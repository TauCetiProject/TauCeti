/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.FullSimplex
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Dirichlet's and Liouville's integrals

For complex exponents with positive real parts, Dirichlet's integrals over the simplex
`V_n = {t ∈ ℝⁿ | t_k ≥ 0, ∑_k t_k ≤ 1}` are (DLMF 5.14.1–5.14.2)

```text
∫_{V_n} (1 − ∑_k t_k)^{z_n − 1} ∏_{k<n} t_k^{z_k − 1} dt = ∏_{k ≤ n} Γ(z_k) / Γ(∑_{k ≤ n} z_k),
∫_{V_n} ∏_{k<n} t_k^{z_k − 1} dt = ∏_{k<n} Γ(z_k) / Γ(1 + ∑_{k<n} z_k),
```

with principal powers of positive reals. The proof is by induction on `n`: slicing the simplex along
its last coordinate `s` (`TauCeti.setIntegral_fullSimplex_eq_iterated`), the integral over
`s ∈ [0, 1 − ∑ y]` is Euler's Beta integral scaled to that interval (`Complex.betaIntegral_scaled`),
which merges the last two exponents into their sum, and `Γ(u) Γ(v) = Γ(u + v) B(u, v)` closes the
induction. The
integrand is integrable because its modulus is, up to a positive constant, the density of the
Dirichlet law with the real parts as shapes, in the chart that drops the slack coordinate
(`TauCeti.Probability.integrable_dirichletChartPDFReal`).

Liouville's integral over the power simplex `{x | x_k > 0, ∑_k (x_k/a_k)^{p_k} ≤ 1}`, for
`a_k, p_k > 0` and `Re α_k > 0`, is (Andrews–Askey–Roy, Cor. 1.8.2)

```text
∫ ∏_k x_k^{α_k − 1} dx = ∏_k (a_k^{α_k} Γ(α_k/p_k) / p_k) / Γ(1 + ∑_k α_k/p_k),
```

by the change of variables `y_k = (x_k/a_k)^{p_k}`, which turns it into the second of Dirichlet's
integrals with the exponents `α_k/p_k`.

## Main results

* `TauCeti.integral_simplex_dirichlet`: DLMF 5.14.2; `TauCeti.integrableOn_simplex_dirichlet`:
  its integrand is integrable on the simplex.
* `TauCeti.lintegral_simplex_dirichlet`: DLMF 5.14.2 for real exponents, as an extended nonnegative
  integral.
* `TauCeti.integral_simplex_prod_cpow`, `TauCeti.integrableOn_simplex_prod_cpow`: DLMF 5.14.1.
* `TauCeti.integral_power_simplex`: Liouville's integral, with the integrability of its integrand.

## References

* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Thm. 1.8.1, p. 32, and Cor. 1.8.2, p. 33.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §12.5, p. 258.
* NIST *Digital Library of Mathematical Functions*, 5.14.1–5.14.2, <https://dlmf.nist.gov/5.14>.

The change of variables for Liouville's integral is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Gamma/Multidimensional/Liouville.lean`.
-/

public section

open Complex Finset MeasureTheory Set WithLp

noncomputable section

namespace TauCeti

/-! ### Dirichlet's integrals on the open simplex -/

/-- The open simplex `{t ∈ ℝⁿ | t_k > 0, ∑_k t_k < 1}`, the interior of the coordinate simplex. -/
private abbrev openSimplex (n : ℕ) : Set (Fin n → ℝ) := {t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}

/-- The open simplex is measurable, being the interior of the coordinate simplex. -/
private theorem measurableSet_openSimplex (n : ℕ) : MeasurableSet (openSimplex n) := by
  simpa only [interior_coordinateSimplex] using
    (isOpen_interior (s := coordinateSimplex (Fin n))).measurableSet

/-- The open simplex and the coordinate simplex agree almost everywhere: the frontier of a convex
set is null. -/
private theorem openSimplex_ae_eq (n : ℕ) : openSimplex n =ᵐ[volume] coordinateSimplex (Fin n) := by
  simpa only [interior_coordinateSimplex] using
    interior_ae_eq_of_null_frontier ((convex_coordinateSimplex (Fin n)).addHaar_frontier volume)

/-- The integrand `(1 − ∑_k t_k)^{z_n − 1} ∏_{k<n} t_k^{z_k − 1}` of Dirichlet's second
integral. -/
private abbrev dirichletIntegrand {n : ℕ} (z : Fin (n + 1) → ℂ) (t : Fin n → ℝ) : ℂ :=
  (1 - ∑ i, (t i : ℂ)) ^ (z (Fin.last n) - 1) * ∏ i : Fin n, (t i : ℂ) ^ (z i.castSucc - 1)

/-- Dirichlet's integrand is measurable. -/
private theorem measurable_dirichletIntegrand {n : ℕ} (z : Fin (n + 1) → ℂ) :
    Measurable (dirichletIntegrand z) := by
  unfold dirichletIntegrand
  fun_prop

/-- On the open simplex, the modulus of Dirichlet's integrand is a positive multiple of the
Dirichlet density with the real parts of the exponents as shapes, read in the chart that drops
the last coordinate. -/
private theorem norm_dirichletIntegrand {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : ∀ i, 0 < (z i).re)
    {t : Fin n → ℝ} (ht : t ∈ openSimplex n) :
    ‖dirichletIntegrand z t‖ =
      (Real.Gamma (∑ i, (z i).re) / ∏ i, Real.Gamma (z i).re)⁻¹ *
        Probability.dirichletChartPDFReal (fun i ↦ (z i).re) (Fin.last n)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finSuccAboveEquiv (Fin.last n)) t) := by
  set σ := finSuccAboveEquiv (Fin.last n)
  set x := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ t
  have hx (i : Fin n) : x (σ i) = t i := by
    simp only [x, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hσ (i : Fin n) : ((σ i : Fin (n + 1))) = i.castSucc := by
    simp [σ, finSuccAboveEquiv_apply]
  have hsum : ∑ j, x j = ∑ i, t i := by
    rw [← σ.sum_comp]
    exact sum_congr rfl fun i _ ↦ hx i
  have hmem : x ∈ Probability.dirichletChartRegion (Fin.last n) := by
    refine Probability.mem_dirichletChartRegion_iff.2 ⟨σ.forall_congr_right.1 fun i ↦ ?_,
      hsum ▸ ht.2⟩
    rw [hx]
    exact ht.1 i
  have hprod : ∏ j, x j ^ ((z j).re - 1) = ∏ i, t i ^ ((z i.castSucc).re - 1) := by
    rw [← σ.prod_comp]
    exact prod_congr rfl fun i _ ↦ by rw [hx, hσ]
  have hC : 0 < Real.Gamma (∑ i, (z i).re) / ∏ i, Real.Gamma (z i).re :=
    div_pos (Real.Gamma_pos_of_pos (sum_pos (fun i _ ↦ hz i) univ_nonempty))
      (prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hz i))
  have hs : 0 < 1 - ∑ i, t i := sub_pos.2 ht.2
  rw [Probability.dirichletChartPDFReal_of_mem _ hmem, hsum, hprod]
  simp only [dirichletIntegrand, norm_mul, norm_prod, mul_assoc, inv_mul_cancel_left₀ hC.ne']
  refine (mul_comm _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun i _ ↦ by
      rw [norm_cpow_eq_rpow_re_of_pos (ht.1 i), sub_re, one_re]
  · rw [show (1 : ℂ) - ∑ i, (t i : ℂ) = ((1 - ∑ i, t i : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos hs, sub_re, one_re]

/-- Dirichlet's integrand is integrable on the open simplex. -/
private theorem integrableOn_dirichletIntegrand {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : ∀ i, 0 < (z i).re) :
    IntegrableOn (dirichletIntegrand z) (openSimplex n) := by
  have hg := ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
    (finSuccAboveEquiv (Fin.last n))).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2
    (Probability.integrable_dirichletChartPDFReal (a := fun i ↦ (z i).re) hz (Fin.last n))
  refine (hg.const_mul (Real.Gamma (∑ i, (z i).re) / ∏ i, Real.Gamma (z i).re)⁻¹).integrableOn.mono'
    (measurable_dirichletIntegrand z).aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_openSimplex n) fun t ht ↦ ?_)
  simp only [Function.comp_apply]
  exact (norm_dirichletIntegrand hz ht).le

/-- Dirichlet's integrand at `(y, s)`: the scaled Beta kernel in `s` times the product over `y`. -/
private theorem dirichletIntegrand_snoc {n : ℕ} (z : Fin (n + 2) → ℂ) (y : Fin n → ℝ) (s : ℝ) :
    dirichletIntegrand z (Fin.snoc y s) =
      (∏ i : Fin n, (y i : ℂ) ^ (z i.castSucc.castSucc - 1)) *
        ((s : ℂ) ^ (z (Fin.last n).castSucc - 1) *
          (((1 - ∑ i, y i : ℝ) : ℂ) - s) ^ (z (Fin.last (n + 1)) - 1)) := by
  simp only [dirichletIntegrand, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  push_cast
  ring_nf

/-- The integral of Dirichlet's integrand over the last coordinate `s ∈ [0, 1 − ∑ y]` of `(y, s)`:
the scaled Beta integral merges the last two exponents. -/
private theorem integral_Icc_dirichletIntegrand_snoc {n : ℕ} (z : Fin (n + 2) → ℂ)
    {y : Fin n → ℝ} (hy : 0 < 1 - ∑ i, y i) :
    ∫ s in Icc 0 (1 - ∑ i, y i), dirichletIntegrand z (Fin.snoc y s) =
      betaIntegral (z (Fin.last n).castSucc) (z (Fin.last (n + 1))) *
        dirichletIntegrand (Fin.snoc (fun i : Fin n ↦ z i.castSucc.castSucc)
          (z (Fin.last n).castSucc + z (Fin.last (n + 1)))) y := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le]
  simp only [dirichletIntegrand_snoc]
  rw [intervalIntegral.integral_const_mul, betaIntegral_scaled _ _ hy]
  simp only [dirichletIntegrand, Fin.snoc_last, Fin.snoc_castSucc]
  push_cast
  ring

/-- Dirichlet's integrand is integrable on the coordinate simplex. -/
private theorem integrableOn_coordinateSimplex_dirichletIntegrand {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : ∀ i, 0 < (z i).re) :
    IntegrableOn (dirichletIntegrand z) (coordinateSimplex (Fin n)) :=
  (integrableOn_dirichletIntegrand hz).congr_set_ae (openSimplex_ae_eq n).symm

/-- **Dirichlet's integral on the coordinate simplex**, by induction on the dimension: the slicing
of the standard simplex along its last coordinate reduces it to the scaled Beta integral. -/
private theorem integral_coordinateSimplex_dirichletIntegrand :
    ∀ {n : ℕ} {z : Fin (n + 1) → ℂ}, (∀ i, 0 < (z i).re) →
      ∫ t in coordinateSimplex (Fin n), dirichletIntegrand z t =
        (∏ i, Gamma (z i)) / Gamma (∑ i, z i)
  | 0, z, hz => by
    have h : coordinateSimplex (Fin 0) = univ := by ext t; simp [mem_coordinateSimplex]
    simp [h, dirichletIntegrand, Gamma_ne_zero_of_re_pos (hz 0), volume_pi,
      measureReal_def]
  | n + 1, z, hz => by
    set u := z (Fin.last n).castSucc
    set v := z (Fin.last (n + 1))
    set z' : Fin (n + 1) → ℂ := Fin.snoc (fun i : Fin n ↦ z i.castSucc.castSucc) (u + v)
    have huv : 0 < (u + v).re := by rw [add_re]; exact add_pos (hz _) (hz _)
    have hz' : ∀ i, 0 < (z' i).re := Fin.lastCases (by simpa [z'] using huv)
      fun i ↦ by simpa [z'] using hz _
    -- transport to the standard simplex `Δⁿ⁺¹` and slice it along the last coordinate
    have hmp := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have hemb := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.measurableEmbedding
    have hΔ : ofLp ⁻¹' coordinateSimplex (Fin (n + 1)) = fullSimplex (n + 1) := by
      ext x
      simp [mem_coordinateSimplex]
    have hint : IntegrableOn (fun x ↦ dirichletIntegrand z (ofLp x)) (fullSimplex (n + 1)) :=
      hΔ ▸ (hmp.integrableOn_comp_preimage hemb).2
        (integrableOn_coordinateSimplex_dirichletIntegrand hz)
    have hslice (y : Fin n → ℝ) (hy : y ∈ openSimplex n) :
        ∫ s in Icc 0 (1 - ∑ i, y i),
            dirichletIntegrand z (ofLp (toLp 2 ((Fin.last n).insertNth s y))) =
          betaIntegral u v * dirichletIntegrand z' y := by
      simp only [Fin.insertNth_last']
      exact integral_Icc_dirichletIntegrand_snoc z (sub_pos.2 hy.2)
    rw [← hmp.setIntegral_preimage_emb hemb, hΔ,
      setIntegral_fullSimplex_eq_iterated hint (Fin.last n),
      ← setIntegral_congr_set (openSimplex_ae_eq n),
      setIntegral_congr_fun (measurableSet_openSimplex n) hslice,
      setIntegral_congr_set (openSimplex_ae_eq n), integral_const_mul,
      integral_coordinateSimplex_dirichletIntegrand hz']
    have hΓ := Gamma_mul_Gamma_eq_betaIntegral (hz (Fin.last n).castSucc) (hz (Fin.last (n + 1)))
    simp only [z', Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    rw [show ∑ i : Fin n, z i.castSucc.castSucc + (u + v) =
      ∑ i : Fin n, z i.castSucc.castSucc + u + v by ring]
    linear_combination (-(∏ i : Fin n, Gamma (z i.castSucc.castSucc)) /
      Gamma (∑ i : Fin n, z i.castSucc.castSucc + u + v)) * hΓ

/-! ### Dirichlet's integrals -/

/-- The integrand of Dirichlet's second integral (DLMF 5.14.2) is integrable on the simplex, for
exponents with positive real parts. -/
theorem integrableOn_simplex_dirichlet {n : ℕ} (z : Fin (n + 1) → ℂ) (hz : ∀ i, 0 < (z i).re) :
    IntegrableOn (fun t : Fin n → ℝ ↦
        (1 - ∑ i, (t i : ℂ)) ^ (z (Fin.last n) - 1) * ∏ i : Fin n, (t i : ℂ) ^ (z i.castSucc - 1))
      {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} := by
  have h : coordinateSimplex (Fin n) = {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} :=
    Set.ext (mem_coordinateSimplex (Fin n))
  exact h ▸ integrableOn_coordinateSimplex_dirichletIntegrand hz

/-- **Dirichlet's integral** (DLMF 5.14.2): for `z : Fin (n + 1) → ℂ` with `Re z_k > 0`,
`∫_{V_n} (1 − ∑_k t_k)^{z_n − 1} ∏_{k<n} t_k^{z_k − 1} dt = ∏_{k ≤ n} Γ(z_k) / Γ(∑_{k ≤ n} z_k)`
over the simplex `V_n = {t | t_k ≥ 0, ∑_k t_k ≤ 1}`. -/
theorem integral_simplex_dirichlet {n : ℕ} (z : Fin (n + 1) → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ∫ t in {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1},
        (1 - ∑ i, (t i : ℂ)) ^ (z (Fin.last n) - 1) * ∏ i : Fin n, (t i : ℂ) ^ (z i.castSucc - 1) =
      (∏ i, Gamma (z i)) / Gamma (∑ i, z i) := by
  have h : coordinateSimplex (Fin n) = {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} :=
    Set.ext (mem_coordinateSimplex (Fin n))
  exact h ▸ integral_coordinateSimplex_dirichletIntegrand hz

/-- **Dirichlet's integral** (DLMF 5.14.2) for real exponents, in the form of an extended
nonnegative integral: for `s : Fin (n + 1) → ℝ` with `s_k > 0`,
`∫_{V_n} (1 − ∑_k t_k)^{s_n − 1} ∏_{k<n} t_k^{s_k − 1} dt = ∏_{k ≤ n} Γ(s_k) / Γ(∑_{k ≤ n} s_k)`
over the simplex `V_n = {t | t_k ≥ 0, ∑_k t_k ≤ 1}`. -/
theorem lintegral_simplex_dirichlet {n : ℕ} (s : Fin (n + 1) → ℝ) (hs : ∀ i, 0 < s i) :
    ∫⁻ t in {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1},
        ENNReal.ofReal ((1 - ∑ i, t i) ^ (s (Fin.last n) - 1) *
          ∏ i : Fin n, t i ^ (s i.castSucc - 1)) =
      ENNReal.ofReal ((∏ i, Real.Gamma (s i)) / Real.Gamma (∑ i, s i)) := by
  set V := {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}
  have hV : MeasurableSet V := by measurability
  have hs' : ∀ i, 0 < (s i : ℂ).re := by simpa using hs
  -- On the simplex the integrand is the complex one at the exponents `s`.
  have hcast : EqOn (fun t : Fin n → ℝ ↦ (1 - ∑ i, (t i : ℂ)) ^ ((s (Fin.last n) : ℂ) - 1) *
      ∏ i : Fin n, (t i : ℂ) ^ ((s i.castSucc : ℂ) - 1))
      (fun t ↦ (((1 - ∑ i, t i) ^ (s (Fin.last n) - 1) *
        ∏ i : Fin n, t i ^ (s i.castSucc - 1) : ℝ) : ℂ)) V := fun t ht ↦ by
    simp only [ofReal_mul, ofReal_prod, ofReal_cpow (sub_nonneg.2 ht.2), ofReal_cpow (ht.1 _),
      ofReal_sub, ofReal_sum, ofReal_one]
  have hint := ((integrableOn_simplex_dirichlet (fun i ↦ (s i : ℂ)) hs').congr_fun hcast hV).re
  simp only [RCLike.re_eq_complex_re, ofReal_re] at hint
  have hval := integral_simplex_dirichlet (fun i ↦ (s i : ℂ)) hs'
  rw [setIntegral_congr_fun hV hcast, integral_complex_ofReal] at hval
  simp only [Gamma_ofReal, ← ofReal_prod, ← ofReal_sum, ← ofReal_div, ofReal_inj] at hval
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hV fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.2 ht.2) _)
      (prod_nonneg fun i _ ↦ Real.rpow_nonneg (ht.1 i) _))]

/-- The exponents of the second integral with `z_n = 1` appended. -/
private theorem re_snoc_one_pos {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, 0 < (z i).re) :
    ∀ i, 0 < ((Fin.snoc z 1 : Fin (n + 1) → ℂ) i).re :=
  Fin.lastCases (by simp) fun i ↦ by simpa using hz i

/-- The integrand of Dirichlet's first integral (DLMF 5.14.1) is integrable on the simplex, for
exponents with positive real parts. -/
theorem integrableOn_simplex_prod_cpow {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, 0 < (z i).re) :
    IntegrableOn (fun t : Fin n → ℝ ↦ ∏ i, (t i : ℂ) ^ (z i - 1))
      {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} := by
  simpa using integrableOn_simplex_dirichlet _ (re_snoc_one_pos hz)

/-- **Dirichlet's integral** (DLMF 5.14.1): for `z : Fin n → ℂ` with `Re z_k > 0`,
`∫_{V_n} ∏_k t_k^{z_k − 1} dt = ∏_k Γ(z_k) / Γ(1 + ∑_k z_k)` over the simplex
`V_n = {t | t_k ≥ 0, ∑_k t_k ≤ 1}`. -/
theorem integral_simplex_prod_cpow {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ∫ t in {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}, ∏ i, (t i : ℂ) ^ (z i - 1) =
      (∏ i, Gamma (z i)) / Gamma (1 + ∑ i, z i) := by
  rw [add_comm 1 (∑ i, z i)]
  simpa [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc] using
    integral_simplex_dirichlet _ (re_snoc_one_pos hz)

/-! ### Liouville's integral -/

/-- The simplex `{y | y_k > 0, ∑_k y_k ≤ 1}` with positive coordinates. -/
private abbrev posSimplex (n : ℕ) : Set (Fin n → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i ≤ 1}

/-- The substitution `x_k = a_k y_k^{1/p_k}` from the simplex to the power simplex. -/
private abbrev powerSimplexMap {n : ℕ} (a p : Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  a i * y i ^ (p i)⁻¹

/-- The derivative of `powerSimplexMap`: the diagonal map with entries `a_k p_k⁻¹ y_k^{1/p_k − 1}`.
-/
private abbrev powerSimplexDeriv {n : ℕ} (a p : Fin n → ℝ) (y : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.piMap fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (a i * (p i)⁻¹ * y i ^ ((p i)⁻¹ - 1))

/-- `powerSimplexMap` has derivative `powerSimplexDeriv` at points with positive coordinates. -/
private theorem hasFDerivAt_powerSimplexMap {n : ℕ} (a p : Fin n → ℝ) {y : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) : HasFDerivAt (powerSimplexMap a p) (powerSimplexDeriv a p y) y := by
  refine hasFDerivAt_pi.2 fun i ↦ ?_
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) i y).rpow_const (p := (p i)⁻¹)
    (Or.inl (hy i).ne')).const_mul (a i)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  ring

/-- `(x_k / a_k)^{p_k}` undoes the substitution `x_k = a_k y_k^{1/p_k}`. -/
private theorem powerSimplexMap_div_rpow {n : ℕ} {a p y : Fin n → ℝ} {i : Fin n} (ha : 0 < a i)
    (hp : 0 < p i) (hy : 0 < y i) :
    (powerSimplexMap a p y i / a i) ^ p i = y i := by
  simp only [powerSimplexMap, mul_div_cancel_left₀ _ ha.ne', Real.rpow_inv_rpow hy.le hp.ne']

/-- The substitution `x_k = a_k y_k^{1/p_k}` maps the simplex onto the power simplex. -/
private theorem image_powerSimplexMap {n : ℕ} {a p : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) :
    powerSimplexMap a p '' posSimplex n = {x | (∀ i, 0 < x i) ∧ ∑ i, (x i / a i) ^ p i ≤ 1} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i ↦ mul_pos (ha i) (Real.rpow_pos_of_pos (hy.1 i) _),
      by simpa only [powerSimplexMap_div_rpow (ha _) (hp _) (hy.1 _)] using hy.2⟩
  · intro hx
    have hxa (i : Fin n) : 0 < x i / a i := div_pos (hx.1 i) (ha i)
    refine ⟨fun i ↦ (x i / a i) ^ p i,
      ⟨fun i ↦ Real.rpow_pos_of_pos (hxa i) _, hx.2⟩, funext fun i ↦ ?_⟩
    simp only [powerSimplexMap, Real.rpow_rpow_inv (hxa i).le (hp i).ne',
      mul_div_cancel₀ _ (ha i).ne']

/-- The substitution `x_k = a_k y_k^{1/p_k}` turns `∏_k x_k^{α_k − 1} dx` into
`∏_k (a_k^{α_k}/p_k) y_k^{α_k/p_k − 1} dy` on the simplex. -/
private theorem abs_det_smul_powerSimplexMap {n : ℕ} {a p : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (α : Fin n → ℂ) {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) :
    |(powerSimplexDeriv a p y).det| • ∏ i, (powerSimplexMap a p y i : ℂ) ^ (α i - 1) =
      (∏ i, (a i : ℂ) ^ α i / p i) * ∏ i, (y i : ℂ) ^ (α i / p i - 1) := by
  rw [ContinuousLinearMap.det_piMap]
  simp only [ContinuousLinearMap.det_toSpanSingleton]
  rw [abs_of_pos (prod_pos fun i _ ↦ mul_pos (mul_pos (ha i) (inv_pos.2 (hp i)))
      (Real.rpow_pos_of_pos (hy i) _)), Complex.real_smul, ofReal_prod, ← prod_mul_distrib,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦
    Complex.ofReal_mul_cpow_mul_rpow_inv_sub_one (ha i).ne' (hy i) (α i)

/-- The substitution `x_k = a_k y_k^{1/p_k}` maps `{y | y_k > 0, ∑_k y_k ≤ 1}` onto the power
simplex `{x | x_k > 0, ∑_k (x_k/a_k)^{p_k} ≤ 1}` and turns `∏_k x_k^{α_k − 1} dx` into
`∏_k (a_k^{α_k}/p_k) y_k^{α_k/p_k − 1} dy`. -/
private theorem powerSimplex_change {n : ℕ} (a p : Fin n → ℝ) (α : Fin n → ℂ)
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) :
    (IntegrableOn (fun x : Fin n → ℝ ↦ ∏ i, (x i : ℂ) ^ (α i - 1))
        {x | (∀ i, 0 < x i) ∧ ∑ i, (x i / a i) ^ p i ≤ 1} ↔
      IntegrableOn (fun y : Fin n → ℝ ↦ ∏ i, (y i : ℂ) ^ (α i / p i - 1)) (posSimplex n)) ∧
    ∫ x in {x : Fin n → ℝ | (∀ i, 0 < x i) ∧ ∑ i, (x i / a i) ^ p i ≤ 1},
        ∏ i, (x i : ℂ) ^ (α i - 1) =
      (∏ i, (a i : ℂ) ^ α i / p i) *
        ∫ y in posSimplex n, ∏ i, (y i : ℂ) ^ (α i / p i - 1) := by
  set C : ℂ := ∏ i, (a i : ℂ) ^ α i / p i
  have hS : MeasurableSet (posSimplex n) := by
    simp only [posSimplex, ofPred_and, ofPred_forall]
    measurability
  have hderiv (y : Fin n → ℝ) (hy : y ∈ posSimplex n) :
      HasFDerivWithinAt (powerSimplexMap a p) (powerSimplexDeriv a p y) (posSimplex n) y :=
    (hasFDerivAt_powerSimplexMap a p hy.1).hasFDerivWithinAt
  have hinj : InjOn (powerSimplexMap a p) (posSimplex n) := fun y hy w hw h ↦ funext fun i ↦ by
    rw [← powerSimplexMap_div_rpow (ha i) (hp i) (hy.1 i),
      ← powerSimplexMap_div_rpow (ha i) (hp i) (hw.1 i), h]
  have heq : (fun y ↦ |(powerSimplexDeriv a p y).det| •
      ∏ i, (powerSimplexMap a p y i : ℂ) ^ (α i - 1)) =ᵐ[volume.restrict (posSimplex n)]
      fun y ↦ C * ∏ i, (y i : ℂ) ^ (α i / p i - 1) :=
    ae_restrict_of_forall_mem hS fun y hy ↦ abs_det_smul_powerSimplexMap ha hp α hy.1
  have hC : C ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ div_ne_zero
    (cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 (ha i).ne'))) (ofReal_ne_zero.2 (hp i).ne')
  rw [← image_powerSimplexMap ha hp]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hderiv hinj,
      IntegrableOn, IntegrableOn, integrable_congr heq]
    exact integrable_const_mul_iff hC.isUnit _
  · rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hderiv hinj,
      integral_congr_ae heq, integral_const_mul]

/-- **Liouville's integral over a power simplex** (Andrews–Askey–Roy, Cor. 1.8.2): for
`a_k > 0`, `p_k > 0` and `Re α_k > 0`, the function `∏_k x_k^{α_k − 1}` is integrable on
`V = {x | x_k > 0, ∑_k (x_k/a_k)^{p_k} ≤ 1}`, and
`∫_V ∏_k x_k^{α_k − 1} dx = ∏_k (a_k^{α_k} Γ(α_k/p_k) / p_k) / Γ(1 + ∑_k α_k/p_k)`. -/
theorem integral_power_simplex {n : ℕ} (a p : Fin n → ℝ) (ha : ∀ k, 0 < a k)
    (hp : ∀ k, 0 < p k) (α : Fin n → ℂ) (hα : ∀ k, 0 < (α k).re) :
    IntegrableOn (fun x : Fin n → ℝ ↦ ∏ k, (x k : ℂ) ^ (α k - 1))
        {x | (∀ k, 0 < x k) ∧ ∑ k, (x k / a k) ^ p k ≤ 1} ∧
      ∫ x in {x : Fin n → ℝ | (∀ k, 0 < x k) ∧ ∑ k, (x k / a k) ^ p k ≤ 1},
          ∏ k, (x k : ℂ) ^ (α k - 1) =
        (∏ k, (a k : ℂ) ^ α k * Gamma (α k / p k) / p k) / Gamma (1 + ∑ k, α k / p k) := by
  have hβ (k : Fin n) : 0 < (α k / p k).re := by
    rw [div_ofReal_re]
    exact div_pos (hα k) (hp k)
  -- the simplex with positive coordinates differs from the closed simplex by a null set
  have hS : posSimplex n =ᵐ[volume] {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
    filter_upwards [openSimplex_ae_eq n] with y hy
    exact ⟨fun h ↦ ⟨fun i ↦ (h.1 i).le, h.2⟩,
      fun h ↦ ⟨(hy.2 ((mem_coordinateSimplex _ _).2 h)).1, h.2⟩⟩
  have hc := powerSimplex_change a p α ha hp
  refine ⟨hc.1.2 ((integrableOn_simplex_prod_cpow _ hβ).congr_set_ae hS), ?_⟩
  rw [hc.2, setIntegral_congr_set hS, integral_simplex_prod_cpow _ hβ, mul_div_assoc',
    ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun k _ ↦ by ring

end TauCeti
