/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant
import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# Dirichlet's and Liouville's integrals

For complex exponents with positive real parts, Dirichlet's integrals over the simplex
`V_n = {t ∈ ℝⁿ | t_k ≥ 0, ∑_k t_k ≤ 1}` are (DLMF 5.14.1–5.14.2)

```text
∫_{V_n} (1 − ∑_k t_k)^{z_n − 1} ∏_{k<n} t_k^{z_k − 1} dt = ∏_{k ≤ n} Γ(z_k) / Γ(∑_{k ≤ n} z_k),
∫_{V_n} ∏_{k<n} t_k^{z_k − 1} dt = ∏_{k<n} Γ(z_k) / Γ(1 + ∑_{k<n} z_k),
```

with principal powers of positive reals. The proof is by induction on `n`: splitting off the last
coordinate `s` of a point `(y, s)` of the open simplex, the integral over `s ∈ (0, 1 − ∑ y)` is
Euler's Beta integral scaled to that interval (`Complex.betaIntegral_scaled`), which merges the
last two exponents into their sum, and `Γ(u) Γ(v) = Γ(u + v) B(u, v)` closes the induction. The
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

open Complex Finset MeasureTheory Set

noncomputable section

namespace TauCeti

/-! ### Dirichlet's integrals on the open simplex -/

/-- The open simplex `{t ∈ ℝⁿ | t_k > 0, ∑_k t_k < 1}`. -/
private abbrev openSimplex (n : ℕ) : Set (Fin n → ℝ) := {t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}

/-- The open simplex is measurable. -/
private theorem measurableSet_openSimplex (n : ℕ) : MeasurableSet (openSimplex n) := by
  simp only [openSimplex, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
    (measurable_pi_apply i)).inter (measurableSet_lt (by fun_prop) measurable_const)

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
  rw [Probability.dirichletChartPDFReal_of_mem _ hmem, hsum, hprod, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hC.ne', one_mul, dirichletIntegrand, norm_mul, norm_prod, mul_comm]
  congr 1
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
    ((ae_restrict_iff' (measurableSet_openSimplex n)).2
      (Filter.Eventually.of_forall fun t ht ↦ ?_))
  rw [norm_dirichletIntegrand hz ht]
  rfl

/-- A point `(y, s)` lies in the open simplex exactly when `y` does and `0 < s < 1 − ∑ y`. -/
private theorem snoc_mem_openSimplex_iff {n : ℕ} (y : Fin n → ℝ) (s : ℝ) :
    (Fin.snoc y s : Fin (n + 1) → ℝ) ∈ openSimplex n.succ ↔
      y ∈ openSimplex n ∧ s ∈ Ioo 0 (1 - ∑ i, y i) := by
  simp only [openSimplex, mem_ofPred_eq, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.sum_univ_castSucc, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hy, hs⟩, hsum⟩
    exact ⟨⟨hy, by linarith⟩, hs, by linarith⟩
  · rintro ⟨⟨hy, -⟩, hs, hsum⟩
    exact ⟨⟨hy, hs⟩, by linarith⟩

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

/-- The integral of Dirichlet's integrand over the last coordinate `s` of `(y, s)`: the scaled
Beta integral merges the last two exponents. -/
private theorem integral_indicator_dirichletIntegrand_snoc {n : ℕ} (z : Fin (n + 2) → ℂ)
    (y : Fin n → ℝ) :
    ∫ s, (openSimplex (n + 1)).indicator (dirichletIntegrand z) (Fin.snoc y s) =
      betaIntegral (z (Fin.last n).castSucc) (z (Fin.last (n + 1))) *
        (openSimplex n).indicator (dirichletIntegrand (Fin.snoc
          (fun i : Fin n ↦ z i.castSucc.castSucc) (z (Fin.last n).castSucc + z (Fin.last (n + 1)))))
          y := by
  by_cases hy : y ∈ openSimplex n
  · have ha : 0 < 1 - ∑ i, y i := sub_pos.2 hy.2
    have hind : (fun s ↦ (openSimplex (n + 1)).indicator (dirichletIntegrand z)
        (Fin.snoc y s)) = (Ioo 0 (1 - ∑ i, y i)).indicator
          fun s ↦ dirichletIntegrand z (Fin.snoc y s) := by
      funext s
      simp only [indicator, snoc_mem_openSimplex_iff, hy, true_and]
    rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha.le, indicator_of_mem hy]
    simp only [dirichletIntegrand_snoc]
    rw [intervalIntegral.integral_const_mul, betaIntegral_scaled _ _ ha]
    simp only [dirichletIntegrand, Fin.snoc_last, Fin.snoc_castSucc]
    push_cast
    ring
  · have h0 (s : ℝ) : (openSimplex (n + 1)).indicator (dirichletIntegrand z) (Fin.snoc y s) = 0 :=
      indicator_of_notMem (fun h ↦ hy ((snoc_mem_openSimplex_iff y s).1 h).1) _
    simp [h0, indicator_of_notMem hy]

/-- **Dirichlet's integral on the open simplex**, by induction on the dimension. -/
private theorem integral_openSimplex_dirichletIntegrand :
    ∀ {n : ℕ} {z : Fin (n + 1) → ℂ}, (∀ i, 0 < (z i).re) →
      ∫ t in openSimplex n, dirichletIntegrand z t = (∏ i, Gamma (z i)) / Gamma (∑ i, z i)
  | 0, z, hz => by
    have h : openSimplex 0 = univ := by ext t; simp [openSimplex]
    simp [h, dirichletIntegrand, Gamma_ne_zero_of_re_pos (hz 0), volume_pi,
      measureReal_def]
  | n + 1, z, hz => by
    set u := z (Fin.last n).castSucc
    set v := z (Fin.last (n + 1))
    set z' : Fin (n + 1) → ℂ := Fin.snoc (fun i : Fin n ↦ z i.castSucc.castSucc) (u + v)
    have huv : 0 < (u + v).re := by rw [add_re]; exact add_pos (hz _) (hz _)
    have hz' : ∀ i, 0 < (z' i).re := Fin.lastCases (by simpa [z'] using huv)
      fun i ↦ by simpa [z'] using hz _
    have hslice := integral_indicator_dirichletIntegrand_snoc z
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
    have hint : Integrable (fun p ↦ (openSimplex (n + 1)).indicator (dirichletIntegrand z)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm p))
        (volume.prod volume) :=
      hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.2
        ((integrable_indicator_iff (measurableSet_openSimplex _)).2
          (integrableOn_dirichletIntegrand hz))
    rw [← integral_indicator (measurableSet_openSimplex _), ← hmp.integral_comp',
      Measure.volume_eq_prod, integral_prod_symm _ hint]
    -- the inverse splitting map inserts the last coordinate: `Fin.insertNthEquiv` is
    -- `Fin.insertNth` by definition
    have hins (y : Fin n → ℝ) (s : ℝ) :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm (s, y) =
          Fin.snoc y s :=
      Fin.insertNth_last' s y
    simp only [hins, hslice]
    rw [integral_const_mul, integral_indicator (measurableSet_openSimplex _),
      integral_openSimplex_dirichletIntegrand hz']
    have hΓ := Gamma_mul_Gamma_eq_betaIntegral (hz (Fin.last n).castSucc) (hz (Fin.last (n + 1)))
    simp only [z', Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    rw [show ∑ i : Fin n, z i.castSucc.castSucc + (u + v) =
      ∑ i : Fin n, z i.castSucc.castSucc + u + v by ring]
    linear_combination (-(∏ i : Fin n, Gamma (z i.castSucc.castSucc)) /
      Gamma (∑ i : Fin n, z i.castSucc.castSucc + u + v)) * hΓ

/-- The open simplex and the closed simplex differ by a null set: the coordinate hyperplanes and
the face `∑_k t_k = 1`. -/
private theorem openSimplex_ae_eq (n : ℕ) :
    openSimplex n =ᵐ[volume] {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} := by
  set S := {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}
  set S' := {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i < 1}
  -- the face `∑_k t_k = 1` is null, since the closed and the half-open simplex have the same
  -- finite volume
  have hle := volume_setOf_forall_nonneg_and_sum_mul_le (ι := Fin n) (fun _ ↦ one_pos)
    zero_le_one
  have hlt := volume_setOf_forall_nonneg_and_sum_mul_lt (ι := Fin n) (fun _ ↦ one_pos) one_pos
  simp only [one_mul] at hle hlt
  have hS' : MeasurableSet S' := by
    simp only [S', ofPred_and, ofPred_forall]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
      (measurable_pi_apply i)).inter (measurableSet_lt (by fun_prop) measurable_const)
  have hface : S' =ᵐ[volume] S := ae_eq_of_subset_of_measure_ge (fun t ht ↦ ⟨ht.1, ht.2.le⟩)
    (hle.trans hlt.symm).le hS'.nullMeasurableSet (hle ▸ ENNReal.ofReal_ne_top)
  -- the coordinate hyperplanes are null
  have hN : ∀ᵐ t : Fin n → ℝ, ∀ i, t i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    have h := Measure.pi_hyperplane (fun _ : Fin n ↦ (volume : Measure ℝ)) i 0
    rw [← volume_pi] at h
    exact measure_mono_null (fun t ht ↦ not_not.1 ht) h
  filter_upwards [hN, hface] with t ht htS
  rw [← htS]
  exact ⟨fun h ↦ ⟨fun i ↦ (h.1 i).le, h.2⟩,
    fun h ↦ ⟨fun i ↦ (h.1 i).lt_of_ne (ht i).symm, h.2⟩⟩

/-! ### Dirichlet's integrals -/

/-- The integrand of Dirichlet's second integral (DLMF 5.14.2) is integrable on the simplex, for
exponents with positive real parts. -/
theorem integrableOn_simplex_dirichlet {n : ℕ} (z : Fin (n + 1) → ℂ) (hz : ∀ i, 0 < (z i).re) :
    IntegrableOn (fun t : Fin n → ℝ ↦
        (1 - ∑ i, (t i : ℂ)) ^ (z (Fin.last n) - 1) * ∏ i : Fin n, (t i : ℂ) ^ (z i.castSucc - 1))
      {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} :=
  (integrableOn_dirichletIntegrand hz).congr_set_ae (openSimplex_ae_eq n).symm

/-- **Dirichlet's integral** (DLMF 5.14.2): for `z : Fin (n + 1) → ℂ` with `Re z_k > 0`,
`∫_{V_n} (1 − ∑_k t_k)^{z_n − 1} ∏_{k<n} t_k^{z_k − 1} dt = ∏_{k ≤ n} Γ(z_k) / Γ(∑_{k ≤ n} z_k)`
over the simplex `V_n = {t | t_k ≥ 0, ∑_k t_k ≤ 1}`. -/
theorem integral_simplex_dirichlet {n : ℕ} (z : Fin (n + 1) → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ∫ t in {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1},
        (1 - ∑ i, (t i : ℂ)) ^ (z (Fin.last n) - 1) * ∏ i : Fin n, (t i : ℂ) ^ (z i.castSucc - 1) =
      (∏ i, Gamma (z i)) / Gamma (∑ i, z i) := by
  rw [← setIntegral_congr_set (openSimplex_ae_eq n)]
  exact integral_openSimplex_dirichletIntegrand hz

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
  simpa [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, add_comm] using
    integral_simplex_dirichlet _ (re_snoc_one_pos hz)

/-! ### Liouville's integral -/

/-- The weight of the substitution `x = a y^{1/p}`: the Jacobian factor `a p⁻¹ y^{1/p − 1}` times
the power `x^{α − 1}` is `(a^α / p) y^{α/p − 1}`. -/
private theorem powerSimplex_weight {a p y : ℝ} (ha : 0 < a) (hy : 0 < y) (α : ℂ) :
    ((a * p⁻¹ * y ^ (p⁻¹ - 1) : ℝ) : ℂ) * ((a * y ^ p⁻¹ : ℝ) : ℂ) ^ (α - 1) =
      (a : ℂ) ^ α / p * (y : ℂ) ^ (α / p - 1) := by
  have ha₀ : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hy₀ : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [ofReal_mul a (y ^ p⁻¹), ofReal_mul_cpow ha.le, ← cpow_mul_ofReal_nonneg hy.le,
    ofReal_mul, ofReal_mul, ofReal_cpow hy.le, ofReal_inv]
  have hA : (a : ℂ) * (a : ℂ) ^ (α - 1) = (a : ℂ) ^ α := by
    nth_rw 1 [← cpow_one (a : ℂ)]
    rw [← cpow_add _ _ ha₀, add_sub_cancel]
  have hY : (y : ℂ) ^ ((p : ℂ)⁻¹ - 1 : ℂ) * (y : ℂ) ^ ((p : ℂ)⁻¹ * (α - 1)) =
      (y : ℂ) ^ (α / p - 1) := by
    rw [← cpow_add _ _ hy₀]
    ring_nf
  push_cast
  linear_combination (p : ℂ)⁻¹ * (y : ℂ) ^ ((p : ℂ)⁻¹ - 1 : ℂ) *
    (y : ℂ) ^ ((p : ℂ)⁻¹ * (α - 1)) * hA + (a : ℂ) ^ α / p * hY

/-- The simplex `{y | y_k > 0, ∑_k y_k ≤ 1}` with positive coordinates. -/
private abbrev posSimplex (n : ℕ) : Set (Fin n → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i ≤ 1}

/-- The substitution `x_k = a_k y_k^{1/p_k}` from the simplex to the power simplex. -/
private abbrev powerSimplexMap {n : ℕ} (a p : Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  a i * y i ^ (p i)⁻¹

/-- The derivative of `powerSimplexMap`: the diagonal map with entries `a_k p_k⁻¹ y_k^{1/p_k − 1}`.
-/
private abbrev powerSimplexDeriv {n : ℕ} (a p : Fin n → ℝ) (y : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ
    (a i * (p i)⁻¹ * y i ^ ((p i)⁻¹ - 1))).comp (ContinuousLinearMap.proj i)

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
private theorem powerSimplexMap_div_rpow {n : ℕ} {a p : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) (i : Fin n) :
    (powerSimplexMap a p y i / a i) ^ p i = y i := by
  simp only [powerSimplexMap, mul_div_cancel_left₀ _ (ha i).ne', ← Real.rpow_mul (hy i).le,
    inv_mul_cancel₀ (hp i).ne', Real.rpow_one]

/-- The substitution `x_k = a_k y_k^{1/p_k}` maps the simplex onto the power simplex. -/
private theorem image_powerSimplexMap {n : ℕ} {a p : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) :
    powerSimplexMap a p '' posSimplex n = {x | (∀ i, 0 < x i) ∧ ∑ i, (x i / a i) ^ p i ≤ 1} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i ↦ mul_pos (ha i) (Real.rpow_pos_of_pos (hy.1 i) _),
      by simpa only [powerSimplexMap_div_rpow ha hp hy.1] using hy.2⟩
  · intro hx
    have hxa (i : Fin n) : 0 < x i / a i := div_pos (hx.1 i) (ha i)
    refine ⟨fun i ↦ (x i / a i) ^ p i,
      ⟨fun i ↦ Real.rpow_pos_of_pos (hxa i) _, hx.2⟩, funext fun i ↦ ?_⟩
    simp only [powerSimplexMap, ← Real.rpow_mul (hxa i).le, mul_inv_cancel₀ (hp i).ne',
      Real.rpow_one, mul_div_cancel₀ _ (ha i).ne']

/-- The substitution `x_k = a_k y_k^{1/p_k}` turns `∏_k x_k^{α_k − 1} dx` into
`∏_k (a_k^{α_k}/p_k) y_k^{α_k/p_k − 1} dy` on the simplex. -/
private theorem abs_det_smul_powerSimplexMap {n : ℕ} {a p : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (α : Fin n → ℂ) {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) :
    |(powerSimplexDeriv a p y).det| • ∏ i, (powerSimplexMap a p y i : ℂ) ^ (α i - 1) =
      (∏ i, (a i : ℂ) ^ α i / p i) * ∏ i, (y i : ℂ) ^ (α i / p i - 1) := by
  rw [ContinuousLinearMap.det_pi]
  simp only [ContinuousLinearMap.det_toSpanSingleton]
  rw [abs_of_pos (prod_pos fun i _ ↦ mul_pos (mul_pos (ha i) (inv_pos.2 (hp i)))
      (Real.rpow_pos_of_pos (hy i) _)), Complex.real_smul, ofReal_prod, ← prod_mul_distrib,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ powerSimplex_weight (ha i) (hy i) (α i)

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
    exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
      (measurable_pi_apply i)).inter (measurableSet_le (by fun_prop) measurable_const)
  have hderiv (y : Fin n → ℝ) (hy : y ∈ posSimplex n) :
      HasFDerivWithinAt (powerSimplexMap a p) (powerSimplexDeriv a p y) (posSimplex n) y :=
    (hasFDerivAt_powerSimplexMap a p hy.1).hasFDerivWithinAt
  have hinj : InjOn (powerSimplexMap a p) (posSimplex n) := fun y hy w hw h ↦ funext fun i ↦ by
    rw [← powerSimplexMap_div_rpow ha hp hy.1 i, ← powerSimplexMap_div_rpow ha hp hw.1 i, h]
  have heq : (fun y ↦ |(powerSimplexDeriv a p y).det| •
      ∏ i, (powerSimplexMap a p y i : ℂ) ^ (α i - 1)) =ᵐ[volume.restrict (posSimplex n)]
      fun y ↦ C * ∏ i, (y i : ℂ) ^ (α i / p i - 1) :=
    (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun y hy ↦
      abs_det_smul_powerSimplexMap ha hp α hy.1)
  have hC : C ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ div_ne_zero
    (cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 (ha i).ne'))) (ofReal_ne_zero.2 (hp i).ne')
  rw [← image_powerSimplexMap ha hp]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hderiv hinj,
      IntegrableOn, IntegrableOn, integrable_congr heq]
    exact ⟨fun h ↦ by
      simpa only [← mul_assoc, inv_mul_cancel₀ hC, one_mul] using h.const_mul C⁻¹,
      fun h ↦ h.const_mul C⟩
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
    exact ⟨fun h ↦ ⟨fun i ↦ (h.1 i).le, h.2⟩, fun h ↦ ⟨(hy.2 h).1, h.2⟩⟩
  have hc := powerSimplex_change a p α ha hp
  refine ⟨hc.1.2 ((integrableOn_simplex_prod_cpow _ hβ).congr_set_ae hS), ?_⟩
  rw [hc.2, setIntegral_congr_set hS, integral_simplex_prod_cpow _ hβ, mul_div_assoc',
    ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun k _ ↦ by ring

end TauCeti
