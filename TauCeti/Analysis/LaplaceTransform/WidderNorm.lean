/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.LaplaceTransform.Improper.PostWidder
import TauCeti.Analysis.LaplaceTransform.PostWidder
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Probability.Distributions.Gamma.Lipschitz
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The Widder norm and Lipschitz functions

The Widder norm of a function `r` on `(0, ∞)` with values in a normed space is
`‖r‖_W = sup_{x > 0, k ≥ 0} x ^ (k + 1) / k! * ‖r⁽ᵏ⁾(x)‖`, an extended nonnegative real number.
Suppose `Φ` takes values in a complex Banach space.
If `Φ` is Lipschitz on `[0, ∞)` with `Φ 0 = 0` and `r x = x * (𝓛Φ)(x)` for `x > 0`, so that `r` is
the Laplace–Stieltjes transform of `Φ`, then `‖r‖_W` is the best Lipschitz constant of `Φ`.

## Main definitions

* `TauCeti.widderNorm r`: the Widder norm of `r : ℝ → E`.

## Main results

* `TauCeti.widderNorm_def`, `TauCeti.ofReal_le_widderNorm`, `TauCeti.widderNorm_le_iff`,
  `TauCeti.widderNorm_le_coe_iff`,
  `Set.EqOn.widderNorm_congr`, `TauCeti.widderNorm_zero`, `TauCeti.widderNorm_eq_zero_iff`:
  basic properties.
* `TauCeti.widderNorm_const_smul`, `TauCeti.widderNorm_neg`, `ContDiffOn.widderNorm_add_le`:
  homogeneity, invariance under negation and the triangle inequality.
* `LipschitzOnWith.widderNorm_le_of_lipschitzOnWith`: if `Φ` is `K`-Lipschitz on `[0, ∞)` and
  `Φ 0 = 0`, then `‖r‖_W ≤ K`.
* `ContinuousOn.lipschitzOnWith_of_widderNorm_le`: for a complex Banach space,
  if `Φ` is continuous on `[0, ∞)` and `‖r‖_W ≤ K`, then `Φ` is `K`-Lipschitz on `[0, ∞)`.
* `LipschitzOnWith.widderNorm_le_iff_lipschitzOnWith`: the isometry for a complex
  Banach space.
* `TauCeti.widderNorm_lt_top_of_exists_lipschitzOnWith`: a function represented by a Lipschitz
  function has finite Widder norm.

## References

* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-Valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Monographs in Mathematics 96, Birkhäuser, 2011, §2.2, Theorem 2.2.1.
* D. V. Widder, *The Laplace Transform*, Princeton Mathematical Series 6, Princeton University
  Press, 1946, Chapter VII, §16.
* B. Braams, `lean-SFIT`, <https://github.com/bjbraams/lean-SFIT>, file
  `SFIT/Laplace/Basic/Widder.lean`, for the definition of the norm and its first properties.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Nat NNReal ENNReal Topology

namespace TauCeti

/-! ### The norm -/

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Widder norm** `sup_{x > 0, k ≥ 0} x ^ (k + 1) / k! * ‖r⁽ᵏ⁾(x)‖` of a function on
`(0, ∞)`. It takes values in `ℝ≥0∞`, and is `⊤` when the weighted derivatives are unbounded. The
derivatives are Mathlib's `iteratedDeriv`, so the norm is meaningful for `r` smooth on `(0, ∞)`. -/
noncomputable def widderNorm (r : ℝ → E) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (_ : 0 < x) (k : ℕ), ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖)

/-- The defining formula of the Widder norm. -/
theorem widderNorm_def (r : ℝ → E) :
    widderNorm r = ⨆ (x : ℝ) (_ : 0 < x) (k : ℕ),
      ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖) :=
  (rfl)

/-- Each weighted derivative is bounded by the Widder norm. -/
theorem ofReal_le_widderNorm (r : ℝ → E) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖) ≤ widderNorm r := by
  rw [widderNorm_def]
  exact le_iSup₂_of_le x hx (le_iSup_of_le k le_rfl)

/-- The Widder norm is at most `K` if and only if every weighted derivative is at most `K`. -/
theorem widderNorm_le_iff {r : ℝ → E} {K : ℝ≥0∞} :
    widderNorm r ≤ K ↔
      ∀ x : ℝ, 0 < x → ∀ k : ℕ, ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖) ≤ K := by
  simp only [widderNorm_def, iSup_le_iff]

/-- For a finite bound, the weighted derivatives can be compared in `ℝ`. -/
theorem widderNorm_le_coe_iff {r : ℝ → E} {K : ℝ≥0} :
    widderNorm r ≤ K ↔
      ∀ x : ℝ, 0 < x → ∀ k : ℕ, x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖ ≤ K := by
  simp only [widderNorm_le_iff, ENNReal.ofReal_le_coe]

/-- The Widder norm depends only on the values on `(0, ∞)`. -/
theorem _root_.Set.EqOn.widderNorm_congr {r₁ r₂ : ℝ → E} (h : EqOn r₁ r₂ (Ioi 0)) :
    widderNorm r₁ = widderNorm r₂ := by
  simp only [widderNorm_def]
  refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun k ↦ ?_
  rw [(h.eventuallyEq_of_mem (Ioi_mem_nhds hx)).iteratedDeriv_eq]

/-- The Widder norm of the zero function is `0`. -/
@[simp]
theorem widderNorm_zero : widderNorm (0 : ℝ → E) = 0 := by
  simp [widderNorm_def]

/-- The Widder norm vanishes exactly when the function vanishes on `(0, ∞)`. -/
@[simp]
theorem widderNorm_eq_zero_iff {r : ℝ → E} : widderNorm r = 0 ↔ EqOn r 0 (Ioi 0) := by
  refine ⟨fun h x (hx : 0 < x) ↦ ?_, fun h ↦ h.widderNorm_congr.trans widderNorm_zero⟩
  have h0 := ofReal_le_widderNorm r hx 0
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one,
    iteratedDeriv_zero] at h0
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h0 hx)

/-- The Widder norm is homogeneous: `‖c • r‖_W = ‖c‖ₑ * ‖r‖_W`. -/
theorem widderNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (r : ℝ → E) : widderNorm (c • r) = ‖c‖ₑ * widderNorm r := by
  have := (ContinuousConstSMul.smulCommClass_real 𝕜 E).symm
  simp only [widderNorm_def, ENNReal.mul_iSup, iteratedDeriv_const_smul_field, norm_smul]
  refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun k ↦ ?_
  rw [mul_left_comm, ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

/-- The Widder norm is invariant under negation. -/
@[simp]
theorem widderNorm_neg (r : ℝ → E) : widderNorm (-r) = widderNorm r := by
  simp [widderNorm_def]

/-- **Triangle inequality** for the Widder norm of functions smooth on `(0, ∞)`. -/
theorem _root_.ContDiffOn.widderNorm_add_le {r₁ r₂ : ℝ → E} (h₁ : ContDiffOn ℝ (⊤ : ℕ∞) r₁ (Ioi 0))
    (h₂ : ContDiffOn ℝ (⊤ : ℕ∞) r₂ (Ioi 0)) :
    widderNorm (r₁ + r₂) ≤ widderNorm r₁ + widderNorm r₂ := by
  refine widderNorm_le_iff.2 fun x hx k ↦ ?_
  have hd {r : ℝ → E} (h : ContDiffOn ℝ (⊤ : ℕ∞) r (Ioi 0)) : ContDiffAt ℝ k r x :=
    contDiffAt_infty.1 (h.contDiffAt (Ioi_mem_nhds hx)) k
  rw [iteratedDeriv_add (hd h₁) (hd h₂)]
  calc ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r₁ x + iteratedDeriv k r₂ x‖)
      ≤ ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r₁ x‖ +
          x ^ (k + 1) / k ! * ‖iteratedDeriv k r₂ x‖) := by
        rw [← mul_add]
        gcongr
        exact norm_add_le _ _
    _ ≤ widderNorm r₁ + widderNorm r₂ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add (ofReal_le_widderNorm r₁ hx k) (ofReal_le_widderNorm r₂ hx k)

end Norm

/-! ### Gamma averages and the weighted derivatives -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ r : ℝ → E}

/-- If `r x = x • F x` for `x > 0`, where `F` is the Laplace transform of `Φ` on `Re z > 0`, then
`r⁽ᵏ⁺¹⁾(x) = x • F⁽ᵏ⁺¹⁾(x) + (k + 1) • F⁽ᵏ⁾(x)`. -/
private theorem iteratedDeriv_succ_of_eq_smul {F : ℂ → E}
    (hF : ∀ z : ℂ, 0 < z.re → HasLaplace Φ z (F z)) (hr : ∀ x : ℝ, 0 < x → r x = (x : ℂ) • F x)
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (k + 1) r x =
      (x : ℂ) • iteratedDeriv (k + 1) F x + ((k : ℂ) + 1) • iteratedDeriv k F x := by
  let G (n : ℕ) (u : ℝ) := iteratedDeriv n F u
  have hG (n : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (G n) (G (n + 1) u) u :=
    hasDerivAt_iteratedDeriv_ofReal (eventually_hasLaplace_of_re_gt hF hu) n
  have heq (n : ℕ) : EqOn (iteratedDeriv n (G 0)) (G n) (Ioi 0) :=
    iteratedDeriv_eqOn_of_derivative_tower (F := G) isOpen_Ioi fun j _ _ hj ↦ hG j hj
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (G 0) (Ioi 0) := by
    refine contDiffOn_of_differentiableOn_deriv fun n _ ↦ ?_
    have hd : DifferentiableOn ℝ (G n) (Ioi 0) :=
      fun _ hy ↦ (hG n hy).differentiableAt.differentiableWithinAt
    exact hd.congr ((iteratedDerivWithin_of_isOpen isOpen_Ioi).trans (heq n))
  have h : r =ᶠ[𝓝 x] fun u : ℝ ↦ u • G 0 u :=
    eventually_of_mem (Ioi_mem_nhds hx) fun u hu ↦ by
      simp only [hr u hu, Complex.coe_smul, G, iteratedDeriv_zero]
  have hd := contDiffAt_infty.1 (hs.contDiffAt (Ioi_mem_nhds hx)) (k + 1)
  rw [h.iteratedDeriv_eq, iteratedDeriv_succ_id_smul k (by exact_mod_cast hd),
    heq (k + 1) hx, heq k hx, Complex.coe_smul, ← Nat.cast_add_one, Nat.cast_smul_eq_nsmul]

/-- If `x⁻¹ • r x` is the Laplace transform of `Φ` at every `x > 0`, then `Φ` has a Laplace
transform `F` on `Re z > 0`, and `r x = x • F x` for `x > 0`. -/
private theorem exists_hasLaplace_and_eq_smul
    (hr : ∀ x : ℝ, 0 < x → HasLaplace Φ x ((x : ℂ)⁻¹ • r x)) :
    ∃ F : ℂ → E, (∀ z : ℂ, 0 < z.re → HasLaplace Φ z (F z)) ∧
      ∀ x : ℝ, 0 < x → r x = (x : ℂ) • F x := by
  have hF (z : ℂ) (hz : 0 < z.re) :
      HasLaplace Φ z (∫ t : ℝ in Ioi 0, Complex.exp (-z * t) • Φ t) :=
    hasLaplace_iff.2 ⟨(hr z.re hz).integrableOn_of_re_le (by simp), rfl⟩
  refine ⟨_, hF, fun x hx ↦ ?_⟩
  rw [← (hr x hx).unique (hF x (by simpa using hx)),
    smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hx.ne')]

/-- Where `r x = x * (𝓛Φ)(x)` for `x > 0`, the average of `y ↦ Φ (t * y)` against the Gamma law of
shape `k + 1` and rate `1` has derivative at `t > 0` equal to `k + 1` times the signed
weighted derivative of order `k + 1` of `r` at `t⁻¹`. -/
private theorem hasDerivAt_integral_gammaMeasure_comp_mul
    (hr : ∀ x : ℝ, 0 < x → HasLaplace Φ x ((x : ℂ)⁻¹ • r x)) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ ∫ y, Φ (u * y) ∂gammaMeasure (k + 1 : ℕ) 1)
      (((-1) ^ (k + 1) * ((k + 1 : ℕ) * (t⁻¹ ^ (k + 1 + 1) / (k + 1)!)) : ℝ) •
        iteratedDeriv (k + 1) r t⁻¹) t := by
  obtain ⟨F, hF, hrF⟩ := exists_hasLaplace_and_eq_smul hr
  have hx : 0 < t⁻¹ := inv_pos.2 ht
  -- The derivative of `x ^ (k + 1) • F⁽ᵏ⁾(x)` is `x ^ k • r⁽ᵏ⁺¹⁾(x)`.
  have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1) • iteratedDeriv k F x)
      (((t⁻¹ : ℝ) : ℂ) ^ k • iteratedDeriv (k + 1) r t⁻¹) t⁻¹ := by
    refine ((Complex.ofRealCLM.hasDerivAt.fun_pow (k + 1)).fun_smul
      (hasDerivAt_iteratedDeriv_ofReal (eventually_hasLaplace_of_re_gt hF hx) k)).congr_deriv ?_
    rw [iteratedDeriv_succ_of_eq_smul hF hrF k hx]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Nat.add_sub_cancel]
    push_cast
    module
  refine (((hpow.scomp t (hasDerivAt_inv ht.ne')).const_smul
    ((-1) ^ k / k ! : ℂ)).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦
      integral_gammaMeasure_comp_mul_eq hu
        (eventually_hasLaplace_of_re_gt hF (inv_pos.2 hu)) k)).congr_deriv ?_
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hk' : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [Nat.factorial_succ, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  simp only [inv_pow]
  field_simp
  ring

/-! ### The norm and the Lipschitz constant -/

/-- If `Φ` is `K`-Lipschitz on `[0, ∞)` with `Φ 0 = 0`, and `r x = x * (𝓛Φ)(x)` for `x > 0`, then
the Widder norm of `r` is at most `K`. -/
theorem _root_.LipschitzOnWith.widderNorm_le_of_lipschitzOnWith {K : ℝ≥0}
    (hΦ : LipschitzOnWith K Φ (Ici 0))
    (hΦ0 : Φ 0 = 0) (hr : ∀ x : ℝ, 0 < x → HasLaplace Φ x ((x : ℂ)⁻¹ • r x)) :
    widderNorm r ≤ K := by
  refine widderNorm_le_coe_iff.2 fun x hx k ↦ ?_
  have hx' : 0 < x⁻¹ := inv_pos.2 hx
  cases k with
  | zero =>
    obtain ⟨F, hF, hrF⟩ := exists_hasLaplace_and_eq_smul hr
    have havg : r x = ∫ y, Φ (x⁻¹ * y) ∂gammaMeasure (0 + 1 : ℕ) 1 := by
      rw [integral_gammaMeasure_comp_mul_eq hx'
        (eventually_hasLaplace_of_re_gt hF (inv_pos.2 hx')) 0, hrF x hx]
      simp
    have h := Probability.norm_integral_gammaMeasure_comp_mul_sub_le (a := (0 + 1 : ℕ))
      (by positivity) zero_le_one hΦ le_rfl hx'.le
    rw [← havg] at h
    simp only [zero_mul, hΦ0, integral_zero, sub_zero, abs_of_pos hx', zero_add, Nat.cast_one,
      div_one, mul_one] at h
    simpa [mul_comm x] using (le_mul_inv_iff₀ hx).1 h
  | succ k =>
    have h := (hasDerivAt_integral_gammaMeasure_comp_mul hr k hx').le_of_lip'
      (C := K * (k + 1 : ℕ)) (by positivity) (eventually_of_mem (Ioi_mem_nhds hx') fun t ht ↦ by
        simpa using Probability.norm_integral_gammaMeasure_comp_mul_sub_le
          (a := (k + 1 : ℕ)) (by positivity) zero_le_one hΦ hx'.le (mem_Ioi.1 ht).le)
    rw [inv_inv, mul_smul, norm_neg_one_pow_smul, norm_smul_of_nonneg (by positivity),
      mul_assoc, mul_comm (K : ℝ)] at h
    exact le_of_mul_le_mul_left h (by positivity)

/-- Let `E` be a complex Banach space.
If `Φ` is continuous on `[0, ∞)`, `r x = x * (𝓛Φ)(x)` for `x > 0`, and the Widder norm of `r` is
at most `K`, then `Φ` is `K`-Lipschitz on `[0, ∞)`. The value `Φ 0` is not restricted. -/
theorem _root_.ContinuousOn.lipschitzOnWith_of_widderNorm_le [CompleteSpace E] {K : ℝ≥0}
    (hΦ : ContinuousOn Φ (Ici 0))
    (hr : ∀ x : ℝ, 0 < x → HasLaplace Φ x ((x : ℂ)⁻¹ • r x)) (hK : widderNorm r ≤ K) :
    LipschitzOnWith K Φ (Ici 0) := by
  rw [← closure_Ioi]
  refine LipschitzOnWith.closure (by rw [closure_Ioi]; exact hΦ)
    (LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm]
  obtain ⟨F, hF, _⟩ := exists_hasLaplace_and_eq_smul hr
  have hlim {u : ℝ} (hu : 0 < u) :
      Tendsto (fun n : ℕ ↦ ∫ y, Φ (u / n * y) ∂gammaMeasure (n + 1 : ℕ) 1) atTop (𝓝 (Φ u)) := by
    have hc := (hr u hu).hasImproperLaplace.improperLaplaceConvergent
    refine (hc.tendsto_postWidder_of_continuousAt hu (hΦ.continuousAt (Ici_mem_nhds hu))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < u / n := by positivity
    have heq : (fun x : ℝ ↦ improperLaplace Φ x) =ᶠ[𝓝 (n / u)] fun x : ℝ ↦ F x :=
      eventually_of_mem (Ioi_mem_nhds (by positivity : 0 < (n : ℝ) / u)) fun x h ↦
        (hF x h).hasImproperLaplace.improperLaplace_eq
    rw [integral_gammaMeasure_comp_mul_eq hx
      (eventually_hasLaplace_of_re_gt hF (inv_pos.2 hx)), inv_div, heq.iteratedDeriv_eq,
      (differentiableOn_of_hasLaplace_re_gt hF).iteratedDeriv_comp_ofReal
        (isOpen_lt continuous_const Complex.continuous_re) n (div_pos (by positivity) hu),
      ← Complex.coe_smul, smul_smul]
    push_cast
    rfl
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 0 1 one_ne_zero
  refine le_of_tendsto_of_tendsto ((hlim hs).sub (hlim ht)).norm
    (by simpa only [one_mul] using hratio.mul_const (K * ‖s - t‖)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hn : (0 : ℝ) < n := by positivity
  -- The average of shape `n + 1` is `(n + 1) * K`-Lipschitz in the dilation factor.
  have h := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (n + 1 : ℕ) * K)
    (fun u hu ↦ (hasDerivAt_integral_gammaMeasure_comp_mul hr n hu).hasDerivWithinAt)
    (fun u hu ↦ ?_) (div_pos ht hn) (div_pos hs hn)
  · rw [← sub_div, norm_div, Real.norm_of_nonneg hn.le] at h
    exact h.trans_eq (by ring)
  · rw [mem_Ioi] at hu
    rw [mul_smul, norm_neg_one_pow_smul, norm_smul_of_nonneg (by positivity), mul_assoc]
    gcongr
    exact widderNorm_le_coe_iff.1 hK _ (inv_pos.2 hu) (n + 1)

/-- **The Widder norm is the best Lipschitz constant.** Let `E` be a complex Banach space.
If `Φ` is Lipschitz on `[0, ∞)` with `Φ 0 = 0` and `r x = x * (𝓛Φ)(x)` for `x > 0`, then
the Widder norm of `r` is at most `K` if and
only if `Φ` is `K`-Lipschitz on `[0, ∞)`. -/
theorem _root_.LipschitzOnWith.widderNorm_le_iff_lipschitzOnWith [CompleteSpace E] {K₀ : ℝ≥0}
    (hΦ : LipschitzOnWith K₀ Φ (Ici 0)) (hΦ0 : Φ 0 = 0)
    (hr : ∀ x : ℝ, 0 < x → HasLaplace Φ x ((x : ℂ)⁻¹ • r x)) (K : ℝ≥0) :
    widderNorm r ≤ K ↔ LipschitzOnWith K Φ (Ici 0) :=
  ⟨hΦ.continuousOn.lipschitzOnWith_of_widderNorm_le hr,
    fun h ↦ h.widderNorm_le_of_lipschitzOnWith hΦ0 hr⟩

/-- If `r x = x * (𝓛Φ)(x)` for `x > 0`, for some `Φ` that is Lipschitz on `[0, ∞)` with `Φ 0 = 0`,
then `r` has finite Widder norm. -/
theorem widderNorm_lt_top_of_exists_lipschitzOnWith
    (h : ∃ (Φ : ℝ → E) (K : ℝ≥0), LipschitzOnWith K Φ (Ici 0) ∧ Φ 0 = 0 ∧
      ∀ x : ℝ, 0 < x → HasLaplace Φ x ((x : ℂ)⁻¹ • r x)) :
    widderNorm r < ⊤ := by
  obtain ⟨Φ, K, hΦ, hΦ0, hr⟩ := h
  exact (hΦ.widderNorm_le_of_lipschitzOnWith hΦ0 hr).trans_lt ENNReal.coe_lt_top

end TauCeti
