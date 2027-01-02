/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.SmallBall
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.RandomField.GaussianField.BorellTIS

/-!
# The sharp exponential square threshold of a Gaussian vector

Let `X` be an a.e. strongly measurable random vector with a Gaussian law in a real seminormed
space `E`, centred or not. By Fernique's theorem `exp (δ ‖X‖²)` is integrable for some `δ > 0`.
Integrability holds exactly when `2 δ σ² < 1`, where `σ² = sup {Var f(X) : ‖f‖ ≤ 1}` is the
supremum of the variances of the scalar projections of `X` over the dual unit ball. The threshold
depends neither on the mean of `X` nor on the size of `𝔼 ‖X‖²`, which may be much larger than `σ²`.

## Main results

* `TauCeti.two_mul_iSup_variance_mul_lt_one_of_integrable_exp_mul_sq`: if `N` dominates
  every member of a family of real Gaussian variables and `exp (α N²)` is integrable, then
  `2 σ² α < 1` for the supremum `σ²` of the variances. The family need not be jointly Gaussian.
* `ProbabilityTheory.HasGaussianLaw.integrable_exp_mul_norm_sq_iff`: the exact threshold for a
  Gaussian vector.

## Implementation notes

A.e. strong measurability puts almost all values of `X` in a separable set. Thus `‖X‖` is almost
surely the supremum of `|f(X)|` over a countable subset of the dual unit ball. Sufficiency is then
the exponential square bound for bounded Gaussian fields that follows from the Borell–TIS
inequality (`ProbabilityTheory.IsGaussianProcess.integrable_exp_mul_sq_iSup_abs`).

For necessity, take `α ≥ 0` and a real Gaussian variable `Y` with variance `v` and finite
exponential moment `𝔼 exp (α Y²)`. Then
`𝔼 exp (α Y²) ≥ (1 - 2 α v) ^ (-1/2)`, with equality when it is centred. If `M` bounds all these
moments for the members of a family, then `2 α v ≤ 1 - M⁻²` uniformly, so the argument does not
need the supremum of the variances to be attained.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991, Corollary 3.2.
* X. Fernique, *Intégrabilité des vecteurs gaussiens*, C. R. Acad. Sci. Paris Sér. A 270 (1970),
  1698–1699.
-/

public section

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

namespace TauCeti

/-- If `M = 𝔼 exp (α Y²)` is finite for a real Gaussian variable `Y` and `α ≥ 0`, then
`2 α Var Y ≤ 1 - M⁻²`, because `M ≥ (1 - 2 α Var Y) ^ (-1/2)`. -/
private theorem two_mul_variance_mul_le {Y : Ω → ℝ} (hY : HasGaussianLaw Y P)
    {α : ℝ} (hα : 0 ≤ α) (hint : Integrable (fun ω ↦ exp (α * Y ω ^ 2)) P) :
    2 * α * Var[Y; P] ≤ 1 - ((∫ ω, exp (α * Y ω ^ 2) ∂P) ^ 2)⁻¹ := by
  have := hY.isProbabilityMeasure
  have hM := integral_exp_pos hint
  have heq := hY.hasLaw_gaussianReal.integral_exp_mul_sq_gaussianReal_noncentral α
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), ← inv_sqrt_eq_rpow] at heq
  set u := 1 - 2 * α * Var[Y; P] with hu
  have hu0 : 0 < u := by
    by_contra h
    rw [sqrt_eq_zero_of_nonpos (not_lt.1 h), inv_zero, zero_mul] at heq
    exact hM.ne' heq
  have h1 : (√u)⁻¹ ≤ ∫ ω, exp (α * Y ω ^ 2) ∂P := by
    rw [heq]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [inv_pow, sq_sqrt hu0.le] at h2
  have h3 := inv_le_of_inv_le₀ hu0 h2
  linarith

/-- **Necessity of the variance threshold.** Let `f t` be real Gaussian variables, centred or not
and not necessarily jointly Gaussian, and let `N` be a random variable with `|f t| ≤ N` almost
surely for every `t`. If `exp (α N²)` is integrable, then `2 σ² α < 1` for the supremum of the
variances `σ² = sup_t Var (f t)`. For a countable bounded Gaussian field and `N = sup_t |f t|`
the converse is `ProbabilityTheory.IsGaussianProcess.integrable_exp_mul_sq_iSup_abs`. -/
theorem two_mul_iSup_variance_mul_lt_one_of_integrable_exp_mul_sq {T : Type*} {f : T → Ω → ℝ}
    (hf : ∀ t, HasGaussianLaw (f t) P) {N : Ω → ℝ} (hN : ∀ t, ∀ᵐ ω ∂P, |f t ω| ≤ N ω) {α : ℝ}
    (hint : Integrable (fun ω ↦ exp (α * N ω ^ 2)) P) : 2 * (⨆ t, Var[f t; P]) * α < 1 := by
  have hσ : 0 ≤ ⨆ t, Var[f t; P] := Real.iSup_nonneg fun t ↦ variance_nonneg _ _
  rcases le_or_gt α 0 with hα | hα
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hα).trans_lt one_pos
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have := (hf (Classical.arbitrary T)).isProbabilityMeasure
  set M := ∫ ω, exp (α * N ω ^ 2) ∂P
  have hM : 0 < M := integral_exp_pos hint
  -- The exponential moment of each `f t` is at most `M`, which bounds its variance.
  have hle (t : T) : Var[f t; P] ≤ (1 - (M ^ 2)⁻¹) / (2 * α) := by
    have hpt : ∀ᵐ ω ∂P, exp (α * f t ω ^ 2) ≤ exp (α * N ω ^ 2) := by
      filter_upwards [hN t] with ω hω
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hω 2
      rw [sq_abs] at hsq
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hsq hα.le)
    have hti : Integrable (fun ω ↦ exp (α * f t ω ^ 2)) P :=
      hint.mono' (((hf t).aemeasurable.pow_const 2).const_mul α).exp.aestronglyMeasurable
        (hpt.mono fun ω hω ↦ by rwa [norm_of_nonneg (exp_pos _).le])
    have hpos := integral_exp_pos hti
    have hinv := inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hpos.le (integral_mono_ae hti hint hpt) 2)
    have hvar := two_mul_variance_mul_le (hf t) hα.le hti
    rw [le_div_iff₀ (by positivity), mul_comm]
    linarith
  calc 2 * (⨆ t, Var[f t; P]) * α = (⨆ t, Var[f t; P]) * (2 * α) := by ring
    _ ≤ 1 - (M ^ 2)⁻¹ := (le_div_iff₀ (by positivity)).1 (ciSup_le hle)
    _ < 1 := sub_lt_self _ (by positivity)

end TauCeti

namespace ProbabilityTheory

/-- **The sharp exponential square threshold of a Gaussian vector.** Let `X` be an almost
everywhere strongly measurable random vector with a Gaussian law, centred or not, in a real
seminormed space. Then `exp (δ ‖X‖²)` is integrable exactly when `2 δ σ² < 1`, where
`σ² = sup {Var f(X) : ‖f‖ ≤ 1}` is the supremum of the variances of the scalar projections of `X`,
which is finite. The space need not be complete or separable, and `δ` may be any real number. In a
second countable space a.e. strong measurability follows from `hX`. -/
theorem HasGaussianLaw.integrable_exp_mul_norm_sq_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {X : Ω → E}
    (hX : HasGaussianLaw X P) (hXm : AEStronglyMeasurable X P) (δ : ℝ) :
    Integrable (fun ω ↦ exp (δ * ‖X ω‖ ^ 2)) P ↔
      2 * δ * (⨆ f : {f : StrongDual ℝ E // ‖f‖ ≤ 1}, Var[fun ω ↦ f.val (X ω); P]) < 1 := by
  have hpt (f : StrongDual ℝ E) (hf : ‖f‖ ≤ 1) (ω : Ω) : |f (X ω)| ≤ ‖X ω‖ := by
    rw [← norm_eq_abs]
    exact StrongDual.norm_apply_le_of_norm_le_one hf (X ω)
  have hlaw (f : {f : StrongDual ℝ E // ‖f‖ ≤ 1}) : HasGaussianLaw (fun ω ↦ f.val (X ω)) P :=
    hX.map_of_measurable f.val f.val.continuous.measurable
  rw [mul_right_comm]
  refine ⟨TauCeti.two_mul_iSup_variance_mul_lt_one_of_integrable_exp_mul_sq hlaw
    fun f ↦ .of_forall (hpt f.val f.property), fun h ↦ ?_⟩
  -- Almost surely the norm is a supremum over countably many functionals in the unit ball.
  obtain ⟨s, hs, hXs⟩ := hXm.isSeparable_ae_range
  obtain ⟨D, hDc, hD, hnorm⟩ := hs.exists_countable_dual_norming (𝕜 := ℝ)
  have := hDc.to_subtype
  have heq : ∀ᵐ ω ∂P, ⨆ f : D, |f.val (X ω)| = ‖X ω‖ := by
    filter_upwards [hXs] with ω hω
    rw [← (hnorm _ hω).sSup_eq, sSup_image']
    simp only [norm_eq_abs]
  -- The variances over these functionals are bounded by the supremum over the whole unit ball.
  have hbdd := bddAbove_range_variance_of_bddAbove_abs hlaw (.of_forall fun ω ↦
    ⟨‖X ω‖, Set.forall_mem_range.2 fun f ↦ hpt f.val f.property ω⟩)
  have hσ : ⨆ f : D, Var[fun ω ↦ f.val (X ω); P] ≤
      ⨆ f : {f : StrongDual ℝ E // ‖f‖ ≤ 1}, Var[fun ω ↦ f.val (X ω); P] :=
    Real.iSup_le (fun f ↦ le_ciSup hbdd ⟨f.val, hD _ f.property⟩)
      (Real.iSup_nonneg fun _ ↦ variance_nonneg _ _)
  have hproc : IsGaussianProcess (fun (f : D) ω ↦ f.val (X ω)) P :=
    hX.isGaussianProcess_apply fun f : D ↦ f.val
  refine (hproc.integrable_exp_mul_sq_iSup_abs (.of_forall fun ω ↦
    ⟨‖X ω‖, Set.forall_mem_range.2 fun f ↦ hpt f.val (hD _ f.property) ω⟩) (α := δ) ?_).congr
      (heq.mono fun ω hω ↦ by simp only [hω])
  rcases le_or_gt δ 0 with hδ | hδ
  · have h0 : 0 ≤ ⨆ f : D, Var[fun ω ↦ f.val (X ω); P] :=
      Real.iSup_nonneg fun _ ↦ variance_nonneg _ _
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ).trans_lt one_pos
  · exact lt_of_le_of_lt (by gcongr) h

end ProbabilityTheory
