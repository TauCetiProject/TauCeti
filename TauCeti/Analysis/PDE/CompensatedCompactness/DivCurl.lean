/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Integral.MaximalFunction
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.CriticalSobolev
import TauCeti.Analysis.Sobolev.W1p.ContDiff

/-!
# The Coifman–Lions–Meyer–Semmes div–curl lemma

This file proves the compensated compactness estimate of Coifman, Lions, Meyer and Semmes (1993)
on a finite-dimensional real inner product space `E` of dimension `n ≥ 2` equipped with an
additive Haar measure `μ`.

For a test profile `φ : E → ℝ`, we define the **mollifier maximal function**

`M_φ f(x) = ⨆ t > 0, ‖∫ y, (t⁻ⁿ φ((x - y) / t)) • f y ∂μ‖ₑ`,

and say that a vector field `V : E → E` is **weakly divergence-free** (`TauCeti.IsWeakDivFree`)
if it is locally integrable and `∫ ⟪V, ∇ψ⟫ = 0` for every compactly supported `C¹` scalar
function `ψ : E → ℝ`.

## Main results

* `TauCeti.mollifierMaximalFunction`: the mollifier maximal function `M_φ f` with respect to a
  profile
  `φ : E → ℝ`.
* `TauCeti.IsWeakDivFree`: the distributional divergence-free condition (`LocallyIntegrable V μ`
  and `∫ ⟪V, ∇ψ⟫ = 0` for all `ψ ∈ C_c¹`).
* `TauCeti.isWeakDivFree_of_sum_inner_fderiv_eq_zero`: a `C¹` vector field whose divergence
  vanishes pointwise along an orthonormal basis is weakly divergence-free.
* `TauCeti.mollifierMaximalFunction_inner_gradient_le`: for `V` weakly divergence-free, `π` of
  class `C¹`, `φ ∈ C_c¹(B(0, 1))` with `‖∇φ‖ ≤ M`, and exponents
  `1 < α`, `1 ≤ β < n` with `α⁻¹ + β⁻¹ = 1 + n⁻¹`,
  `M_φ(⟪V, ∇π⟫)(x) ≤ C(n, α, β, M, μ) · (M(‖V‖^α)(x))^(1/α) · (M(‖∇π‖^β)(x))^(1/β)`.
* `TauCeti.exists_lintegral_mollifierMaximalFunction_inner_gradient_le`: for `1 < p < ∞` with Hölder
  conjugate `p'`, there is a finite constant `C = C(n, p, M, μ)` such that every weakly
  divergence-free `V` and every `C¹` potential `π` satisfy
  `∫⁻ x, M_φ(⟪V, ∇π⟫)(x) ∂μ ≤ C · ‖V‖_{Lᵖ} · ‖∇π‖_{L^{p'}}`.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) 72 (1993), 247–286.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set
open scoped ENNReal Gradient RealInnerProductSpace

section MollifierMaximalFunction

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mollifier maximal function of `f : E → F` with respect to a profile `φ : E → ℝ` and
measure `μ`: the supremum over scales `t > 0` of the extended norm of the dilated convolution
`∫ y, (t⁻ⁿ φ(t⁻¹ • (x - y))) • f y ∂μ`, where `n = Module.finrank ℝ E`. -/
noncomputable def mollifierMaximalFunction (μ : Measure E) (φ : E → ℝ) (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t),
    ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y ∂μ‖ₑ

/-- Unfolding lemma for `TauCeti.mollifierMaximalFunction`. -/
theorem mollifierMaximalFunction_def (μ : Measure E) (φ : E → ℝ) (f : E → F) (x : E) :
    mollifierMaximalFunction μ φ f x =
      ⨆ (t : ℝ) (_ : 0 < t),
        ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y ∂μ‖ₑ :=
  (rfl)

/-- At every positive scale `t`, the dilated convolution is bounded by the smooth maximal
function. -/
theorem enorm_integral_dilate_le_mollifierMaximalFunction (μ : Measure E) (φ : E → ℝ) (f : E → F)
    (x : E) {t : ℝ} (ht : 0 < t) :
    ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y ∂μ‖ₑ ≤
      mollifierMaximalFunction μ φ f x :=
  le_iSup₂_of_le t ht le_rfl

/-- To bound `mollifierMaximalFunction μ φ f x` by `a`, it suffices to bound the dilated
convolution at every scale `t > 0`. -/
theorem mollifierMaximalFunction_le {μ : Measure E} {φ : E → ℝ} {f : E → F} {x : E} {a : ℝ≥0∞}
    (h : ∀ t > 0, ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y ∂μ‖ₑ ≤ a) :
    mollifierMaximalFunction μ φ f x ≤ a :=
  iSup₂_le h

/-- The mollifier maximal function of the zero map is zero. -/
@[simp]
theorem mollifierMaximalFunction_zero (μ : Measure E) (φ : E → ℝ) (x : E) :
    mollifierMaximalFunction μ φ (0 : E → F) x = 0 := by
  simp [mollifierMaximalFunction]

/-- Scalar multiplication pulls out of the mollifier maximal function as `‖c‖ₑ`. -/
theorem mollifierMaximalFunction_const_smul (μ : Measure E) (φ : E → ℝ) (c : ℝ) (f : E → F)
    (x : E) :
    mollifierMaximalFunction μ φ (fun y => c • f y) x =
      ‖c‖ₑ * mollifierMaximalFunction μ φ f x := by
  simp only [mollifierMaximalFunction, ENNReal.mul_iSup]
  congr 1 with t
  congr 1 with _
  have hsmul :
      (fun y => (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • (c • f y)) =
        fun y => c • ((t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • f y) := by
    ext y
    rw [smul_comm]
  rw [hsmul, integral_smul, eNorm_smul]

/-- Almost everywhere equal functions have the same mollifier maximal function. -/
theorem mollifierMaximalFunction_congr_ae {μ : Measure E} {φ : E → ℝ} {f g : E → F}
    (h : f =ᵐ[μ] g) (x : E) :
    mollifierMaximalFunction μ φ f x = mollifierMaximalFunction μ φ g x := by
  simp only [mollifierMaximalFunction]
  congr 1 with t
  congr 1 with _
  congr 1
  exact integral_congr_ae (h.mono fun y hy => by dsimp only; rw [hy])

end MollifierMaximalFunction

section WeakDivFree

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- A vector field `V : E → E` is **weakly divergence-free** with respect to `μ` if it is
locally integrable and `∫ x, ⟪V x, ∇ ψ x⟫ ∂μ = 0` for every compactly supported `C¹` scalar
function `ψ : E → ℝ`. -/
def IsWeakDivFree (μ : Measure E) (V : E → E) : Prop :=
  LocallyIntegrable V μ ∧
    ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ x, ⟪V x, ∇ ψ x⟫ ∂μ = 0

/-- Unfolding lemma for `TauCeti.IsWeakDivFree`. -/
theorem isWeakDivFree_def (μ : Measure E) (V : E → E) :
    IsWeakDivFree μ V ↔
      LocallyIntegrable V μ ∧
        ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ x, ⟪V x, ∇ ψ x⟫ ∂μ = 0 :=
  Iff.rfl

/-- A weakly divergence-free vector field is locally integrable. -/
theorem IsWeakDivFree.locallyIntegrable {μ : Measure E} {V : E → E} (hV : IsWeakDivFree μ V) :
    LocallyIntegrable V μ :=
  hV.1

/-- A weakly divergence-free vector field pairs to zero against the gradient of any compactly
supported `C¹` test function. -/
theorem IsWeakDivFree.integral_inner_gradient_eq_zero {μ : Measure E} {V : E → E}
    (hV : IsWeakDivFree μ V) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) :
    ∫ x, ⟪V x, ∇ ψ x⟫ ∂μ = 0 :=
  hV.2 ψ hψ hsupp

/-- The zero vector field is weakly divergence-free. -/
@[simp]
theorem isWeakDivFree_zero (μ : Measure E) : IsWeakDivFree μ (0 : E → E) :=
  ⟨(integrable_zero E E μ).locallyIntegrable, fun _ _ _ => by simp⟩

/-- The negation of a weakly divergence-free vector field is weakly divergence-free. -/
theorem IsWeakDivFree.neg {μ : Measure E} {V : E → E} (hV : IsWeakDivFree μ V) :
    IsWeakDivFree μ (-V) :=
  ⟨hV.1.neg, fun ψ hψ hsupp => by
    simpa [integral_neg] using congrArg Neg.neg (hV.2 ψ hψ hsupp)⟩

/-- A scalar multiple of a weakly divergence-free vector field is weakly divergence-free. -/
theorem IsWeakDivFree.smul {μ : Measure E} {V : E → E} (hV : IsWeakDivFree μ V) (c : ℝ) :
    IsWeakDivFree μ (fun x => c • V x) :=
  ⟨hV.1.smul c, fun ψ hψ hsupp => by
    simp only [inner_smul_left, RCLike.conj_to_real, integral_const_mul, hV.2 ψ hψ hsupp, mul_zero]⟩

/-- Almost everywhere equality preserves the weakly divergence-free property. -/
theorem IsWeakDivFree.congr_ae {μ : Measure E} {V W : E → E} (hV : IsWeakDivFree μ V)
    (h : V =ᵐ[μ] W) : IsWeakDivFree μ W :=
  ⟨hV.1.congr h, fun ψ hψ hsupp => by
    have heq : (fun x => ⟪V x, ∇ ψ x⟫) =ᵐ[μ] fun x => ⟪W x, ∇ ψ x⟫ :=
      h.mono fun x hx => by dsimp only; rw [hx]
    rw [← integral_congr_ae heq]
    exact hV.2 ψ hψ hsupp⟩

/-- A `C¹` vector field on a finite-dimensional real inner product space whose classical
divergence `∑ i, ⟪∂_{b i} V x, b i⟫` vanishes identically along an orthonormal basis `b` is
weakly divergence-free with respect to any additive Haar measure. -/
theorem isWeakDivFree_of_sum_inner_fderiv_eq_zero [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {V : E → E} (hV : ContDiff ℝ 1 V)
    (hdiv : ∀ x, ∑ i : ι, ⟪fderiv ℝ V x (b i), b i⟫ = 0) :
    IsWeakDivFree μ V := by
  refine ⟨hV.continuous.locallyIntegrable, fun ψ hψ hsupp => ?_⟩
  -- Expand `⟪V x, ∇ ψ x⟫ = ∑ i, ∂_{b i} (ψ · ⟪V, b i⟫) x` using `div V = 0`.
  have hpoint : ∀ x,
      ⟪V x, ∇ ψ x⟫ =
        ∑ i : ι, fderiv ℝ (fun y => ψ y * ⟪V y, b i⟫) x (b i) := fun x => by
    have hVdiff : DifferentiableAt ℝ V x := hV.differentiable one_ne_zero x
    have hψdiff : DifferentiableAt ℝ ψ x := hψ.differentiable one_ne_zero x
    have hinner : ∀ i : ι,
        fderiv ℝ (fun y => ψ y * ⟪V y, b i⟫) x (b i) =
          fderiv ℝ ψ x (b i) * ⟪V x, b i⟫ + ψ x * ⟪fderiv ℝ V x (b i), b i⟫ := fun i => by
      have hVi : HasFDerivAt (fun y => ⟪V y, b i⟫)
          ((innerSL ℝ (b i)).comp (fderiv ℝ V x)) x := by
        simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (b i)] using
          (innerSL ℝ (b i)).hasFDerivAt.comp x hVdiff.hasFDerivAt
      have hprod := (hψdiff.hasFDerivAt.fun_mul hVi).fderiv
      rw [hprod]
      simp [real_inner_comm (b i)]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv x, mul_zero, add_zero]
    rw [← b.sum_inner_mul_inner (V x) (∇ ψ x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgf : ⟪∇ ψ x, b i⟫ = fderiv ℝ ψ x (b i) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [real_inner_comm (∇ ψ x) (b i), hgf, mul_comm]
  simp_rw [hpoint]
  have hterm_cd : ∀ i : ι, ContDiff ℝ 1 (fun y => ψ y * ⟪V y, b i⟫) := fun i => by
    have hinner_cd : ContDiff ℝ 1 (fun y => ⟪V y, b i⟫) := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (b i)] using
        (innerSL ℝ (b i)).contDiff.comp hV
    exact hψ.mul hinner_cd
  have hterm_int : ∀ i : ι, Integrable (fun x => fderiv ℝ (fun y => ψ y * ⟪V y, b i⟫) x (b i)) μ :=
    fun i => integrable_fderiv_apply_of_hasCompactSupport (hterm_cd i) hsupp.mul_right (b i)
  have hterm_zero : ∀ i : ι, ∫ x, fderiv ℝ (fun y => ψ y * ⟪V y, b i⟫) x (b i) ∂μ = 0 :=
    fun i => integral_fderiv_apply_eq_zero_of_hasCompactSupport (hterm_cd i) hsupp.mul_right (b i)
  rw [integral_finsetSum _ fun i _ => hterm_int i]
  exact Finset.sum_eq_zero fun i _ => hterm_zero i

end WeakDivFree

section DivCurl

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: pairing a locally integrable vector field with a continuous compactly supported vector
field yields an integrable function. -/
private theorem integrable_inner_of_locallyIntegrable_of_hasCompactSupport {μ : Measure E}
    {V g : E → E} (hV : LocallyIntegrable V μ) (hg : Continuous g) (hgsupp : HasCompactSupport g) :
    Integrable (fun y => ⟪V y, g y⟫) μ := by
  have hK : IsCompact (tsupport g) := hgsupp
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hVint : IntegrableOn V (tsupport g) μ := hV.integrableOn_isCompact hK
  have hdom : Integrable ((tsupport g).indicator (fun y => max C 0 * ‖V y‖)) μ :=
    (integrable_indicator_iff hK.measurableSet).2 (hVint.norm.const_mul (max C 0))
  refine hdom.mono' (hV.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport g
  · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs]
    calc |⟪V y, g y⟫| ≤ ‖V y‖ * ‖g y‖ := abs_real_inner_le_norm (V y) (g y)
      _ ≤ ‖V y‖ * max C 0 := by gcongr; exact (hC y hy).trans (le_max_left _ _)
      _ = max C 0 * ‖V y‖ := mul_comm _ _
  · have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [Set.indicator_of_notMem hy, hgy]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper: the gradient of the dilated profile `y ↦ t⁻ⁿ φ(t⁻¹ • (x - y))` has norm at most
`t^{-(n+1)} * M`. -/
private theorem norm_gradient_dilate_profile_le {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) (x : E) {t : ℝ} (ht : 0 < t) (y : E) :
    ‖∇ (fun z => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - z))) y‖ ≤
      t ^ (-((finrank ℝ E : ℝ) + 1)) * M := by
  rw [norm_gradient_eq_norm_fderiv]
  -- Compute the Fréchet derivative of the dilated profile by the chain rule.
  have hfd : HasFDerivAt (fun z => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - z)))
      (t ^ (-(finrank ℝ E : ℝ)) •
        ((fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E))) y := by
    have h1 : HasFDerivAt (fun z : E => t⁻¹ • (x - z))
        ((-t⁻¹) • ContinuousLinearMap.id ℝ E) y := by
      have hsub : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
        simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
      have h2 : HasFDerivAt (fun z : E => t⁻¹ • (x - z))
          (t⁻¹ • (-ContinuousLinearMap.id ℝ E)) y := hsub.const_smul t⁻¹
      simpa [neg_smul, smul_neg] using h2
    exact ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp y h1).const_mul _
  rw [hfd.fderiv]
  -- Bound the operator norm and combine the powers of `t`.
  have hnorm_le :
      ‖t ^ (-(finrank ℝ E : ℝ)) •
        ((fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E))‖ ≤
        t ^ (-(finrank ℝ E : ℝ)) * (‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * t⁻¹) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    gcongr
    calc ‖(fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E)‖
        ≤ ‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * ‖(-t⁻¹) • ContinuousLinearMap.id ℝ E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * t⁻¹ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 ht)]
          exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) ContinuousLinearMap.norm_id_le
  calc ‖t ^ (-(finrank ℝ E : ℝ)) •
          ((fderiv ℝ φ (t⁻¹ • (x - y))).comp ((-t⁻¹) • ContinuousLinearMap.id ℝ E))‖
      ≤ t ^ (-(finrank ℝ E : ℝ)) * (‖fderiv ℝ φ (t⁻¹ • (x - y))‖ * t⁻¹) := hnorm_le
    _ ≤ t ^ (-(finrank ℝ E : ℝ)) * (M * t⁻¹) := by
        gcongr
        rw [← norm_gradient_eq_norm_fderiv]
        exact hM _
    _ = t ^ (-(finrank ℝ E : ℝ)) * t ^ (-1 : ℝ) * M := by
        rw [Real.rpow_neg_one]; ring
    _ = t ^ (-((finrank ℝ E : ℝ) + 1)) * M := by
        rw [← Real.rpow_add ht]; ring_nf

omit [MeasurableSpace E] [BorelSpace E] in
/-- Helper: the dilated profile `y ↦ t⁻ⁿ φ(t⁻¹ • (x - y))` is `C¹` with compact support
contained in `ball x t` and gradient norm bounded by `t^{-(n+1)} * M`. -/
private theorem dilate_profile_props {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M)
    (x : E) {t : ℝ} (ht : 0 < t) :
    let φt : E → ℝ := fun y => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))
    ContDiff ℝ 1 φt ∧ HasCompactSupport φt ∧ tsupport φt ⊆ ball x t ∧
      ∀ y, ‖∇ φt y‖ ≤ t ^ (-((finrank ℝ E : ℝ) + 1)) * M := by
  intro φt
  -- Regularity and support containment follow from the affine rescaling `y ↦ t⁻¹ • (x - y)`.
  have haff : ContDiff ℝ 1 (fun y : E => t⁻¹ • (x - y)) :=
    contDiff_const.smul (contDiff_const.sub contDiff_id)
  have hφt : ContDiff ℝ 1 φt := contDiff_const.mul (hφ.comp haff)
  have htsupp : tsupport φt ⊆ ball x t := by
    have hcomp_supp : tsupport φt ⊆ (fun y : E => t⁻¹ • (x - y)) ⁻¹' tsupport φ := by
      refine closure_minimal ?_ ((isClosed_tsupport φ).preimage haff.continuous)
      intro y hy
      have hφy : t⁻¹ • (x - y) ∈ Function.support φ := fun h0 => hy (by simp [φt, h0])
      exact subset_tsupport φ hφy
    intro y hy
    have hmem := hsupp (hcomp_supp hy)
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
      inv_mul_lt_iff₀ ht, mul_one] at hmem
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact hmem
  have hcs : HasCompactSupport φt :=
    (isCompact_closedBall x t).of_isClosed_subset (isClosed_tsupport φt)
      (htsupp.trans ball_subset_closedBall)
  exact ⟨hφt, hcs, htsupp, norm_gradient_dilate_profile_le hφ hM x ht⟩

/-- Helper: integrate by parts against a weakly divergence-free field `V` and bound the dilated
convolution by the ball integral of `‖V‖ * ‖π - c‖`. -/
private theorem enorm_integral_dilate_inner_gradient_le (μ : Measure E)
    {V : E → E} (hVdiv : IsWeakDivFree μ V)
    {π : E → ℝ} (hπ : ContDiff ℝ 1 π) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M)
    (x : E) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • ⟪V y, ∇ π y⟫ ∂μ‖ₑ ≤
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
        ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set φt : E → ℝ := fun y => t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))
  obtain ⟨hφt_cd, hφt_cs, hφt_supp, hφt_grad⟩ := dilate_profile_props hφ hsupp hM x ht
  -- Apply `IsWeakDivFree μ V` to `ψ(y) = φt(y) * (π(y) - c)`.
  set ψ : E → ℝ := fun y => φt y * (π y - c)
  have hdiv0 : ∫ y, ⟪V y, ∇ ψ y⟫ ∂μ = 0 :=
    hVdiv.integral_inner_gradient_eq_zero (hφt_cd.mul (hπ.sub contDiff_const)) hφt_cs.mul_right
  have hgrad_ψ : ∀ y, ∇ ψ y = φt y • ∇ π y + (π y - c) • ∇ φt y := fun y => by
    have hπc : DifferentiableAt ℝ (fun y => π y - c) y :=
      (hπ.differentiable one_ne_zero y).sub (differentiableAt_const c)
    have h1 := gradient_fun_mul (hφt_cd.differentiable one_ne_zero y) hπc
    have h2 : ∇ (fun y => π y - c) y = ∇ π y := by
      simpa only [sub_eq_add_neg] using gradient_add_const (-c) (f := π) (x := y)
    rw [h2] at h1; simpa only [ψ, φt, starRingEnd_apply, star_trivial, add_comm] using h1
  have hint1 : Integrable (fun y => ⟪V y, φt y • ∇ π y⟫) μ :=
    integrable_inner_of_locallyIntegrable_of_hasCompactSupport hVdiv.locallyIntegrable
      (hφt_cd.continuous.smul (hπ.continuous_gradient one_ne_zero)) hφt_cs.smul_right
  have hint2 : Integrable (fun y => ⟪V y, (π y - c) • ∇ φt y⟫) μ :=
    integrable_inner_of_locallyIntegrable_of_hasCompactSupport hVdiv.locallyIntegrable
      ((hπ.continuous.sub continuous_const).smul (hφt_cd.continuous_gradient one_ne_zero))
      hφt_cs.gradient.smul_left
  have heq_neg : ∫ y, (φt y) • ⟪V y, ∇ π y⟫ ∂μ = - ∫ y, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ := by
    have hsplit : (fun y => ⟪V y, ∇ ψ y⟫) =
        fun y => ⟪V y, φt y • ∇ π y⟫ + ⟪V y, (π y - c) • ∇ φt y⟫ := by
      ext y; rw [hgrad_ψ y, inner_add_right]
    rw [hsplit, integral_add hint1 hint2] at hdiv0
    simp only [inner_smul_right] at hdiv0; simp only [smul_eq_mul]; linarith
  -- Restrict to `ball x t` and apply the pointwise bound on `∇ φt`.
  have hset_eq : ∫ y, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ =
      ∫ y in ball x t, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [gradient_of_notMem_tsupport (fun h => hy (hφt_supp h)), inner_zero_right, mul_zero]
  rw [heq_neg, eNorm_neg, hset_eq]
  calc ‖∫ y in ball x t, (π y - c) * ⟪V y, ∇ φt y⟫ ∂μ‖ₑ
      ≤ ∫⁻ y in ball x t, ‖(π y - c) * ⟪V y, ∇ φt y⟫‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y in ball x t,
          ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) * (‖V y‖ₑ * ‖π y - c‖ₑ) ∂μ := by
        refine lintegral_mono fun y => ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) hM0)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, Real.norm_eq_abs]
        calc ‖π y - c‖ * |⟪V y, ∇ φt y⟫|
            ≤ ‖π y - c‖ * (‖V y‖ * (t ^ (-((finrank ℝ E : ℝ) + 1)) * M)) := by
              gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hφt_grad y)
          _ = t ^ (-((finrank ℝ E : ℝ) + 1)) * M * (‖V y‖ * ‖π y - c‖) := by ring
    _ = ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Helper: critical Sobolev–Poincaré inequality on `ball x t` for a `C¹` scalar function. -/
private theorem lintegral_sub_setAverage_rpow_le_gradient (μ : Measure E) [μ.IsAddHaarMeasure]
    {π : E → ℝ} (hπ : ContDiff ℝ 1 π) {β βstar : ℝ} (hβ1 : 1 ≤ β) (hβstar_pos : 0 < βstar)
    (hβstar_inv : βstar⁻¹ = β⁻¹ - (finrank ℝ E : ℝ)⁻¹) (hn_pos : (0 : ℝ) < finrank ℝ E)
    (x : E) (t : ℝ) :
    (∫⁻ y in ball x t, ‖π y - ⨍ z in ball x t, π z ∂μ‖ₑ ^ βstar ∂μ) ^ βstar⁻¹ ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * βstar /
        μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        (∫⁻ y in ball x t, ‖∇ π y‖ₑ ^ β ∂μ) ^ β⁻¹ := by
  -- Represent `π` as a `W^{1, β}` function on `ball x t` and apply critical Sobolev–Poincaré.
  have hβ_pos : 0 < β := by linarith
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal β) :=
    ⟨by simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hβ1⟩
  set B : TopologicalSpace.Opens E := ⟨ball x t, isOpen_ball⟩
  set c : ℝ := ⨍ z in ball x t, π z ∂μ
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := μ) (Omega := B)
      (p := ENNReal.ofReal β) isOpen_univ hπ.contDiffOn (isCompact_closedBall x t)
      ball_subset_closedBall (subset_univ _)
  have hexp_enn :
      (ENNReal.ofReal βstar)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (ENNReal.ofReal β)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hβstar_pos, ← ENNReal.ofReal_inv_of_pos hβ_pos,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; linarith
  have hsp :=
    W1p.eLpNorm_value_sub_setAverage_le_mul_eLpNorm_gradient_of_ball_subset
      (mu := μ) (Omega := B) (p := ENNReal.ofReal β) (pstar := ENNReal.ofReal βstar)
      ENNReal.ofReal_ne_top hexp_enn (c := x) (R := t) subset_rfl u
  have hlhs :
      eLpNorm (fun y => W1p.value u y - ⨍ z in ball x t, W1p.value u z ∂μ)
          (ENNReal.ofReal βstar) (μ.restrict (ball x t)) =
        (∫⁻ y in ball x t, ‖π y - c‖ₑ ^ βstar ∂μ) ^ βstar⁻¹ := by
    have hval' : (fun y => W1p.value u y - c) =ᵐ[μ.restrict (ball x t)] fun y => π y - c :=
      hu_val.mono fun y hy => congrArg (· - c) hy
    have havg_u : ⨍ z in ball x t, W1p.value u z ∂μ = c := average_congr hu_val
    have hcont_sub : Continuous (fun y => π y - c) := hπ.continuous.sub continuous_const
    rw [havg_u, eLpNorm_congr_ae hval',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hβstar_pos).ne'
        ENNReal.ofReal_ne_top hcont_sub.aestronglyMeasurable,
      ENNReal.toReal_ofReal hβstar_pos.le, one_div]
  have hrhs :
      eLpNorm (W1p.gradient u) (ENNReal.ofReal β) (μ.restrict (ball x t)) =
        (∫⁻ y in ball x t, ‖∇ π y‖ₑ ^ β ∂μ) ^ β⁻¹ := by
    have hgrad' : (W1p.gradient u : E → E) =ᵐ[μ.restrict (ball x t)] ∇ π := hu_grad
    rw [eLpNorm_congr_ae hgrad',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hβ_pos).ne'
        ENNReal.ofReal_ne_top (hπ.continuous_gradient one_ne_zero).aestronglyMeasurable,
      ENNReal.toReal_ofReal hβ_pos.le, one_div]
  rw [hlhs, hrhs, ENNReal.toReal_ofReal hβstar_pos.le] at hsp
  exact hsp

omit [BorelSpace E] in
/-- Helper: bound the `L^r` norm on `ball x t` by `μ(ball x t)^(1/r)` times the centred
maximal function of `‖f‖^r`. -/
private theorem lintegral_rpow_ball_le_measure_mul_maximalFunction {G : Type*}
    [SeminormedAddCommGroup G] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → G) {r : ℝ} (hr : 0 < r) (x : E) (t : ℝ) :
    (∫⁻ y in ball x t, ‖f y‖ₑ ^ r ∂μ) ^ r⁻¹ ≤
      μ (ball x t) ^ r⁻¹ * maximalFunction μ (fun y => ‖f y‖ ^ r) x ^ r⁻¹ := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le)]
  gcongr
  calc ∫⁻ y in ball x t, ‖f y‖ₑ ^ r ∂μ
      = ∫⁻ y in ball x t, ‖‖f y‖ ^ r‖ₑ ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [← ofReal_norm, ← ofReal_norm,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
    _ ≤ μ (ball x t) * maximalFunction μ (fun y => ‖f y‖ ^ r) x :=
        setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne

/-- Helper: scale and unit-ball volume cancellation in the pointwise CLMS estimate. -/
private theorem divCurl_scale_cancel (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn_pos : (0 : ℝ) < finrank ℝ E) {M α β βstar : ℝ} (hM0 : 0 ≤ M) (hα_pos : 0 < α)
    (hβ_pos : 0 < β) (hβstar_pos : 0 < βstar)
    (hexp : α⁻¹ + β⁻¹ = 1 + (finrank ℝ E : ℝ)⁻¹) (x : E) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
        ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * βstar /
          μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
        (μ (ball x t) ^ α⁻¹ * μ (ball x t) ^ β⁻¹) =
      ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) * βstar * μ.real (ball (0 : E) 1))) := by
  have hμ0_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  -- Compute `μ(ball x t)^(α⁻¹ + β⁻¹)` via Haar scaling.
  have hμ_scale :
      μ (ball x t) ^ α⁻¹ * μ (ball x t) ^ β⁻¹ =
        ENNReal.ofReal (t ^ ((finrank ℝ E : ℝ) + 1) *
          μ.real (ball (0 : E) 1) ^ (1 + (finrank ℝ E : ℝ)⁻¹)) := by
    rw [← ENNReal.rpow_add_of_nonneg (x := μ (ball x t)) α⁻¹ β⁻¹
      (inv_nonneg.2 hα_pos.le) (inv_nonneg.2 hβ_pos.le), hexp,
      Measure.addHaar_ball_of_pos μ x ht,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := μ) (x := (0 : E)) (r := 1)).ne,
      ← ENNReal.ofReal_mul (pow_nonneg ht.le _), ← Measure.real_def,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (pow_nonneg ht.le _) hμ0_pos.le) (by positivity),
      Real.mul_rpow (pow_nonneg ht.le _) hμ0_pos.le,
      ← Real.rpow_natCast t (finrank ℝ E), ← Real.rpow_mul ht.le]
    congr 2; field_simp
  rw [hμ_scale, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) hM0),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hM0)
      (div_nonneg (by positivity) (by positivity)))]
  congr 1
  have ht_cancel : t ^ (-((finrank ℝ E : ℝ) + 1)) * t ^ ((finrank ℝ E : ℝ) + 1) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hμ_cancel :
      μ.real (ball (0 : E) 1) ^ (1 + (finrank ℝ E : ℝ)⁻¹) /
        μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹ = μ.real (ball (0 : E) 1) := by
    rw [Real.rpow_add hμ0_pos, Real.rpow_one, mul_div_cancel_right₀ _
      (Real.rpow_pos_of_pos hμ0_pos _).ne']
  calc t ^ (-((finrank ℝ E : ℝ) + 1)) * M *
          (2 ^ (finrank ℝ E + 5) * βstar / μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
          (t ^ ((finrank ℝ E : ℝ) + 1) *
            μ.real (ball (0 : E) 1) ^ (1 + (finrank ℝ E : ℝ)⁻¹))
      = (t ^ (-((finrank ℝ E : ℝ) + 1)) * t ^ ((finrank ℝ E : ℝ) + 1)) *
          (M * (2 ^ (finrank ℝ E + 5) * βstar *
            (μ.real (ball (0 : E) 1) ^ (1 + (finrank ℝ E : ℝ)⁻¹) /
              μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹))) := by ring
    _ = M * (2 ^ (finrank ℝ E + 5) * βstar * μ.real (ball (0 : E) 1)) := by
        rw [ht_cancel, hμ_cancel, one_mul]

/-- **Pointwise Coifman–Lions–Meyer–Semmes div–curl estimate.**
On a finite-dimensional real inner product space `E` with an additive Haar measure `μ`, let
`V : E → E` be weakly divergence-free, let `π : E → ℝ`
be `C¹`, and let `φ : E → ℝ` be `C¹` with `tsupport φ ⊆ ball 0 1` and `‖∇φ‖ ≤ M`. For any
exponents `1 < α` and `1 ≤ β < n` with `α⁻¹ + β⁻¹ = 1 + n⁻¹`, at every point `x : E`,

`M_φ(⟪V, ∇π⟫)(x) ≤ C · (M(‖V‖^α)(x))^(1/α) · (M(‖∇π‖^β)(x))^(1/β)`,

with `C = M · 2^(n + 5) · (n β / (n - β)) · μ(B(0, 1))`. -/
theorem mollifierMaximalFunction_inner_gradient_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {V : E → E} (hVdiv : IsWeakDivFree μ V)
    {π : E → ℝ} (hπ : ContDiff ℝ 1 π) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M)
    {α β : ℝ} (hα : 1 < α) (hβ1 : 1 ≤ β) (hβn : β < finrank ℝ E)
    (hexp : α⁻¹ + β⁻¹ = 1 + (finrank ℝ E : ℝ)⁻¹) (x : E) :
    mollifierMaximalFunction μ φ (fun y => ⟪V y, ∇ π y⟫) x ≤
      ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) *
          ((finrank ℝ E : ℝ) * β / ((finrank ℝ E : ℝ) - β)) * μ.real (ball 0 1))) *
        maximalFunction μ (fun y => ‖V y‖ ^ α) x ^ α⁻¹ *
        maximalFunction μ (fun y => ‖∇ π y‖ ^ β) x ^ β⁻¹ := by
  have hn_pos : (0 : ℝ) < finrank ℝ E := by linarith
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  set βstar : ℝ := (finrank ℝ E : ℝ) * β / ((finrank ℝ E : ℝ) - β) with hβstar_def
  have hβstar_pos : 0 < βstar := div_pos (mul_pos hn_pos hβ_pos) (sub_pos.2 hβn)
  have hβstar_inv : βstar⁻¹ = β⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by rw [hβstar_def]; field_simp
  have hconj : α.HolderConjugate βstar :=
    Real.holderConjugate_iff.2 ⟨hα, by linarith⟩
  -- Bound the dilated convolution at each scale `t > 0`.
  refine mollifierMaximalFunction_le fun t ht => ?_
  set c : ℝ := ⨍ y in ball x t, π y ∂μ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hstep1 := enorm_integral_dilate_inner_gradient_le μ hVdiv hπ hφ hsupp hM x ht c
  have hholder : ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ ≤
      (∫⁻ y in ball x t, ‖V y‖ₑ ^ α ∂μ) ^ α⁻¹ *
        (∫⁻ y in ball x t, ‖π y - c‖ₑ ^ βstar ∂μ) ^ βstar⁻¹ := by
    simpa only [Pi.mul_apply, Pi.sub_apply, one_div] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball x t)) hconj
        hVdiv.locallyIntegrable.aestronglyMeasurable.eNorm.restrict
        ((hπ.continuous.sub (continuous_const (y := c))).aestronglyMeasurable.eNorm.restrict)
  have hsp_π := lintegral_sub_setAverage_rpow_le_gradient μ hπ hβ1 hβstar_pos hβstar_inv hn_pos x t
  have hV_max := lintegral_rpow_ball_le_measure_mul_maximalFunction μ V hα_pos x t
  have hG_max := lintegral_rpow_ball_le_measure_mul_maximalFunction μ (∇ π) hβ_pos x t
  have hconst_eq := divCurl_scale_cancel μ hn_pos hM0 hα_pos hβ_pos hβstar_pos hexp x ht
  calc ‖∫ y, (t ^ (-(finrank ℝ E : ℝ)) * φ (t⁻¹ • (x - y))) • ⟪V y, ∇ π y⟫ ∂μ‖ₑ
      ≤ ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ∫⁻ y in ball x t, ‖V y‖ₑ * ‖π y - c‖ₑ ∂μ := hstep1
    _ ≤ ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ((∫⁻ y in ball x t, ‖V y‖ₑ ^ α ∂μ) ^ α⁻¹ *
            (∫⁻ y in ball x t, ‖π y - c‖ₑ ^ βstar ∂μ) ^ βstar⁻¹) := by gcongr
    _ ≤ ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ((μ (ball x t) ^ α⁻¹ * maximalFunction μ (fun y => ‖V y‖ ^ α) x ^ α⁻¹) *
            (ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * βstar /
              μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
              (μ (ball x t) ^ β⁻¹ * maximalFunction μ (fun y => ‖∇ π y‖ ^ β) x ^ β⁻¹))) := by
        gcongr
        exact hsp_π.trans (mul_le_mul_right hG_max _)
    _ = ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 1)) * M) *
          ENNReal.ofReal (2 ^ (finrank ℝ E + 5) * βstar /
            μ.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹) *
          (μ (ball x t) ^ α⁻¹ * μ (ball x t) ^ β⁻¹) *
          maximalFunction μ (fun y => ‖V y‖ ^ α) x ^ α⁻¹ *
          maximalFunction μ (fun y => ‖∇ π y‖ ^ β) x ^ β⁻¹ := by ring
    _ = ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) * βstar * μ.real (ball (0 : E) 1))) *
          maximalFunction μ (fun y => ‖V y‖ ^ α) x ^ α⁻¹ *
          maximalFunction μ (fun y => ‖∇ π y‖ ^ β) x ^ β⁻¹ := by
        rw [hconst_eq]

/-- Helper: choose intermediate exponents `α, β` in the CLMS exponent window for `n ≥ 2` and
Hölder conjugate `(p, p')`. -/
private theorem exists_clms_exponents {n : ℕ} (hn : 2 ≤ n) {p p' : ℝ}
    (hp : p.HolderConjugate p') :
    ∃ α β : ℝ, 1 < α ∧ α < p ∧ 1 < β ∧ β < p' ∧ β < (n : ℝ) ∧
      α⁻¹ + β⁻¹ = 1 + (n : ℝ)⁻¹ := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hp1 : 1 < p := hp.lt
  have hp'1 : 1 < p' := hp.symm.lt
  have hp_pos : 0 < p := by linarith
  have hp'_pos : 0 < p' := by linarith
  have hpinv_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hninv_lt : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set u : ℝ := (max p⁻¹ (n : ℝ)⁻¹ + min 1 (p⁻¹ + (n : ℝ)⁻¹)) / 2
  set v : ℝ := 1 + (n : ℝ)⁻¹ - u
  have hlt : max p⁻¹ (n : ℝ)⁻¹ < min 1 (p⁻¹ + (n : ℝ)⁻¹) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hpinv_lt, lt_add_of_pos_right _ (inv_pos.2 hn_pos)⟩,
      ⟨hninv_lt, lt_add_of_pos_left _ (inv_pos.2 hp_pos)⟩⟩
  have hu_gt_max : max p⁻¹ (n : ℝ)⁻¹ < u := by simp only [u]; linarith
  have hu_lt_min : u < min 1 (p⁻¹ + (n : ℝ)⁻¹) := by simp only [u]; linarith
  have hu_gt_pinv : p⁻¹ < u := (le_max_left _ _).trans_lt hu_gt_max
  have hu_lt_one : u < 1 := hu_lt_min.trans_le (min_le_left _ _)
  have hu_lt_sum : u < p⁻¹ + (n : ℝ)⁻¹ := hu_lt_min.trans_le (min_le_right _ _)
  have hu_pos : 0 < u := (inv_pos.2 hp_pos).trans hu_gt_pinv
  have hv_gt_ninv : (n : ℝ)⁻¹ < v := by linarith
  have hv_gt_p'inv : p'⁻¹ < v := by linarith [hp.inv_add_inv_eq_one]
  have hv_lt_one : v < 1 := by linarith [(le_max_right p⁻¹ (n : ℝ)⁻¹).trans_lt hu_gt_max]
  have hv_pos : 0 < v := (inv_pos.2 hn_pos).trans hv_gt_ninv
  refine ⟨u⁻¹, v⁻¹, (one_lt_inv₀ hu_pos).2 hu_lt_one, ?_,
    (one_lt_inv₀ hv_pos).2 hv_lt_one, ?_, ?_, ?_⟩
  · exact (inv_lt_comm₀ hu_pos hp_pos).2 hu_gt_pinv
  · exact (inv_lt_comm₀ hv_pos hp'_pos).2 hv_gt_p'inv
  · exact (inv_lt_comm₀ hv_pos hn_pos).2 hv_gt_ninv
  · simp only [inv_inv]; linarith

/-- Helper: strong-type `L^q` bound for `(M(‖f‖^r))^(1/r)` when `0 < r < q`. -/
private theorem lintegral_rpow_maximalFunction_rpow_le {G : Type*} [SeminormedAddCommGroup G]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → G} (hf : AEStronglyMeasurable f μ)
    {r q : ℝ} (hr : 0 < r) (hrq : r < q) :
    (∫⁻ x, (maximalFunction μ (fun y => ‖f y‖ ^ r) x ^ r⁻¹) ^ q ∂μ) ^ q⁻¹ ≤
      maximalFunctionConst (finrank ℝ E) (q / r) ^ q⁻¹ *
        eLpNorm f (ENNReal.ofReal q) μ := by
  have hq : 0 < q := hr.trans hrq
  have hqr : 1 < q / r := (one_lt_div hr).2 hrq
  have hf_aem : AEMeasurable (fun x => ‖‖f x‖ ^ r‖ₑ) μ :=
    (hf.norm.aemeasurable.pow_const r).aestronglyMeasurable.eNorm
  have hpow : ∀ x,
      (maximalFunction μ (fun y => ‖f y‖ ^ r) x ^ r⁻¹) ^ q =
        maximalFunction μ (fun y => ‖f y‖ ^ r) x ^ (q / r) := fun x => by
    rw [← ENNReal.rpow_mul, div_eq_inv_mul]
  simp_rw [hpow]
  have hmax := lintegral_rpow_maximalFunction_le μ hf_aem hqr
  have hrhs_eq : ∫⁻ x, ‖‖f x‖ ^ r‖ₑ ^ (q / r) ∂μ = ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ofReal_norm,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
      ← ENNReal.rpow_mul, mul_div_cancel₀ q hr.ne']
  rw [hrhs_eq] at hmax
  calc (∫⁻ x, maximalFunction μ (fun y => ‖f y‖ ^ r) x ^ (q / r) ∂μ) ^ q⁻¹
      ≤ (maximalFunctionConst (finrank ℝ E) (q / r) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ q⁻¹ := by gcongr
    _ = maximalFunctionConst (finrank ℝ E) (q / r) ^ q⁻¹ *
          (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ q⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le)
    _ = maximalFunctionConst (finrank ℝ E) (q / r) ^ q⁻¹ * eLpNorm f (ENNReal.ofReal q) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
          ENNReal.toReal_ofReal hq.le, one_div]

/-- **The Coifman–Lions–Meyer–Semmes div–curl lemma in `H¹` (maximal-function form).**
On a finite-dimensional real inner product space `E` of dimension `n ≥ 2` with an additive Haar
measure `μ`, let `1 < p < ∞` with Hölder conjugate `p'`, and let `φ : E → ℝ` be `C¹` with
`tsupport φ ⊆ ball 0 1` and `‖∇φ‖ ≤ M`. Then there exists a finite constant
`C = C(n, p, M, μ)` such that for every weakly divergence-free vector field `V : E → E` and
every `C¹` scalar function `π : E → ℝ`,

`∫⁻ x, M_φ(⟪V, ∇π⟫)(x) ∂μ ≤ C · ‖V‖_{Lᵖ(μ)} · ‖∇π‖_{L^{p'}(μ)}`. -/
theorem exists_lintegral_mollifierMaximalFunction_inner_gradient_le (μ : Measure E)
    [μ.IsAddHaarMeasure] (hn : 2 ≤ finrank ℝ E) {p p' : ℝ} (hp : p.HolderConjugate p')
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ ball 0 1)
    {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {V : E → E}, IsWeakDivFree μ V →
      ∀ {π : E → ℝ}, ContDiff ℝ 1 π →
        ∫⁻ x, mollifierMaximalFunction μ φ (fun y => ⟪V y, ∇ π y⟫) x ∂μ ≤
          C * eLpNorm V (ENNReal.ofReal p) μ * eLpNorm (∇ π) (ENNReal.ofReal p') μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp.lt
  have hp'_pos : 0 < p' := zero_lt_one.trans hp.symm.lt
  obtain ⟨α, β, hα1, hαp, hβ1, hβp', hβn, hexp⟩ := exists_clms_exponents hn hp
  set C₀ : ℝ≥0∞ :=
    ENNReal.ofReal (M * (2 ^ (finrank ℝ E + 5) *
      ((finrank ℝ E : ℝ) * β / ((finrank ℝ E : ℝ) - β)) * μ.real (ball (0 : E) 1)))
  set C : ℝ≥0∞ := C₀ * maximalFunctionConst (finrank ℝ E) (p / α) ^ p⁻¹ *
    maximalFunctionConst (finrank ℝ E) (p' / β) ^ p'⁻¹
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp_pos.le) (maximalFunctionConst_ne_top _ _)))
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp'_pos.le) (maximalFunctionConst_ne_top _ _)),
    fun {V} hVdiv {π} hπ => ?_⟩
  -- Integrate the pointwise CLMS estimate and apply Hölder + strong-type maximal bounds.
  have hpt : ∀ x, mollifierMaximalFunction μ φ (fun y => ⟪V y, ∇ π y⟫) x ≤
      C₀ * (maximalFunction μ (fun y => ‖V y‖ ^ α) x ^ α⁻¹ *
        maximalFunction μ (fun y => ‖∇ π y‖ ^ β) x ^ β⁻¹) := fun x => by
    simpa only [C₀, mul_assoc] using mollifierMaximalFunction_inner_gradient_le μ hVdiv
      hπ hφ hsupp hM hα1 hβ1.le hβn hexp x
  have hV_strong := lintegral_rpow_maximalFunction_rpow_le μ
    hVdiv.locallyIntegrable.aestronglyMeasurable
    (zero_lt_one.trans hα1) hαp
  have hG_strong := lintegral_rpow_maximalFunction_rpow_le μ
    (hπ.continuous_gradient one_ne_zero).aestronglyMeasurable (zero_lt_one.trans hβ1) hβp'
  calc ∫⁻ x, mollifierMaximalFunction μ φ (fun y => ⟪V y, ∇ π y⟫) x ∂μ
      ≤ ∫⁻ x, C₀ * (maximalFunction μ (fun y => ‖V y‖ ^ α) x ^ α⁻¹ *
          maximalFunction μ (fun y => ‖∇ π y‖ ^ β) x ^ β⁻¹) ∂μ := lintegral_mono hpt
    _ = C₀ * ∫⁻ x, maximalFunction μ (fun y => ‖V y‖ ^ α) x ^ α⁻¹ *
          maximalFunction μ (fun y => ‖∇ π y‖ ^ β) x ^ β⁻¹ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ C₀ * ((∫⁻ x, (maximalFunction μ (fun y => ‖V y‖ ^ α) x ^ α⁻¹) ^ p ∂μ) ^ p⁻¹ *
          (∫⁻ x, (maximalFunction μ (fun y => ‖∇ π y‖ ^ β) x ^ β⁻¹) ^ p' ∂μ) ^ p'⁻¹) := by
        gcongr
        simpa only [Pi.mul_apply, one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
          ((measurable_maximalFunction μ _).pow_const α⁻¹).aemeasurable
          ((measurable_maximalFunction μ _).pow_const β⁻¹).aemeasurable
    _ ≤ C₀ * ((maximalFunctionConst (finrank ℝ E) (p / α) ^ p⁻¹ *
            eLpNorm V (ENNReal.ofReal p) μ) *
          (maximalFunctionConst (finrank ℝ E) (p' / β) ^ p'⁻¹ *
            eLpNorm (∇ π) (ENNReal.ofReal p') μ)) := by gcongr
    _ = C * eLpNorm V (ENNReal.ofReal p) μ * eLpNorm (∇ π) (ENNReal.ofReal p') μ := by
        simp only [C]; ring

end DivCurl

end TauCeti
