/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Operations
public import TauCeti.MeasureTheory.Group.Height
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Geometry.Lie.InvariantVectorField.ParametricIntegral
import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Integrable
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.RepresentationTheory.Automorphic.SchwartzFunction
import TauCeti.RepresentationTheory.Automorphic.Smoothing.Integrable

/-!
# Smoothing a function of moderate growth by an adelic Schwartz function

Let `K` be a height on `G × Gf`, where `G` is a real Lie group and `Gf` a locally profinite group,
with left-invariant measures `μ` and `m`, where `m` is s-finite and finite on compact sets, for
instance a Haar measure on a second countable `Gf`. An adelic Schwartz function `Φ` acts on a
measurable function `φ` of moderate growth on `G × Gf`
(`TauCeti.GroupHeight.moderateGrowthSubmodule`) by right convolution,
`(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)`.

If some negative power of `K (·, 1)` is `μ`-integrable, then the integral converges absolutely and
`R(Φ) φ` is smooth of finite level, although `φ` is only measurable. For the smoothness, substitute
`p ↦ x⁻¹ * p` to move the variable `x` into `Φ` and differentiate under the integral sign: a right
derivative of `R(Φ) φ` falls on `Φ` as the negative of a left derivative,
`R_X (R(Φ) φ) = R(-L_X Φ) φ`. The operator `R(Φ)` does not raise the growth exponent: if
`φ = O(K ^ N)`, then `R(Φ) φ = O(K ^ N)`, for every real `N`.

If `φ` is left invariant under a subgroup `Γ`, for instance under the rational points, then so is
`R(Φ) φ`.

## Main definitions

* `TauCeti.AdelicSchwartzFunction.smoothing hK`: the operators `R(Φ)`, a bilinear map into the
  smooth functions of finite level.

## Main results

* `TauCeti.AdelicSchwartzFunction.integrable_mul_comp_mul_left`: absolute convergence.
* `TauCeti.AdelicSchwartzFunction.contMDiff_integral_inv_mul_and_frameDeriv_of_dominated`:
  smoothness and first derivatives of `x ↦ ∫ p, Φ (x⁻¹ * p) * φ p ∂ρ` in the archimedean variable,
  for a general measure `ρ`, if the integrand and its derivatives are dominated.
* `TauCeti.adelicSmoothFunctions.integral_mul_comp_mul_left_mem_level`: the level of
  `x ↦ ∫ p, Φ p * φ (x * p) ∂ρ`, for a left invariant measure `ρ`.
* `TauCeti.AdelicSchwartzFunction.smoothing_mem_level`: the level of `R(Φ) φ`.
* `TauCeti.AdelicSchwartzFunction.derivedAction_one_tmul_smoothing`: the first derivative.
* `TauCeti.AdelicSchwartzFunction.exists_forall_norm_smoothing_le_integral`,
  `TauCeti.AdelicSchwartzFunction.exists_forall_norm_smoothing_le`,
  `TauCeti.AdelicSchwartzFunction.isBigO_smoothing`: the growth of `R(Φ) φ`.
* `TauCeti.AdelicSchwartzFunction.rightTranslate_smoothing`: `R(y) R(Φ) φ = R(Φ (y⁻¹ ·)) φ`.
* `TauCeti.AdelicSchwartzFunction.smoothing_mem_leftInvariant`: preservation of left invariance.
* `TauCeti.AdelicSchwartzFunction.smoothing_const`: the action on constants.
* `TauCeti.AdelicSchwartzFunction.smoothing_changeHeight`: independence of the height.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.8, eq. (2.5.8.6), p. 18.
-/

public section

noncomputable section

open Asymptotics Function MeasureTheory Set
open scoped ContDiff Manifold TensorProduct Topology

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf]

/-! ### Derivatives of the integrand -/

section Integrand

variable {H : GroupHeight G} [IsTopologicalGroup Gf] [CompleteSpace E]

/-- The function `Φ (x⁻¹ * p) * c` of `x` is the adelic Schwartz function
`c • leftTranslate p (inversion Φ)`. -/
private theorem smul_leftTranslate_inversion_apply (Φ : AdelicSchwartzFunction I H Gf)
    (p : G × Gf) (c : ℂ) (x : G × Gf) :
    (c • leftTranslate p (inversion Φ)) x = Φ (x⁻¹ * p) * c := by
  simp [mul_comm]

/-- The integrand `Φ (x⁻¹ * p) * c` is smooth in the archimedean variable `x`. -/
private theorem contMDiff_inv_mul (Φ : AdelicSchwartzFunction I H Gf) (h : Gf) (p : G × Gf)
    (c : ℂ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x : G ↦ Φ ((x, h)⁻¹ * p) * c := by
  simpa only [smul_leftTranslate_inversion_apply] using
    (c • leftTranslate p (inversion Φ)).contMDiff_slice h

/-- Right differentiation in `x` of `Φ (x⁻¹ * p)` is minus left differentiation of `Φ`. -/
private theorem frameDeriv_inv_mul (Φ : AdelicSchwartzFunction I H Gf) (h : Gf)
    (p : G × Gf) (c : ℂ) (X : GroupLieAlgebra I G) :
    frameDeriv I mulInvariantVectorField X (fun x : G ↦ Φ ((x, h)⁻¹ * p) * c) =
      fun x ↦ (-leftDeriv X Φ) ((x, h)⁻¹ * p) * c := by
  funext x
  have h' := rightDeriv_apply X (c • leftTranslate p (inversion Φ)) (x, h)
  simp only [smul_leftTranslate_inversion_apply] at h'
  rw [← h', map_smul, rightDeriv_leftTranslate, rightDeriv_inversion, ← map_neg,
    smul_leftTranslate_inversion_apply]

/-- The iterated right derivatives in `x` of `Φ (x⁻¹ * p)`. -/
private theorem frameDerivWord_inv_mul (Φ : AdelicSchwartzFunction I H Gf)
    (h : Gf) (p : G × Gf) (c : ℂ) (v : List (GroupLieAlgebra I G)) :
    frameDerivWord I mulInvariantVectorField v (fun x : G ↦ Φ ((x, h)⁻¹ * p) * c) =
      fun x ↦ (v.foldr (fun X Ψ ↦ -leftDeriv X Ψ) Φ) ((x, h)⁻¹ * p) * c := by
  induction v with
  | nil => simp
  | cons X v ih => rw [frameDerivWord_cons, ih, frameDeriv_inv_mul, List.foldr_cons]

/-- **Differentiation under the integral sign.** Suppose that the functions
`Φ (x⁻¹ * p) * φ p` of `p` are measurable, and that for `Φ` and each of its iterated left
derivatives `Ψ` the functions `Ψ (x⁻¹ * p) * φ p` of `p` are dominated by an integrable function,
locally uniformly in the archimedean component of `x`. Then `∫ p, Φ (x⁻¹ * p) * φ p` is smooth in
that component, and its right derivatives fall on `Φ` as the negatives of left derivatives. -/
theorem contMDiff_integral_inv_mul_and_frameDeriv_of_dominated [FiniteDimensional ℝ E]
    [I.Boundaryless] [MeasurableSpace G] [MeasurableSpace Gf] {ρ : Measure (G × Gf)}
    (Φ : AdelicSchwartzFunction I H Gf) {φ : G × Gf → ℂ} (h : Gf)
    (hm : ∀ x : G, AEStronglyMeasurable (fun p ↦ Φ ((x, h)⁻¹ * p) * φ p) ρ)
    (hb : ∀ (v : List (GroupLieAlgebra I G)) (x₀ : G), ∃ b : G × Gf → ℝ, Integrable b ρ ∧
      ∃ u ∈ 𝓝 x₀, ∀ᵐ p ∂ρ, ∀ x ∈ u,
        ‖(v.foldr (fun X Ψ ↦ -leftDeriv X Ψ) Φ) ((x, h)⁻¹ * p) * φ p‖ ≤ b p) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : G ↦ ∫ p, Φ ((x, h)⁻¹ * p) * φ p ∂ρ) ∧
      ∀ X, frameDeriv I mulInvariantVectorField X (fun x : G ↦ ∫ p, Φ ((x, h)⁻¹ * p) * φ p ∂ρ) =
        fun x ↦ ∫ p, (-leftDeriv X Φ) ((x, h)⁻¹ * p) * φ p ∂ρ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have hf : ∀ᵐ p ∂ρ, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x : G ↦ Φ ((x, h)⁻¹ * p) * φ p :=
    .of_forall fun p ↦ contMDiff_inv_mul Φ h p _
  refine ⟨contMDiff_integral_of_dominated_mulInvariantVectorField hf hm fun v x₀ ↦ by
    simpa only [frameDerivWord_inv_mul] using hb v x₀, fun X ↦ ?_⟩
  have := frameDerivWord_mulInvariantVectorField_integral_of_dominated hf hm (fun v x₀ ↦ by
    simpa only [frameDerivWord_inv_mul] using hb v x₀) [X]
  simpa only [frameDerivWord_cons, frameDerivWord_nil, frameDeriv_inv_mul] using this

end Integrand

omit [LieGroup I ∞ G] [TopologicalSpace Gf] in
/-- **The level of a right convolution.** Let `ρ` be a left invariant measure, and let `Φ` and
`φ` be arbitrary functions. If `Φ` is left invariant in the finite variable under `J`, and
`∫ p, Φ (x⁻¹ * p) * φ p ∂ρ` is smooth in the archimedean component of `x`, then
`x ↦ ∫ p, Φ p * φ (x * p) ∂ρ` is smooth of level `J`. -/
theorem _root_.TauCeti.adelicSmoothFunctions.integral_mul_comp_mul_left_mem_level
    [MeasurableSpace G] [MeasurableSpace Gf] [MeasurableMul (G × Gf)] {ρ : Measure (G × Gf)}
    [ρ.IsMulLeftInvariant] {Φ φ : G × Gf → ℂ}
    (h : ∀ h : Gf, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x : G ↦ ∫ p, Φ ((x, h)⁻¹ * p) * φ p ∂ρ)
    {J : Subgroup Gf} (hJ : ∀ u ∈ J, ∀ g h, Φ (g, u * h) = Φ (g, h)) :
    (fun x ↦ ∫ p, Φ p * φ (x * p) ∂ρ) ∈ adelicSmoothFunctions.level I G J := by
  have hx (x : G × Gf) : ∫ p, Φ p * φ (x * p) ∂ρ = ∫ p, Φ (x⁻¹ * p) * φ p ∂ρ :=
    integral_smul_comp_mul_left Φ φ x
  simp only [hx]
  refine adelicSmoothFunctions.mem_level_iff.2 ⟨h, fun g u hu ↦
    mem_rightTranslationStabilizer.2 fun h ↦ integral_congr_ae (.of_forall fun p ↦ ?_)⟩
  simp only [Prod.inv_mk, Prod.mul_def, mul_inv_rev, mul_assoc, hJ u⁻¹ (inv_mem hu)]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsTopologicalGroup Gf] [MeasurableSpace Gf] [BorelSpace Gf] {m : Measure Gf} [SFinite m]
  {K : GroupHeight (G × Gf)} (hK : K.restrictFst.HasIntegrableInvPow μ)

/-! ### Convergence -/

section Convergence

variable [μ.IsMulLeftInvariant] [m.IsMulLeftInvariant]

include hK in
/-- **Absolute convergence** of the integral defining `R(Φ) φ`, for a measurable function `φ` of
moderate growth. -/
theorem integrable_mul_comp_mul_left [IsFiniteMeasureOnCompacts m]
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) {φ : G × Gf → ℂ}
    (hφ : φ ∈ K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) (x : G × Gf) :
    Integrable (fun p ↦ Φ p * φ (x * p)) (μ.prod m) := by
  have := hK.sigmaFinite
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨hφm, hφg⟩ := GroupHeight.mem_moderateGrowthSubmodule.1 hφ
  obtain ⟨N, -, hN⟩ := hφg.isBigO
  have h := (integrable_mul hK hN hφm (leftTranslate x Φ)).comp_mul_left x
  simpa using h

end Convergence

/-! ### The operators -/

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsFiniteMeasureOnCompacts m]

omit [SFinite m] in
include hK in
/-- Smoothness and the first derivatives of `R(Φ) φ` in the archimedean variable. -/
private theorem contMDiff_integral_and_frameDeriv (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
    {φ : G × Gf → ℂ} (hφ : φ ∈ K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) (h : Gf) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : G ↦ ∫ p, Φ ((x, h)⁻¹ * p) * φ p ∂μ.prod m) ∧
      ∀ X, frameDeriv I mulInvariantVectorField X
        (fun x : G ↦ ∫ p, Φ ((x, h)⁻¹ * p) * φ p ∂μ.prod m) =
          fun x ↦ ∫ p, (-leftDeriv X Φ) ((x, h)⁻¹ * p) * φ p ∂μ.prod m := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  obtain ⟨hφm, hφg⟩ := GroupHeight.mem_moderateGrowthSubmodule.1 hφ
  obtain ⟨N, -, hN⟩ := hφg.isBigO
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  refine contMDiff_integral_inv_mul_and_frameDeriv_of_dominated Φ h
    (fun x ↦ (Φ.continuous.comp (continuous_const_mul _)).aestronglyMeasurable.mul hφm)
    fun v x₀ ↦ ?_
  obtain ⟨Q, hQ, hx₀⟩ := exists_compact_mem_nhds x₀
  obtain ⟨b, hbi, hb⟩ := exists_integrable_forall_norm_mul_le hK hN
    (v.foldr (fun X Ψ ↦ -leftDeriv X Ψ) Φ) (hQ.prod (isCompact_singleton (x := h))) (ν := m)
  exact ⟨b, hbi, Q, hx₀, .of_forall fun p x hx ↦ hb (x, h) ⟨hx, rfl⟩ p⟩

variable [μ.IsMulLeftInvariant] [m.IsMulLeftInvariant]

include hK in
/-- `R(Φ) φ` is smooth of the level of `Φ`. -/
private theorem integral_mem_level (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
    {φ : G × Gf → ℂ} (hφ : φ ∈ K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) {J : Subgroup Gf}
    (hJ : ∀ u ∈ J, ∀ g h, Φ (g, u * h) = Φ (g, h)) :
    (fun x ↦ ∫ p, Φ p * φ (x * p) ∂μ.prod m) ∈ adelicSmoothFunctions.level I G J := by
  have := hK.sigmaFinite
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact adelicSmoothFunctions.integral_mul_comp_mul_left_mem_level
    (fun h ↦ (contMDiff_integral_and_frameDeriv hK Φ hφ h).1) hJ

/-- **Smoothing by adelic Schwartz functions.** The operator `R(Φ)`, given by
`(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)`, maps the measurable functions of moderate growth to
the smooth functions of finite level. It is bilinear in `Φ` and `φ`. -/
def smoothing : AdelicSchwartzFunction I K.restrictFst Gf →ₗ[ℂ]
    K.moderateGrowthSubmodule ℂ ℂ (μ.prod m) →ₗ[ℂ] adelicSmoothFunctions I G Gf :=
  LinearMap.mk₂ ℂ
    (fun Φ φ ↦ ⟨fun x ↦ ∫ p, Φ p * φ.val (x * p) ∂μ.prod m,
      have ⟨J, hJ⟩ := Φ.exists_openSubgroup_forall_eq
      adelicSmoothFunctions.level_le J
        (integral_mem_level hK Φ φ.property fun u hu g h ↦ (hJ u hu g h).1)⟩)
    (fun Φ Φ' φ ↦ Subtype.ext <| funext fun x ↦ by
      simpa [add_mul] using integral_add (integrable_mul_comp_mul_left hK Φ φ.property x)
        (integrable_mul_comp_mul_left hK Φ' φ.property x))
    (fun c Φ φ ↦ Subtype.ext <| funext fun x ↦ by simp [mul_assoc, integral_const_mul])
    (fun Φ φ φ' ↦ Subtype.ext <| funext fun x ↦ by
      simpa [mul_add] using integral_add (integrable_mul_comp_mul_left hK Φ φ.property x)
        (integrable_mul_comp_mul_left hK Φ φ'.property x))
    (fun c Φ φ ↦ Subtype.ext <| funext fun x ↦ by
      simp [mul_left_comm _ c, integral_const_mul])

variable (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
  (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m))

/-- `(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)`. -/
@[simp]
theorem smoothing_apply (x : G × Gf) :
    (smoothing hK Φ φ).val x = ∫ p, Φ p * φ.val (x * p) ∂μ.prod m :=
  (rfl)

/-- `(R(Φ) φ) x = ∫ p, Φ (x⁻¹ * p) * φ p ∂(μ.prod m)`. -/
theorem smoothing_apply' (x : G × Gf) :
    (smoothing hK Φ φ).val x = ∫ p, Φ (x⁻¹ * p) * φ.val p ∂μ.prod m :=
  have := hK.sigmaFinite
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  (smoothing_apply hK Φ φ x).trans (integral_smul_comp_mul_left Φ φ.val x)

/-- **The level of `R(Φ) φ`.** If `Φ` is left invariant in the finite variable under a subgroup `J`,
then `R(Φ) φ` has level `J`, whatever `φ` is. -/
theorem smoothing_mem_level {J : Subgroup Gf} (hJ : ∀ u ∈ J, ∀ g h, Φ (g, u * h) = Φ (g, h)) :
    (smoothing hK Φ φ).val ∈ adelicSmoothFunctions.level I G J := by
  rw [funext (smoothing_apply hK Φ φ)]
  exact integral_mem_level hK Φ φ.property hJ

/-- `R(Φ)` maps the constant function `c` to the constant function `(∫ Φ) c`. -/
theorem smoothing_const (c : ℂ) :
    smoothing hK Φ ⟨fun _ ↦ c, K.const_mem_moderateGrowthSubmodule (μ.prod m) c⟩ =
      algebraMap ℂ (adelicSmoothFunctions I G Gf) ((∫ p, Φ p ∂μ.prod m) * c) :=
  Subtype.ext <| funext fun x ↦ by simp [integral_mul_const]

/-- **Change of the height.** If the height `K'` is polynomially dominated by `K`, then the
operators `R(Φ)` relative to `K` and `K'` agree on the measurable functions of moderate growth
relative to `K'`. -/
theorem smoothing_changeHeight {K' : GroupHeight (G × Gf)} (h : HasModerateGrowth ⇑K ⇑K')
    (hK' : K'.restrictFst.HasIntegrableInvPow μ) (φ : K'.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) :
    smoothing hK' (changeHeight (GroupHeight.hasModerateGrowth_restrictFst h) Φ) φ =
      smoothing (hK'.of_hasModerateGrowth (GroupHeight.hasModerateGrowth_restrictFst h)) Φ
        ⟨φ, GroupHeight.moderateGrowthSubmodule_le_of_hasModerateGrowth h φ.property⟩ :=
  Subtype.ext <| funext fun x ↦ by simp

/-- **Translation**: `R(y) (R(Φ) φ) = R(Φ (y⁻¹ ·)) φ`. -/
theorem rightTranslate_smoothing (y : G × Gf) :
    adelicSmoothFunctions.rightTranslate I G Gf y (smoothing hK Φ φ) =
      smoothing hK (leftTranslate y Φ) φ :=
  Subtype.ext <| funext fun x ↦ by
    rw [adelicSmoothFunctions.rightTranslate_apply, ← Prod.mul_def, smoothing_apply',
      smoothing_apply']
    simp [mul_assoc]

/-- If `φ` is left invariant under `Γ`, then so is `R(Φ) φ`. -/
theorem smoothing_mem_leftInvariant {Γ : Subgroup (G × Gf)}
    (hφ : ∀ γ ∈ Γ, ∀ x, φ.val (γ * x) = φ.val x) :
    smoothing hK Φ φ ∈ adelicSmoothFunctions.leftInvariant I Γ :=
  adelicSmoothFunctions.mem_leftInvariant_iff.2 fun γ hγ x ↦ by
    simp only [smoothing_apply, mul_assoc, hφ γ hγ]

/-- **The first derivative of `R(Φ) φ` falls on `Φ`**: `R_X (R(Φ) φ) = R(-L_X Φ) φ`. -/
theorem derivedAction_one_tmul_smoothing (X : GroupLieAlgebra I G) :
    adelicSmoothFunctions.derivedAction I G Gf (1 ⊗ₜ[ℝ] X) (smoothing hK Φ φ) =
      smoothing hK (-leftDeriv X Φ) φ := by
  refine Subtype.ext <| funext fun ⟨x, h⟩ ↦ ?_
  rw [adelicSmoothFunctions.derivedAction_one_tmul_apply, smoothing_apply', ← frameDeriv_apply]
  have h' := congrFun ((contMDiff_integral_and_frameDeriv hK Φ φ.property h).2 X) x
  rw [← h']
  congr 1
  exact funext fun x ↦ (adelicSmoothFunctions.slice_apply _ _ _).trans
    (smoothing_apply' hK Φ φ (x, h))

/-! ### Growth -/

variable (I m) in
/-- **Growth of `R(Φ) φ`, with constants uniform in `Φ` and `φ`.** For every real exponent `N` there
are a constant `C` and a natural number `k` such that `‖φ‖ ≤ A * K ^ N` implies
`‖R(Φ) φ‖ ≤ C * (∫ K ^ k * ‖Φ‖) * A * K ^ N`, for all `Φ` and `φ`. -/
theorem exists_forall_norm_smoothing_le_integral (N : ℝ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
      (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) (A : ℝ), (∀ p, ‖φ.val p‖ ≤ A * K p ^ N) →
        ∀ x, ‖(smoothing hK Φ φ).val x‖ ≤
          C * (∫ p, K p ^ k * ‖Φ p‖ ∂μ.prod m) * A * K x ^ N := by
  obtain ⟨C, k, hC, hmul⟩ := K.exists_mul_rpow_le N
  refine ⟨C, k, hC.le, fun Φ φ A hA x ↦ ?_⟩
  have hi := integrable_pow_mul_norm hK Φ k (m := m)
  have hA₀ : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 1))
    (Real.rpow_pos_of_pos (K.pos 1) N)
  rw [smoothing_apply]
  refine (norm_integral_le_of_norm_le (hi.const_mul (C * A * K x ^ N))
    (.of_forall fun p ↦ ?_)).trans_eq ?_
  · calc ‖Φ p * φ.val (x * p)‖ ≤ ‖Φ p‖ * (A * (C * (K x ^ N * K p ^ k))) := by
          rw [norm_mul]
          gcongr
          exact (hA _).trans (by gcongr; exact hmul x p)
      _ = C * A * K x ^ N * (K p ^ k * ‖Φ p‖) := by ring
  · rw [integral_const_mul]
    ring

/-- **Growth of `R(Φ) φ`, with uniform constants.** For every real exponent `N` there is a constant
`C`, depending on `Φ` and `N` but not on `φ`, such that `‖φ‖ ≤ A * K ^ N` implies
`‖R(Φ) φ‖ ≤ C * A * K ^ N`. -/
theorem exists_forall_norm_smoothing_le (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m)) (A : ℝ),
      (∀ p, ‖φ.val p‖ ≤ A * K p ^ N) →
        ∀ x, ‖(smoothing hK Φ φ).val x‖ ≤ C * A * K x ^ N :=
  have ⟨C, k, hC, h⟩ := exists_forall_norm_smoothing_le_integral I m hK N
  ⟨C * ∫ p, K p ^ k * ‖Φ p‖ ∂μ.prod m, mul_nonneg hC <| integral_nonneg fun p ↦
    mul_nonneg (pow_nonneg (K.nonneg p) k) (norm_nonneg _), h Φ⟩

/-- **`R(Φ)` does not raise the growth exponent.** If `φ = O(K ^ N)`, then `R(Φ) φ = O(K ^ N)`. -/
theorem isBigO_smoothing {N : ℝ} (hφ : φ.val =O[⊤] fun p ↦ K p ^ N) :
    (smoothing hK Φ φ).val =O[⊤] fun p ↦ K p ^ N := by
  obtain ⟨A, hA⟩ := isBigO_top.1 hφ
  obtain ⟨C, -, hC⟩ := exists_forall_norm_smoothing_le hK Φ N (m := m)
  have hn (p) : ‖K p ^ N‖ = K p ^ N := Real.norm_of_nonneg (Real.rpow_nonneg (K.nonneg p) N)
  simp only [hn] at hA
  exact isBigO_top.2 ⟨C * A, fun x ↦ by simpa only [hn] using hC φ A hA x⟩

/-- `R(Φ) φ` is again a measurable function of moderate growth. -/
theorem smoothing_mem_moderateGrowthSubmodule :
    (smoothing hK Φ φ).val ∈ K.moderateGrowthSubmodule ℂ ℂ (μ.prod m) := by
  obtain ⟨N, hN, h⟩ := (GroupHeight.mem_moderateGrowthSubmodule.1 φ.property).2.isBigO
  refine GroupHeight.mem_moderateGrowthSubmodule.2
    ⟨(adelicSmoothFunctions.continuous _).aestronglyMeasurable, ?_⟩
  exact (HasModerateGrowth.iff_isBigO K.nonneg).2 ⟨N, hN, isBigO_smoothing hK Φ φ h⟩

end TauCeti.AdelicSchwartzFunction
