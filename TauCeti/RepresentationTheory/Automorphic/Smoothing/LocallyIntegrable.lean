/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.TestFunction
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Translate
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.BaseChange
import TauCeti.MeasureTheory.Group.Integral

/-!
# Smoothing a locally integrable function by an adelic test function

Let `G` be a real Lie group and `Gf` a locally profinite group, with left-invariant measures `μ` and
`m`. An adelic test function `F` acts on a locally integrable function `φ` on `G × Gf` by right
convolution,
`(R(F) φ) x = ∫ p, F p * φ (x * p) ∂(μ.prod m)`.

The function `R(F) φ` is smooth of finite level, and its derivatives are again smoothings of `φ` by
test functions, which depend on `F` but not on `φ`. In contrast with
`TauCeti.AdelicSchwartzFunction.smoothing`, no growth condition is imposed on `φ`. This is needed
for the classes in `Lᵖ(Γ \ (G × Gf))`: their pullbacks to `G × Gf` are locally integrable, but they
need not have moderate growth.

## Main definitions

* `TauCeti.AdelicTestFunction.smoothing hφ`: the map `F ↦ R(F) φ`, linear in `F`.

## Main results

* `TauCeti.AdelicTestFunction.integrable_mul_comp_mul_left`: absolute convergence.
* `TauCeti.AdelicTestFunction.smoothing_congr_ae`, `TauCeti.AdelicTestFunction.smoothing_add_left`,
  `TauCeti.AdelicTestFunction.smoothing_smul_left`: the dependence of `R(F) φ` on `φ`.
* `TauCeti.AdelicTestFunction.smoothing_mem_level`,
  `TauCeti.AdelicTestFunction.smoothing_mem_leftInvariant`: the level of `R(F) φ`, and its left
  invariance if `φ` is left invariant.
* `TauCeti.AdelicTestFunction.derivedAction_one_tmul_smoothing`,
  `TauCeti.AdelicTestFunction.exists_forall_representation_smoothing_eq`: the derivatives of
  `R(F) φ`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open Function LocallyConstant MeasureTheory Set
open scoped ContDiff Manifold Pointwise TensorProduct Topology

namespace TauCeti.AdelicTestFunction

open AdelicSchwartzFunction (ofTestFunction ofTestFunction_apply leftDeriv_ofTestFunction)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant]
  [MeasurableSpace Gf] [BorelSpace Gf] {m : Measure Gf} [SFinite m]
  [m.IsMulLeftInvariant]
  {φ : G × Gf → ℂ} (hφ : LocallyIntegrable φ (μ.prod m))

variable [T2Space Gf]

omit [μ.IsMulLeftInvariant] [SFinite m] [m.IsMulLeftInvariant] in
include hφ in
/-- The integrand `F (x⁻¹ * p) * φ p` is integrable in `p`. -/
private theorem integrable_inv_mul_mul (F : AdelicTestFunction I G Gf) (x : G × Gf) :
    Integrable (fun p ↦ toFunction I G Gf F (x⁻¹ * p) * φ p) (μ.prod m) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  simpa only [smul_eq_mul, comp_def] using hφ.integrable_smul_left_of_hasCompactSupport
    (F.continuous_toFunction.comp (continuous_const_mul x⁻¹))
    (F.hasCompactSupport_toFunction.comp_homeomorph (Homeomorph.mulLeft x⁻¹))

include hφ in
/-- **Absolute convergence** of the integral defining `R(F) φ`, for a locally integrable function
`φ`. -/
theorem integrable_mul_comp_mul_left (F : AdelicTestFunction I G Gf) (x : G × Gf) :
    Integrable (fun p ↦ toFunction I G Gf F p * φ (x * p)) (μ.prod m) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  simpa using (integrable_inv_mul_mul hφ F x).comp_mul_left x

variable [FiniteDimensional ℝ E] [I.Boundaryless]

omit [μ.IsMulLeftInvariant] [SFinite m] [m.IsMulLeftInvariant] in
include hφ in
/-- Smoothness and the first derivatives of `R(F) φ` in the archimedean variable. -/
private theorem contMDiff_integral_and_frameDeriv (F : AdelicTestFunction I G Gf) (h : Gf) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : G ↦ ∫ p, toFunction I G Gf F ((x, h)⁻¹ * p) * φ p ∂μ.prod m) ∧
      ∀ X, frameDeriv I mulInvariantVectorField X
        (fun x : G ↦ ∫ p, toFunction I G Gf F ((x, h)⁻¹ * p) * φ p ∂μ.prod m) =
          fun x ↦ ∫ p, toFunction I G Gf (-(LieTestFunction.leftDeriv X).rTensor _ F)
            ((x, h)⁻¹ * p) * φ p ∂μ.prod m := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  have hword (v : List (GroupLieAlgebra I G)) : ∃ F' : AdelicTestFunction I G Gf,
      v.foldr (fun X Ψ ↦ -AdelicSchwartzFunction.leftDeriv X Ψ) (ofTestFunction I 1 Gf F) =
        ofTestFunction I 1 Gf F' := by
    induction v with
    | nil => exact ⟨F, rfl⟩
    | cons X v ih =>
      obtain ⟨F', hF'⟩ := ih
      exact ⟨-(LieTestFunction.leftDeriv X).rTensor _ F', by
        rw [List.foldr_cons, hF', leftDeriv_ofTestFunction, map_neg]⟩
  have key := AdelicSchwartzFunction.contMDiff_integral_inv_mul_and_frameDeriv_of_dominated
    (ofTestFunction I 1 Gf F) h (fun x ↦ by
      simpa only [ofTestFunction_apply] using
        (integrable_inv_mul_mul hφ F (x, h)).aestronglyMeasurable) fun v x₀ ↦ by
      obtain ⟨F', hF'⟩ := hword v
      obtain ⟨Q, hQ, hx₀⟩ := exists_compact_mem_nhds x₀
      obtain ⟨C, hC⟩ :=
        F'.hasCompactSupport_toFunction.exists_bound_of_continuous F'.continuous_toFunction
      have hK := (hQ.prod (isCompact_singleton (x := h))).mul F'.hasCompactSupport_toFunction
      refine ⟨_, (integrable_indicator_iff hK.measurableSet).2
        ((hφ.integrableOn_isCompact hK).norm.const_mul C), Q, hx₀, .of_forall fun p x hx ↦ ?_⟩
      rw [hF', ofTestFunction_apply, norm_mul]
      by_cases hp : (x, h)⁻¹ * p ∈ tsupport (toFunction I G Gf F')
      · have hmem := Set.mul_mem_mul (show (x, h) ∈ Q ×ˢ {h} from ⟨hx, rfl⟩) hp
        rw [mul_inv_cancel_left] at hmem
        rw [Set.indicator_of_mem hmem]
        gcongr
        exact hC _
      · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero, zero_mul]
        exact Set.indicator_nonneg (fun _ _ ↦
          mul_nonneg ((norm_nonneg _).trans (hC 1)) (norm_nonneg _)) _
  simpa only [leftDeriv_ofTestFunction, ← map_neg, ofTestFunction_apply] using key

/-- `R(F) φ` is smooth of the level of `F`. -/
private theorem integral_mem_level (hφ : LocallyIntegrable φ (μ.prod m))
    (F : AdelicTestFunction I G Gf) {J : Subgroup Gf}
    (hJ : ∀ u ∈ J, ∀ g h, toFunction I G Gf F (g, u * h) = toFunction I G Gf F (g, h)) :
    (fun x ↦ ∫ p, toFunction I G Gf F p * φ (x * p) ∂μ.prod m) ∈
      adelicSmoothFunctions.level I G J := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact adelicSmoothFunctions.integral_mul_comp_mul_left_mem_level
    (fun h ↦ (contMDiff_integral_and_frameDeriv hφ F h).1) hJ

/-- **Smoothing by adelic test functions.** For a locally integrable function `φ` on `G × Gf`, the
linear map `F ↦ R(F) φ` from the adelic test functions to the smooth functions of finite level,
where `(R(F) φ) x = ∫ p, F p * φ (x * p) ∂(μ.prod m)`. -/
def smoothing : AdelicTestFunction I G Gf →ₗ[ℂ] adelicSmoothFunctions I G Gf where
  toFun F := ⟨fun x ↦ ∫ p, toFunction I G Gf F p * φ (x * p) ∂μ.prod m,
    have ⟨J, hJ⟩ := F.exists_openSubgroup_forall_toFunction_eq
    adelicSmoothFunctions.level_le J (integral_mem_level hφ F fun u hu g h ↦ (hJ u hu g h).1)⟩
  map_add' F F' := Subtype.ext <| funext fun x ↦ by
    simpa [add_mul] using integral_add (integrable_mul_comp_mul_left hφ F x)
      (integrable_mul_comp_mul_left hφ F' x)
  map_smul' c F := Subtype.ext <| funext fun x ↦ by simp [mul_assoc, integral_const_mul]

variable (F : AdelicTestFunction I G Gf)

/-- `(R(F) φ) x = ∫ p, F p * φ (x * p) ∂(μ.prod m)`. -/
@[simp]
theorem smoothing_apply (x : G × Gf) :
    (smoothing hφ F).val x = ∫ p, toFunction I G Gf F p * φ (x * p) ∂μ.prod m :=
  (rfl)

/-- `(R(F) φ) x = ∫ p, F (x⁻¹ * p) * φ p ∂(μ.prod m)`. -/
theorem smoothing_apply' (x : G × Gf) :
    (smoothing hφ F).val x = ∫ p, toFunction I G Gf F (x⁻¹ * p) * φ p ∂μ.prod m :=
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  (smoothing_apply hφ F x).trans (integral_smul_comp_mul_left (toFunction I G Gf F) φ x)

variable {F} in
/-- `R(F) φ` depends only on the values of `φ` almost everywhere. -/
theorem smoothing_congr_ae {ψ : G × Gf → ℂ} (h : φ =ᵐ[μ.prod m] ψ) :
    smoothing hφ F = smoothing (hφ.congr h) F :=
  Subtype.ext <| funext fun x ↦ by
    rw [smoothing_apply', smoothing_apply']
    exact integral_congr_ae (h.mono fun p hp ↦ by simp only [hp])

/-- `R(F) φ` is additive in `φ`. -/
theorem smoothing_add_left {ψ : G × Gf → ℂ} (hψ : LocallyIntegrable ψ (μ.prod m)) :
    smoothing (hφ.add hψ) F = smoothing hφ F + smoothing hψ F :=
  Subtype.ext <| funext fun x ↦ by
    simpa [mul_add] using integral_add (integrable_mul_comp_mul_left hφ F x)
      (integrable_mul_comp_mul_left hψ F x)

/-- `R(F) φ` is homogeneous in `φ`. -/
theorem smoothing_smul_left (c : ℂ) : smoothing (hφ.smul c) F = c • smoothing hφ F :=
  Subtype.ext <| funext fun x ↦ by simp [mul_left_comm _ c, integral_const_mul]

/-- On locally integrable functions of moderate growth, smoothing by a test function is smoothing by
the corresponding adelic Schwartz function. -/
theorem _root_.TauCeti.AdelicSchwartzFunction.smoothing_ofTestFunction
    [IsFiniteMeasureOnCompacts m] {K : GroupHeight (G × Gf)}
    (hK : K.restrictFst.HasIntegrableInvPow μ) (φ : K.moderateGrowthSubmodule ℂ ℂ (μ.prod m))
    (hφ : LocallyIntegrable φ.val (μ.prod m)) :
    AdelicSchwartzFunction.smoothing hK (ofTestFunction I _ Gf F) φ = smoothing hφ F :=
  Subtype.ext <| funext fun x ↦ by simp

/-- **The level of `R(F) φ`.** If `F` is left invariant in the finite variable under a subgroup `J`,
then `R(F) φ` has level `J`, whatever `φ` is. -/
theorem smoothing_mem_level {J : Subgroup Gf}
    (hJ : ∀ u ∈ J, ∀ g h, toFunction I G Gf F (g, u * h) = toFunction I G Gf F (g, h)) :
    (smoothing hφ F).val ∈ adelicSmoothFunctions.level I G J := by
  rw [funext (smoothing_apply hφ F)]
  exact integral_mem_level hφ F hJ

/-- If `φ` is left invariant under `Γ`, then so is `R(F) φ`. -/
theorem smoothing_mem_leftInvariant {Γ : Subgroup (G × Gf)}
    (hΓ : ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) :
    smoothing hφ F ∈ adelicSmoothFunctions.leftInvariant I Γ :=
  adelicSmoothFunctions.mem_leftInvariant_iff.2 fun γ hγ x ↦ by
    simp only [smoothing_apply, mul_assoc, hΓ γ hγ]

/-- **Translation**: `R(y) (R(F) φ) = R(F (y⁻¹ ·)) φ`. -/
theorem rightTranslate_smoothing (y : G × Gf) :
    adelicSmoothFunctions.rightTranslate I G Gf y (smoothing hφ F) =
      smoothing hφ (leftTranslate y F) :=
  Subtype.ext <| funext fun x ↦ by
    rw [adelicSmoothFunctions.rightTranslate_apply, ← Prod.mul_def, smoothing_apply',
      smoothing_apply']
    simp [mul_assoc]

/-- **The first derivative of `R(F) φ` falls on `F`**: `R_X (R(F) φ) = R(-L_X F) φ`. -/
theorem derivedAction_one_tmul_smoothing (X : GroupLieAlgebra I G) :
    adelicSmoothFunctions.derivedAction I G Gf (1 ⊗ₜ[ℝ] X) (smoothing hφ F) =
      smoothing hφ (-(LieTestFunction.leftDeriv X).rTensor _ F) := by
  refine Subtype.ext <| funext fun ⟨x, h⟩ ↦ ?_
  rw [adelicSmoothFunctions.derivedAction_one_tmul_apply, smoothing_apply', ← frameDeriv_apply,
    ← congrFun ((contMDiff_integral_and_frameDeriv hφ F h).2 X) x]
  congr 1
  exact funext fun x ↦ (adelicSmoothFunctions.slice_apply _ _ _).trans
    (smoothing_apply' hφ F (x, h))

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Every derivative of a smoothed function is a smoothed function.** For `u` in the enveloping
algebra of the complexified Lie algebra there is a test function `F'`, depending only on `F` and
`u`, with `u · R(F) φ = R(F') φ` for all locally integrable functions `φ`. -/
theorem exists_forall_representation_smoothing_eq
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    ∃ F' : AdelicTestFunction I G Gf, ∀ {φ : G × Gf → ℂ} (hφ : LocallyIntegrable φ (μ.prod m)),
      UniversalEnvelopingAlgebra.representation ℂ _ (adelicSmoothFunctions I G Gf) u
        (smoothing hφ F) = smoothing hφ F' := by
  open TauCeti.UniversalEnvelopingAlgebra in
  induction u using UniversalEnvelopingAlgebra.baseChange_induction generalizing F with
  | one => exact ⟨F, fun hφ ↦ by simp⟩
  | add u v hu hv =>
    obtain ⟨F₁, h₁⟩ := hu F
    obtain ⟨F₂, h₂⟩ := hv F
    exact ⟨F₁ + F₂, fun hφ ↦ by rw [map_add, LinearMap.add_apply, h₁, h₂, map_add]⟩
  | smul c u hu =>
    obtain ⟨F₁, h₁⟩ := hu F
    exact ⟨c • F₁, fun hφ ↦ by rw [map_smul, LinearMap.smul_apply, h₁, map_smul]⟩
  | mul_ι u X hu =>
    obtain ⟨F₁, h₁⟩ := hu (-(LieTestFunction.leftDeriv X).rTensor _ F)
    exact ⟨F₁, fun hφ ↦ by
      rw [map_mul, mul_apply_eq_comp, representation_ι_apply,
        adelicSmoothFunctions.lie_eq_derivedAction, derivedAction_one_tmul_smoothing, h₁]⟩

end TauCeti.AdelicTestFunction
