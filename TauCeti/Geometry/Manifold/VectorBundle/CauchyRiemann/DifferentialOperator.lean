/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Symbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# A smooth real Cauchy–Riemann operator as a first-order differential operator

The smooth-section action of a smooth real Cauchy–Riemann operator is a differential operator
of order at most one on the actual bundle of `(0,1)`-forms. In the geometric convention its
principal symbol is `v ↦ (ξ ⊗ v)^{0,1}`. On a surface the symbol is bijective at every nonzero
real covector.

The total-space topology, fibre-bundle and vector-bundle structures of the `(0,1)`-range, and the
real vector-bundle structure of `V`, are scoped instances: open
`TauCeti.IsRealCauchyRiemannOperator` (with `open scoped`) to state results about
`TauCeti.IsRealCauchyRiemannOperator.differentialOperator`.
-/

public noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.IsRealCauchyRiemannOperator

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : SmoothAlmostComplexStructure I M}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V]

scoped instance : VectorBundle ℝ F V := VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V I]
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

local notation "Z" => (Fin (finrank ℝ E / 2 * finrank ℂ F) → ℂ)
local notation "W" => (fun x ↦ j.zeroOneFormSubmodule (V := V) x)

/-- The native total-space topology of the smooth `(0,1)`-range. -/
scoped instance instZeroOneTopology : TopologicalSpace (TotalSpace Z W) :=
  subbundleTopology (E →L[ℝ] F) W

/-- The native smooth frame atlas of the `(0,1)`-range. -/
scoped instance instZeroOneFiberBundle : FiberBundle Z W :=
  j.zeroOneFiberBundle (F := F) (V := V) ∞ le_rfl

scoped instance : VectorBundle ℂ Z W := j.zeroOneVectorBundle (F := F) (V := V) ∞ le_rfl
scoped instance : VectorBundle ℝ Z W := VectorBundle.restrictScalars ℝ ℂ Z W

/-- Project the smooth covariant derivative to the native `(0,1)`-subbundle. -/
private def smoothSectionAction (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ)
    (σ : Cₛ^∞⟮I; F, V⟯) : Cₛ^∞⟮I; Z, W⟯ :=
  ⟨fun x ↦ j.zeroOnePartToRange x (D σ x), by
    have hσ : CMDiff (∞ + 1) (T% (σ : Π x : M, V x)) := by simpa using σ.contMDiff
    exact ((j.contMDiff_zeroOneFormProjection (F := F) (V := V) ∞ le_rfl).comp
      (hDs.contMDiff_univ hσ)).congr fun x ↦ by
        rw [Function.comp_apply, SmoothAlmostComplexStructure.zeroOneFormProjection_apply]⟩

private theorem smoothSectionAction_apply (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    smoothSectionAction (j := j) hDs σ x = j.zeroOnePartToRange x (D σ x) := by
  simp only [smoothSectionAction, ContMDiffSection.coeFn_mk]

/-- The action on smooth sections with values in the native `(0,1)`-subbundle. -/
def smoothSectionLinearMap (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; Z, W⟯ where
  toFun := smoothSectionAction (j := j) hDs
  map_add' σ τ := ContMDiffSection.ext fun x ↦ by
    simp only [ContMDiffSection.coe_add, Pi.add_apply, smoothSectionAction_apply]
    rw [hD.add (σ.contMDiff.mdifferentiableAt (by simp))
      (τ.contMDiff.mdifferentiableAt (by simp)), map_add]
  map_smul' c σ := ContMDiffSection.ext fun x ↦ by
    simp only [RingHom.id_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      smoothSectionAction_apply]
    rw [hD.smul_const c (σ.contMDiff.mdifferentiableAt (by simp))]
    exact (j.zeroOnePartToRange (V := V) x).map_smul_of_tower c (D σ x)

/-- In each fibre the smooth section action is the projection of the derivative to its range. -/
theorem smoothSectionLinearMap_apply (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    hD.smoothSectionLinearMap hDs σ x = j.zeroOnePartToRange x (D σ x) :=
  smoothSectionAction_apply hDs σ x

/-- The bundled action evaluates to the given real Cauchy–Riemann operator. -/
@[simp]
theorem coe_smoothSectionLinearMap_apply (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    ((hD.smoothSectionLinearMap hDs σ x : W x) : TangentSpace I x →L[ℝ] V x) = D σ x := by
  rw [smoothSectionLinearMap_apply, SmoothAlmostComplexStructure.coe_zeroOnePartToRange,
    (hD.isZeroOneForm σ x).zeroOnePart_eq]

/-- The multiplication commutator evaluates to the projected tensor of the differential of the
multiplier with the section value. -/
theorem smulCommutator_smoothSectionLinearMap_apply (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) (f : C^∞⟮I, M; ℝ⟯)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    smulCommutator ℝ f (hD.smoothSectionLinearMap hDs) σ x =
      j.zeroOnePartSMulRight x (mvfderiv I f x) (σ x) := by
  apply Subtype.ext
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    Submodule.coe_sub, Pi.smul_apply', Submodule.coe_smul_of_tower,
    coe_smoothSectionLinearMap_apply, SmoothAlmostComplexStructure.coe_zeroOnePartSMulRight,
    ContMDiffSection.coe_smul_contMDiffMap]
  rw [hD.leibniz (σ.contMDiff.mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp)), add_sub_cancel_left]
  exact (j.zeroOnePart_smulRight f σ x).symm

/-- The native smooth-section action, bundled as a differential operator of order at most one. -/
def differentialOperator (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; Z, W⟯ 1 :=
  ⟨hD.smoothSectionLinearMap hDs, mem_differentialOperators_succ_iff.2 fun f ↦
    mem_differentialOperators_zero_iff.2 fun g σ ↦ ContMDiffSection.ext fun x ↦ by
      simp only [ContMDiffSection.smul_apply, hD.smulCommutator_smoothSectionLinearMap_apply]
      exact (j.zeroOnePartSMulRight x (mvfderiv I f x)).map_smul_of_tower (g x) (σ x)⟩

/-- The underlying linear map of the bundled operator is the smooth section action. -/
@[simp]
theorem differentialOperator_val (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) :
    (hD.differentialOperator hDs).val = hD.smoothSectionLinearMap hDs :=
  (rfl)

/-- The operator of order at most one agrees with the underlying real Cauchy–Riemann operator. -/
theorem coe_differentialOperator_apply (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    (((hD.differentialOperator hDs).val σ x : W x) : TangentSpace I x →L[ℝ] V x) = D σ x := by
  rw [differentialOperator_val, coe_smoothSectionLinearMap_apply]

variable [T2Space M]

scoped instance : FiniteDimensional ℝ F := Module.Finite.trans ℂ F

/-- The geometric principal symbol is the native `(0,1)`-projection of `ξ ⊗ v`. -/
theorem sectionPrincipalSymbol_differentialOperator (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) {x : M} (hx : I.IsInteriorPoint x)
    (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx (hD.differentialOperator hDs) ξ =
      (j.zeroOnePartSMulRight x ξ).restrictScalars ℝ := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨σ, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := F) (V := V) ∞ x v
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    differentialOperator_val, LinearMap.restrictScalars_apply]
  simpa only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply] using hD.smulCommutator_smoothSectionLinearMap_apply hDs f σ x

/-- The smooth real Cauchy–Riemann operator is elliptic in real dimension two. -/
theorem isSectionElliptic_differentialOperator (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D Set.univ) (hE : finrank ℝ E = 2) :
    IsSectionElliptic (hD.differentialOperator hDs) := by
  refine isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun hx ξ hξ ↦ ?_
  rw [sectionPrincipalSymbol_differentialOperator]
  exact j.zeroOnePartSMulRight_bijective hE x hξ

end TauCeti.IsRealCauchyRiemannOperator
