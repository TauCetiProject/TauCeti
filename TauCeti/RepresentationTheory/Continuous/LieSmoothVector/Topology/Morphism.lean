/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Continuous intertwiners on spaces of smooth vectors

A continuous intertwiner preserves smooth vectors and commutes with the derived action.
Consequently it commutes with every word of derived operators and bounds the target word
seminorm by the source word seminorm times its operator norm. Thus it gives a continuous
linear map for any finite family of derivations, and a continuous intertwiner of the lifted
representations for a spanning family.
-/

open scoped ContDiff Manifold

namespace ContIntertwiningMap

open ContRepresentation ContRepresentation.LieSmoothSpace TauCeti TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [NormedSpace ℝ V] [NormedSpace ℝ W]

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [NormedSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}
  (f : ContIntertwiningMap π ρ)
  [SMulCommClass ℝ 𝕜 V] [SMulCommClass ℝ 𝕜 W]
  {ι : Type*} {X : ι → LeftInvariantDerivation I G}

variable [Fintype ι]

private theorem continuous_mapLieSmoothVectors :
    Continuous ((linearEquiv I ρ X).symm.toLinearMap ∘ₗ f.mapLieSmoothVectors ∘ₗ
      (linearEquiv I π X).toLinearMap) := by
  refine WithSeminorms.continuous_of_isBounded (withSeminorms I π X) (withSeminorms I ρ X) _
    (Seminorm.IsBounded.of_real fun k ↦ ⟨{k}, ‖f.toRealContinuousLinearMap‖, fun v ↦ ?_⟩)
  simp only [Finset.sup_singleton, seminormFamily_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, linearEquiv_apply, linearEquiv_symm_apply, wordSeminorm_apply,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← mapLieSmoothVectors_wordAction, coe_mapLieSmoothVectors_apply,
    ← toRealContinuousLinearMap_apply]
  exact f.toRealContinuousLinearMap.le_opNorm _

/-- The induced continuous linear map between the word-seminorm spaces of smooth vectors. -/
public def continuousMorphism : LieSmoothSpace I π X →L[𝕜] LieSmoothSpace I ρ X where
  toLinearMap := (linearEquiv I ρ X).symm.toLinearMap ∘ₗ f.mapLieSmoothVectors ∘ₗ
    (linearEquiv I π X).toLinearMap
  cont := f.continuous_mapLieSmoothVectors

/-- The induced map is the original intertwiner on the underlying vectors. -/
@[simp]
public theorem toSmooth_continuousMorphism (v : LieSmoothSpace I π X) :
    ((f.continuousMorphism v).toSmooth : W) = f (v.toSmooth : V) := by
  simp only [continuousMorphism, ContinuousLinearMap.coe_mk', LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, linearEquiv_apply, linearEquiv_symm_apply,
        coe_mapLieSmoothVectors_apply]

/-- The inclusion of smooth vectors commutes with the induced map. -/
public theorem inclusion_comp_continuousMorphism :
    (inclusion I ρ X).comp f.continuousMorphism =
      f.toContinuousLinearMap.comp (inclusion I π X) := by
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, inclusion_apply, toSmooth_continuousMorphism,
    toContinuousLinearMap_apply]

/-- Lifting the identity gives the identity on the smooth-vector space. -/
@[simp]
public theorem continuousMorphism_id :
    (ContIntertwiningMap.id : ContIntertwiningMap π π).continuousMorphism =
      ContinuousLinearMap.id 𝕜 (LieSmoothSpace I π X) := by
  ext v : 1
  exact LieSmoothSpace.ext (Subtype.ext (by simp [id_apply]))

section Composition

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace 𝕜 U]
  [SMulCommClass ℝ 𝕜 U] {σ : ContRepresentation 𝕜 G U}

/-- Lifting continuous intertwiners respects composition. -/
@[simp]
public theorem continuousMorphism_comp (g : ContIntertwiningMap ρ σ) :
    (g.comp f).continuousMorphism (I := I) (X := X) =
      g.continuousMorphism.comp f.continuousMorphism := by
  ext v : 1
  apply LieSmoothSpace.ext
  apply Subtype.ext
  simp only [toSmooth_continuousMorphism, ContinuousLinearMap.comp_apply,
    ← toContinuousLinearMap_apply, toContinuousLinearMap_comp]

end Composition

variable [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V] [IsScalarTower ℝ 𝕜 W]

/-- The lifted continuous intertwiner commutes with the continuous derived action. -/
public theorem continuousMorphism_derivative (Y : LeftInvariantDerivation I G)
    (hY : Y ∈ Submodule.span ℝ (Set.range X)) (v : LieSmoothSpace I π X) :
    f.continuousMorphism (derivative I π X Y hY v) =
      derivative I ρ X Y hY (f.continuousMorphism v) := by
  apply LieSmoothSpace.ext
  apply Subtype.ext
  simp only [toSmooth_continuousMorphism, toSmooth_derivative,
    coe_lieSmoothVectorsDerivative_apply]
  exact f.map_lieDerivative ((mem_lieSmoothVectors I π).1 v.toSmooth.property) Y

/-- For a spanning family, the induced map intertwines the lifted continuous representations. -/
public def lieSmoothIntertwiningMap (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    ContIntertwiningMap (contRepresentation I π X hX) (contRepresentation I ρ X hX) where
  toContinuousLinearMap := f.continuousMorphism
  isIntertwining' g := by
    ext v : 1
    apply LieSmoothSpace.ext
    apply Subtype.ext
    simp only [ContinuousLinearMap.comp_apply, toSmooth_continuousMorphism,
      toSmooth_contRepresentation_apply, coe_lieSmoothVectorsAction_apply]
    exact f.isIntertwining g (v.toSmooth : V)

/-- The bundled lift has the induced continuous linear map as its underlying map. -/
@[simp]
public theorem toContinuousLinearMap_lieSmoothIntertwiningMap
    (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    (f.lieSmoothIntertwiningMap hX).toContinuousLinearMap = f.continuousMorphism := by
  unfold lieSmoothIntertwiningMap
  rfl

/-- The bundled lift acts by the original intertwiner on the underlying vectors. -/
@[simp]
public theorem toSmooth_lieSmoothIntertwiningMap_apply
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (v : LieSmoothSpace I π X) :
    ((f.lieSmoothIntertwiningMap hX v).toSmooth : W) = f (v.toSmooth : V) := by
  rw [← toContinuousLinearMap_apply, toContinuousLinearMap_lieSmoothIntertwiningMap,
    toSmooth_continuousMorphism]

end ContIntertwiningMap
