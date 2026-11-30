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

section Smooth

variable {R : Type*} [Ring R] [Module R V] [Module R W]
  {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}
  (f : ContIntertwiningMap π ρ)

private def toRealCLM : V →L[ℝ] W :=
  f.toContinuousLinearMap.toLinearMap.toAddMonoidHom.toRealLinearMap f.cont

/-- A continuous intertwiner sends smooth vectors to smooth vectors. -/
public theorem isLieSmoothVector_map {v : V} (hv : IsLieSmoothVector I π v) :
    IsLieSmoothVector I ρ (f v) := by
  let T := f.toRealCLM
  refine (isLieSmoothVector_iff I ρ).2
    ((T.contMDiff.comp ((isLieSmoothVector_iff I π).1 hv)).congr fun g ↦ ?_)
  exact (f.isIntertwining g v).symm

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A continuous intertwiner commutes with the derived action on smooth vectors. -/
public theorem map_lieDerivative {v : V} (hv : IsLieSmoothVector I π v)
    (Y : LeftInvariantDerivation I G) :
    f (lieDerivative π Y v) = lieDerivative ρ Y (f v) := by
  let T := f.toRealCLM
  have h := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hv.hasDerivAt_lieDerivative Y)
  have heq : (T ∘ fun t : ℝ ↦ π (lieExp (t • Y)) v) =
      fun t : ℝ ↦ ρ (lieExp (t • Y)) (f v) :=
    funext fun t ↦ f.isIntertwining (lieExp (t • Y)) v
  rw [heq] at h
  exact h.unique ((f.isLieSmoothVector_map hv).hasDerivAt_lieDerivative Y)

end Smooth

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [NormedSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}
  (f : ContIntertwiningMap π ρ)
  [SMulCommClass ℝ 𝕜 V] [SMulCommClass ℝ 𝕜 W]
  {ι : Type*} {X : ι → LeftInvariantDerivation I G}

private def smoothLinearMap : lieSmoothVectors I π →ₗ[𝕜] lieSmoothVectors I ρ :=
  (f.toContinuousLinearMap.toLinearMap ∘ₗ (lieSmoothVectors I π).subtype).codRestrict
    (lieSmoothVectors I ρ) fun v ↦ (mem_lieSmoothVectors I ρ).2
      (f.isLieSmoothVector_map ((mem_lieSmoothVectors I π).1 v.property))

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G] in
private theorem smoothLinearMap_coe (v : lieSmoothVectors I π) : (f.smoothLinearMap v : W) = f v :=
  rfl

/-- Intertwining commutes with any word of derived operators on smooth vectors. -/
private theorem smoothLinearMap_wordAction (w : List ι) (v : lieSmoothVectors I π) :
    f.smoothLinearMap (wordAction I π X w v) = wordAction I ρ X w (f.smoothLinearMap v) := by
  induction w with
  | nil => simp only [wordAction_nil, one_apply_eq_self]
  | cons j w ih =>
    rw [wordAction_cons, wordAction_cons, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    apply Subtype.ext
    simp only [smoothLinearMap_coe, coe_lieSmoothVectorsDerivative_apply]
    exact f.map_lieDerivative ((mem_lieSmoothVectors I π).1 (wordAction I π X w v).property) (X j)

variable [Fintype ι]

private theorem continuous_smoothLinearMap :
    Continuous ((linearEquiv I ρ X).symm.toLinearMap ∘ₗ f.smoothLinearMap ∘ₗ
      (linearEquiv I π X).toLinearMap) := by
  refine WithSeminorms.continuous_of_isBounded (withSeminorms I π X) (withSeminorms I ρ X) _
    (Seminorm.IsBounded.of_real fun k ↦ ⟨{k}, ‖f.toRealCLM‖, fun v ↦ ?_⟩)
  simp only [Finset.sup_singleton, seminormFamily_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, linearEquiv_apply, linearEquiv_symm_apply, wordSeminorm_apply,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [← smoothLinearMap_wordAction]
  rw [smoothLinearMap_coe]
  exact f.toRealCLM.le_opNorm _

/-- The induced continuous linear map between the word-seminorm spaces of smooth vectors. -/
public def continuousMorphism : LieSmoothSpace I π X →L[𝕜] LieSmoothSpace I ρ X where
  toLinearMap := (linearEquiv I ρ X).symm.toLinearMap ∘ₗ f.smoothLinearMap ∘ₗ
    (linearEquiv I π X).toLinearMap
  cont := f.continuous_smoothLinearMap

/-- The induced map is the original intertwiner on the underlying vectors. -/
@[simp]
public theorem continuousMorphism_toSmooth (v : LieSmoothSpace I π X) :
    ((f.continuousMorphism v).toSmooth : W) = f (v.toSmooth : V) := by
  change ((linearEquiv I ρ X).symm (f.smoothLinearMap ((linearEquiv I π X) v))).toSmooth.val = _
  rw [linearEquiv_symm_apply, linearEquiv_apply]
  exact f.smoothLinearMap_coe v.toSmooth

/-- The inclusion of smooth vectors commutes with the induced map. -/
public theorem inclusion_comp_continuousMorphism :
    (inclusion I ρ X).comp f.continuousMorphism =
      f.toContinuousLinearMap.comp (inclusion I π X) := by
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, inclusion_apply, continuousMorphism_toSmooth,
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
  simp only [continuousMorphism_toSmooth, ContinuousLinearMap.comp_apply]
  rfl

end Composition

variable [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V] [IsScalarTower ℝ 𝕜 W]

/-- For a spanning family, the induced map intertwines the lifted continuous representations. -/
public def lieSmoothIntertwiningMap (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    ContIntertwiningMap (contRepresentation I π X hX) (contRepresentation I ρ X hX) where
  toContinuousLinearMap := f.continuousMorphism
  isIntertwining' g := by
    ext v : 1
    apply LieSmoothSpace.ext
    apply Subtype.ext
    simp only [ContinuousLinearMap.comp_apply, continuousMorphism_toSmooth,
      toSmooth_contRepresentation_apply, coe_lieSmoothVectorsAction_apply]
    exact f.isIntertwining g (v.toSmooth : V)

/-- The bundled lift has the induced continuous linear map as its underlying map. -/
@[simp]
public theorem toContinuousLinearMap_lieSmoothIntertwiningMap
    (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    (f.lieSmoothIntertwiningMap hX).toContinuousLinearMap = f.continuousMorphism := by
  unfold lieSmoothIntertwiningMap
  rfl

end ContIntertwiningMap
