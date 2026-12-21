/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Faithfulness

/-!
# The Lie functor on continuous homomorphisms

Every continuous homomorphism between finite-dimensional real Lie groups is smooth. This file
uses that automatic smoothness result to expose the Lie functor directly on bundled continuous
homomorphisms. Its identity, composition, exponential, and faithfulness laws are inherited from
the smooth Lie functor.

## Main results

* `ContinuousMonoidHom.lieMap` is the Lie map of a continuous homomorphism.
* `ContinuousMonoidHom.leftInvariantDerivationEquivGroupLieAlgebra_lieMap`: the Lie map, read on
  the tangent spaces at the identity, is the differential at the identity.
* `ContinuousMonoidHom.lieMap_comp` gives its composition law.
* `ContinuousMonoidHom.lieMap_injective` gives faithfulness on preconnected sources.
* `ContinuousMonoidHom.lieMap_apply_eq_of_lieExp`: a real-linear map `φ` with
  `exp ∘ φ = f ∘ exp` is the Lie map of `f`.
* `ContinuousMonoidHom.bijective_lieMap_iff_bijective_groupLieAlgebraMap`: the Lie map of `f` is
  bijective exactly when its differential at the identity is.
-/

public section

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace ContinuousMonoidHom

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [LieGroup I ∞ G] [LieGroup I' ∞ G']

/-- The Lie-algebra homomorphism induced by a continuous homomorphism between finite-dimensional
real Lie groups. -/
public noncomputable def lieMap (f : G →ₜ* G') :
    LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G' :=
  _root_.lieMap (f.toContMDiffMonoidMorphism I I')

/-- The Lie map of a continuous homomorphism is the smooth Lie map obtained by automatic
smoothness. -/
theorem lieMap_def (f : G →ₜ* G') :
    lieMap (I := I) (I' := I') f =
      _root_.lieMap (f.toContMDiffMonoidMorphism I I') :=
  (rfl)

/-- Read on the tangent spaces at the identity, the Lie map of a continuous homomorphism `f` is its
differential `df` at the identity, `MonoidHom.groupLieAlgebraMap`. -/
theorem leftInvariantDerivationEquivGroupLieAlgebra_lieMap [T2Space G] [T2Space G']
    (h₁ : I.IsInteriorPoint (1 : G)) (h₁' : I'.IsInteriorPoint (1 : G')) (f : G →ₜ* G')
    (X : LeftInvariantDerivation I G) :
    leftInvariantDerivationEquivGroupLieAlgebra h₁' (lieMap (I := I) (I' := I') f X) =
      (f : G →* G').groupLieAlgebraMap I I' (leftInvariantDerivationEquivGroupLieAlgebra h₁ X) := by
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap
    (f.toContMDiffMonoidMorphism I I') X
  have hf : (f.toContMDiffMonoidMorphism I I').toMonoidHom = (f : G →* G') :=
    MonoidHom.ext fun x ↦ by simp
  rw [hf, LieEquiv.symm_apply_eq, leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at h
  rw [lieMap_def]
  exact h.symm

/-- The Lie map of the identity continuous homomorphism is the identity. -/
@[simp]
theorem lieMap_id :
    lieMap (I := I) (I' := I) (ContinuousMonoidHom.id G) = 1 := by
  have h : (ContinuousMonoidHom.id G).toContMDiffMonoidMorphism I I =
      ContMDiffMonoidMorphism.id := by
    apply DFunLike.coe_injective
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
      ContMDiffMonoidMorphism.coe_id, ContinuousMonoidHom.coe_id]
  rw [lieMap, h, _root_.lieMap_id]

/-- The Lie map of a composite of continuous homomorphisms is the composite of their Lie maps. -/
theorem lieMap_comp
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G'']
    [FiniteDimensional ℝ E''] [LieGroup I'' ∞ G'']
    (f : G →ₜ* G') (g : G' →ₜ* G'') :
    lieMap (I := I) (I' := I'') (g.comp f) =
      (lieMap (I := I') (I' := I'') g).comp (lieMap (I := I) (I' := I') f) := by
  have h : (g.comp f).toContMDiffMonoidMorphism I I'' =
      (g.toContMDiffMonoidMorphism I' I'').comp
        (f.toContMDiffMonoidMorphism I I') := by
    apply DFunLike.coe_injective
    rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
      ContMDiffMonoidMorphism.coe_comp,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
      ContinuousMonoidHom.coe_comp]
  rw [lieMap, lieMap, lieMap, h, _root_.lieMap_comp]

/-- A continuous homomorphism intertwines Lie-group exponentials through its Lie map. -/
theorem map_lieExp (f : G →ₜ* G') (X : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : T2Space G' := I'.t2Space_of_lieGroup ∞
    f (_root_.lieExp X) = _root_.lieExp (lieMap (I := I) (I' := I') f X) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space G' := I'.t2Space_of_lieGroup ∞
  dsimp only
  rw [lieMap, ← ContinuousMonoidHom.coe_toContMDiffMonoidMorphism
    (I := I) (I' := I') f]
  exact _root_.map_lieExp (f.toContMDiffMonoidMorphism I I') X

/-- The Lie map is injective on continuous homomorphisms out of a preconnected Lie group. -/
@[grind inj]
theorem lieMap_injective [PreconnectedSpace G] :
    Function.Injective (lieMap (I := I) (I' := I') :
      (G →ₜ* G') → LeftInvariantDerivation I G →ₗ⁅ℝ⁆ LeftInvariantDerivation I' G') := by
  intro f g h
  have hsmooth : f.toContMDiffMonoidMorphism I I' =
      g.toContMDiffMonoidMorphism I I' := by
    apply _root_.lieMap_injective
    exact h
  ext x
  simpa only [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism] using
    congrArg (fun k : ContMDiffMonoidMorphism I I' ∞ G G' ↦ k x) hsmooth

/-- **The Lie map is determined by the exponential.** A real-linear map `φ : 𝔤 → 𝔤'` with
`exp(φ X) = f(exp X)` for every `X` is the Lie map of `f`. -/
theorem lieMap_apply_eq_of_lieExp [T2Space G] [BoundarylessManifold I G] [T2Space G']
    [BoundarylessManifold I' G'] (f : G →ₜ* G')
    (φ : LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I' G')
    (h : ∀ X, _root_.lieExp (φ X) = f (_root_.lieExp X)) (X : LeftInvariantDerivation I G) :
    lieMap (I := I) (I' := I') f X = φ X := by
  apply oneParameterSubgroup_injective (I := I') (G := G')
  ext t
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← map_lieExp, ← map_smul, h]

section GroupLieAlgebra

variable [T2Space G] [BoundarylessManifold I G] [T2Space G'] [BoundarylessManifold I' G']

/-- **The Lie map is bijective exactly when the differential is.** The Lie map of a continuous
homomorphism of Lie groups without boundary is bijective exactly when its differential at the
identity is. -/
theorem bijective_lieMap_iff_bijective_groupLieAlgebraMap (f : G →ₜ* G') :
    Function.Bijective (lieMap (I := I) (I' := I') f) ↔
      Function.Bijective ((f : G →* G').groupLieAlgebraMap I I') := by
  set ε := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  set ε' := leftInvariantDerivationEquivGroupLieAlgebra (I := I') (G := G')
    BoundarylessManifold.isInteriorPoint
  have hconj : ⇑((f : G →* G').groupLieAlgebraMap I I') =
      ε' ∘ lieMap (I := I) (I' := I') f ∘ ε.symm := by
    ext ξ
    exact (congrArg ((f : G →* G').groupLieAlgebraMap I I') (ε.apply_symm_apply ξ)).symm.trans
      (leftInvariantDerivationEquivGroupLieAlgebra_lieMap BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint f (ε.symm ξ)).symm
  rw [hconj, ε'.bijective.of_comp_iff', ε.symm.bijective.of_comp_iff]

end GroupLieAlgebra

end ContinuousMonoidHom
