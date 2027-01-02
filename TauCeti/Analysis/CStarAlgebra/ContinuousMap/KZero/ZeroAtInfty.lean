/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ContinuousMap.KZero.Basic
public import TauCeti.Topology.KTheory.CompactSupport.Basic
public import TauCeti.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Operator `K₀` of `C₀(X)` and compactly supported topological `K⁰`

Let `X` be a locally compact Hausdorff space. The operator `K₀` group of the nonunital C⋆-algebra
`C₀(X, ℂ)` is the compactly supported topological `K⁰` group of `X`:

`TauCeti.UnitizationKZero.compactlySupportedTopologicalKZeroEquiv X : K₀(C₀(X, ℂ)) ≃+ K_c(X)`.

Both sides are defined by adding a point. The unitization of `C₀(X, ℂ)` is the algebra `C(X⁺, ℂ)` of
continuous functions on the one-point compactification, and its augmentation is evaluation at `∞`.
So `K₀(C₀(X, ℂ))`, the kernel of the augmentation on `K₀(C(X⁺, ℂ))`, corresponds to the classes in
`K⁰(X⁺)` of rank `0` at `∞`, which are the classes of `K_c(X) = K(X⁺, {∞})`.

When `X` is not compact these groups are not the group `K⁰(X)` of all vector bundles on `X`.
Forgetting the support, `K_c(X) → K⁰(X)`, is an isomorphism for compact `X`, and then the present
isomorphism is the one of `TauCeti.ProjectionKZero.topologicalKZeroEquiv`.

## Main definitions

* `UnitizationKZero.compactlySupportedTopologicalKZeroEquiv`: the isomorphism
  `K₀(C₀(X, ℂ)) ≃+ K_c(X)`.

## Main results

* `UnitizationKZero.toTopologicalKZero_compactlySupportedTopologicalKZeroEquiv`: the image in
  `K⁰(X⁺)`, which characterises the isomorphism.
* `UnitizationKZero.compactlySupportedTopologicalKZeroEquiv_map`: compatibility with pullback
  along pointed maps of one-point compactifications.
* `UnitizationKZero.compactlySupportedTopologicalKZeroEquiv_map_compNonUnitalStarAlgHom`:
  compatibility with pullback along proper maps.
* `UnitizationKZero.compactlySupportedTopologicalKZeroEquiv_map_extendZeroNonUnitalStarAlgHom`:
  compatibility with extension along open embeddings.
* `UnitizationKZero.forgetSupport_compactlySupportedTopologicalKZeroEquiv`: for compact `X`,
  agreement with the isomorphism `K₀(C(X, ℂ)) ≃+ K⁰(X)`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  §1.7 and §5.5.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.4.
-/

public section

noncomputable section

open OnePoint Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace TauCeti.UnitizationKZero

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]

/-- The rank at `∞` of the class in `K⁰(X⁺)` corresponding to `a ∈ K₀(C₀(X, ℂ)⁺)` is the
augmentation of `a`. -/
@[simp]
theorem topologicalKZeroAugmentation_projectionKZeroTopologicalKZeroEquiv
    (a : ProjectionKZero (Unitization ℂ C₀(X, ℂ))) :
    TopologicalKZero.augmentation ℂ ∞ (ProjectionKZero.topologicalKZeroEquiv (OnePoint X)
        (ProjectionKZero.map (.ofClass (unitizationStarAlgEquiv X ℂ ℂ)) a)) =
      ProjectionKZero.rankAddEquiv ℂ (augmentation ℂ C₀(X, ℂ) a) := by
  rw [TopologicalKZero.augmentation_apply, ProjectionKZero.rankHom_topologicalKZeroEquiv,
    ProjectionKZero.map_map, augmentation_def]
  congr 3
  ext f
  simp

variable (X) in
/-- The isomorphism `K₀(C₀(X, ℂ)⁺) ≃+ K⁰(X⁺)` induced by `C₀(X, ℂ)⁺ ≃ C(X⁺, ℂ)`. -/
private def unitizationTopologicalKZeroEquiv :
    ProjectionKZero (Unitization ℂ C₀(X, ℂ)) ≃+ TopologicalKZero ℂ (OnePoint X) :=
  (ProjectionKZero.mapEquiv (unitizationStarAlgEquiv X ℂ ℂ).toStarRingEquiv).trans
    (ProjectionKZero.topologicalKZeroEquiv (OnePoint X))

private theorem unitizationTopologicalKZeroEquiv_apply
    (a : ProjectionKZero (Unitization ℂ C₀(X, ℂ))) :
    unitizationTopologicalKZeroEquiv X a = ProjectionKZero.topologicalKZeroEquiv (OnePoint X)
      (ProjectionKZero.map (.ofClass (unitizationStarAlgEquiv X ℂ ℂ)) a) := by
  rw [unitizationTopologicalKZeroEquiv, AddEquiv.trans_apply, ProjectionKZero.mapEquiv_apply]
  exact congrArg (fun f ↦ ProjectionKZero.topologicalKZeroEquiv _ (ProjectionKZero.map f a))
    (NonUnitalStarRingHom.ext fun f ↦ by simp)

variable (X) in
/-- **Operator `K₀` of `C₀(X)` is compactly supported `K⁰` of `X`.** For a locally compact Hausdorff
space `X`, the operator `K₀` group of the C⋆-algebra `C₀(X, ℂ)` is the relative group
`K(X⁺, {∞})` of the one-point compactification of `X`. It is determined by its image
in `K⁰(X⁺)`, which is computed by
`TauCeti.UnitizationKZero.toTopologicalKZero_compactlySupportedTopologicalKZeroEquiv`. -/
def compactlySupportedTopologicalKZeroEquiv :
    UnitizationKZero ℂ C₀(X, ℂ) ≃+ CompactlySupportedTopologicalKZero ℂ X :=
  -- The isomorphism `K₀(C₀(X, ℂ)⁺) ≃+ K⁰(X⁺)` restricts to the kernels of the augmentations. The
  -- second kernel is the ideal `reduced ℂ ∞`. Its elements are by definition the elements of its
  -- additive subgroup, with the same coercion to `K⁰(X⁺)` and the same addition.
  (AddSubgroup.congrOfMapEq (B := (TopologicalKZero.reduced ℂ (∞ : OnePoint X)).toAddSubgroup)
    (unitizationTopologicalKZeroEquiv X) <| AddSubgroup.map_equiv_eq_of_forall_mem_iff _ fun a ↦ by
      rw [Submodule.mem_toAddSubgroup, TopologicalKZero.mem_reduced_iff, mem_iff,
        unitizationTopologicalKZeroEquiv_apply,
        topologicalKZeroAugmentation_projectionKZeroTopologicalKZeroEquiv,
        EmbeddingLike.map_eq_zero_iff (f := ProjectionKZero.rankAddEquiv ℂ)]).trans
  (RelativeTopologicalKZero.addEquivReduced ℂ (∞ : OnePoint X)).symm

/-- The image in `K⁰(X⁺)` of the class in `K_c(X) = K(X⁺, {∞})` corresponding to `a` is the class
corresponding to `a`, seen as an element of `K₀(C₀(X, ℂ)⁺) ≃ K₀(C(X⁺, ℂ))`. Since
`K_c(X) → K⁰(X⁺)` is injective, this determines the isomorphism. -/
@[simp]
theorem toTopologicalKZero_compactlySupportedTopologicalKZeroEquiv
    (a : UnitizationKZero ℂ C₀(X, ℂ)) :
    RelativeTopologicalKZero.toTopologicalKZero ℂ (OnePoint X) {∞}
        (compactlySupportedTopologicalKZeroEquiv X a) =
      ProjectionKZero.topologicalKZeroEquiv (OnePoint X)
        (ProjectionKZero.map (.ofClass (unitizationStarAlgEquiv X ℂ ℂ)) a) := by
  rw [compactlySupportedTopologicalKZeroEquiv, AddEquiv.trans_apply,
    RelativeTopologicalKZero.toTopologicalKZero_addEquivReduced_symm,
    ← unitizationTopologicalKZeroEquiv_apply]
  -- The ideal `reduced ℂ ∞` and its additive subgroup have the same elements by definition, see
  -- `compactlySupportedTopologicalKZeroEquiv`.
  exact AddSubgroup.coe_congrOfMapEq_apply _ _ a

/-- **Naturality for pointed maps.** Let `F : X⁺ → Y⁺` be a continuous map of one-point
compactifications with `F ∞ = ∞`, and let `φ : C₀(Y, ℂ) → C₀(X, ℂ)` be precomposition with `F`, for
functions extended by `0` at `∞`. Then the homomorphism of operator `K₀` groups induced by `φ`
corresponds to the pullback `K(Y⁺, {∞}) → K(X⁺, {∞})` along `F`. The map `F` may send points of `X`
to `∞`. -/
theorem compactlySupportedTopologicalKZeroEquiv_map {F : C(OnePoint X, OnePoint Y)}
    (hF : Set.MapsTo F {∞} {∞}) {φ : C₀(Y, ℂ) →⋆ₙₐ[ℂ] C₀(X, ℂ)}
    (hφ : ∀ g, (φ g).toOnePoint = g.toOnePoint.comp F)
    (a : UnitizationKZero ℂ C₀(Y, ℂ)) :
    compactlySupportedTopologicalKZeroEquiv X (map φ a) =
      RelativeTopologicalKZero.pullback ℂ F hF (compactlySupportedTopologicalKZeroEquiv Y a) := by
  apply CompactlySupportedTopologicalKZero.toTopologicalKZero_injective
  rw [RelativeTopologicalKZero.toTopologicalKZero_pullback,
    toTopologicalKZero_compactlySupportedTopologicalKZeroEquiv,
    toTopologicalKZero_compactlySupportedTopologicalKZeroEquiv,
    ← ProjectionKZero.topologicalKZeroEquiv_map, coe_map, ProjectionKZero.map_map,
    ProjectionKZero.map_map]
  congr 3
  ext g x
  simp [unitizationEquiv_apply, hφ]

/-- **Proper pullback.** For a proper map `f : X → Y` of locally compact Hausdorff spaces, the
homomorphism of operator `K₀` groups induced by `C₀(Y, ℂ) → C₀(X, ℂ)`, `g ↦ g ∘ f`, corresponds to
the pullback `K_c(Y) → K_c(X)`. -/
@[simp]
theorem compactlySupportedTopologicalKZeroEquiv_map_compNonUnitalStarAlgHom (f : CocompactMap X Y)
    (a : UnitizationKZero ℂ C₀(Y, ℂ)) :
    compactlySupportedTopologicalKZeroEquiv X (map (compNonUnitalStarAlgHom ℂ ℂ f) a) =
      CompactlySupportedTopologicalKZero.pullback ℂ f f.isProperMap
        (compactlySupportedTopologicalKZeroEquiv Y a) := by
  rw [CompactlySupportedTopologicalKZero.pullback_def]
  refine compactlySupportedTopologicalKZeroEquiv_map _ (fun g ↦ ?_) a
  ext x
  induction x using OnePoint.rec <;> simp

/-- **Open extension.** For an open embedding `e : X → Y` of locally compact Hausdorff spaces, the
homomorphism of operator `K₀` groups induced by extension by zero, `C₀(X, ℂ) → C₀(Y, ℂ)`,
corresponds to the extension homomorphism `K_c(X) → K_c(Y)`. -/
@[simp]
theorem compactlySupportedTopologicalKZeroEquiv_map_extendZeroNonUnitalStarAlgHom {e : X → Y}
    (he : IsOpenEmbedding e) (a : UnitizationKZero ℂ C₀(X, ℂ)) :
    compactlySupportedTopologicalKZeroEquiv Y (map (extendZeroNonUnitalStarAlgHom ℂ ℂ he) a) =
      CompactlySupportedTopologicalKZero.extend ℂ e he
        (compactlySupportedTopologicalKZeroEquiv X a) := by
  rw [CompactlySupportedTopologicalKZero.extend_def]
  refine compactlySupportedTopologicalKZeroEquiv_map _ (fun g ↦ ?_) a
  ext y
  induction y using OnePoint.rec with
  | infty => simp
  | coe y =>
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hy
      simp [he.injective]
    · simp [hy]

/-- **Compact spaces.** For a compact Hausdorff space `X`, where `C₀(X, ℂ) = C(X, ℂ)`, forgetting
the support turns the isomorphism `K₀(C₀(X, ℂ)) ≃+ K_c(X)` into the isomorphism
`K₀(C(X, ℂ)) ≃+ K⁰(X)` of `TauCeti.ProjectionKZero.topologicalKZeroEquiv`. -/
@[simp]
theorem forgetSupport_compactlySupportedTopologicalKZeroEquiv {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (a : UnitizationKZero ℂ C₀(X, ℂ)) :
    CompactlySupportedTopologicalKZero.forgetSupport ℂ X
        (compactlySupportedTopologicalKZeroEquiv X a) =
      ProjectionKZero.topologicalKZeroEquiv X (unitalEquiv ℂ C(X, ℂ)
        (mapEquiv (ContinuousMap.liftZeroAtInftyStarAlgEquiv ℂ X ℂ).symm a)) := by
  rw [CompactlySupportedTopologicalKZero.forgetSupport_apply,
    toTopologicalKZero_compactlySupportedTopologicalKZeroEquiv,
    ← ProjectionKZero.topologicalKZeroEquiv_map, unitalEquiv_apply_eq_map, mapEquiv_apply, coe_map,
    ProjectionKZero.map_map, ProjectionKZero.map_map]
  congr 3
  ext g x
  simp

end TauCeti.UnitizationKZero
