/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Proper
public import TauCeti.Examples.AlgebraicGeometry.AlgebraicSpace.Separated

/-!
# Examples for proper morphisms of algebraic spaces

* The notions agree with those for schemes.
* The affine line over a field is separated, locally of finite type and quasi-compact, and not
  universally closed.
* Let `k` be a field of characteristic different from `2`. The folded line over `k`, an algebraic
  space which is not a scheme (Stacks, Example 65.14.1 (02Z1)), is quasi-compact over every affine
  scheme, and is proper over no scheme.

## References

* [Stacks Project, Example 65.14.1](https://stacks.math.columbia.edu/tag/02Z1)
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces Polynomial

universe u

-- For morphisms of schemes, the notions are the usual ones.
example {X Y : Scheme.{u}} (f : X ⟶ Y) : QuasiCompactSpace (yoneda.map f) ↔ QuasiCompact f := by
  simp

example {X Y : Scheme.{u}} (f : X ⟶ Y) :
    UniversallyClosedSpace (yoneda.map f) ↔ UniversallyClosed f := by
  simp

example {X Y : Scheme.{u}} (f : X ⟶ Y) : IsProperSpace (yoneda.map f) ↔ IsProper f := by
  simp

-- The second projection of a fibre product along a proper morphism of algebraic spaces is proper.
example {F G H : AlgSpace.{u}} (f : F ⟶ H) (g : G ⟶ H) (hf : IsProperSpace f.hom) :
    IsProperSpace (pullback.snd f g).hom :=
  (IsProperSpace.inverseImage AlgSpace.toPresheaf).pullback_snd f g hf

namespace TauCeti.AlgebraicGeometry.Spaces.ProperExample

open SeparatedExample

variable (k : Type u) [Field k]

/-- The affine line over a field is not universally closed. -/
theorem not_universallyClosed_affineLineToSpec : ¬ UniversallyClosed (affineLineToSpec k) :=
  -- Otherwise its ring of functions would be a field.
  fun _ ↦ Polynomial.not_isField k <|
    (Scheme.ΓSpecIso (.of k[X])).symm.commRingCatIsoToRingEquiv.toMulEquiv.isField
      (isField_of_universallyClosed k (affineLineToSpec k))

-- The affine line is separated, locally of finite type and quasi-compact, but not proper.
example : IsSeparatedSpace (yoneda.map (affineLineToSpec k)) ∧
    LocallyOfFiniteTypeSpace (yoneda.map (affineLineToSpec k)) ∧
      QuasiCompactSpace (yoneda.map (affineLineToSpec k)) ∧
        ¬ IsProperSpace (yoneda.map (affineLineToSpec k)) := by
  have : LocallyOfFiniteType (affineLineToSpec k) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    infer_instance
  refine ⟨IsSeparatedSpace.yoneda_map_iff.2 inferInstance,
    LocallyOfFiniteTypeSpace.yoneda_map_iff.2 this,
    QuasiCompactSpace.yoneda_map_iff.2 inferInstance, fun h ↦ ?_⟩
  exact not_universallyClosed_affineLineToSpec k
    (UniversallyClosedSpace.yoneda_map_iff.1 h.universallyClosedSpace)

variable {k}

/-- In characteristic different from `2`, the folded line is quasi-compact over every affine
scheme. -/
theorem quasiCompactSpace_foldedLine (h2 : (2 : k) ≠ 0) {S : Scheme.{u}} [IsAffine S]
    (f : foldedLine k ⟶ yoneda.obj S) : QuasiCompactSpace f := by
  -- The affine line is an étale atlas of the folded line.
  have ha := quotientSpace.etaleAtlas_π (EtaleEquivRel.coprodDesc_gmToAffineLine h2.isUnit)
  exact (QuasiCompactSpace.iff_compactSpace ⟨_, _, ha⟩).2
    (SurjectiveOnPoints.iff_surjective_ofHom.2 ha.ofHom_surjective).compactSpace

/-- In characteristic different from `2`, the folded line is not proper over any scheme. -/
theorem not_isProperSpace_foldedLine (h2 : (2 : k) ≠ 0) {S : Scheme.{u}}
    (f : foldedLine k ⟶ yoneda.obj S) : ¬ IsProperSpace f :=
  fun hf ↦ not_isSeparatedSpace_foldedLine h2 f hf.isSeparatedSpace

end TauCeti.AlgebraicGeometry.Spaces.ProperExample
