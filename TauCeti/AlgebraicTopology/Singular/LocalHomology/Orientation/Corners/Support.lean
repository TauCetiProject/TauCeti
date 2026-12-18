/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Corners.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Interior

/-!
# The support isomorphism of the orientation local system of a manifold with corners

Let `M` be a Hausdorff charted space modelled with corners, through `I`, on a real normed space
`E` of finite dimension, such as a manifold with boundary modelled on the half-space `𝓡∂ d`. For
the orientation local system `or_M` of `M` (`ModelWithCorners.orientationLocalSystem`), which
restricts on the interior `M° = I.interior M` to the orientation local system `or_{M°}` of the
interior through the comparison `κ : val^* or_M ≅ or_{M°}`
(`ModelWithCorners.orientationLocalSystemInteriorIso`), changing the coefficients along `κ⁻¹` and
then excising onto the open set `M°`
(`TauCeti.LocalCoefficientSystem.twistedLocalHomologyExcisionIso`) gives, for a set `K` whose
closure lies in `M°`, the **support isomorphism** `Hₖ(M°, M° ∖ K; or_{M°}) ≅ Hₖ(M, M ∖ K; or_M)`
(`ModelWithCorners.orientationLocalSystemSupportIso`). It commutes with the restriction maps
(`ModelWithCorners.twistedHomologyComplRestriction_comp_orientationLocalSystemSupportIso_hom`), so
in particular it is compatible with enlarging the support and its local maps at the points of `K`
are the support isomorphisms of the points. It carries classes of the interior, such as those
glued from local orientations, to classes of `M` with coefficients in its orientation local system,
with the same local images. Together with the uniqueness of
`TauCeti.LocalCoefficientSystem.twistedLocalHomology_ext_of_subset_interior`, classes of a manifold
with boundary relative to the complement of a compact subset of its interior, with coefficients in
`or_M`, are therefore constructed in the interior and characterized by their local images there.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, the discussion of manifolds with boundary, and
  Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Set TauCeti

universe w

namespace ModelWithCorners

open LocalCoefficientSystem

variable {E : Type w} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type w) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M]

/-- **The support isomorphism of the orientation local system.** For a set `K` whose closure lies
in the interior `M°` of `M`, the isomorphism
`Hₖ(M°, M° ∖ K; or_{M°}) ≅ Hₖ(M, M ∖ K; or_M)` from the local homology of the interior along the
preimage of `K`, with coefficients in its orientation local system, to the local homology of `M`
along `K` with coefficients in the orientation local system of `M`: change the coefficients along
the inverse of the interior comparison `val^* or_M ≅ or_{M°}`
(`ModelWithCorners.orientationLocalSystemInteriorIso`), then apply the map of twisted local
homology induced by the inclusion of `M°`, an isomorphism by excision since the closure of `K`
lies in the open set `M°` (`ModelWithCorners.orientationLocalSystemSupportIso_hom`). -/
def orientationLocalSystemSupportIso (d : ℕ) {K : Set M} (hK : closure K ⊆ I.interior M)
    (k : ℕ) :
    twistedLocalHomology (X := TopCat.of (I.interior M))
        (localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) (I.interior M) E
          d) (Subtype.val ⁻¹' K) k ≅
      (I.orientationLocalSystem M d).twistedLocalHomology K k :=
  (TopPair.ofSubset (X := TopCat.of (I.interior M))
      (Subtype.val ⁻¹' K)ᶜ).twistedHomologyCoefficientIso
      ((I.orientationLocalSystemInteriorIso M d).symm ≪≫
        eqToIso (I.interiorFundamentalGroupoidEquivalence_functor_comp M _)) k ≪≫
    (I.orientationLocalSystem M d).twistedLocalHomologyExcisionIso
      (I.isOpen_interior_of_finiteDimensional M) hK k

/-- The support isomorphism of the orientation local system is the change of coefficients along
the inverse of the interior comparison, followed by the map of twisted local homology induced by
the inclusion of the interior. -/
theorem orientationLocalSystemSupportIso_hom (d : ℕ) {K : Set M}
    (hK : closure K ⊆ I.interior M) (k : ℕ) :
    (I.orientationLocalSystemSupportIso M d hK k).hom =
      (TopPair.ofSubset (X := TopCat.of (I.interior M))
          (Subtype.val ⁻¹' K)ᶜ).twistedHomologyCoefficientMap
          ((I.orientationLocalSystemInteriorIso M d).inv ≫
            eqToHom (I.interiorFundamentalGroupoidEquivalence_functor_comp M _)) k ≫
        (I.orientationLocalSystem M d).twistedLocalHomologyMap
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) subset_rfl k := by
  rw [orientationLocalSystemSupportIso, Iso.trans_hom, twistedLocalHomologyExcisionIso_hom]
  -- The pairs in the interior agree with the source of the map of twisted local homology only up
  -- to unfolding, so the coefficient isomorphism is unfolded by a term rather than by `rw`.
  exact congrArg (· ≫ _) (TopPair.twistedHomologyCoefficientIso_hom _ k)

/-- **The support isomorphisms commute with restriction.** For `S ⊆ T` with the closure of `T` in
the interior, restricting from the preimage of `T` to that of `S` in the interior and then applying
the support isomorphism of `S` is applying the support isomorphism of `T` and then restricting from
`T` to `S` in `M`. For `S = {x}` this identifies the local images at the points `x ∈ T` of the
classes carried to `M` with the support isomorphisms
`Hₖ(M°, M° ∖ {x}; or_{M°}) ≅ Hₖ(M, M ∖ {x}; or_M)` of the points; in general it is the
compatibility of the support isomorphisms with enlarging the support from `S` to `T`. -/
@[reassoc]
theorem twistedHomologyComplRestriction_comp_orientationLocalSystemSupportIso_hom (d : ℕ)
    {S T : Set M} (hT : closure T ⊆ I.interior M) (h : S ⊆ T) (k : ℕ) :
    twistedHomologyComplRestriction (E := TopCat.of (I.interior M))
        (localHomologySystem (A := ModuleCat.{w} ℤ) (ModuleCat.of ℤ (ULift.{w} ℤ)) (I.interior M) E
          d) (preimage_mono (f := Subtype.val) h) k ≫
        (I.orientationLocalSystemSupportIso M d ((closure_mono h).trans hT) k).hom =
      (I.orientationLocalSystemSupportIso M d hT k).hom ≫
        (I.orientationLocalSystem M d).twistedHomologyComplRestriction h k := by
  rw [orientationLocalSystemSupportIso_hom, orientationLocalSystemSupportIso_hom, Category.assoc,
    twistedLocalHomologyMap_comp_twistedHomologyComplRestriction]
  -- Move the restriction past the change of coefficients and into the map of twisted local
  -- homology. The pairs in the interior agree with the source of that map only up to unfolding,
  -- which `rw` cannot see through, so the equalities are composed as terms.
  exact (twistedHomologyComplRestriction_naturality_coefficient_assoc
    (X := TopCat.of (I.interior M)) _ _ k _).trans
      (congrArg (_ ≫ ·) (twistedHomologyComplRestriction_comp_twistedLocalHomologyMap _ _ _ _ k))

end ModelWithCorners
