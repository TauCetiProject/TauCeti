/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.SpreadOut
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.AlgebraicGeometry.Morphisms.PreIndSpreads
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Inheritance of morphism properties on affine schemes

Let `p` be a finitely presented morphism from an affine scheme to a stage of a cofiltered
diagram of affine schemes. Suppose its base change to the limit has a property that implies
local finite presentation and comes from a local ring homomorphism property that spreads
out of filtered colimits. Then the base change of `p` to some later stage has the property.
This applies in particular to étaleness (Stacks Project, Tag 07RP).

The model supplied by
`CategoryTheory.Functor.exists_isPullback_of_hasRingHomProperty_of_isAffine` can differ
from the given one. By `CategoryTheory.Limits.IsLimit.exists_iso_pullback_of_iso`
(Stacks Project, Tags 01ZM and 081E), the two become isomorphic over a common refinement.
This comparison follows the properness descent argument of
`exists_isProper_pullback_snd_of_isLimit_affine` in `TauCeti.AlgebraicGeometry.Limits.Proper`.

The base change stability needed to pass to that refinement follows from
`CategoryTheory.MorphismProperty.isStableUnderBaseChange_of_preIndSpreads`.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

/-- Suppose `P` implies local finite presentation and corresponds to a local ring homomorphism
property that spreads out of filtered colimits. If a finitely presented map
`p : X ⟶ D.obj i` between affine schemes has `P` over the limit of the cofiltered diagram
of affine schemes `D`, then `p` has `P` after base change along some `D.map t` with `t : j ⟶ i`. -/
theorem exists_pullback_snd_of_hasRingHomProperty_of_isAffine
    {I : Type u} [SmallCategory I] [IsCofilteredOrEmpty I] {D : I ⥤ Scheme.{u}}
    [∀ i, IsAffine (D.obj i)] {c : Cone D} (hc : IsLimit c)
    (P : MorphismProperty Scheme.{u})
    {Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop}
    [HasRingHomProperty P Q] [(RingHom.toMorphismProperty Q).PreIndSpreads.{u}]
    (hfp : P ≤ @LocallyOfFinitePresentation) {i : I} {X : Scheme.{u}} [IsAffine X]
    (p : X ⟶ D.obj i) [LocallyOfFinitePresentation p] (hp : P (pullback.snd p (c.π.app i))) :
    ∃ (j : I) (t : j ⟶ i), P (pullback.snd p (D.map t)) := by
  have := P.isStableUnderBaseChange_of_preIndSpreads
  have : IsCofiltered I := .mk (nonempty := ⟨i⟩)
  have := isAffineHom_π_app D c hc i
  obtain ⟨j, Y, _, q, hq, _, sq⟩ :=
    D.exists_isPullback_of_hasRingHomProperty_of_isAffine c hc P _ hp
  have : LocallyOfFinitePresentation q := hfp _ hq
  -- Over the common stage k, the square for q identifies the two pullbacks to the limit.
  obtain ⟨k, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs i j
  let p' := pullback.snd p (D.map a)
  let q' := pullback.fst (D.map b) q
  let e := pullbackSymmetry (c.π.app k) p' ≪≫ c.pullbackSndOverIso a p ≪≫
    sq.flip.isoPullback ≪≫ (c.pullbackOverIso b q).symm
  have he : e.hom ≫ pullback.fst (c.π.app k) q' = pullback.fst (c.π.app k) p' := by
    simp [e, p', q']
  obtain ⟨l, t, e', he', -⟩ := hc.exists_iso_pullback_of_iso e he
  refine ⟨l, t ≫ a, ?_⟩
  rw [D.map_comp]
  apply P.pullback_snd_comp_of_iterated_pullback
  rw [← pullbackSymmetry_hom_comp_fst p' (D.map t), ← he']
  simp only [P.cancel_left_of_respectsIso]
  exact P.pullback_fst _ _ (P.pullback_fst _ _ hq)

end CategoryTheory.Limits.IsLimit
