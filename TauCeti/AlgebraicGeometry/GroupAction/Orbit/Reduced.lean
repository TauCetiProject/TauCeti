/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Scheme.ReducedSubscheme

/-!
# The reduced subscheme on an orbit

Let a group scheme `G` of finite type over a field `k` act on a scheme `X` of finite type over `k`,
and let `x` be a rational point of `X`. The orbit of `x` is a locally closed subset of `X`, and it
carries two natural structures of a locally closed subscheme. One is the reduced structure
(`TauCeti.SchemeAction.exists_isReduced_range_eq_orbit`). The other is the orbit scheme
`TauCeti.SchemeAction.orbitOver`, the locally closed scheme image of the orbit morphism, on which
`G` acts and which commutes with extension of the ground field.

The reduced subscheme is the reduction of the orbit scheme: its immersion in `X` factors through the
orbit scheme by a thickening (`TauCeti.SchemeAction.exists_isThickening_comp_orbitInclusion`), also
after extension of the ground field
(`TauCeti.SchemeAction.exists_isThickening_comp_orbitInclusion_pullback`). If the orbit scheme is
reduced, for instance if `G` is reduced, these thickenings are isomorphisms
(`TauCeti.SchemeAction.exists_iso_comp_orbitInclusion`,
`TauCeti.SchemeAction.exists_iso_comp_orbitInclusion_pullback`), and the action of `G` restricts to
the reduced subscheme. Otherwise it does not (`TauCeti.SchemeAction.isReduced_orbitScheme_iff`).
This happens for the infinitesimal group `αₚ` acting on the affine line by translation: the orbit of
`0` is the point `0`, but its orbit scheme is a copy of `αₚ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.65 and §§7.c–7.f.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace TauCeti.SchemeAction

universe u

variable {k : Type u} [Field k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

/-- The orbit of a rational point underlies a reduced locally closed subscheme of `X`: there is an
immersion over the ground field from a reduced scheme to `X` whose image is the orbit. -/
theorem exists_isReduced_range_eq_orbit :
    ∃ (Y : Over (Spec (.of k))) (j : Y ⟶ X),
      IsReduced Y.left ∧ IsImmersion j.left ∧ Set.range j.left = orbit G x :=
  have ⟨_, j, hY, hj, h⟩ :=
    Scheme.exists_isReduced_isImmersion_range_eq (isLocallyClosed_orbit G x)
  ⟨Over.mk (j ≫ X.hom), Over.homMk j, hY, hj, h⟩

variable {Y : Over (Spec (.of k))} [IsReduced Y.left] (j : Y ⟶ X) [IsImmersion j.left]
  (hj : Set.range j.left = orbit G x)

include hj

/-- **The reduced subscheme on an orbit is the reduction of the orbit scheme.** An immersion `j` in
`X` from a reduced scheme `Y` whose image is the orbit of `x` factors through the orbit scheme by a
thickening. The group need not be reduced. -/
theorem exists_isThickening_comp_orbitInclusion :
    ∃ c : Y ⟶ orbitOver G x, IsThickening c.left ∧ c ≫ orbitInclusion G x = j := by
  obtain ⟨c, hc, h⟩ := j.left.exists_isThickening_comp_eq_of_range_eq (orbitι G x)
    (hj.trans (range_orbitι G x).symm)
  have hw : c ≫ orbitToBase G x = Y.hom := by rw [orbitToBase_def, reassoc_of% h, Over.w]
  exact ⟨Over.homMk c hw, hc,
    Over.OverMorphism.ext ((congrArg (c ≫ ·) (orbitInclusion_left G x)).trans h)⟩

/-- **The reduced subscheme on an orbit is the orbit scheme** as soon as the orbit scheme is
reduced, for instance for a reduced group: the two are isomorphic over `X`. -/
theorem exists_iso_comp_orbitInclusion [IsReduced (orbitScheme G x)] :
    ∃ e : Y ≅ orbitOver G x, e.hom ≫ orbitInclusion G x = j := by
  obtain ⟨e, h⟩ := j.left.exists_iso_comp_eq_of_range_eq (orbitι G x)
    (hj.trans (range_orbitι G x).symm)
  have hw : e.hom ≫ orbitToBase G x = Y.hom := by rw [orbitToBase_def, reassoc_of% h, Over.w]
  exact ⟨Over.isoMk e hw,
    Over.OverMorphism.ext ((congrArg (e.hom ≫ ·) (orbitInclusion_left G x)).trans h)⟩

section BaseChange

variable {K : Type u} [Field K] (f : Spec (.of K) ⟶ Spec (.of k))

/-- **The reduced subscheme on an orbit after extension of the field.** Let `K` be an extension of
`k`. The base change to `K` of the reduced subscheme on the orbit of `x` need not be reduced. Its
immersion in the base change of `X` factors through the orbit scheme over `K` by a thickening. -/
theorem exists_isThickening_comp_orbitInclusion_pullback :
    letI := (Over.pullback f).modObjObj G X
    ∃ c : (Over.pullback f).obj Y ⟶ orbitOver ((Over.pullback f).obj G)
        (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map x),
      IsThickening c.left ∧ c ≫ orbitInclusion ((Over.pullback f).obj G)
        (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map x) =
          (Over.pullback f).map j := by
  let := (Over.pullback f).modObjObj G X
  obtain ⟨c, hc, h⟩ := exists_isThickening_comp_orbitInclusion G x j hj
  have : IsThickening ((Over.pullback f).map c).left :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left f c).flip hc
  refine ⟨(Over.pullback f).map c ≫ (orbitOverBaseChangeIso f G x).inv, ?_, ?_⟩
  · rw [Over.comp_left, orbitOverBaseChangeIso_inv_left]
    infer_instance
  · rw [Category.assoc, orbitOverBaseChangeIso_inv_inclusion, ← Functor.map_comp, h]

/-- If the orbit scheme over `k` is reduced, then the base change of the reduced subscheme on the
orbit of `x` to an extension `K` of `k` is isomorphic, over the base change of `X`, to the orbit
scheme over `K`. -/
theorem exists_iso_comp_orbitInclusion_pullback [IsReduced (orbitScheme G x)] :
    letI := (Over.pullback f).modObjObj G X
    ∃ e : (Over.pullback f).obj Y ≅ orbitOver ((Over.pullback f).obj G)
        (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map x),
      e.hom ≫ orbitInclusion ((Over.pullback f).obj G)
        (Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map x) =
          (Over.pullback f).map j := by
  let := (Over.pullback f).modObjObj G X
  obtain ⟨e, he⟩ := exists_iso_comp_orbitInclusion G x j hj
  refine ⟨(Over.pullback f).mapIso e ≪≫ (orbitOverBaseChangeIso f G x).symm, ?_⟩
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    orbitOverBaseChangeIso_inv_inclusion, ← Functor.map_comp, he]

end BaseChange

/-- **When the action restricts to the reduced subscheme on an orbit.** Let `j : Y ⟶ X` be an
immersion of a reduced scheme whose image is the orbit of `x`. The action morphism `G × Y ⟶ X`
factors through `Y`, and so defines an action of `G` on `Y` by
`TauCeti.CategoryTheory.ModObj.ofMono`, if and only if the orbit scheme of `x` is reduced. -/
theorem isReduced_orbitScheme_iff :
    IsReduced (orbitScheme G x) ↔ ∃ a : G ⊗ Y ⟶ Y, a ≫ j = G ◁ j ≫ γ[G, X] := by
  refine ⟨fun _ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := exists_iso_comp_orbitInclusion G x j hj
    exact ⟨G ◁ e.hom ≫ γ[G, orbitOver G x] ≫ e.inv, by simp⟩
  · -- The point `x` lies on `Y`, so the orbit morphism factors through `Y`.
    obtain ⟨y, hy⟩ := x.left.exists_comp_eq_of_isPreimmersion_of_range_subset j.left
      (hj ▸ Set.range_subset_iff.mpr (left_apply_mem_orbit G x))
    let y' : 𝟙_ (Over (Spec (.of k))) ⟶ Y :=
      Over.homMk y (by rw [← Over.w x, ← hy, Category.assoc, Over.w])
    have hy' : y' ≫ j = x := Over.OverMorphism.ext hy
    let p : G ⟶ Y := lift (𝟙 G) (toUnit G ≫ y') ≫ a
    have hp : p ≫ j = orbitMap G x := by
      rw [Category.assoc, ha, lift_whiskerLeft_assoc, Category.assoc, hy', ← Hom.smul_def,
        ← comp_orbitMap, Category.id_comp]
    -- So the reduced scheme `Y` dominates the orbit scheme.
    obtain ⟨c, _, hc⟩ := exists_isThickening_comp_orbitInclusion G x j hj
    have hpc : p ≫ c = orbitProjection G x := by
      rw [← cancel_mono (orbitInclusion G x), Category.assoc, hc, hp, orbitProjection_inclusion]
    have : IsSchemeTheoreticallyDominant (p.left ≫ c.left) := by
      rw [← Over.comp_left, hpc, orbitProjection_left]
      infer_instance
    have := IsSchemeTheoreticallyDominant.of_comp p.left c.left
    exact IsSchemeTheoreticallyDominant.isReduced c.left

end TauCeti.SchemeAction
