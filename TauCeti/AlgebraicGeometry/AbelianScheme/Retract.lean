/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Retract
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits

/-!
# Retracts of abelian schemes and splitting of idempotents

A group scheme `G` over `S` which is a retract of an abelian scheme `A` over `S`, through
morphisms `i : G ⟶ A` and `r : A ⟶ G` over `S` with `i ≫ r = 𝟙 G`, is again an abelian scheme
(`TauCeti.AlgebraicGeometry.AbelianScheme.ofRetract`). Neither `i` nor `r` needs to respect the
group laws, and the base is arbitrary:

* `G` is proper over `S`: the retraction `r` is separated because `A` is, so its section `i` is a
  closed immersion, and `G ⟶ S` is the composite of `i` with the proper morphism `A ⟶ S`;
* `G` is smooth over `S`, since smoothness is stable under retracts
  (`AlgebraicGeometry.Smooth.of_retract_of_comp_eq`);
* `G` has geometrically connected fibres, since `r` is surjective and every geometric fibre of
  `G` is the image of the connected geometric fibre of `A`
  (`AlgebraicGeometry.GeometricallyConnected.of_comp_surjective`).

As a consequence, **idempotent endomorphisms of abelian schemes split**: for a homomorphism
`e : A ⟶ A` with `e ≫ e = e`, the equalizer of `e` and `𝟙 A` computed among group schemes over
`S`, that is the subgroup scheme of points fixed by `e`, is a retract of `A` and hence an abelian
scheme, and `e` factors through it as a retraction followed by the inclusion. The category of
abelian schemes over `S` is therefore idempotent complete
(`TauCeti.AlgebraicGeometry.AbelianScheme.instIsIdempotentComplete`), and by
`CategoryTheory.Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent` the
equalizer of `𝟙 A` and `e` exists in it.

Abelian schemes are cut out of finite powers `Aⁿ` by projectors in this way. For a ring `R`
acting on a commutative `A` and a finite projective right `R`-module `M` with a splitting
`M ⊕ N ≅ Rⁿ`, the Serre tensor construction `M ⊗_R A` is the image of the corresponding projector
on `Aⁿ`, the scheme-theoretic kernel of `𝟙 - e`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianScheme.ofRetract`: a group scheme over `S` that is a retract
  of an abelian scheme over `S` is an abelian scheme.
* `TauCeti.AlgebraicGeometry.AbelianScheme.baseChange_ofRetract`: the construction commutes with
  base change.
* `TauCeti.AlgebraicGeometry.AbelianScheme.instIsIdempotentComplete`: idempotents split in the
  category of abelian schemes over `S`.

## References

* B. Conrad, *Gross–Zagier revisited*, §7, Theorem 7.2 and its proof (the Serre tensor
  construction as the image of a projector).
* C.-L. Chai, B. Conrad and F. Oort, *Complex multiplication and lifting problems*, §1.7.4.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

namespace AbelianScheme

universe u

variable {S T : Scheme.{u}}

/-- **A group scheme which is a retract of an abelian scheme is an abelian scheme.** If `G` is a
group object of `Over S` and `h : Retract G A.toOver` exhibits it as a retract of an abelian scheme
`A` over `S`, by morphisms over `S` that need not respect the group laws, then `G` with its own
group law is an abelian scheme over `S`.

The body is exposed so that `(ofRetract A h).toOver` is definitionally `G`, with its given group
law, and the morphisms of `h` can be used directly as morphisms to and from it. -/
@[expose] noncomputable def ofRetract (A : AbelianScheme S) {G : Over S} [grp : GrpObj G]
    (h : Retract G A.toOver) : AbelianScheme S :=
  -- The underlying morphisms of schemes exhibit `G.left` as a retract of `A.toScheme`.
  have hir : h.i.left ≫ h.r.left = 𝟙 G.left := (h.map (Over.forget S)).retract
  { toOver := G
    grpObj := grp
    isProper := by
      -- `h.r` is separated, since it is followed by `G ⟶ S` to give the separated `A ⟶ S`, so
      -- its section `h.i` is a closed immersion, and `G ⟶ S` is `h.i` followed by `A ⟶ S`.
      have : IsSeparated (h.r.left ≫ G.hom) := (Over.w h.r).symm ▸ inferInstance
      have : IsSeparated h.r.left := .of_comp h.r.left G.hom
      have : IsClosedImmersion (h.i.left ≫ h.r.left) := hir ▸ inferInstance
      have : IsClosedImmersion h.i.left := .of_comp h.i.left h.r.left
      exact Over.w h.i ▸ inferInstance
    smooth := Smooth.of_retract_of_comp_eq G.hom A.toOver.hom h.i.left h.r.left hir (Over.w h.r)
    geometricallyConnected := by
      -- `h.r` has a section, so it is surjective.
      have : Surjective (h.i.left ≫ h.r.left) := hir ▸ inferInstance
      have : Surjective h.r.left := .of_comp h.i.left h.r.left
      have : GeometricallyConnected (h.r.left ≫ G.hom) := (Over.w h.r).symm ▸ inferInstance
      exact .of_comp_surjective h.r.left G.hom }

@[simp]
lemma ofRetract_toOver (A : AbelianScheme S) {G : Over S} [GrpObj G] (h : Retract G A.toOver) :
    (ofRetract A h).toOver = G :=
  (rfl)

/-- The group object underlying `ofRetract A h` is the given group object on `G`. Together with
`toGrpFunctor_obj`, `simp` rewrites `toGrpFunctor.obj (ofRetract A h)` to `Grp.mk G`. -/
@[simp]
lemma grpMk_ofRetract_toOver (A : AbelianScheme S) {G : Over S} [GrpObj G]
    (h : Retract G A.toOver) : Grp.mk (ofRetract A h).toOver = Grp.mk G :=
  (rfl)

/-- **Retracts commute with base change.** For `f : T ⟶ S`, the base change of the abelian scheme
cut out by a retract `h` of `A` is the abelian scheme cut out by the pulled-back retract of the
base change of `A`. -/
lemma baseChange_ofRetract (A : AbelianScheme S) {G : Over S} [GrpObj G]
    (h : Retract G A.toOver) (f : T ⟶ S) :
    (ofRetract A h).baseChange f =
      ofRetract (A.baseChange f) (G := (Over.pullback f).obj G) (grp := Functor.grpObjObj)
        (h.map (Over.pullback f)) :=
  (rfl)

/-! ### Splitting idempotents -/

/-- **Idempotent homomorphisms of abelian schemes split.** For a homomorphism `e : A ⟶ A` with
`e ≫ e = e`, the equalizer of `e` and `𝟙 A` among group schemes over `S`, the subgroup scheme of
points fixed by `e`, is a retract of `A` and therefore an abelian scheme (`ofRetract`); `e` is the
composite of the retraction onto it and the inclusion. By
`CategoryTheory.Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent`, the
equalizer of `𝟙 A` and `e` then exists in the category of abelian schemes over `S`. -/
instance instIsIdempotentComplete : IsIdempotentComplete (AbelianScheme S) := by
  refine ⟨fun A e he ↦ ?_⟩
  -- Group schemes over `S` have equalizers, so idempotents split there.
  have : IsIdempotentComplete (Grp (Over S)) :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
      fun _ _ _ ↦ inferInstance
  obtain ⟨G, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split (toGrpFunctor.obj A)
    (toGrpFunctor.map e) (by rw [← Functor.map_comp, he])
  exact ⟨ofRetract A (G := G.X) ((Retract.mk i r hir).map (Grp.forget _)),
    InducedCategory.homMk i, InducedCategory.homMk r, InducedCategory.hom_ext hir,
    InducedCategory.hom_ext hri⟩

end AbelianScheme

end AlgebraicGeometry

end TauCeti
