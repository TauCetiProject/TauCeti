/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Sections of algebraic spaces are determined after an fpqc base change

Let `F` be a presheaf on schemes with representable diagonal, for instance an algebraic space, and
`p : T' ⟶ T` an fpqc cover of schemes, for instance a surjective, flat and quasi-compact morphism.
Two sections of `F` over `T` with the same pullback along `p` are equal
(`TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.hom_ext_of_fpqc`): the locus `W ⟶ T` where
they agree is a monomorphism of schemes through which `p` factors, hence an isomorphism.
No sheaf condition is used.

The same holds for a presheaf on schemes over `S` whose total presheaf has representable diagonal,
for instance an algebraic space over `S`
(`TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.over_map_injective_of_fpqc`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F : SchemePresheaf.{u}} {T T' : Scheme.{u}}

/-- Two sections over `T` of a presheaf with representable diagonal, given as morphisms `h_T ⟶ F`,
are equal if they agree after pullback along an fpqc cover. -/
theorem RepresentableDiagonal.hom_ext_of_fpqc (hF : RepresentableDiagonal F) (p : T' ⟶ T)
    [IsFpqcCover p] {α β : yoneda.obj T ⟶ F}
    (h : yoneda.map p ≫ α = yoneda.map p ≫ β) : α = β := by
  -- `m : W ⟶ T` is the monomorphism of schemes representing the equality of `α` and `β`.
  have hd := hF.monomorphisms_diag
  let g : yoneda.obj T ⟶ F ⨯ F := prod.lift α β
  let m := hd.rep.snd g
  have hm : Mono m := hd.property_snd g
  -- The fpqc cover `p` factors through `m`, so `m` is an isomorphism.
  let t : T' ⟶ hd.rep.pullback g :=
    hd.rep.lift (g := g) (yoneda.map p ≫ α) p (by ext1 <;> simp [g, h])
  have : IsIso m := ExtremalEpi.isIso p t m (hd.rep.lift_snd _ _ _)
  rw [← cancel_epi (yoneda.map m)]
  simpa using hd.rep.map_diag_snd_comp_eq (G := g) (u := 𝟙 T) (v := 𝟙 T) (a := α) (b := β)
    (by simp [g]) (by simp [g])

/-- Two sections over `T` of a presheaf with representable diagonal are equal if they agree after
pullback along an fpqc cover. -/
theorem RepresentableDiagonal.map_injective_of_fpqc (hF : RepresentableDiagonal F) (p : T' ⟶ T)
    [IsFpqcCover p] : Function.Injective (F.map p.op) := fun a b h ↦
  yonedaEquiv.symm.injective (hF.hom_ext_of_fpqc p (by
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left, h]))

/-- Let `P` be a presheaf on schemes over `S` whose total presheaf has representable diagonal. Two
sections of `P` over `T` are equal if they agree after pullback along a morphism of schemes
over `S` which is an fpqc cover. -/
theorem RepresentableDiagonal.over_map_injective_of_fpqc {S : Scheme.{u}}
    {P : (Over S)ᵒᵖ ⥤ Type u} (hP : RepresentableDiagonal (Over.sigmaPresheaf P)) {T T' : Over S}
    (p : T' ⟶ T) [IsFpqcCover p.left] : Function.Injective (P.map p.op) := by
  intro a b h
  -- A section `a` over `T` is a section `⟨T.hom, a⟩` of the total presheaf, since `T` and
  -- `Over.mk T.hom` agree by eta for objects of `Over S`.
  refine sigma_mk_injective (β := fun k : T.left ⟶ S ↦ P.obj (op (Over.mk k)))
    (hP.map_injective_of_fpqc p.left ?_)
  rw [Over.sigmaPresheaf_map_left_mk, Over.sigmaPresheaf_map_left_mk, h]

end TauCeti.AlgebraicGeometry.Spaces
