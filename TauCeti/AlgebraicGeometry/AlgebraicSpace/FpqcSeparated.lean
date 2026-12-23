/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Sections of algebraic spaces are determined after an fpqc base change

Let `F` be a presheaf on schemes with representable diagonal, for instance an algebraic space, and
`p : T' ⟶ T` a surjective, flat and quasi-compact morphism of schemes. Two sections of `F` over `T`
with the same pullback along `p` are equal
(`TauCeti.AlgebraicGeometry.Spaces.RepresentableDiagonal.hom_ext_of_fpqc`): the locus `W ⟶ T` where
they agree is representable by schemes, and it becomes an isomorphism after base change along `p`.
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
are equal if they agree after pullback along a surjective, flat and quasi-compact morphism. -/
theorem RepresentableDiagonal.hom_ext_of_fpqc (hF : RepresentableDiagonal F) (p : T' ⟶ T)
    [Surjective p] [Flat p] [QuasiCompact p] {α β : yoneda.obj T ⟶ F}
    (h : yoneda.map p ≫ α = yoneda.map p ≫ β) : α = β := by
  -- `m : W ⟶ T` is the monomorphism of schemes representing the equality of `α` and `β`.
  have hd := hF.monomorphisms_diag
  let g : yoneda.obj T ⟶ F ⨯ F := prod.lift α β
  let m := hd.rep.snd g
  have hm : Mono m := hd.property_snd g
  have hsq := hd.rep.isPullback g
  -- The morphism `p` factors through `m`.
  let t : yoneda.obj T' ⟶ yoneda.obj (hd.rep.pullback g) :=
    hsq.lift (yoneda.map p ≫ α) (yoneda.map p) (by ext1 <;> simp [g, h])
  have ht : yoneda.preimage t ≫ m = p :=
    yoneda.map_injective (by simpa using hsq.lift_snd _ _ _)
  -- So the base change of `m` along `p` is a monomorphism with a section, hence an isomorphism.
  have hiso : IsIso (pullback.fst p m) :=
    have : IsSplitEpi (pullback.fst p m) :=
      ⟨⟨⟨pullback.lift (𝟙 _) (yoneda.preimage t) (by simp [ht]), pullback.lift_fst _ _ _⟩⟩⟩
    isIso_of_mono_of_isSplitEpi _
  have : IsIso m := of_pullback_fst_of_descendsAlong (P := isomorphisms Scheme.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := p) ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ hiso
  rw [← cancel_epi (yoneda.map m)]
  have h₁ := congrArg (· ≫ prod.fst) hsq.w
  have h₂ := congrArg (· ≫ prod.snd) hsq.w
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd, g, diag, Category.comp_id] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Two sections over `T` of a presheaf with representable diagonal are equal if they agree after
pullback along a surjective, flat and quasi-compact morphism. -/
theorem RepresentableDiagonal.map_injective_of_fpqc (hF : RepresentableDiagonal F) (p : T' ⟶ T)
    [Surjective p] [Flat p] [QuasiCompact p] : Function.Injective (F.map p.op) := fun a b h ↦
  yonedaEquiv.symm.injective (hF.hom_ext_of_fpqc p (by
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left, h]))

/-- Let `P` be a presheaf on schemes over `S` whose total presheaf has representable diagonal. Two
sections of `P` over `T` are equal if they agree after pullback along a surjective, flat and
quasi-compact morphism of schemes over `S`. -/
theorem RepresentableDiagonal.over_map_injective_of_fpqc {S : Scheme.{u}}
    {P : (Over S)ᵒᵖ ⥤ Type u} (hP : RepresentableDiagonal (Over.sigmaPresheaf P)) {T T' : Over S}
    (p : T' ⟶ T) [Surjective p.left] [Flat p.left] [QuasiCompact p.left] :
    Function.Injective (P.map p.op) := by
  intro a b h
  -- A section `a` over `T` is a section `⟨T.hom, a⟩` of the total presheaf, since `T` and
  -- `Over.mk T.hom` agree by eta for objects of `Over S`.
  refine sigma_mk_injective (β := fun k : T.left ⟶ S ↦ P.obj (op (Over.mk k)))
    (hP.map_injective_of_fpqc p.left ?_)
  rw [Over.sigmaPresheaf_map_left_mk, Over.sigmaPresheaf_map_left_mk, h]

end TauCeti.AlgebraicGeometry.Spaces
