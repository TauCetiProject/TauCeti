/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Testing a pointwise right Kan extension between preorders

For an indexing functor between preorders, the cone at `U` can be tested using
the elements above `U` in the source. This is useful for gluing limits along
unions of upper sets.
-/

open CategoryTheory Limits

universe u v w w'

namespace CategoryTheory.Functor.RightExtension

variable {P : Type u} {R : Type v} [Preorder P] [Preorder R]
    {C : Type w} [Category.{w'} C] {L : P ⥤ R} {F : P ⥤ C}

/-- Test pointwise right Kan extension by maps indexed by the elements above `U`. -/
public theorem nonempty_isPointwiseRightKanExtensionAt_iff_preorder
    (G : R ⥤ C) (e : L ⋙ G ⟶ F) (U : R) :
    Nonempty ((mk G e).IsPointwiseRightKanExtensionAt U) ↔
      ∀ (T : C) (a : ∀ x : P, U ≤ L.obj x → (T ⟶ F.obj x)),
        (∀ x y (hx : U ≤ L.obj x) (hy : U ≤ L.obj y) (h : x ≤ y),
          a x hx ≫ F.map (homOfLE h) = a y hy) →
        ∃! l : T ⟶ G.obj U, ∀ x (hx : U ≤ L.obj x),
          l ≫ G.map (homOfLE hx) ≫ e.app x = a x hx := by
  let V := (mk G e).coneAt U
  constructor
  · rintro ⟨h⟩ T a ha
    change IsLimit V at h
    let s : Cone (StructuredArrow.proj U L ⋙ F) :=
      { pt := T
        π := {
          app z := a z.right (leOfHom z.hom)
          naturality z z' f := by
            exact (Category.id_comp _).trans (ha _ _ _ _ (leOfHom f.right)).symm } }
    refine ⟨h.lift s, fun x hx ↦ h.fac s (StructuredArrow.mk (Y := x) (homOfLE hx)), ?_⟩
    intro l hl
    refine h.hom_ext fun z ↦ ?_
    rw [h.fac]
    exact hl z.right (leOfHom z.hom)
  · intro h
    refine ⟨IsLimit.ofExistsUnique (t := V) fun s ↦ ?_⟩
    let z (x : P) (hx : U ≤ L.obj x) : StructuredArrow U L := StructuredArrow.mk (homOfLE hx)
    obtain ⟨l, hl, huniq⟩ := h s.pt (fun x hx ↦ s.π.app (z x hx)) (by
      intro x y hx hy hxy
      exact s.w (show z x hx ⟶ z y hy from StructuredArrow.homMk (homOfLE hxy)))
    refine ⟨l, fun j ↦ ?_, fun l' hl' ↦ huniq l' (fun x hx ↦ hl' (z x hx))⟩
    rw [StructuredArrow.eq_mk j]
    exact hl j.right (leOfHom j.hom)

end CategoryTheory.Functor.RightExtension
