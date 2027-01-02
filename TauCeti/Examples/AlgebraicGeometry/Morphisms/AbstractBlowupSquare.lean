/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Examples of abstract blowup squares

These examples test the boundary cases of
`TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare`, for the cartesian square on a proper morphism
`f : X ⟶ Y` and a closed immersion `i : Z ⟶ Y`:

* for `Z` empty, the square is an abstract blowup square exactly when `f` is an isomorphism;
* for `X` empty, it is one exactly when `i` is surjective, so `f` need not be surjective;
* in particular it is one for `X` empty and `i` a thickening, or `i` the identity of `Y`; in the
  last case the covering `X ⨿ Z ⟶ Y` is an isomorphism;
* for `f` the identity of `Y`, it is one for every closed immersion `i`;
* for every abstract blowup square, `X ×_Y X` is covered by the diagonal and by `E ×_Z E`;
* for the fold map `Y ⨿ Y ⟶ Y`, it is not one when `Z` is empty and `Y` is not.

The blowup of the affine plane at the origin is treated in
`TauCeti/Examples/AlgebraicGeometry/Blowup/Modification.lean`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (i : Z ⟶ Y)

-- If the centre is empty, the condition says that `f` is an isomorphism.
example [IsEmpty Z] :
    IsAbstractBlowupSquare (pullback.fst f i) (pullback.snd f i) f i ↔ IsIso f :=
  ⟨fun h ↦ h.isIso_of_isEmpty, fun _ ↦ .of_isIso (.of_hasPullback f i)⟩

-- If `X` is empty, the condition says that `i` is surjective.
example [IsEmpty X] [IsClosedImmersion i] :
    IsAbstractBlowupSquare (pullback.fst f i) (pullback.snd f i) f i ↔ Surjective i :=
  ⟨fun h ↦ ⟨fun y ↦ (h.mem_range_or_mem_range y).resolve_left fun ⟨x, _⟩ ↦ isEmptyElim x⟩,
    fun _ ↦ .of_surjective (.of_hasPullback f i)⟩

-- A thickening alone covers its target.
example [IsEmpty X] [IsThickening i] :
    IsAbstractBlowupSquare (pullback.fst f i) (pullback.snd f i) f i :=
  .of_surjective (.of_hasPullback f i)

-- The boundary square with `Z = Y` and `X`, hence `E`, empty.
example [IsEmpty X] : IsAbstractBlowupSquare (𝟙 X) f f (𝟙 Y) :=
  .of_surjective .of_id_fst

-- The covering of `Y` that it gives is the identity, up to the empty summand.
example [IsEmpty X] : IsIso (coprod.desc f (𝟙 Y)) := by
  have : IsIso (coprod.inr : Y ⟶ X ⨿ Y) :=
    (BinaryCofan.isColimit_iff_isIso_inr isInitialOfIsEmpty (.mk coprod.inl coprod.inr)).mp
      ⟨coprodIsCoprod X Y⟩
  exact IsIso.of_isIso_fac_left (coprod.inr_desc f (𝟙 Y))

-- The identity modification, with an arbitrary centre.
example [IsClosedImmersion i] : IsAbstractBlowupSquare i (𝟙 Z) (𝟙 Y) i :=
  .of_isIso .of_id_snd

-- The diagonal and the self-product of `E` over `Z` cover the self-product of `X` over `Y`.
example {E : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
    (h : IsAbstractBlowupSquare e q f i) (c : ↥(pullback f f)) :
    c ∈ Set.range (pullback.diagonal f) ∨
      c ∈ Set.range (pullback.map q q f f e e i h.isPullback.w.symm h.isPullback.w.symm) :=
  h.mem_range_or_mem_range_of_isPullback (.of_hasPullback f f) (pullback.diagonal_fst f)
    (IsPullback.pullback_map h.isPullback.flip h.isPullback.flip).flip c

-- The fold map of a nonempty scheme with empty centre: it is proper, but not an isomorphism.
example [Nonempty Y] [IsEmpty Z] {E : Scheme.{u}} (e : E ⟶ Y ⨿ Y) (q : E ⟶ Z) :
    ¬IsAbstractBlowupSquare e q (coprod.desc (𝟙 Y) (𝟙 Y)) i := by
  intro h
  have := h.isIso_of_isEmpty
  have : IsIso (coprod.inl : Y ⟶ Y ⨿ Y) :=
    IsIso.of_isIso_fac_right (coprod.inl_desc (𝟙 Y) (𝟙 Y))
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, hx⟩ := (coprod.inl : Y ⟶ Y ⨿ Y).surjective ((coprod.inr : Y ⟶ Y ⨿ Y) y)
  exact inl_ne_inr Y Y x y hx
