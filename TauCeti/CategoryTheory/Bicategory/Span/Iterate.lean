/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Span.Framed

/-!
# Iterates of a span

The iterates of a span `s` from an object to itself under composition of spans. The iterate for
`n = 0` is the identity span, and the iterate for `n + 1` is the composite of the iterate for `n`
with `s`: its apex is the fibre product of the apex of `s.iterate n`, over the right leg, with that
of `s`, over the left leg. A map of spans over a map `f` of objects induces maps of iterates over
`f`.

## Main definitions

* `CategoryTheory.Span.ofLegs`: the span with two given legs, with no condition on them.
* `CategoryTheory.Span.iterate`: the iterates of a span.
* `CategoryTheory.Span.FramedHom.iterate`: the maps induced on iterates by a map of spans.

## Main results

* `CategoryTheory.Span.iterate_l_comp`: if the legs of a span agree after a map `f`, so do the
  legs of its iterates.
* `CategoryTheory.Span.iterate_l_mem`: a property of morphisms that contains the identities and is
  stable under composition and base change passes from the left leg of a span to the left legs of
  its iterates.
-/

public section

namespace CategoryTheory.Span

open Limits

variable {C : Type*} [Category* C]

/-- The span with legs `l` and `r`, with no condition on them. -/
@[expose, implicit_reducible, simps]
def ofLegs {a c d : C} (l : a ⟶ c) (r : a ⟶ d) : Span (⊤ : MorphismProperty C) ⊤ c d where
  apex := a
  l := l
  r := r
  wl := trivial
  wr := trivial

variable {Wₗ Wᵣ : MorphismProperty C} [Wₗ.ContainsIdentities] [Wᵣ.ContainsIdentities]
  [Wₗ.HasPullbacksAgainst Wᵣ] [Wₗ.IsStableUnderBaseChangeAgainst Wᵣ]
  [Wᵣ.IsStableUnderBaseChangeAgainst Wₗ] [Wₗ.IsStableUnderComposition]
  [Wᵣ.IsStableUnderComposition] {c d : C}

/-- The iterates of a span `s` from `c` to itself: the identity span for `n = 0`, and the
composite of `s.iterate n` with `s` for `n + 1`. -/
-- The apex and the legs must compute in the types of maps from and to the iterates.
@[expose, implicit_reducible]
noncomputable def iterate (s : Span Wₗ Wᵣ c c) : ℕ → Span Wₗ Wᵣ c c
  | 0 => Span.id c
  | n + 1 => (s.iterate n).comp s

@[simp]
theorem iterate_zero (s : Span Wₗ Wᵣ c c) : s.iterate 0 = Span.id c :=
  rfl

theorem iterate_succ (s : Span Wₗ Wᵣ c c) (n : ℕ) : s.iterate (n + 1) = (s.iterate n).comp s :=
  rfl

/-- If the two legs of a span agree after a map `f`, so do the two legs of its iterates. -/
theorem iterate_l_comp (s : Span Wₗ Wᵣ c c) {f : c ⟶ d} (h : s.l ≫ f = s.r ≫ f) (n : ℕ) :
    (s.iterate n).l ≫ f = (s.iterate n).r ≫ f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ, comp_l, comp_r, Category.assoc, ih, pullback.condition_assoc, h,
      Category.assoc]

/-- If the left leg of a span has a property of morphisms that contains the identities and is stable
under composition and base change, so have the left legs of its iterates. -/
theorem iterate_l_mem (s : Span Wₗ Wᵣ c c) {P : MorphismProperty C} [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] (h : P s.l) (n : ℕ) : P (s.iterate n).l := by
  induction n with
  | zero => exact P.id_mem c
  | succ n ih =>
    exact P.comp_mem _ _ (P.of_isPullback (IsPullback.of_hasPullback _ _).flip h) ih

/-- The maps induced on iterates by a map of spans over a map `f` of objects: `f` itself for
`n = 0`, and for `n + 1` the map of fibre products induced by `φ.iterate n` and `φ`. -/
@[expose, implicit_reducible]
noncomputable def FramedHom.iterate {s : Span Wₗ Wᵣ c c} {t : Span Wₗ Wᵣ d d} {f : c ⟶ d}
    (φ : FramedHom s t f f) : (n : ℕ) → FramedHom (s.iterate n) (t.iterate n) f f
  | 0 => unitCell f
  | n + 1 =>
    { hom := pullback.map _ _ _ _ (φ.iterate n).hom φ.hom f (φ.iterate n).hom_r.symm φ.hom_l.symm
      hom_l := by simp [iterate_succ]
      hom_r := by simp [iterate_succ] }

@[simp]
theorem FramedHom.iterate_zero {s : Span Wₗ Wᵣ c c} {t : Span Wₗ Wᵣ d d} {f : c ⟶ d}
    (φ : FramedHom s t f f) : φ.iterate 0 = unitCell f :=
  rfl

theorem FramedHom.iterate_succ_hom {s : Span Wₗ Wᵣ c c} {t : Span Wₗ Wᵣ d d} {f : c ⟶ d}
    (φ : FramedHom s t f f) (n : ℕ) : (φ.iterate (n + 1)).hom =
      pullback.map _ _ _ _ (φ.iterate n).hom φ.hom f (φ.iterate n).hom_r.symm φ.hom_l.symm :=
  rfl

end CategoryTheory.Span
