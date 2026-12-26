/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder

/-!
# Anodyne extensions by homotopies of pairs

Lifts of a square against a Kan fibration can be transported along a homotopy of
endomorphisms of the source pair. In particular, a monomorphism `i : U ⟶ Y` is anodyne
if the identity of the pair is connected by a cospan of homotopies to an endomorphism
factoring through `U`. Neither homotopy needs to fix `U` pointwise.
-/

public section

universe u

open CategoryTheory MonoidalCategory HomotopicalAlgebra Simplicial

namespace SSet

open modelCategoryQuillen

variable {U Y E B : SSet.{u}} {i : U ⟶ Y} [Mono i] {v : U ⟶ E} {p : E ⟶ B} {w : Y ⟶ B}
  {a b : U ⟶ U} {f g : Y ⟶ Y}

/-- For a Kan fibration, existence of a lift after precomposing a square with a map of
pairs depends only on the homotopy class of that map of pairs. -/
theorem exists_lift_iff_of_pair_homotopy [Fibration p] (sq : CommSq v i p w)
    (H : Homotopy f g) (h : Homotopy a b) (he : h.h ≫ i = i ▷ Δ[1] ≫ H.h) :
    (∃ l : Y ⟶ E, i ≫ l = a ≫ v ∧ l ≫ p = f ≫ w) ↔
      ∃ l : Y ⟶ E, i ≫ l = b ≫ v ∧ l ≫ p = g ≫ w := by
  have e : (h.h ≫ v) ≫ p = i ▷ Δ[1] ≫ H.h ≫ w := by
    rw [Category.assoc, sq.w, reassoc_of% he]
  constructor
  · rintro ⟨l, hl, hlp⟩
    obtain ⟨L, -, hL, hLp⟩ := exists_lift_cylinder_ι₀_of_mono i p (H.h ≫ w) l (h.h ≫ v)
      (by simpa using hlp) e (by simpa using hl)
    refine ⟨ι₁ ≫ L, ?_, ?_⟩
    · rw [← ι₁_comp_assoc, hL, h.h₁_assoc]
    · rw [Category.assoc, hLp, H.h₁_assoc]
  · rintro ⟨l, hl, hlp⟩
    obtain ⟨L, -, hL, hLp⟩ := exists_lift_cylinder_ι₁_of_mono i p (H.h ≫ w) l (h.h ≫ v)
      (by simpa using hlp) e (by simpa using hl)
    refine ⟨ι₀ ≫ L, ?_, ?_⟩
    · rw [← ι₀_comp_assoc, hL, h.h₀_assoc]
    · rw [Category.assoc, hLp, H.h₀_assoc]

/-- A monomorphism is anodyne if the identity of the pair is connected by homotopies
`id ⟶ k ⟵ r ≫ i` to a map factoring through its source. -/
theorem anodyneExtensions.of_pair_homotopies (r : Y ⟶ U)
    (H : Homotopy (𝟙 Y) g) (h : Homotopy (𝟙 U) b) (he : h.h ≫ i = i ▷ Δ[1] ≫ H.h)
    (H' : Homotopy (r ≫ i) g) (h' : Homotopy (i ≫ r) b)
    (he' : h'.h ≫ i = i ▷ Δ[1] ≫ H'.h) : anodyneExtensions i := by
  intro E B p hp
  have : Fibration p := (fibration_iff _).2 hp
  refine ⟨fun {v w} sq ↦ ?_⟩
  -- The factorization gives a lift at one end of the cospan.
  obtain ⟨l, hl, hlp⟩ := (exists_lift_iff_of_pair_homotopy sq H h he).mpr
    ((exists_lift_iff_of_pair_homotopy sq H' h' he').mp
      ⟨r ≫ v, by simp, by simp [sq.w]⟩)
  exact ⟨⟨l, by simpa using hl, by simpa using hlp⟩⟩

end SSet
