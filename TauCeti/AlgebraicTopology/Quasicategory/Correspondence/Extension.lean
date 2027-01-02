/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Universal
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Composition

/-!
# Low-dimensional tests for twisted arrow diagrams

There is a single horizontal test on each triangle and a single Cartesian test on
each tetrahedron. This reduces inner horn filling to a constrained extension problem
on the right twisted arrow simplicial set, and solves it for the inner two-horn.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : SimplexCategory}

private lemma mem_of_test (s : shape.obj n ⟶ C)
    (h : ∀ f : ⦋2⦌ ⟶ n, yonedaEquiv
      (horizontal (SimplexCategory.δ 2) 2 (by decide) ≫ shape.map f ≫ s) ∈ E)
    (a : ⦋1⦌ ⟶ n) (j : Fin (n.len + 1)) (ha : a.toOrderHom 1 ≤ j) :
    yonedaEquiv (horizontal a j ha ≫ s) ∈ E := by
  let f : ⦋2⦌ ⟶ n := SimplexCategory.mkOfLeComp _ _ j
    (a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) ha
  have e : SimplexCategory.δ 2 ≫ f = a := SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have H := h f
  change yonedaEquiv (horizontal (SimplexCategory.δ 2 ≫ f) j (by exact ha) ≫ s) ∈ E at H
  simpa only [e] using H

private lemma cartesian_of_test (s : shape.obj n ⟶ C)
    (h : ∀ f : ⦋3⦌ ⟶ n, IsPullbackSquare (rect
      (SimplexCategory.mkOfLe 0 1 (by decide)) (SimplexCategory.mkOfLe 2 3 (by decide))
      (by decide) ≫ shape.map f ≫ s))
    (a b : ⦋1⦌ ⟶ n) (hab : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    IsPullbackSquare (rect a b hab ≫ s) := by
  let f : ⦋3⦌ ⟶ n := Double.combine (m := ⦋1⦌) (n := n) a.toOrderHom
    (fun i ↦ b.toOrderHom i.rev) a.toOrderHom.monotone
    (fun _ _ e ↦ b.toOrderHom.monotone (Fin.rev_le_rev.mpr e))
    (fun i j ↦ (a.toOrderHom.monotone (Fin.le_last i)).trans
      (hab.trans (b.toOrderHom.monotone (Fin.zero_le _))))
  have ea : SimplexCategory.mkOfLe 0 1 (by decide) ≫ f = a :=
    SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have eb : SimplexCategory.mkOfLe 2 3 (by decide) ≫ f = b :=
    SimplexCategory.Hom.ext_one_left _ _ rfl rfl
  have H := h f
  change IsPullbackSquare (rect (SimplexCategory.mkOfLe 0 1 (by decide) ≫ f)
    (SimplexCategory.mkOfLe 2 3 (by decide) ≫ f) (by exact hab) ≫ s) at H
  simpa only [ea, eb] using H

/-- The universal property can be tested using only triangles and tetrahedra of
the source. Degenerate simplices are included. -/
theorem isAdmissible_iff (g : twistedArrow.obj X ⟶ C) : IsAdmissible E g ↔
    (∀ x : X _⦋2⦌, yonedaEquiv
      (horizontal (SimplexCategory.δ 2) 2 (by decide) ≫ diagram g x) ∈ E) ∧
    (∀ x : X _⦋3⦌, IsPullbackSquare (rect
      (SimplexCategory.mkOfLe 0 1 (by decide)) (SimplexCategory.mkOfLe 2 3 (by decide))
      (by decide) ≫ diagram g x)) := by
  refine ⟨fun h ↦ ⟨fun x ↦ (h _ x).mem _ _ _, fun x ↦ (h _ x).cartesian _ _ _⟩, ?_⟩
  rintro ⟨h, k⟩ m x
  refine ⟨mem_of_test _ (fun f ↦ ?_), cartesian_of_test _ (fun f ↦ ?_)⟩
  · rw [← diagram_map]
    exact h _
  · rw [← diagram_map]
    exact k _

/-- Transport an extension problem to twisted arrows, including its prescribed
boundary data. -/
theorem extension_iff (i : X ⟶ Y) (p : X ⟶ corr C E) :
    (∃ q : Y ⟶ corr C E, p = i ≫ q) ↔
      ∃ g : twistedArrow.obj Y ⟶ C, IsAdmissible E g ∧
        toTwistedArrow p = twistedArrow.map i ≫ g := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, isAdmissible_toTwistedArrow q, toTwistedArrow_precomp i q⟩
  · rintro ⟨g, h, e⟩
    refine ⟨ofTwistedArrow g h, (homEquiv X C E).injective (Subtype.ext ?_)⟩
    change toTwistedArrow p = toTwistedArrow _
    rw [toTwistedArrow_precomp, toTwistedArrow_ofTwistedArrow, e]

/-- Admissible maps on the twisted arrows of the inner two-horn extend over
the twisted arrows of the triangle. -/
theorem exists_extension_horn₂₁ [Quasicategory C] (hE : IsGeometricSetup C E)
    (f : twistedArrow.obj Λ[2, 1] ⟶ C) (h : IsAdmissible E f) :
    ∃ g : twistedArrow.obj Δ[2] ⟶ C, IsAdmissible E g ∧ f = twistedArrow.map Λ[2, 1].ι ≫ g := by
  obtain ⟨q, hq⟩ := exists_horn₂₁_filler hE (ofTwistedArrow f h)
  have H := (extension_iff Λ[2, 1].ι (ofTwistedArrow f h)).mp ⟨q, hq.symm⟩
  rwa [toTwistedArrow_ofTwistedArrow] at H

/-- After dimension two the remaining quasicategory condition is an extension
problem on the twisted arrows of higher inner horns. -/
theorem quasicategory_iff_extension [Quasicategory C] (hE : IsGeometricSetup C E) :
    Quasicategory (corr C E) ↔
      ∀ (n : ℕ) (i : Fin (n + 4)), 0 < i → i < Fin.last (n + 3) →
      ∀ f : twistedArrow.obj Λ[n + 3, i] ⟶ C, IsAdmissible E f →
        ∃ g : twistedArrow.obj Δ[n + 3] ⟶ C, IsAdmissible E g ∧
          f = twistedArrow.map Λ[n + 3, i].ι ≫ g := by
  constructor
  · intro h n i h₀ hₙ f hf
    have H := (extension_iff Λ[n + 3, i].ι (ofTwistedArrow f hf)).mp
      (Quasicategory.hornFilling h₀ hₙ _)
    rwa [toTwistedArrow_ofTwistedArrow] at H
  · intro h
    constructor
    rintro (_ | n) i p h₀ hₙ
    · obtain rfl : i = 1 := (by decide : ∀ j : Fin 3, 0 < j → j < Fin.last 2 → j = 1) i h₀ hₙ
      obtain ⟨q, hq⟩ := exists_horn₂₁_filler hE p
      exact ⟨q, hq.symm⟩
    · exact (extension_iff _ p).mpr (h n i h₀ hₙ _ (isAdmissible_toTwistedArrow p))

end SSet.corr
