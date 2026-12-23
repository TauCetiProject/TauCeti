/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Markoff.Rotation

/-!
# Generators of the Markoff action on ordered triples

A step of Γ is a single Vieta move or a transposition of distinct coordinate positions.
A generator fixing the triple still gives a step. The reflexive transitive closure gives
the orbit relation without adjoining sign changes. In particular, each conic rotation
acts within these orbits as a word of length two.

See Bourgain, Gamburd and Sarnak, *Markoff surfaces and strong approximation: 1*,
arXiv:1607.01530, §§1–2.
-/

public section

namespace TauCeti

open Relation

variable {R : Type*} [CommRing R] {c k : R} {x y : Fin 3 → R}

/-- One generator of Γ at coefficient `c`, acting on ordered triples. -/
inductive MarkoffGammaStep (c : R) (x : Fin 3 → R) : (Fin 3 → R) → Prop
  /-- Replace one coordinate by the other quadratic root. -/
  | move (i : Fin 3) : MarkoffGammaStep c x (markoffHurwitzMove c i x)
  /-- Interchange two distinct positions. -/
  | swap (i j : Fin 3) (h : i ≠ j) : MarkoffGammaStep c x (x ∘ Equiv.swap i j)

/-- The successors in one step are exactly the three Vieta images and the images
under coordinate transpositions. -/
theorem markoffGammaStep_iff :
    MarkoffGammaStep c x y ↔ (∃ i, y = markoffHurwitzMove c i x) ∨
      ∃ i j, i ≠ j ∧ y = x ∘ Equiv.swap i j := by
  constructor
  · rintro (_ | ⟨i, j, h⟩)
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨i, j, h, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩)
    · exact .move i
    · exact .swap i j h

/-- Every step can be reversed by the same generator. -/
@[symm] theorem MarkoffGammaStep.symm (h : MarkoffGammaStep c x y) : MarkoffGammaStep c y x := by
  cases h with
  | move i =>
    simpa using MarkoffGammaStep.move (c := c) (x := markoffHurwitzMove c i x) i
  | swap i j hij =>
    have e : (x ∘ Equiv.swap i j) ∘ Equiv.swap i j = x := by funext t; simp
    simpa only [e] using MarkoffGammaStep.swap (c := c) (x := x ∘ Equiv.swap i j) i j hij

instance : Std.Symm (MarkoffGammaStep c) := ⟨fun _ _ ↦ MarkoffGammaStep.symm⟩

/-- A generator preserves every level of the Markoff–Hurwitz form. -/
theorem MarkoffGammaStep.mem_markoffHurwitzSet_iff (h : MarkoffGammaStep c x y) :
    y ∈ markoffHurwitzSet 3 c k ↔ x ∈ markoffHurwitzSet 3 c k := by
  cases h <;> simp

/-- The origin has no other successor under Γ. -/
@[simp] theorem markoffGammaStep_zero_left : MarkoffGammaStep c 0 y ↔ y = 0 := by
  constructor
  · intro h
    cases h with
    | move i => exact markoffHurwitzMove_zero c i
    | swap => rfl
  · rintro rfl
    simpa only [markoffHurwitzMove_zero] using MarkoffGammaStep.move (c := c) (x := 0) 0

/-- Only the origin can reach the origin in one step. -/
@[simp] theorem markoffGammaStep_zero_right : MarkoffGammaStep c x 0 ↔ x = 0 := by
  rw [← markoffGammaStep_zero_left (c := c)]
  exact ⟨MarkoffGammaStep.symm, MarkoffGammaStep.symm⟩

/-- A rotation is a transposition followed by a Vieta move. -/
theorem exists_markoffGammaStep_markoffHurwitzRotation (c : R) (i : Fin 3) (x : Fin 3 → R) :
    ∃ y, MarkoffGammaStep c x y ∧ MarkoffGammaStep c y (markoffHurwitzRotation c i x) := by
  have h : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  refine ⟨_, .swap _ _ h, ?_⟩
  apply markoffGammaStep_iff.mpr
  left
  refine ⟨i + 2, ?_⟩
  ext j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [-markoffHurwitzMove_apply_self,
      markoffHurwitzMove_apply_self_fin_three, Equiv.swap_apply_def]

/-- A set closed under the generators of Γ is closed under all rotations. -/
theorem mapsTo_markoffHurwitzRotation_of_markoffGammaStep {s : Set (Fin 3 → R)}
    (hs : ∀ x ∈ s, ∀ y, MarkoffGammaStep c x y → y ∈ s) (i : Fin 3) :
    Set.MapsTo (markoffHurwitzRotation c i) s s := by
  intro x hx
  obtain ⟨y, hy, hz⟩ := exists_markoffGammaStep_markoffHurwitzRotation c i x
  exact hs y (hs x hx y hy) _ hz

/-- Every Γ-orbit is stable under conic rotations. -/
theorem mapsTo_markoffHurwitzRotation_reflTransGen (c : R) (x : Fin 3 → R) (i : Fin 3) :
    Set.MapsTo (markoffHurwitzRotation c i) {y | ReflTransGen (MarkoffGammaStep c) x y}
      {y | ReflTransGen (MarkoffGammaStep c) x y} :=
  mapsTo_markoffHurwitzRotation_of_markoffGammaStep (fun _ hy _ h ↦ ReflTransGen.tail hy h) i

end TauCeti
