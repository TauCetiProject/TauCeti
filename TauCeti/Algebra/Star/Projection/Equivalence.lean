/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Projection.Unitary

/-!
# Unitary equivalence of star projections

Projection unitary equivalence (`TauCeti.IsUnitarilyEquivalent`) on `[Monoid S] [StarMul S]`:
* `TauCeti.IsUnitarilyEquivalent`: `p` and `q` are star projections conjugated by a unitary.
* `TauCeti.IsUnitarilyEquivalent.refl`, `.symm`, `.trans`, `.map`, `isUnitarilyEquivalent_iff`,
  `isUnitarilyEquivalent_self_iff`, `isUnitarilyEquivalent_comm`, and
  `IsStarProjection.isUnitarilyEquivalent_conj`: equivalence properties, functoriality, and
  conjugation.
-/

public section

namespace TauCeti
section IsUnitarilyEquivalent
variable {S : Type*} [Monoid S] [StarMul S] {p q r : S}

/-- Two elements are unitarily equivalent projections when both are star projections and some
unitary `u : unitary S` satisfies `(u : S) * p * star (u : S) = q`. -/
def IsUnitarilyEquivalent (p q : S) : Prop :=
  IsStarProjection p ∧ IsStarProjection q ∧ ∃ u : unitary S, (u : S) * p * star (u : S) = q

namespace IsUnitarilyEquivalent
/-- The left element of a unitary equivalence is a star projection. -/
theorem isStarProjection_left (h : IsUnitarilyEquivalent p q) : IsStarProjection p := h.1
/-- The right element of a unitary equivalence is a star projection. -/
theorem isStarProjection_right (h : IsUnitarilyEquivalent p q) : IsStarProjection q := h.2.1
/-- Extract a unitary conjugating `p` to `q`. -/
theorem exists_unitary (h : IsUnitarilyEquivalent p q) :
    ∃ u : unitary S, (u : S) * p * star (u : S) = q := h.2.2
/-- Every star projection is unitarily equivalent to itself. -/
protected theorem refl (hp : IsStarProjection p) : IsUnitarilyEquivalent p p := ⟨hp, hp, 1, by simp⟩
/-- Unitary equivalence of star projections is symmetric. -/
protected theorem symm (h : IsUnitarilyEquivalent p q) : IsUnitarilyEquivalent q p :=
  let ⟨hp, hq, u, hu⟩ := h
  ⟨hq, hp, star u, by
    rw [← hu, Unitary.coe_star, star_star, mul_assoc (star (u : S)), mul_assoc ((u : S) * p),
      Unitary.coe_star_mul_self, mul_one, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]⟩
/-- Unitary equivalence of star projections is transitive. -/
protected theorem trans (h₁ : IsUnitarilyEquivalent p q) (h₂ : IsUnitarilyEquivalent q r) :
    IsUnitarilyEquivalent p r :=
  let ⟨hp, _, u, hu⟩ := h₁; let ⟨_, hr, v, hv⟩ := h₂
  ⟨hp, hr, v * u, by
    rw [Submonoid.coe_mul, star_mul, mul_assoc (v : S) (u : S) p,
      ← mul_assoc ((v : S) * ((u : S) * p)), mul_assoc (v : S) ((u : S) * p), hu, hv]⟩
/-- Unitary equivalence of star projections is preserved by unital star-monoid homomorphisms. -/
protected theorem map {T F : Type*} [Monoid T] [StarMul T] [FunLike F S T]
    [MonoidHomClass F S T] [StarHomClass F S T] (h : IsUnitarilyEquivalent p q) (f : F) :
    IsUnitarilyEquivalent (f p) (f q) :=
  let ⟨hp, hq, u, hu⟩ := h
  ⟨hp.map f, hq.map f, ⟨f u, Unitary.map_mem f u.prop⟩, by
    simpa only [← map_star, ← map_mul] using congrArg f hu⟩
end IsUnitarilyEquivalent

/-- The witness criterion for unitary equivalence of a star projection. -/
theorem isUnitarilyEquivalent_iff (hp : IsStarProjection p) :
    IsUnitarilyEquivalent p q ↔ ∃ u : unitary S, (u : S) * p * star (u : S) = q :=
  ⟨IsUnitarilyEquivalent.exists_unitary, fun ⟨u, hu⟩ => ⟨hp, hu ▸ hp.conj_unitary u, u, hu⟩⟩
/-- An element is unitarily equivalent to itself as a star projection iff it is a star
projection. -/
@[simp] theorem isUnitarilyEquivalent_self_iff : IsUnitarilyEquivalent p p ↔ IsStarProjection p :=
  ⟨IsUnitarilyEquivalent.isStarProjection_left, IsUnitarilyEquivalent.refl⟩
/-- Reversing the two elements preserves unitary equivalence of star projections. -/
theorem isUnitarilyEquivalent_comm : IsUnitarilyEquivalent p q ↔ IsUnitarilyEquivalent q p :=
  ⟨IsUnitarilyEquivalent.symm, IsUnitarilyEquivalent.symm⟩
/-- A star projection `p` is unitarily equivalent to `(u : S) * p * star (u : S)` for any unitary
`u`. -/
theorem _root_.IsStarProjection.isUnitarilyEquivalent_conj (hp : IsStarProjection p)
    (u : unitary S) : IsUnitarilyEquivalent p ((u : S) * p * star (u : S)) :=
  ⟨hp, hp.conj_unitary u, u, rfl⟩
end IsUnitarilyEquivalent
end TauCeti
