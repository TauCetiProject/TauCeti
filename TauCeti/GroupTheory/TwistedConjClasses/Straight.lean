/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Straight
public import TauCeti.GroupTheory.TwistedConjClasses

/-!
# Straight twisted conjugacy classes

Let `τ` be an endomorphism of a group `G` and `ℓ : G → ℕ` a function, thought of as a length. A
`τ`-twisted conjugacy class is **straight** when it contains a `τ`-straight element
(`MonoidHom.IsStraight`). If `ℓ` is subadditive and `τ` does not increase it, the straight elements
of such a class are its elements of minimal length. So straightness of a class can be tested on any
one element of minimal length.

## Main definitions

* `MonoidHom.TwistedConjClasses.IsStraight`: the straight twisted conjugacy classes.

## Main results

* `MonoidHom.TwistedConjClasses.isStraight_mk_iff_of_forall_length_le`: if `ℓ` is subadditive and
  `τ` does not increase it, the class of an element of minimal length is straight exactly when that
  element is.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §§2.4 and 3.2.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G] {τ : G →* G} {ℓ : G → ℕ} {w : G}

namespace TwistedConjClasses

/-- A twisted conjugacy class is **straight** when it contains a straight element. -/
def IsStraight (ℓ : G → ℕ) (c : τ.TwistedConjClasses) : Prop :=
  ∃ w, mk τ w = c ∧ τ.IsStraight ℓ w

variable {c : τ.TwistedConjClasses}

/-- A class is straight when it is the class of a straight element. -/
theorem isStraight_iff : c.IsStraight ℓ ↔ ∃ w, mk τ w = c ∧ τ.IsStraight ℓ w :=
  Iff.rfl

/-- The class of a straight element is straight. -/
theorem _root_.MonoidHom.IsStraight.mk (hw : τ.IsStraight ℓ w) :
    (TwistedConjClasses.mk τ w).IsStraight ℓ :=
  ⟨w, rfl, hw⟩

/-- **Straightness of a class can be tested on an element of minimal length.** -/
theorem isStraight_mk_iff_of_forall_length_le (hmul : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hτ : ∀ x, ℓ (τ x) ≤ ℓ x) (hw : ∀ g, ℓ w ≤ ℓ (g * w * (τ g)⁻¹)) :
    (mk τ w).IsStraight ℓ ↔ τ.IsStraight ℓ w := by
  refine ⟨fun ⟨v, hvw, hv⟩ ↦ ?_, IsStraight.mk⟩
  have hle : ℓ w ≤ ℓ v := by
    obtain ⟨g, rfl⟩ := mk_eq_mk_iff.mp hvw
    exact hw g
  obtain ⟨g, rfl⟩ := mk_eq_mk_iff.mp hvw.symm
  exact hv.of_length_le hmul hτ hle

end TwistedConjClasses

end MonoidHom
