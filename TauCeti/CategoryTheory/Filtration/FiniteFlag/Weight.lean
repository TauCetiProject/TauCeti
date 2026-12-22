/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Multiplicity

/-!
# Detecting individual flag multiplicities

An additive invariant vanishing on the other labels measures one multiplicity, with
weight its value at the chosen representative. For example, a Hom length additive
on the filtered category can measure a multiplicity even over a nonsplit base.
In a torsion-free target, one nonzero weight suffices to determine that entry, without independence
of all the classes and without a smallness hypothesis.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {P : ObjectProperty C} {X Y : C} {n m : ℕ}
  {ι : Type*} {Θ : ι → C}

variable {A : Type*} [AddCommGroup A]

namespace FiniteFlag.IsLabeling

/-- A test supported at a single label measures its count in any labeled flag. -/
theorem obj_eq_nsmul {F : FiniteFlag E P X n} {l : Fin n → ι} (hl : F.IsLabeling Θ l)
    (a : ExactK0.AdditiveInvariant E A) (i : ι) (h₀ : ∀ j, j ≠ i → a.obj (Θ j) = 0) :
    a.obj X = (∑ k, Finsupp.single (l k) 1 : ι →₀ ℕ) i • a.obj (Θ i) := by
  classical
  have he : (fun j ↦ a.obj (Θ j)) = Pi.single i (a.obj (Θ i)) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · rw [Pi.single_eq_of_ne hj, h₀ j hj]
  rw [hl.obj_eq_linearCombination a, he, Finsupp.linearCombination_single_index]

end FiniteFlag.IsLabeling

namespace hasFiniteFlag

/-- The weighted formula for a filtered object, valid also for a zero weight. -/
theorem obj_eq_nsmul_multiplicities
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (a : ExactK0.AdditiveInvariant E A) (i : ι) (h₀ : ∀ j, j ≠ i → a.obj (Θ j) = 0) :
    a.obj X = hX.multiplicities i • a.obj (Θ i) := by
  obtain ⟨_, _, _, hl, he⟩ := hX.exists_labeling_multiplicities
  rw [he]
  exact hl.obj_eq_nsmul a i h₀

variable [IsAddTorsionFree A]

/-- A nonzero diagonal entry makes the weighted equation a test for a specified
multiplicity. The weight need not be invertible. -/
theorem multiplicities_apply_eq_iff
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (a : ExactK0.AdditiveInvariant E A) (i : ι) (h₀ : ∀ j, j ≠ i → a.obj (Θ j) = 0)
    (hi : a.obj (Θ i) ≠ 0) (k : ℕ) :
    hX.multiplicities i = k ↔ a.obj X = k • a.obj (Θ i) := by
  rw [hX.obj_eq_nsmul_multiplicities a i h₀, IsAddTorsionFree.nsmul_left_inj hi]

/-- A nonzero weight at one label ensures the count of that label is independent
of both the flag and the labeling, even if the remaining counts are ambiguous. -/
theorem multiplicities_apply_eq_of_weight
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (a : ExactK0.AdditiveInvariant E A) (i : ι) (h₀ : ∀ j, j ≠ i → a.obj (Θ j) = 0)
    (hi : a.obj (Θ i) ≠ 0) {F : FiniteFlag E P X n} {l : Fin n → ι}
    (hl : F.IsLabeling Θ l) :
    hX.multiplicities i = (∑ k, Finsupp.single (l k) 1 : ι →₀ ℕ) i := by
  rw [hX.multiplicities_apply_eq_iff a i h₀ hi]
  exact hl.obj_eq_nsmul a i h₀

/-- The test sees the chosen factor precisely when its multiplicity is positive. -/
theorem multiplicities_pos_iff
    (hX : E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X)
    (a : ExactK0.AdditiveInvariant E A) (i : ι) (h₀ : ∀ j, j ≠ i → a.obj (Θ j) = 0)
    (hi : a.obj (Θ i) ≠ 0) :
    0 < hX.multiplicities i ↔ a.obj X ≠ 0 := by
  simp [Nat.pos_iff_ne_zero, hX.multiplicities_apply_eq_iff a i h₀ hi]

end hasFiniteFlag

end TauCeti.ExactStructure
