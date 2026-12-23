/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization

/-!
# Majorization of increasing tuples

For increasing tuples the dominance criterion compares the partial sums of the smallest
coordinates in the reverse direction. This form is useful when invariant factors are
ordered by increasing divisibility.
-/

public section

namespace TauCeti

variable {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] {n : ℕ}

/-- For monotone tuples, majorization is equivalent to the reversed inequalities on prefix
sums and equality of the total sums. -/
theorem majorizes_iff_prefixSum_of_monotone {x y : Fin n → M} (hx : Monotone x)
    (hy : Monotone y) :
    Majorizes x y ↔ (∀ k, prefixSum k y ≤ prefixSum k x) ∧ ∑ i, x i = ∑ i, y i := by
  have hx' : Antitone (x ∘ Fin.revPerm) := fun _ _ h ↦ hx (Fin.rev_le_rev.mpr h)
  have hy' : Antitone (y ∘ Fin.revPerm) := fun _ _ h ↦ hy (Fin.rev_le_rev.mpr h)
  rw [← majorizes_comp_perm_left_iff Fin.revPerm, ← majorizes_comp_perm_right_iff Fin.revPerm,
    majorizes_iff_prefixSum_of_antitone hx' hy']
  simp only [Function.comp_def, Fin.revPerm_apply, prefixSum_comp_rev_eq_sum_sub]
  have hsum (a : Fin n → M) : ∑ i : Fin n, a i.rev = ∑ i, a i :=
    Equiv.sum_comp Fin.revPerm a
  rw [hsum x, hsum y]
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨fun k ↦ ?_, hs⟩
    have h' := h (n - k)
    rw [hs, sub_le_sub_iff_left] at h'
    simpa only [Nat.sub_sub_eq_min, min_comm n k, prefixSum_min] using h'
  · rintro ⟨h, hs⟩
    exact ⟨fun k ↦ by rw [hs, sub_le_sub_iff_left]; exact h (n - k), hs⟩

/-- Adding two majorizations between monotone tuples preserves majorization. -/
theorem Majorizes.add_of_monotone {x y z w : Fin n → M} (hxy : Majorizes x y)
    (hzw : Majorizes z w) (hx : Monotone x) (hy : Monotone y) (hz : Monotone z) (hw : Monotone w) :
    Majorizes (x + z) (y + w) := by
  obtain ⟨h₁, hs₁⟩ := (majorizes_iff_prefixSum_of_monotone hx hy).mp hxy
  obtain ⟨h₂, hs₂⟩ := (majorizes_iff_prefixSum_of_monotone hz hw).mp hzw
  have h₃ : Monotone (x + z) := hx.add hz
  have h₄ : Monotone (y + w) := hy.add hw
  refine (majorizes_iff_prefixSum_of_monotone h₃ h₄).mpr ⟨fun k ↦ ?_, ?_⟩
  · rw [prefixSum_add, prefixSum_add]
    exact add_le_add (h₁ k) (h₂ k)
  · simp [Finset.sum_add_distrib, hs₁, hs₂]

end TauCeti
