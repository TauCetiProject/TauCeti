/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic

/-!
# Minimal representatives of the cosets `W_J w`

For a Coxeter system `cs` and a set `J` of simple generators, minimality is phrased for the left
cosets `u W_J` of the standard parabolic subgroup `W_J = cs.parabolic J`
(`CoxeterSystem.IsMinimalCosetRep J u`). The minimal elements of the right cosets `W_J w`, which
are Kostant's representatives `^J W` when `W_J` is the Weyl group of a Levi subgroup, are therefore
the `w` with `cs.IsMinimalCosetRep J w⁻¹`. This file restates that condition on `w` itself:

* `w` is no longer than any element `u w` of its coset `W_J w`
  (`CoxeterSystem.isMinimalCosetRep_inv_iff`), because length is invariant under inversion;
* equivalently, no simple reflection of `J` is a left descent of `w`
  (`CoxeterSystem.isMinimalCosetRep_inv_iff_forall_not_isLeftDescent`).

With `CoxeterSystem.existsUnique_mem_parabolic_mul` and
`CoxeterSystem.length_mul_of_forall_not_isLeftDescent`, every element factors uniquely as `u v`
with `u ∈ W_J` and `v` minimal in `W_J v`, and then `ℓ (u v) = ℓ u + ℓ v`.

The two extreme cases are recorded for every Coxeter system: for `J = ∅` the subgroup `W_J` is
trivial and every element is minimal (`CoxeterSystem.isMinimalCosetRep_empty`); for `J` the set of
all generators `W_J = W` and only `1` is minimal (`CoxeterSystem.isMinimalCosetRep_univ_iff`). For a
Weyl group these are the parabolic subgroups `P = B`, with Levi subgroup the torus, and `P = G`.

## Main results

* `CoxeterSystem.isMinimalCosetRep_inv_iff`: `w⁻¹` is minimal in `w⁻¹ W_J` exactly when
  `ℓ w ≤ ℓ (u * w)` for every `u ∈ W_J`.
* `CoxeterSystem.isMinimalCosetRep_inv_iff_forall_not_isLeftDescent`: exactly when no simple
  reflection of `J` is a left descent of `w`.
* `CoxeterSystem.isMinimalCosetRep_empty` and `CoxeterSystem.isMinimalCosetRep_univ_iff`: the cases
  `J = ∅` and `J = univ`.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.4.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 1.10.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {J : Set B}

/-- `w⁻¹` is the minimal representative of its coset `w⁻¹ W_J` exactly when no simple reflection
of `J` is a left descent of `w`. -/
theorem isMinimalCosetRep_inv_iff_forall_not_isLeftDescent {w : W} :
    cs.IsMinimalCosetRep J w⁻¹ ↔ ∀ j ∈ J, ¬ cs.IsLeftDescent w j := by
  simp only [cs.isMinimalCosetRep_iff, cs.isRightDescent_inv_iff]

/-- **Minimal elements of the cosets `W_J w`.** `w⁻¹` is the minimal representative of its coset
`w⁻¹ W_J` exactly when `w` is no longer than any element `u w` of its coset `W_J w`. -/
theorem isMinimalCosetRep_inv_iff {w : W} :
    cs.IsMinimalCosetRep J w⁻¹ ↔ ∀ u ∈ cs.parabolic J, cs.length w ≤ cs.length (u * w) := by
  rw [isMinimalCosetRep_inv_iff_forall_not_isLeftDescent]
  refine ⟨fun h u hu ↦ ?_, fun h j hj hdesc ↦ ?_⟩
  · rw [cs.length_mul_of_forall_not_isLeftDescent hu h]
    exact Nat.le_add_left _ _
  · have := h _ (cs.simple_mem_parabolic hj)
    have := cs.isLeftDescent_iff.mp hdesc
    omega

/-- **No generators**: the standard parabolic subgroup of `∅` is trivial, so every element is the
minimal representative of its coset. -/
theorem isMinimalCosetRep_empty (w : W) : cs.IsMinimalCosetRep ∅ w :=
  cs.isMinimalCosetRep_iff.mpr fun _ h ↦ (Set.notMem_empty _ h).elim

/-- **All generators**: the standard parabolic subgroup of `Set.univ` is `W`, so the identity is
the only minimal coset representative. -/
theorem isMinimalCosetRep_univ_iff {w : W} : cs.IsMinimalCosetRep Set.univ w ↔ w = 1 := by
  refine ⟨fun h ↦ by_contra fun hw ↦ ?_, fun h ↦ h ▸ cs.isMinimalCosetRep_one _⟩
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
  exact cs.isMinimalCosetRep_iff.mp h i (Set.mem_univ i) hi

/-- **The lengths of the minimal elements of the cosets `W_J w` have no gaps.** Below the length
of any such minimal element, every length is the length of another one, obtained by deleting
right descents (`CoxeterSystem.IsMinimalCosetRep.simple_mul_of_isLeftDescent`). -/
theorem exists_isMinimalCosetRep_inv_length_eq_of_le {w : W} (hw : cs.IsMinimalCosetRep J w⁻¹)
    {k : ℕ} (hk : k ≤ cs.length w) : ∃ v, cs.IsMinimalCosetRep J v⁻¹ ∧ cs.length v = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing w with
  | zero => exact ⟨w, hw, hd⟩
  | succ d ih =>
    have hne : w ≠ 1 := by
      rintro rfl
      simp at hd
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
    have hmin : cs.IsMinimalCosetRep J (w * cs.simple i)⁻¹ := by
      rw [mul_inv_rev, cs.inv_simple]
      exact hw.simple_mul_of_isLeftDescent cs (cs.isLeftDescent_inv_iff.mpr hi)
    have h := cs.isRightDescent_iff.mp hi
    exact ih hmin (by omega) (by omega)

end CoxeterSystem
