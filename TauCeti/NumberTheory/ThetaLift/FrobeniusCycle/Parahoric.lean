/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence

/-!
# Letter matrices on the Levi and parahoric subgroups

For a Frobenius cycle and a labelling `τ : Fin k → α` of the indices, this file compares the
letter matrices `g_s` with the Levi subgroup `TauCeti.leviSubgroup τ W` and, for a linear order
`α`, the parahoric subgroup `TauCeti.parahoricSubgroup τ (maximalIdeal W)` of `τ`. For `g` in the
parahoric subgroup, `p` divides the entry `(i, j)` of `g_s` when `τ i < τ j` at an even letter
`s` and, since odd letters use the inverse transpose, when `τ j < τ i` at an odd letter `s`. For
`g` in the Levi subgroup, the entries of every `g_s` between indices of distinct labels vanish.

## Main results

* `TauCeti.FrobeniusCycle.p_dvd_letterMatrix_of_mem_parahoricSubgroup`: for `g` in the parahoric
  subgroup, `p` divides the entry `(i, j)` of `g_s` when `τ i < τ j` at an even letter `s` or
  `τ j < τ i` at an odd letter `s`.
* `TauCeti.FrobeniusCycle.p_dvd_letterMatrix_of_isDeep_of_not_isDeep`: for `g` in the two-block
  parahoric subgroup, `p` divides the entry `(i, j)` of `g_s` when `x (j, s)` is deep and
  `x (i, s)` is not.
* `TauCeti.FrobeniusCycle.letterMatrix_apply_eq_zero_of_mem_parahoricSubgroup`: the entries in
  the first result vanish when `p` is zero in the coefficient ring.
* `TauCeti.FrobeniusCycle.isUnit_letterMatrix_diag_of_mem_parahoricSubgroup`: the diagonal
  entries are units for elements of the lower Iwahori, without a characteristic assumption.
* `TauCeti.FrobeniusCycle.letterMatrix_apply_eq_zero_of_mem_leviSubgroup`: vanishing of the
  entries between distinct labels for an element of the Levi subgroup.

## References

* The formal proof whose route this follows: the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
  `New/UpperBound/ElementaryDivisors/TwistingData.lean`
  (`New.FrobeniusCycle.p_dvd_letterMatrix_of_mem_parahoric`).
-/

public section

open IsLocalRing TauCeti.GeneralLinear

namespace TauCeti.FrobeniusCycle

variable {W : Type*} [CommRing W] [IsLocalRing W] {R : Type*} [CommRing R] {N : ℕ}
  (T : FrobeniusCycle W R N) {k : ℕ} {α : Type*}

/-- For `g` in the parahoric subgroup of `τ`, `p` divides the entry `(i, j)` of the letter matrix
`g_s` if `s` is even and `τ i < τ j`, or if `s` is odd and `τ j < τ i`. -/
theorem p_dvd_letterMatrix_of_mem_parahoricSubgroup [LinearOrder α] {τ : Fin k → α}
    {g : GL (Fin k) W} (hg : g ∈ parahoricSubgroup τ (maximalIdeal W)) {s : ZMod N}
    {i j : Fin k} (h : T.isEven s = true ∧ τ i < τ j ∨ T.isEven s = false ∧ τ j < τ i) :
    (T.p : R) ∣ T.letterMatrix s g i j := by
  rcases h with ⟨hs, h⟩ | ⟨hs, h⟩
  · rw [T.letterMatrix_of_isEven hs, Matrix.map_apply]
    exact T.dvd_ι_of_mem_maximalIdeal ((mem_parahoricSubgroup τ _).mp hg i j h) s
  · rw [T.letterMatrix_of_not_isEven hs, Matrix.map_apply, Matrix.transpose_apply]
    exact T.dvd_ι_of_mem_maximalIdeal
      ((mem_parahoricSubgroup τ _).mp ((parahoricSubgroup τ _).inv_mem hg) j i h) s

/-- For `g` in the two-block parahoric subgroup, `p` divides the entry `(i, j)` of the letter matrix
`g_s` if the variable `(j, s)` is deep and `(i, s)` is not. -/
theorem p_dvd_letterMatrix_of_isDeep_of_not_isDeep {r : ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W)) {s : ZMod N} {i j : Fin k}
    (hj : T.IsDeep r (j, s)) (hi : ¬T.IsDeep r (i, s)) :
    (T.p : R) ∣ T.letterMatrix s g i j := by
  refine T.p_dvd_letterMatrix_of_mem_parahoricSubgroup hg ?_
  cases hs : T.isEven s
  · exact Or.inr ⟨rfl, (twoBlockLabel_lt_iff r j i).mpr
      ⟨by simpa [hs] using hj, by simpa [hs] using hi⟩⟩
  · exact Or.inl ⟨rfl, (twoBlockLabel_lt_iff r i j).mpr
      ⟨by simpa [hs] using hi, by simpa [hs] using hj⟩⟩

/-- When `p` vanishes in the coefficient ring, a parahoric letter matrix vanishes at entries
with `τ i < τ j` at even letters and with `τ j < τ i` at odd letters. -/
theorem letterMatrix_apply_eq_zero_of_mem_parahoricSubgroup [LinearOrder α]
    (hp : (T.p : R) = 0) {τ : Fin k → α} {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup τ (maximalIdeal W))
    {s : ZMod N} {i j : Fin k}
    (h : T.isEven s = true ∧ τ i < τ j ∨ T.isEven s = false ∧ τ j < τ i) :
    T.letterMatrix s g i j = 0 := by
  simpa only [hp, zero_dvd_iff] using
    T.p_dvd_letterMatrix_of_mem_parahoricSubgroup hg h

/-- Each diagonal entry of a letter matrix for the identity-labelled parahoric subgroup
(the lower Iwahori) is a unit, in any coefficient ring. -/
theorem isUnit_letterMatrix_diag_of_mem_parahoricSubgroup {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup id (maximalIdeal W)) (s : ZMod N) (i : Fin k) :
    IsUnit (T.letterMatrix s g i i) := by
  -- On the order-dual index, lower Iwahori membership is upper-triangular congruence.
  have hdiag {h : GL (Fin k) W} (hh : h ∈ parahoricSubgroup id (maximalIdeal W)) :
      IsUnit (h i i) := by
    have hupper : (h : GL (Fin k)ᵒᵈ W) ∈
        upperTriangularCongruenceSubgroup (Fin k)ᵒᵈ (maximalIdeal W) := by
      rwa [← parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup]
    exact isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
      (ringJacobson_eq_maximalIdeal W).ge hupper (OrderDual.toDual i)
  cases hs : T.isEven s
  · rw [T.letterMatrix_of_not_isEven hs, Matrix.map_apply, Matrix.transpose_apply]
    exact (hdiag (inv_mem hg)).map (T.ι s)
  · rw [T.letterMatrix_of_isEven hs, Matrix.map_apply]
    exact (hdiag hg).map (T.ι s)

/-- For `g` in the Levi subgroup of `τ`, the entries of every letter matrix `g_s` between
indices of distinct labels vanish. -/
theorem letterMatrix_apply_eq_zero_of_mem_leviSubgroup {τ : Fin k → α} {g : GL (Fin k) W}
    (hg : g ∈ leviSubgroup τ W) (s : ZMod N) {i j : Fin k} (h : τ i ≠ τ j) :
    T.letterMatrix s g i j = 0 := by
  cases hs : T.isEven s
  · rw [T.letterMatrix_of_not_isEven hs, Matrix.map_apply, Matrix.transpose_apply,
      (mem_leviSubgroup τ).mp ((leviSubgroup τ W).inv_mem hg) j i h.symm, map_zero]
  · rw [T.letterMatrix_of_isEven hs, Matrix.map_apply, (mem_leviSubgroup τ).mp hg i j h,
      map_zero]

end TauCeti.FrobeniusCycle
