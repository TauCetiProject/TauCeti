/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Support.Disjoint
import Mathlib.Order.SuccPred.Nat
import TauCeti.Algebra.Group.Action.List
import TauCeti.GroupTheory.Perm.AdjacentSwap.Sort
import TauCeti.Logic.Equiv.Basic

/-!
# Exchanging neighbours in a linear extension

A linear extension of a finite poset `P` with `n` elements lists the elements of `P` so that smaller
elements come first (`TauCeti.LinExt P n`). This file defines the operator `τ_i` on linear
extensions, which exchanges the elements in the positions `i` and `i + 1` when they are incomparable
and does nothing otherwise (`TauCeti.LinExt.tau`).

Each `τ_i` is an involution, and `τ_i`, `τ_j` commute when `|i - j| > 1`. The operators
`τ_i τ_(i+1) τ_i` and `τ_(i+1) τ_i τ_(i+1)` differ in general. Any two linear extensions of `P` are
related by a word in the `τ_i`. Schützenberger's promotion and evacuation of linear extensions are
such words.

The operators are defined for a preorder `P`, where a linear extension only has to respect the
strict order; there `τ_i` exchanges the two elements unless the first is strictly smaller. In a
partial order this is the condition that they are incomparable
(`TauCeti.LinExt.incompRel_iff_not_lt`).

## Main definitions

* `TauCeti.LinExt.tau w i`: the operator `τ_i` applied to the linear extension `w`.
* `TauCeti.LinExt.tauPerm P n i`: the operator `τ_i` as a permutation of the linear extensions.

## Main results

* `TauCeti.LinExt.tau_tau`: `τ_i` is an involution.
* `TauCeti.LinExt.tau_comm`: `τ_i` and `τ_j` commute for `i + 1 < j`.
* `TauCeti.LinExt.exists_foldl_tau_eq`: any two linear extensions are related by a word in
  the `τ_i`.
* `TauCeti.LinExt.symm_val_tau_lt_iff_of_ne`: `τ_i` keeps the set of the first `j` elements, except
  possibly for `j = i + 1`.
* `OrderIso.linExtCongr_tau`: order isomorphisms commute with `τ_i`.
* `TauCeti.LinExt.dualEquiv_tau`: reversing the words turns `τ_i` into `τ_(n-2-i)` for the opposite
  order.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.20.
* R. P. Stanley, *Promotion and evacuation*, Electron. J. Combin. 16(2) (2009), #R9, §2.
* The operators and the proofs that they preserve linear extensions, are involutions and commute
  are adapted from AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0),
  `EnumerativeCombinatorics/Poset/Promotion/TauOperator.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `EnumerativeCombinatorics.tauSwap`,
  `EnumerativeCombinatorics.tauAct`,
  `EnumerativeCombinatorics.exists_tauSwap_labelFn_eq_aux`,
  `EnumerativeCombinatorics.tauSwap_tauSwap`, `EnumerativeCombinatorics.tauSwap_comm` and
  `EnumerativeCombinatorics.tauPerm`, stated there for label functions `P → ℕ`. The effect of
  reversing the words is `EnumerativeCombinatorics.tauSwap_dualLabel` of
  `EnumerativeCombinatorics/Poset/Promotion/EvacuationWord.lean` in the same project.
-/

public section

namespace TauCeti

open Equiv

namespace LinExt

variable {P : Type*} [Preorder P] {n : ℕ}

open Classical in
/-- The operator `τ_i` on linear extensions: it exchanges the elements in the positions `i` and
`i + 1`, unless the first is smaller than the second. In a partial order it exchanges them exactly
when they are incomparable, by `TauCeti.LinExt.incompRel_iff_not_lt`. For `n ≤ i + 1`, where there
is no position `i + 1`, it is the identity. -/
noncomputable def tau (w : LinExt P n) (i : ℕ) : LinExt P n :=
  if h : ∃ hi : i + 1 < n, ¬ w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩ then
    ⟨(swap ⟨i, by have := h.1; omega⟩ ⟨i + 1, h.1⟩).trans w.val, fun x y hxy => by
      obtain ⟨hi, hlt⟩ := h
      simp only [symm_trans_apply, symm_swap]
      refine swap_apply_lt_swap_apply (by simp) (w.property hxy) ?_
      rintro ⟨hx, hy⟩
      rw [← hx, ← hy, apply_symm_apply, apply_symm_apply] at hlt
      exact hlt hxy⟩
  else w

/-- `τ_i` exchanges the elements in the positions `i` and `i + 1` when the first is not smaller. -/
theorem val_tau_of_not_lt (w : LinExt P n) {i : ℕ} (hi : i + 1 < n)
    (h : ¬ w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩) :
    (w.tau i).val = (swap ⟨i, by omega⟩ ⟨i + 1, hi⟩).trans w.val := by
  rw [tau, dite_eq_left ⟨hi, h⟩]

/-- `τ_i` fixes a linear extension in which the element in position `i` is smaller than the one in
position `i + 1`. -/
theorem tau_of_lt (w : LinExt P n) {i : ℕ} (hi : i + 1 < n)
    (h : w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩) : w.tau i = w := by
  rw [tau, dite_eq_right fun h' => h'.2 h]

/-- `τ_i` is the identity when there is no position `i + 1`. -/
@[simp]
theorem tau_of_le (w : LinExt P n) {i : ℕ} (hi : n ≤ i + 1) : w.tau i = w := by
  rw [tau, dite_eq_right fun h' => absurd h'.1 (by omega)]

/-- `τ_i` fixes a linear extension exactly when the element in position `i` is smaller than the one
in position `i + 1`. -/
theorem tau_eq_self_iff (w : LinExt P n) {i : ℕ} (hi : i + 1 < n) :
    w.tau i = w ↔ w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩ := by
  refine ⟨fun h => by_contra fun hlt => ?_, w.tau_of_lt hi⟩
  have := congr(($h).val ⟨i, by omega⟩)
  simp [w.val_tau_of_not_lt hi hlt] at this

/-- `τ_i` does not move the elements in positions other than `i` and `i + 1`. -/
theorem val_tau_apply_of_ne (w : LinExt P n) {i : ℕ} {a : Fin n} (h : (a : ℕ) ≠ i)
    (h' : (a : ℕ) ≠ i + 1) : (w.tau i).val a = w.val a := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · by_cases hlt : w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩
    · rw [w.tau_of_lt hi hlt]
    · rw [w.val_tau_of_not_lt hi hlt, trans_apply, swap_apply_of_ne_of_ne] <;>
        simpa [Fin.ext_iff]
  · rw [w.tau_of_le hi]

/-- A word in the `τ_i` does not move the element in a position that none of its letters moves. -/
theorem val_foldl_tau_apply_of_forall_ne (w : LinExt P n) {l : List ℕ} {a : Fin n}
    (h : ∀ i ∈ l, (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1) : (l.foldl tau w).val a = w.val a :=
  List.foldlRecOn l tau (motive := fun v => v.val a = w.val a) rfl fun v hv i hi =>
    (v.val_tau_apply_of_ne (h i hi).1 (h i hi).2).trans hv

/-- For `j ≠ i + 1`, `τ_i` does not change the set of the first `j` elements of a linear
extension. -/
theorem symm_val_tau_lt_iff_of_ne (w : LinExt P n) {i j : ℕ} (hj : j ≠ i + 1) (x : P) :
    ((w.tau i).val.symm x : ℕ) < j ↔ (w.val.symm x : ℕ) < j := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · by_cases hlt : w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩
    · rw [w.tau_of_lt hi hlt]
    · rw [w.val_tau_of_not_lt hi hlt, symm_trans_apply, symm_swap, swap_apply_def]
      split_ifs with h₁ h₂
      · simp only [h₁]
        omega
      · simp only [h₂]
        omega
      · rfl
  · rw [w.tau_of_le hi]

/-- `τ_i` is an involution. -/
@[simp]
theorem tau_tau (w : LinExt P n) (i : ℕ) : (w.tau i).tau i = w := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · by_cases hlt : w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩
    · rw [w.tau_of_lt hi hlt, w.tau_of_lt hi hlt]
    · have h := w.val_tau_of_not_lt hi hlt
      apply Subtype.ext
      rw [val_tau_of_not_lt _ hi, h, ← trans_assoc, swap_swap, refl_trans]
      -- the first of the exchanged elements is not smaller, as it came later in `w`
      intro h'
      simp only [h, trans_apply, swap_apply_left, swap_apply_right] at h'
      exact absurd (w.lt_of_apply_lt h') (by simp [Fin.lt_def])
  · rw [w.tau_of_le hi, w.tau_of_le hi]

/-- `τ_i` and `τ_j` commute when `i + 1 < j`. -/
theorem tau_comm (w : LinExt P n) {i j : ℕ} (hij : i + 1 < j) :
    (w.tau i).tau j = (w.tau j).tau i := by
  rcases lt_or_ge (j + 1) n with hj | hj
  swap
  · rw [tau_of_le _ hj, tau_of_le _ hj]
  have hi : i + 1 < n := by omega
  -- neither operator changes the condition under which the other one exchanges two elements
  have hi₁ : (w.tau j).val ⟨i, by omega⟩ = w.val ⟨i, by omega⟩ :=
    w.val_tau_apply_of_ne (by simp; omega) (by simp; omega)
  have hi₂ : (w.tau j).val ⟨i + 1, hi⟩ = w.val ⟨i + 1, hi⟩ :=
    w.val_tau_apply_of_ne (by simp; omega) (by simp; omega)
  have hj₁ : (w.tau i).val ⟨j, by omega⟩ = w.val ⟨j, by omega⟩ :=
    w.val_tau_apply_of_ne (by simp; omega) (by simp; omega)
  have hj₂ : (w.tau i).val ⟨j + 1, hj⟩ = w.val ⟨j + 1, hj⟩ :=
    w.val_tau_apply_of_ne (by simp; omega) (by simp; omega)
  by_cases hwi : w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩
  · rw [w.tau_of_lt hi hwi, tau_of_lt _ hi (by rwa [hi₁, hi₂])]
  by_cases hwj : w.val ⟨j, by omega⟩ < w.val ⟨j + 1, hj⟩
  · rw [w.tau_of_lt hj hwj, tau_of_lt _ hj (by rwa [hj₁, hj₂])]
  have hswap := (Perm.disjoint_swap_swap (x := (⟨i, by omega⟩ : Fin n)) (y := ⟨i + 1, hi⟩)
    (z := ⟨j, by omega⟩) (t := ⟨j + 1, hj⟩) (by simp; omega)).commute.eq
  have hwi' : ¬ (w.tau j).val ⟨i, by omega⟩ < (w.tau j).val ⟨i + 1, hi⟩ := by rwa [hi₁, hi₂]
  have hwj' : ¬ (w.tau i).val ⟨j, by omega⟩ < (w.tau i).val ⟨j + 1, hj⟩ := by rwa [hj₁, hj₂]
  apply Subtype.ext
  simp only [val_tau_of_not_lt _ hj hwj', val_tau_of_not_lt _ hi hwi', w.val_tau_of_not_lt hi hwi,
    w.val_tau_of_not_lt hj hwj, ← trans_assoc, ← Perm.mul_def, hswap]

/-- The operators `τ_i` commute with the change of the number of letters to an equal one. -/
@[simp]
theorem tau_cast {m : ℕ} (w : LinExt P m) (h : m = n) (i : ℕ) :
    (w.cast h).tau i = (w.tau i).cast h := by
  subst h
  simp

/-- The operator `τ_i` as a permutation of the linear extensions of `P`. -/
noncomputable def tauPerm (P : Type*) [Preorder P] (n i : ℕ) : Perm (LinExt P n) :=
  Function.Involutive.toPerm (fun w => w.tau i) fun w => w.tau_tau i

@[simp]
theorem tauPerm_apply (i : ℕ) (w : LinExt P n) : tauPerm P n i w = w.tau i :=
  (rfl)

/-- The permutation `τ_i` is the identity when there is no position `i + 1`. -/
@[simp]
theorem tauPerm_of_le {i : ℕ} (hi : n ≤ i + 1) : tauPerm P n i = 1 := by
  ext1 w
  simp [hi]

@[simp]
theorem tauPerm_mul_self (i : ℕ) : tauPerm P n i * tauPerm P n i = 1 := by
  ext1 w
  simp

@[simp]
theorem tauPerm_inv (i : ℕ) : (tauPerm P n i)⁻¹ = tauPerm P n i :=
  inv_eq_of_mul_eq_one_left (tauPerm_mul_self i)

@[simp]
theorem tauPerm_symm (i : ℕ) : (tauPerm P n i).symm = tauPerm P n i := by
  rw [← Perm.inv_def, tauPerm_inv]

/-- The permutations `τ_i` and `τ_j` commute when `i + 1 < j`. -/
theorem commute_tauPerm {i j : ℕ} (hij : i + 1 < j) : Commute (tauPerm P n i) (tauPerm P n j) := by
  ext1 w
  simp [w.tau_comm hij]

/-- Applying the operators `τ_i` for the letters `i` of a word from left to right is the inverse of
the product of the permutations `τ_i`, as the product applies its last factor first. -/
theorem foldl_tau (w : LinExt P n) (l : List ℕ) :
    l.foldl tau w = ((l.map (tauPerm P n)).prod)⁻¹ w := by
  simpa [List.foldl_map] using ((l.map (tauPerm P n)).inv_prod_smul w).symm

/-- Reversing the words turns `τ_i` into the operator `τ_(n-2-i)` for the opposite order. -/
theorem dualEquiv_tau (w : LinExt P n) {i : ℕ} (hi : i + 1 < n) :
    dualEquiv P n (w.tau i) = (dualEquiv P n w).tau (n - 2 - i) := by
  have hi' : n - 2 - i + 1 < n := by omega
  have h₁ : (⟨n - 2 - i, by omega⟩ : Fin n) = Fin.rev ⟨i + 1, hi⟩ := by
    simp only [Fin.ext_iff, Fin.val_rev]; omega
  have h₂ : (⟨n - 2 - i + 1, hi'⟩ : Fin n) = Fin.rev ⟨i, by omega⟩ := by
    simp only [Fin.ext_iff, Fin.val_rev]; omega
  by_cases hlt : w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩
  · rw [w.tau_of_lt hi hlt, tau_of_lt _ hi' (by simpa [h₁, h₂] using hlt)]
  · have hlt' : ¬ (dualEquiv P n w).val ⟨n - 2 - i, by omega⟩ <
        (dualEquiv P n w).val ⟨n - 2 - i + 1, hi'⟩ := by simpa [h₁, h₂] using hlt
    refine Subtype.ext (Equiv.ext fun a => ?_)
    obtain ⟨a, rfl⟩ := Fin.rev_surjective a
    simp [w.val_tau_of_not_lt hi hlt, val_tau_of_not_lt _ hi' hlt', h₁, h₂,
      Fin.rev_injective.swap_apply, swap_comm]

/-- **Any two linear extensions are related by a word in the `τ_i`**, whose letters are applied from
left to right. -/
theorem exists_foldl_tau_eq (w v : LinExt P n) : ∃ l : List ℕ, l.foldl tau w = v := by
  -- sort the word of positions in `v` of the elements listed by `w`
  obtain ⟨σ, ⟨l, hl⟩, hσ⟩ := exists_monotone_of_covBy_swap (v.val.symm ∘ w.val)
    (fun σ => ∃ l : List ℕ, (l.foldl tau w).val = σ.trans w.val)
    ⟨1, [], by simp [Perm.one_def]⟩ <| by
    rintro σ ⟨i, hi'⟩ ⟨j, hj⟩ hij hlt ⟨l, hl⟩
    obtain rfl : i + 1 = j := by simpa using hij
    -- the two elements are out of order in `v`, so `τ_i` exchanges them
    have hnlt : ¬ (l.foldl tau w).val ⟨i, hi'⟩ < (l.foldl tau w).val ⟨i + 1, hj⟩ := by
      rw [hl]
      exact fun h => hlt.not_gt (by simpa using v.property h)
    refine ⟨l ++ [i], ?_⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, val_tau_of_not_lt _ hj hnlt, hl,
      Perm.mul_def, trans_assoc]
  have h1 : (w.val.trans v.val.symm : Perm (Fin n)) * σ = 1 :=
    (Perm.monotone_iff _).1 (by simpa only [Perm.coe_mul, coe_trans] using hσ)
  refine ⟨l, Subtype.ext (hl.trans (Equiv.ext fun a => ?_))⟩
  simpa [symm_apply_eq] using congr($h1 a)

end LinExt

end TauCeti

namespace OrderIso

open TauCeti

variable {P Q : Type*} [Preorder P] [Preorder Q] {n : ℕ}

/-- The operators `τ_i` are natural: an order isomorphism carries those of `P` to those of `Q`. -/
@[simp]
theorem linExtCongr_tau (e : P ≃o Q) (w : LinExt P n) (i : ℕ) :
    e.linExtCongr n (w.tau i) = (e.linExtCongr n w).tau i := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · by_cases hlt : w.val ⟨i, by omega⟩ < w.val ⟨i + 1, hi⟩
    · rw [w.tau_of_lt hi hlt, LinExt.tau_of_lt _ hi (by simpa using hlt)]
    · refine Subtype.ext (Equiv.ext fun a => ?_)
      have hlt' : ¬ (e.linExtCongr n w).val ⟨i, by omega⟩ <
          (e.linExtCongr n w).val ⟨i + 1, hi⟩ := by simpa using hlt
      simp [w.val_tau_of_not_lt hi hlt, LinExt.val_tau_of_not_lt _ hi hlt']
  · simp [hi]

/-- An order isomorphism commutes with every word in the operators `τ_i`. -/
@[simp]
theorem linExtCongr_foldl_tau (e : P ≃o Q) (w : LinExt P n) (l : List ℕ) :
    e.linExtCongr n (l.foldl LinExt.tau w) = l.foldl LinExt.tau (e.linExtCongr n w) :=
  (List.foldl_hom _ fun w i => (e.linExtCongr_tau w i).symm).symm

end OrderIso
