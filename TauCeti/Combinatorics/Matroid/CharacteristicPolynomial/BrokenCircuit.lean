/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.BrokenCircuit
public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Tutte
import TauCeti.Combinatorics.Matroid.Minor.Finite
import TauCeti.Combinatorics.Matroid.Minor.Rank
import TauCeti.Combinatorics.Matroid.Rank.ENat

/-!
# Whitney's broken circuit theorem

Let `M` be a finite matroid of rank `r` on a linearly ordered type. Whitney's broken circuit
theorem (`Matroid.characteristicPolynomial_eq_sum_noBrokenCircuit`) expands the characteristic
polynomial over the subsets of the ground set that contain no broken circuit:
`χ_M(q) = ∑_S (-1)^|S| q^(r - |S|)`. Such sets are independent, so `|S| ≤ r` and the exponent
does not truncate. Comparing coefficients
(`Matroid.neg_one_pow_mul_coeff_characteristicPolynomial`), for `i ≤ r`, `(-1)^i` times the
coefficient of `q^(r - i)` in `χ_M` is the number of `i`-element sets without a broken circuit. In
particular this coefficient is zero or has the sign `(-1)^i`. If `M` has a loop, the empty set is a
broken circuit and both sides vanish.

The proof is by induction on the size of the ground set, splitting at its smallest element `e`. If
`e` is a loop, both sides vanish. Suppose that `e` is not a loop. Then a set without `e` contains no
broken circuit of `M` exactly when it contains none of `M ＼ {e}`, and for `e ∉ T` the set
`insert e T` contains no broken circuit of `M` exactly when `T` contains none of `M ／ {e}`
(`Matroid.noBrokenCircuit_delete_iff`, `Matroid.noBrokenCircuit_contract_iff`). By induction the
sets containing `e` contribute `-χ_(M ／ {e})`. The sets without `e` contribute `χ_(M ＼ {e})` if
`e` is not a coloop, and `q * χ_(M ＼ {e})` if it is, since deleting a coloop lowers the rank by
one. The sum is `χ_M` by the deletion–contraction recursion in the first case, and by
`χ_M = (q - 1) * χ_(M ／ {e})` and `M ＼ {e} = M ／ {e}` in the second.

## References

* H. Whitney, *A logical expansion in mathematics*, Bull. Amer. Math. Soc. 38 (1932), 572–579.
* R. P. Stanley, *An introduction to hyperplane arrangements*, Theorem 4.12.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} [LinearOrder α] (M : Matroid α) [M.Finite]

/-- A finite set inside the ground set without a broken circuit has at most `r(E)` elements,
since it is independent. -/
private lemma card_le_toNat_eRank_of_noBrokenCircuit {N : Matroid α} [N.Finite] {S : Finset α}
    (hS : N.NoBrokenCircuit S) (hSE : (S : Set α) ⊆ N.E) : #S ≤ N.eRank.toNat :=
  (N.indep_iff_toNat_eRk_eq_card S).1 (hS.indep hSE) ▸ N.toNat_eRk_le_toNat_eRank S

open scoped Classical in
/-- The inductive step of Whitney's theorem: the theorem for the deletion and the contraction of
the smallest element `e` of the ground set, which is not a loop, gives it for `M`. -/
private lemma characteristicPolynomial_eq_sum_noBrokenCircuit_of_minors {e : α} (he : M.IsNonloop e)
    (hmin : e ∈ lowerBounds M.E)
    (hdel : (M ＼ {e}).characteristicPolynomial =
      ∑ S ∈ (M ＼ {e}).ground_finite.toFinset.powerset.filter
        (fun S : Finset α ↦ (M ＼ {e}).NoBrokenCircuit ↑S),
        (-1) ^ #S * X ^ ((M ＼ {e}).eRank.toNat - #S))
    (hcon : (M ／ {e}).characteristicPolynomial =
      ∑ S ∈ (M ／ {e}).ground_finite.toFinset.powerset.filter
        (fun S : Finset α ↦ (M ／ {e}).NoBrokenCircuit ↑S),
        (-1) ^ #S * X ^ ((M ／ {e}).eRank.toNat - #S)) :
    M.characteristicPolynomial =
      ∑ S ∈ M.ground_finite.toFinset.powerset.filter
        (fun S : Finset α ↦ M.NoBrokenCircuit ↑S),
        (-1) ^ #S * X ^ (M.eRank.toNat - #S) := by
  set s := M.ground_finite.toFinset.erase e with hs
  have hr := he.toNat_eRank
  rw [toFinset_ground_deleteElem, sum_filter] at hdel
  rw [toFinset_ground_contractElem, sum_filter] at hcon
  -- Split the sum according to whether a set contains `e`.
  rw [sum_filter, ← insert_erase (M.ground_finite.mem_toFinset.2 he.mem_ground), ← hs,
    sum_powerset_insert (notMem_erase e _)]
  -- The sets containing `e` contribute `-χ_(M ／ {e})`.
  have hins : ∑ T ∈ s.powerset, (if M.NoBrokenCircuit ↑(insert e T) then
      (-1) ^ #(insert e T) * X ^ (M.eRank.toNat - #(insert e T)) else 0 : ℤ[X]) =
      -(M ／ {e}).characteristicPolynomial := by
    rw [hcon, ← sum_neg_distrib]
    refine sum_congr rfl fun T hT ↦ ?_
    have heT : e ∉ T := fun h ↦ by simpa [hs] using mem_powerset.1 hT h
    rw [coe_insert, ← noBrokenCircuit_contract_iff hmin he, card_insert_of_notMem heT, hr]
    split_ifs
    · rw [Nat.add_sub_add_right, pow_succ]
      ring
    · simp
  -- The sets without `e` are those of the deletion.
  have hdel' : ∀ T ∈ s.powerset, M.NoBrokenCircuit ↑T ↔ (M ＼ {e}).NoBrokenCircuit ↑T :=
    fun T hT ↦ by
      have heT : e ∉ T := fun h ↦ by simpa [hs] using mem_powerset.1 hT h
      rw [noBrokenCircuit_delete_iff hmin he, Set.sdiff_singleton_eq_self (by simpa)]
  rw [hins, ← sub_eq_add_neg]
  by_cases hc : M.IsColoop e
  · -- For a coloop, the rank drops by one on deletion, which pulls out a factor `X`.
    have hdc : M ＼ {e} = M ／ {e} :=
      (contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.2 hc)).symm
    have hχ : (M ／ {e}).characteristicPolynomial = (M ＼ {e}).characteristicPolynomial := by
      simp_rw [hdc]
    have hr' : M.eRank.toNat = (M ＼ {e}).eRank.toNat + 1 := by rw [hr, hdc]
    rw [characteristicPolynomial_eq_X_sub_one_mul_of_isColoop M hc, sub_mul, one_mul]
    congr 1
    rw [hχ, hdel, mul_sum, hr']
    refine sum_congr rfl fun T hT ↦ ?_
    rw [hdel' T hT]
    split_ifs with hT'
    · have hTE : (T : Set α) ⊆ (M ＼ {e}).E := by
        simpa [← coe_subset, hs, Set.subset_sdiff, and_comm] using mem_powerset.1 hT
      rw [Nat.sub_add_comm (card_le_toNat_eRank_of_noBrokenCircuit hT' hTE), pow_succ]
      ring
    · simp
  · rw [characteristicPolynomial_eq_delete_sub_contract M he.mem_ground hc, hdel,
      eRank_deleteElem_of_not_isColoop hc]
    congr 1
    exact sum_congr rfl fun T hT ↦ by rw [hdel' T hT]

open scoped Classical in
/-- **Whitney's broken circuit theorem**. For a finite matroid `M` of rank `r` on a linearly
ordered type, `χ_M(X) = ∑_S (-1)^|S| X^(r - |S|)`, the sum over the subsets `S` of the ground set
that contain no broken circuit. -/
theorem characteristicPolynomial_eq_sum_noBrokenCircuit :
    M.characteristicPolynomial =
      ∑ S ∈ M.ground_finite.toFinset.powerset.filter
        (fun S : Finset α ↦ M.NoBrokenCircuit ↑S),
        (-1) ^ #S * X ^ (M.eRank.toNat - #S) := by
  -- Induction on the size of the ground set.
  suffices h : ∀ n (N : Matroid α) [N.Finite], N.E.ncard = n →
      N.characteristicPolynomial =
        ∑ S ∈ N.ground_finite.toFinset.powerset.filter
        (fun S : Finset α ↦ N.NoBrokenCircuit ↑S),
          (-1) ^ #S * X ^ (N.eRank.toNat - #S) from h _ M rfl
  intro n
  induction n with
  | zero =>
    intro N _ hN
    obtain rfl := ground_eq_empty_iff.1 ((Set.ncard_eq_zero N.ground_finite).1 hN)
    have h₀ : (emptyOn α).NoBrokenCircuit ∅ :=
      noBrokenCircuit_empty_iff.2 (loopless_iff_forall_not_isLoop.2 (by simp))
    simp [sum_filter, h₀]
  | succ n ih =>
    intro N _ hN
    have hne : N.ground_finite.toFinset.Nonempty :=
      N.ground_finite.toFinset_nonempty.2 (Set.nonempty_of_ncard_ne_zero (by omega))
    set e := N.ground_finite.toFinset.min' hne
    have he : e ∈ N.E := N.ground_finite.mem_toFinset.1 (min'_mem _ hne)
    have hmin : e ∈ lowerBounds N.E := fun x hx ↦ min'_le _ _ (N.ground_finite.mem_toFinset.2 hx)
    have hn : (N.E \ {e}).ncard = n := by
      have := Set.ncard_sdiff_singleton_add_one he N.ground_finite
      omega
    by_cases hl : N.IsLoop e
    · -- With a loop, the empty set is a broken circuit and both sides vanish.
      rw [characteristicPolynomial_eq_zero_of_isLoop N hl, eq_comm]
      exact sum_eq_zero fun S hS ↦ (hl.not_noBrokenCircuit (mem_filter.1 hS).2).elim
    exact characteristicPolynomial_eq_sum_noBrokenCircuit_of_minors N
      ((N.isLoop_or_isNonloop e he).resolve_left hl) hmin
      (ih (N ＼ {e}) (by rwa [delete_ground])) (ih (N ／ {e}) (by rwa [contract_ground]))

open scoped Classical in
/-- The coefficients of the characteristic polynomial count the sets without a broken circuit:
for a finite matroid `M` of rank `r` on a linearly ordered type and `i ≤ r`, `(-1)^i` times the
coefficient of `X^(r - i)` in `χ_M` is the number of `i`-element subsets of the ground set that
contain no broken circuit. -/
theorem neg_one_pow_mul_coeff_characteristicPolynomial {i : ℕ} (hi : i ≤ M.eRank.toNat) :
    (-1) ^ i * M.characteristicPolynomial.coeff (M.eRank.toNat - i) =
      #(M.ground_finite.toFinset.powerset.filter
        fun S : Finset α ↦ M.NoBrokenCircuit ↑S ∧ #S = i) := by
  rw [characteristicPolynomial_eq_sum_noBrokenCircuit, finsetSum_coeff, mul_sum,
    ← filter_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  obtain ⟨hS, hSnbc⟩ := mem_filter.1 hS
  have hcard := card_le_toNat_eRank_of_noBrokenCircuit hSnbc
    (by simpa [← coe_subset] using mem_powerset.1 hS)
  have hC : ((-1 : ℤ[X]) ^ #S) = C ((-1) ^ #S) := by simp
  rw [hC, coeff_C_mul_X_pow]
  by_cases h : #S = i
  · subst h
    simp [← mul_pow]
  · have : M.eRank.toNat - i ≠ M.eRank.toNat - #S := by omega
    simp [h, this]

end Matroid
