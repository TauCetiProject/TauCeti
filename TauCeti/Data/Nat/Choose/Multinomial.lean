/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Multinomial coefficients

* Successively choosing the parts of a multinomial coefficient lets us apply the binomial
  multiplicity bound from Kummer's theorem to each choice. The resulting size bound is useful
  for clearing multinomial denominators in a local ring.
* Grouping the ordered `k`-tuples `t` with entries in a finite set `s` by their occurrence counts
  `i ↦ #{j | t j = i}` turns a sum over tuples of a function of these counts into a sum over the
  antidiagonal `s.piAntidiag k`, in which the count vector `α` has multiplicity
  `Nat.multinomial s α`. For `f i e = x i ^ e` this is the multinomial theorem. In the method of
  moments it regroups the expansion of a `k`-th power of a sum of independent variables by the
  multiplicity with which each variable occurs. In particular, the number of words of length `k`
  in which each letter `c` occurs `α c` times is `Nat.multinomial univ α` when `∑ c, α c = k`,
  and `0` otherwise (`Finset.card_filter_forall_card_filter_eq`). Hence the number of lists
  representing a multiset `s`, its orderings, is `s.countPerms`
  (`Multiset.natCard_coe_eq_countPerms`). Summing `∏ j, f (t j)` over the
  `k`-tuples with a fixed count vector `α` gives `Nat.multinomial univ α * ∏ i, f i ^ α i` when
  `∑ i, α i = k`, and `0` otherwise (`TauCeti.sum_filter_card_filter_prod_eq`). Splitting the words
  of length `∑ i, D i` into consecutive blocks of lengths `D i` along `finSigmaFinEquiv`, the same
  sum over the words with a fixed count vector `d i` in each block `i` factors over the blocks
  (`TauCeti.sum_filter_card_filter_finSigmaFinEquiv_prod_eq`).
* Repeating every part `f i` once for each element of a finite type `κ` multiplies the
  multinomial coefficient of the total over `κ` by the `card κ`-th power of the original
  coefficient (`Nat.multinomial_univ_comp_fst`). For two copies this is the count
  `centralBinom n * multinomial(m)²` of closed lattice paths with `mⱼ` steps each way along the
  `j`-th axis.
-/

public section

namespace Finset

/-- The multiplicity of `p` in a multinomial coefficient for `s.card` parts is bounded by
`s.card - 1` times the base-`p` logarithm of the sum of the parts. -/
theorem factorization_multinomial_le_mul_log {ι : Type*} (s : Finset ι) (a : ι → ℕ) (p : ℕ) :
    (Nat.multinomial s a).factorization p ≤ (s.card - 1) * Nat.log p (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hcard : 1 ≤ s.card := hs.card_pos
    rw [Nat.multinomial_cons hi, Nat.factorization_mul
      (Nat.choose_pos (Nat.le_add_right _ _)).ne' (Nat.multinomial_pos s a).ne', Finsupp.add_apply,
      sum_cons, card_cons, Nat.add_sub_cancel]
    calc
      _ ≤ Nat.log p (a i + ∑ j ∈ s, a j) + (s.card - 1) * Nat.log p (a i + ∑ j ∈ s, a j) :=
        add_le_add Nat.factorization_choose_le_log
          (ih.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.le_add_left _ _))))
      _ = _ := by rw [← one_add_mul, Nat.add_comm 1, Nat.sub_add_cancel hcard]

/-- A sum over the ordered `k`-tuples `t` with entries in `s` of a product of terms
`f i (#{j | t j = i})`, depending only on how often each `i ∈ s` occurs in `t`, is the sum over the
count vectors `α ∈ s.piAntidiag k` of `Nat.multinomial s α * ∏ i ∈ s, f i (α i)`: exactly
`Nat.multinomial s α` tuples have count vector `α`. For `f i e = x i ^ e` both sides are expansions
of `(∑ i ∈ s, x i) ^ k`, by `Finset.sum_pow'` and `Finset.sum_pow_eq_sum_piAntidiag`. -/
theorem sum_piFinset_prod_card_filter_eq_sum_piAntidiag {ι R : Type*} [DecidableEq ι]
    [CommSemiring R] (s : Finset ι) (f : ι → ℕ → R) (k : ℕ) :
    ∑ t ∈ Fintype.piFinset fun _ : Fin k => s, ∏ i ∈ s, f i #{j | t j = i} =
      ∑ α ∈ s.piAntidiag k, Nat.multinomial s α * ∏ i ∈ s, f i (α i) := by
  -- Apply to both expansions of `(∑ i ∈ s, X i) ^ k` the linear functional sending each monomial
  -- `∏ i ∈ s, X i ^ x i` to `∏ i ∈ s, f i (x i)`.
  let L := (MvPolynomial.basisMonomials ι R).constr R fun d => ∏ i ∈ s, f i (d i)
  have hL (x : ι → ℕ) : L (∏ i ∈ s, MvPolynomial.X i ^ x i) = ∏ i ∈ s, f i (x i) := by
    have := (MvPolynomial.basisMonomials ι R).constr_basis R (fun d => ∏ i ∈ s, f i (d i))
      (Finsupp.indicator s fun i _ => x i)
    rw [MvPolynomial.coe_basisMonomials] at this
    rw [MvPolynomial.prod_X_pow, this]
    exact prod_congr rfl fun i hi => by simp [Finsupp.indicator_of_mem hi]
  have key := congrArg L ((sum_pow' s (MvPolynomial.X (R := R)) k).symm.trans
    (sum_pow_eq_sum_piAntidiag s _ k))
  simp only [map_sum, ← nsmul_eq_mul, map_nsmul, hL] at key
  simp only [nsmul_eq_mul] at key
  rw [← key]
  refine sum_congr rfl fun t ht => ?_
  rw [← prod_fiberwise_of_maps_to' fun j _ => Fintype.mem_piFinset.1 ht j]
  simp only [prod_const, hL]

/-- The number of words `w : Fin n → ι` in which each letter `c` occurs exactly `k c` times is the
multinomial coefficient `Nat.multinomial univ k` when `∑ c, k c = n`, and `0` otherwise. -/
theorem card_filter_forall_card_filter_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (k : ι → ℕ) :
    #{w : Fin n → ι | ∀ c, #{i | w i = c} = k c} =
      if ∑ c, k c = n then Nat.multinomial univ k else 0 := by
  have h := sum_piFinset_prod_card_filter_eq_sum_piAntidiag (R := ℕ) univ
    (fun c e => if e = k c then 1 else 0) n
  simp only [Fintype.piFinset_univ, prod_boole, mem_univ, forall_const, sum_boole, Nat.cast_id,
    mul_ite, mul_one, mul_zero] at h
  rw [h]
  simp only [← funext_iff, sum_ite_eq', mem_piAntidiag, mem_univ, implies_true, and_true]

end Finset

namespace Multiset

/-- Lists representing a multiset `s` are equivalently lists of length `s.card` with the
same letter counts as `s`. -/
private def coeEquivLengthCount {α : Type*} [DecidableEq α] (s : Multiset α) :
    {l : List α // (l : Multiset α) = s} ≃
      {l : List α // l.length = s.card ∧ ∀ a, l.count a = s.count a} :=
  Equiv.subtypeEquivRight fun l ↦ ⟨
    fun h ↦ ⟨by rw [← Multiset.coe_card, h], fun a ↦ by rw [← Multiset.coe_count, h]⟩,
    fun h ↦ Multiset.ext' fun a ↦ by rw [Multiset.coe_count, h.2 a]⟩

/-- Lists of length `s.card` with the letter counts of a multiset `s` are equivalently
functions from `Fin s.card` whose associated lists have those letter counts. -/
private def lengthCountEquivFin {α : Type*} [DecidableEq α] (s : Multiset α) :
    {l : List α // l.length = s.card ∧ ∀ a, l.count a = s.count a} ≃
      {v : Fin s.card → α // ∀ a, (List.ofFn v).count a = s.count a} := by
  have hlist (v : Fin s.card → α) :
      ((Equiv.vectorEquivFin α s.card).symm v).val = List.ofFn v :=
    List.Vector.toList_ofFn v
  let toVector := (Equiv.vectorEquivFin α s.card).symm.subtypeEquiv
    (p := fun v : Fin s.card → α ↦ ∀ a, (List.ofFn v).count a = s.count a)
    (q := fun v : List.Vector α s.card ↦ ∀ a, v.val.count a = s.count a)
    (fun v ↦ by rw [hlist])
  let toList := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun l : List α ↦ l.length = s.card) (fun l ↦ ∀ a, l.count a = s.count a)
  exact (toVector.trans toList).symm

/-- Functions from `Fin n` to the support of `s` with prescribed fiber cardinalities are
equivalently functions to the ambient type whose associated lists have the letter counts of `s`. -/
private def finCountSupportEquiv {α : Type*} [DecidableEq α] (s : Multiset α) (n : ℕ) :
    {v : Fin n → s.toFinset // ∀ c, (Finset.univ.filter fun i ↦ v i = c).card = s.count (c : α)} ≃
      {v : Fin n → α // ∀ a, (List.ofFn v).count a = s.count a} where
  toFun v := ⟨fun i ↦ (v.val i : α), by
    intro a
    rw [List.count_ofFn]
    by_cases ha : a ∈ s.toFinset
    · let c : s.toFinset := ⟨a, ha⟩
      rw [← v.property c]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff, c]
    · rw [Multiset.count_eq_zero.mpr (by simpa only [Multiset.mem_toFinset] using ha),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _hi hia
      exact ha (hia ▸ (v.val i).property)⟩
  invFun v := ⟨fun i ↦ ⟨v.val i, by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, ← v.property]
      exact List.count_pos_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩, by
    intro c
    have hv := v.property c
    rw [List.count_ofFn] at hv
    rw [← hv]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    rfl

/-- The number of lists `l` with `(l : Multiset α) = s`, that is, of the orderings of the
elements of the multiset `s`, is `s.countPerms`, the multinomial coefficient of the multiplicities
of `s`. -/
theorem natCard_coe_eq_countPerms {α : Type*} [DecidableEq α] (s : Multiset α) :
    Nat.card {l : List α // (l : Multiset α) = s} = s.countPerms := by
  classical
  have hsum : ∑ c : s.toFinset, s.count (c : α) = s.card :=
    (Finset.sum_coe_sort (f := s.count) (s := s.toFinset)).trans
      (Multiset.toFinset_sum_count_eq s)
  have hmult :
      s.countPerms = Nat.multinomial Finset.univ (fun c : s.toFinset ↦ s.count (c : α)) := by
    rw [Multiset.countPerms, Finsupp.multinomial_eq, Nat.multinomial, Nat.multinomial]
    congr 1
    · exact congrArg Nat.factorial ((Multiset.toFinsupp_sum_eq s).trans hsum.symm)
    · rw [Multiset.toFinsupp_support]
      exact (Finset.prod_attach s.toFinset (fun a ↦ (s.count a).factorial)).symm
  calc
    Nat.card {l : List α // (l : Multiset α) = s} =
        Nat.card {v : Fin s.card → s.toFinset //
          ∀ c, (Finset.univ.filter fun i ↦ v i = c).card = s.count (c : α)} :=
      Nat.card_congr ((coeEquivLengthCount s).trans
        ((lengthCountEquivFin s).trans (finCountSupportEquiv s s.card).symm))
    _ = (Finset.univ.filter fun v : Fin s.card → s.toFinset ↦
        ∀ c, (Finset.univ.filter fun i ↦ v i = c).card = s.count (c : α)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = if ∑ c : s.toFinset, s.count (c : α) = s.card then
        Nat.multinomial Finset.univ (fun c : s.toFinset ↦ s.count (c : α)) else 0 :=
      Finset.card_filter_forall_card_filter_eq s.card (fun c : s.toFinset ↦ s.count (c : α))
    _ = s.countPerms := by rw [ite_eq_left hsum, hmult]

end Multiset

namespace Nat

open Finset

/-- **Repeating every part.** Repeating each part `f i` of a multinomial coefficient once for each
`k : κ` gives the coefficient that first distributes the `card κ` copies of the total `∑ i, f i`,
times the `card κ`-th power of the original coefficient: both count the words of length
`card κ * ∑ i, f i` in the letters `ι × κ` in which `(i, k)` occurs `f i` times. -/
theorem multinomial_univ_comp_fst {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℕ) :
    multinomial univ (fun c : ι × κ ↦ f c.1) =
      multinomial univ (fun _ : κ ↦ ∑ i, f i) * multinomial univ f ^ Fintype.card κ := by
  have hfac : ∏ c : ι × κ, (f c.1)! = (∏ i, (f i)!) ^ Fintype.card κ := by
    rw [Fintype.prod_prod_type, ← prod_pow]
    simp [prod_const]
  have hsum : ∑ c : ι × κ, f c.1 = Fintype.card κ * ∑ i, f i := by
    simp [Fintype.sum_prod_type, sum_mul, mul_comm]
  -- The factorial of the repeated total, split into `card κ` blocks of size `∑ i, f i`.
  have hconst : (∑ i, f i)! ^ Fintype.card κ * multinomial univ (fun _ : κ ↦ ∑ i, f i) =
      (Fintype.card κ * ∑ i, f i)! := by
    simpa [prod_const] using multinomial_spec univ (fun _ : κ ↦ ∑ i, f i)
  refine Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos (s := univ) fun (c : ι × κ) _ ↦ (f c.1).factorial_pos) ?_
  rw [multinomial_spec, hsum, ← hconst, hfac, ← multinomial_spec univ f]
  ring

end Nat

namespace TauCeti

open Finset

/-- Summing `∏ j, f (t j)` over the `k`-tuples `t` in which each `i` occurs exactly `α i` times
gives `Nat.multinomial univ α * ∏ i, f i ^ α i` when the counts add up to `k`, and `0` otherwise:
when `∑ i, α i = k`, exactly `Nat.multinomial univ α` tuples have the count vector `α`, and each
contributes `∏ i, f i ^ α i`; otherwise no tuple has the count vector `α`. -/
theorem sum_filter_card_filter_prod_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (f : ι → R) (k : ℕ) (α : ι → ℕ) :
    ∑ t : Fin k → ι with ∀ i, #{j | t j = i} = α i, ∏ j, f (t j) =
      if ∑ i, α i = k then (Nat.multinomial univ α : R) * ∏ i, f i ^ α i else 0 := by
  have hprod (t : Fin k → ι) (ht : ∀ i, #{j | t j = i} = α i) :
      ∏ j, f (t j) = ∏ i, f i ^ α i := by
    rw [← prod_pow_card_filter_eq_prod_comp (fun j _ ↦ mem_univ (t j)) f]
    simp only [ht]
  rw [sum_congr rfl fun t ht ↦ hprod t (mem_filter.1 ht).2, sum_const,
    card_filter_forall_card_filter_eq, nsmul_eq_mul]
  split_ifs <;> simp

/-- **Weighted word counts in blocks.** Split the words `w` of length `∑ i, D i` into consecutive
blocks of lengths `D i` along `finSigmaFinEquiv`. If `∑ c, d i c = D i` for every `i`, then summing
`∏ k, f (w k)` over the words whose block `i` contains each letter `c` exactly `d i c` times gives
`∏ i, Nat.multinomial univ (d i) * ∏ c, f c ^ d i c`. -/
theorem sum_filter_card_filter_finSigmaFinEquiv_prod_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {m : ℕ} (D : Fin m → ℕ) (d : Fin m → ι → ℕ) (hd : ∀ i, ∑ c, d i c = D i)
    (f : ι → R) :
    ∑ w : Fin (∑ i, D i) → ι with ∀ i c, #{j : Fin (D i) | w (finSigmaFinEquiv ⟨i, j⟩) = c} =
        d i c, ∏ k, f (w k) =
      ∏ i, (Nat.multinomial univ (d i) : R) * ∏ c, f c ^ d i c := by
  -- Reindex the words as families of blocks, then factor the sum over the blocks.
  let Φ : (Fin (∑ i, D i) → ι) ≃ ((i : Fin m) → Fin (D i) → ι) :=
    (finSigmaFinEquiv.symm.arrowCongr (Equiv.refl ι)).trans (Equiv.piCurry fun _ _ ↦ ι)
  have hΦ (w : Fin (∑ i, D i) → ι) (i : Fin m) (j : Fin (D i)) :
      Φ w i j = w (finSigmaFinEquiv ⟨i, j⟩) := by
    simp [Φ, Sigma.curry]
  rw [sum_equiv Φ (t := Fintype.piFinset fun i ↦
      ({v : Fin (D i) → ι | ∀ c, #{j | v j = c} = d i c} : Finset _))
      (g := fun u ↦ ∏ i, ∏ j, f (u i j)),
    ← prod_univ_sum (fun i ↦ ({v : Fin (D i) → ι | ∀ c, #{j | v j = c} = d i c} : Finset _))
      fun _ v ↦ ∏ j, f (v j)]
  · refine prod_congr rfl fun i _ ↦ ?_
    simp only [sum_filter_card_filter_prod_eq, hd i, ↓reduceIte]
  · intro w
    simp [Fintype.mem_piFinset, hΦ]
  · intro w _
    rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
    simp [hΦ]

end TauCeti
