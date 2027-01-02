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
public import TauCeti.Data.MultiIndex
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Data.Fin.Tuple.NatAntidiagonal
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Multinomial coefficients

* Successively choosing the parts of a multinomial coefficient lets us apply the binomial
  multiplicity bound at a prime from Kummer's theorem to each choice. The resulting size bound is
  useful for clearing multinomial denominators in a local ring.
* Grouping the ordered `k`-tuples `t` with entries in a finite set `s` by their occurrence counts
  `i ↦ #{j | t j = i}` turns a sum over tuples of a function of these counts into a sum over the
  antidiagonal `s.piAntidiag k`, in which the count vector `α` has multiplicity
  `Nat.multinomial s α`. For `f i e = x i ^ e` this is the multinomial theorem. In the method of
  moments it regroups the expansion of a `k`-th power of a sum of independent variables by the
  multiplicity with which each variable occurs. In particular, the number of words of length `k`
  in which each letter `c` occurs `α c` times is `Nat.multinomial univ α` when `∑ c, α c = k`,
  and `0` otherwise (`Finset.card_filter_forall_card_filter_eq`). Likewise the maps from a finite
  type `N` with fibres of prescribed sizes `v b` number `Nat.multinomial univ v` when
  `∑ b, v b = card N` (`Nat.card_subtype_card_fiber_eq_multinomial`). If `N` is divided into classes
  and the fibre sizes are prescribed on each class, with the size of the class as their sum, the
  number of maps is the product of the multinomial coefficients of the classes
  (`TauCeti.card_filter_forall_card_filter_and_eq_prod_multinomial`). Summing `∏ j, f (t j)` over
  the `k`-tuples with a fixed count vector `α` gives `Nat.multinomial univ α * ∏ i, f i ^ α i` when
  `∑ i, α i = k`, and `0` otherwise (`TauCeti.sum_filter_card_filter_prod_eq`). Splitting the words
  of length `∑ i, D i` into consecutive blocks of lengths `D i` along `finSigmaFinEquiv`, the same
  sum over the words with a fixed count vector `d i` in each block `i` factors over the blocks when
  `∑ c, d i c = D i` for every `i`
  (`TauCeti.sum_filter_card_filter_finSigmaFinEquiv_prod_eq`).
* Multiplied by the factorials of its parts, the multinomial coefficient of a multiset of natural
  numbers is the factorial of their sum (`Multiset.multinomial_mul_prod_factorial`).
* Multiplied by the factorials of the multiplicities of a multiset `s`, `s.countPerms` is
  `(card s)!` (`Multiset.countPerms_mul_prod_factorial`). It is the number of functions on a finite
  type with `card s` elements whose multiset of values is `s`
  (`Nat.card_subtype_map_univ_eq_countPerms`), and so, through `List.ofFn`, the number of lists
  representing `s`, its orderings (`Multiset.natCard_coe_eq_countPerms`). Adding `k` copies of a
  new element to `s` multiplies it by `(card s + k).choose k`
  (`Multiset.countPerms_add_replicate`).
* Multiplied by `(m!) ^ card κ`, the multinomial coefficient of `card κ` parts equal to `m` is
  `(card κ * m)!` (`Nat.factorial_pow_mul_multinomial_const`). In a division semiring of
  characteristic zero it is the quotient `(card κ * m)! / (m!) ^ card κ`
  (`Nat.cast_multinomial_const`).
* Repeating every part `f i` once for each element of a finite type `κ` multiplies the
  multinomial coefficient of the total over `κ` by the `card κ`-th power of the original
  coefficient (`Nat.multinomial_univ_comp_fst`). For two copies this is the count
  `centralBinom n * multinomial(m)²` of closed lattice paths with `mⱼ` steps each way along the
  `j`-th axis.
* Among count vectors `l` with the same total as `k`, `multinomial s l * ∏ i ∈ s, k i ^ l i` is
  largest at `l = k` (`Nat.multinomial_mul_prod_pow_le`). For a positive total this says that the
  type class of a count vector is most likely under its own empirical law. The maximal term is at
  least `N ^ N` divided by `(N + 1) ^ #s`, an upper bound on the number of vectors with
  total `N = ∑ i ∈ s, k i` (`Nat.pow_le_mul_multinomial_mul_prod_pow`).
* A multinomial coefficient of three parts is a product of two binomial coefficients
  (`Nat.multinomial_univ_three_eq_choose_mul_choose`).
* Pascal's rule: unless all parts are `0`, a multinomial coefficient is the sum of those obtained
  by lowering one nonzero part by `1` (`Nat.multinomial_eq_sum_multinomial_sub_single`).
* Indexing the multinomial theorem for `(1 + x₁ + ⋯ + xₘ)^d` by the multi-indices
  `j ∈ TauCeti.MultiIndex m d` of degree at most `d`, the coefficient of `x₁ ^ j₁ ⋯ xₘ ^ jₘ` is the
  multinomial coefficient of `d - |j|, j₁, …, jₘ` (`TauCeti.sum_multinomial_mul_prod_pow`). These
  `m + 1` parts sum to `d` (`TauCeti.MultiIndex.sum_option_elim'_eq`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.2, (1.23) (p. 27 of the author's version of 15 July 2011), for the maps with prescribed fibre
  sizes.
-/

public section

namespace Finset

/-- The exponent of `p` in the prime factorization of a multinomial coefficient for `s.card` parts
is at most `s.card - 1` times the base-`p` logarithm of the sum of the parts. For `p` prime this
exponent is the multiplicity of `p`; for `p` not prime it is `0`. -/
theorem factorization_multinomial_le_mul_log {ι : Type*} (s : Finset ι) (a : ι → ℕ) (p : ℕ) :
    (Nat.multinomial s a).factorization p ≤ (s.card - 1) * Nat.log p (∑ i ∈ s, a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have hcard : 1 ≤ s.card := hs.card_pos
    rw [Nat.multinomial_cons hi, Nat.factorization_mul
      (Nat.choose_pos (Nat.le_add_right _ _)).ne' (Nat.multinomial_pos s a).ne', add_apply,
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

/-- **The factorial form of a multinomial coefficient**, without division: multiplied by the
factorials of its parts `a₁, …, a_r`, it is the factorial of `a₁ + ⋯ + a_r`. This is Mathlib's
`Nat.multinomial_spec` for multisets, and the case `q = 1` of
`Multiset.qMultinomial_mul_prod_qFactorial`. -/
theorem multinomial_mul_prod_factorial (m : Multiset ℕ) :
    m.multinomial * (m.map Nat.factorial).prod = m.sum.factorial := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [multinomial_cons, map_cons, prod_cons, sum_cons,
      ← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add, ← ih]
    ring

/-- **The number of arrangements of a multiset**, with denominators cleared: multiplied by the
factorials of the multiplicities, it is the factorial of the cardinality. -/
theorem countPerms_mul_prod_factorial {α : Type*} [DecidableEq α] (s : Multiset α) :
    s.countPerms * ∏ a ∈ s.toFinset, (s.count a).factorial = (card s).factorial := by
  rw [countPerms, Finsupp.multinomial_eq, toFinsupp_support, Nat.mul_comm]
  simpa using Nat.multinomial_spec s.toFinset s.toFinsupp

/-- To arrange a multiset together with `k` copies of a new element, choose the places of the new
element and arrange the multiset on the others. This is Mathlib's
`Sym.countPerms_coe_fill_of_notMem` for multisets. -/
theorem countPerms_add_replicate {α : Type*} [DecidableEq α] {s : Multiset α} {a : α}
    (ha : a ∉ s) (k : ℕ) :
    (s + replicate k a).countPerms = (card s + k).choose k * s.countPerms := by
  simpa [Sym.coe_fill, Sym.coe_replicate] using Sym.countPerms_coe_fill_of_notMem (n := card s + k)
    (m := ⟨k, by omega⟩) (s := Sym.mk s (by simp)) (x := a) (by simpa using ha)

/-- **The arrangements of a multiset along a finite type**: if `s` has as many elements as `X`, the
functions on `X` whose multiset of values is `s` number `s.countPerms`. -/
theorem _root_.Nat.card_subtype_map_univ_eq_countPerms {X S : Type*} [Fintype X] [DecidableEq S]
    {s : Multiset S} (hs : card s = Fintype.card X) :
    Nat.card {u : X → S // Finset.univ.val.map u = s} = s.countPerms := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.prod_factorial_pos s.toFinset fun y ↦ s.count y) ?_
  rw [Nat.card_subtype_map_univ_eq_mul_prod_factorial hs, s.countPerms_mul_prod_factorial, hs]

/-- The number of lists `l` with `(l : Multiset α) = s`, that is, of the orderings of the
elements of the multiset `s`, is `s.countPerms`, the multinomial coefficient of the multiplicities
of `s`. -/
theorem natCard_coe_eq_countPerms {α : Type*} [DecidableEq α] (s : Multiset α) :
    Nat.card {l : List α // (l : Multiset α) = s} = s.countPerms := by
  let e : {v : Fin s.card → α // Finset.univ.val.map v = s} ≃
      {l : List α // (l : Multiset α) = s} :=
    ((Equiv.vectorEquivFin α s.card).symm.subtypeEquiv fun v ↦ by
      rw [Fin.univ_val_map, ← List.Vector.toList_ofFn]
      unfold Equiv.vectorEquivFin
      rfl).trans
      (Equiv.subtypeSubtypeEquivSubtype fun h ↦ by
        rw [← Multiset.coe_card, h])
  rw [← Nat.card_congr e, Nat.card_subtype_map_univ_eq_countPerms (by simp)]

end Multiset

namespace Nat

open Finset

/-- A multinomial coefficient of three parts as a product of two binomial coefficients: choose the
last two parts together, and then the last part among them. -/
theorem multinomial_univ_three_eq_choose_mul_choose (a b c : ℕ) :
    multinomial univ ![a, b, c] = (a + b + c).choose (b + c) * (b + c).choose c := by
  have hspec := multinomial_spec univ ![a, b, c]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val] at hspec
  have hpos : 0 < a.factorial * b.factorial * c.factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [hspec, add_assoc, ← add_choose_mul_factorial_mul_factorial a (b + c),
    ← add_choose_mul_factorial_mul_factorial b c]
  ring

/-- **Maps with prescribed fibre sizes.** If the sizes `v b` add up to the number of elements of
`N`, the maps `f : N → X` with exactly `v b` points over each `b` number the multinomial coefficient
`(card N)! / ∏ b, (v b)!`. -/
theorem card_subtype_card_fiber_eq_multinomial {N X : Type*} [Fintype N] [Fintype X]
    [DecidableEq X] {v : X → ℕ} (hv : ∑ b, v b = Fintype.card N) :
    Nat.card {f : N → X // ∀ b, #{a | f a = b} = v b} = multinomial univ v := by
  -- Number the elements of `N`, so that the maps become words.
  let e : {f : N → X // ∀ b, #{a | f a = b} = v b} ≃
      {w : Fin (Fintype.card N) → X // ∀ b, #{i | w i = b} = v b} :=
    ((Fintype.equivFin N).arrowCongr (Equiv.refl X)).subtypeEquiv fun f ↦ forall_congr' fun b ↦ by
      rw [card_equiv (Fintype.equivFin N) (t := {i | f ((Fintype.equivFin N).symm i) = b})
        (by simp)]
      simp [Equiv.arrowCongr_apply]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter_forall_card_filter_eq, ite_eq_left hv]

/-- A zero exponent may be removed from a multinomial coefficient. -/
theorem multinomial_univ_eq_comp_succAbove {n : ℕ} {a : Fin (n + 1) → ℕ} {k : Fin (n + 1)}
    (hk : a k = 0) : Nat.multinomial univ a = Nat.multinomial univ (a ∘ k.succAbove) := by
  simp only [Nat.multinomial, Fin.sum_univ_succAbove _ k, Fin.prod_univ_succAbove _ k, hk,
    Function.comp_apply, zero_add, Nat.factorial_zero, one_mul]

/-- **Pascal's rule for multinomial coefficients.** Unless all parts are `0`, a multinomial
coefficient is the sum of those obtained by lowering one nonzero part by `1`. In terms of words
with prescribed numbers of occurrences of each letter, this sorts them by their first letter. -/
theorem multinomial_eq_sum_multinomial_sub_single {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} (hf : ∑ i ∈ s, f i ≠ 0) :
    Nat.multinomial s f = ∑ i ∈ s with f i ≠ 0, Nat.multinomial s (f - Pi.single i 1) := by
  -- Multiply both sides by the factorials of the parts.
  refine Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i (_ : i ∈ s) => (f i).factorial_pos) ?_
  rw [Nat.multinomial_spec, Finset.mul_sum]
  have key : ∀ i ∈ s.filter (f · ≠ 0), (∏ j ∈ s, (f j).factorial) *
      Nat.multinomial s (f - Pi.single i 1) = f i * (∑ j ∈ s, f j - 1).factorial := by
    intro i hi
    obtain ⟨his, hi0⟩ := Finset.mem_filter.1 hi
    have hi' : (f - Pi.single i 1 : ι → ℕ) i = f i - 1 := by simp
    have hj' {j : ι} (hj : j ∈ s.erase i) : (f - Pi.single i 1 : ι → ℕ) j = f j := by
      simp [Finset.ne_of_mem_erase hj]
    have hsum : ∑ j ∈ s, (f - Pi.single i 1 : ι → ℕ) j = ∑ j ∈ s, f j - 1 :=
      sum_sub_pi_single_one his hi0
    have hprod : ∏ j ∈ s, (f j).factorial =
        f i * ∏ j ∈ s, ((f - Pi.single i 1 : ι → ℕ) j).factorial := by
      rw [← Finset.mul_prod_erase _ _ his, ← Finset.mul_prod_erase _ _ his, ← mul_assoc, hi',
        Nat.mul_factorial_pred hi0]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by rw [hj' hj])
    rw [hprod, mul_assoc, Nat.multinomial_spec, hsum]
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, Finset.sum_filter_ne_zero,
    Nat.mul_factorial_pred hf]

/-- **Equal parts.** Multiplied by `(m!) ^ card κ`, the multinomial coefficient of `card κ` parts,
all equal to `m`, is `(card κ * m)!`. -/
theorem factorial_pow_mul_multinomial_const {κ : Type*} [Fintype κ] (m : ℕ) :
    m ! ^ Fintype.card κ * multinomial univ (fun _ : κ ↦ m) = (Fintype.card κ * m)! := by
  simpa [prod_const] using multinomial_spec univ (fun _ : κ ↦ m)

/-- **Equal parts, as a quotient.** In a division semiring of characteristic zero, the multinomial
coefficient of `card κ` parts, all equal to `m`, is `(card κ * m)! / (m!) ^ card κ`. -/
theorem cast_multinomial_const {K κ : Type*} [DivisionSemiring K] [CharZero K] [Fintype κ]
    (m : ℕ) :
    multinomial univ (fun _ : κ ↦ m) = (Fintype.card κ * m)! / (m ! : K) ^ Fintype.card κ := by
  rw [eq_div_iff (pow_ne_zero _ (mod_cast m.factorial_ne_zero)),
    ← factorial_pow_mul_multinomial_const (κ := κ) m]
  push_cast
  exact (Nat.cast_commute _ _).eq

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
  have hconst := factorial_pow_mul_multinomial_const (κ := κ) (∑ i, f i)
  refine Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos (s := univ) fun (c : ι × κ) _ ↦ (f c.1).factorial_pos) ?_
  rw [multinomial_spec, hsum, ← hconst, hfac, ← multinomial_spec univ f]
  ring


/-- **The most likely type class.** If two count vectors `k` and `l` on `s` have the same total,
then `multinomial s l * ∏ i ∈ s, k i ^ l i ≤ multinomial s k * ∏ i ∈ s, k i ^ k i`.
When `N = ∑ i ∈ s, k i` is positive, dividing by `N ^ N` gives the probabilities that `N`
independent letters with law `k i / ∑ j ∈ s, k j` have count vector `l` and `k`: the type class
of a count vector is the most likely one under its own empirical law. -/
theorem multinomial_mul_prod_pow_le {ι : Type*} (s : Finset ι) {k l : ι → ℕ}
    (h : ∑ i ∈ s, l i = ∑ i ∈ s, k i) :
    multinomial s l * ∏ i ∈ s, k i ^ l i ≤ multinomial s k * ∏ i ∈ s, k i ^ k i := by
  refine Nat.le_of_mul_le_mul_right ?_
    (Nat.mul_pos (prod_pos (s := s) fun i _ ↦ (k i).factorial_pos)
      (prod_pos (s := s) fun i _ ↦ (l i).factorial_pos))
  calc multinomial s l * (∏ i ∈ s, k i ^ l i) * ((∏ i ∈ s, (k i)!) * ∏ i ∈ s, (l i)!)
        = ((∏ i ∈ s, (l i)!) * multinomial s l) * ∏ i ∈ s, (k i ^ l i * (k i)!) := by
          rw [prod_mul_distrib]
          ring
    _ ≤ ((∏ i ∈ s, (k i)!) * multinomial s k) * ∏ i ∈ s, (k i ^ k i * (l i)!) := by
          rw [multinomial_spec, multinomial_spec, h]
          exact Nat.mul_le_mul_left _
            (prod_le_prod fun i _ ↦ pow_mul_factorial_le_pow_mul_factorial (k i) (l i))
    _ = multinomial s k * (∏ i ∈ s, k i ^ k i) * ((∏ i ∈ s, (k i)!) * ∏ i ∈ s, (l i)!) := by
          rw [prod_mul_distrib]
          ring


/-- The term indexed by `k` in the multinomial expansion of `N ^ N` for `N = ∑ i ∈ s, k i`
is maximal. There are at most `(N + 1) ^ #s` count vectors on `s` with total `N`, so multiplying
this term by that bound gives at least the whole expansion. -/
theorem pow_le_mul_multinomial_mul_prod_pow {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    (∑ i ∈ s, k i) ^ (∑ i ∈ s, k i) ≤
      (∑ i ∈ s, k i + 1) ^ #s * (multinomial s k * ∏ i ∈ s, k i ^ k i) := by
  classical
  have bound (f : s → ℕ) : (∑ i, f i) ^ (∑ i, f i) ≤
      (∑ i, f i + 1) ^ Fintype.card s * (multinomial univ f * ∏ i, f i ^ f i) := by
    have hcard : #((univ : Finset s).piAntidiag (∑ i, f i)) ≤ (∑ i, f i + 1) ^ Fintype.card s := by
      exact (card_le_card (subset_biUnion_of_mem (piAntidiag univ) (self_mem_range_succ _))).trans
        (card_biUnion_range_piAntidiag_le _)
    calc (∑ i, f i) ^ (∑ i, f i) = ∑ l ∈ univ.piAntidiag (∑ i, f i),
          multinomial univ l * ∏ i, f i ^ l i := sum_pow_eq_sum_piAntidiag _ _ _
      _ ≤ ∑ _l ∈ univ.piAntidiag (∑ i, f i), multinomial univ f * ∏ i, f i ^ f i :=
          sum_le_sum fun l hl ↦ multinomial_mul_prod_pow_le univ (mem_piAntidiag.1 hl).1
      _ ≤ (∑ i, f i + 1) ^ Fintype.card s * (multinomial univ f * ∏ i, f i ^ f i) := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hcard
  simpa only [multinomial, sum_coe_sort, prod_coe_sort s (fun i ↦ (k i)!),
    prod_coe_sort s (fun i ↦ k i ^ k i), Fintype.card_coe] using bound (fun i ↦ k i)

end Nat

namespace TauCeti

open Finset

/-- **Maps with prescribed fibre sizes on each class**: let `p : α → κ` divide `α` into classes, and
let `d j : ι → ℕ` have the size of the class of `j` as its total. The maps `f : α → ι` that take
each value `i` at exactly `d j i` points of the class of `j`, for every `j`, number the product over
`j` of the multinomial coefficients of `d j`. -/
theorem card_filter_forall_card_filter_and_eq_prod_multinomial {α ι κ : Type*} [Fintype α]
    [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (p : α → κ)
    {d : κ → ι → ℕ} (hd : ∀ j, ∑ i, d j i = #{a | p a = j}) :
    #{f : α → ι | ∀ j i, #{a | p a = j ∧ f a = i} = d j i} = ∏ j, Nat.multinomial univ (d j) := by
  -- A map on `α` is a family of maps, one on each class.
  let e : (α → ι) ≃ ∀ j, {a // p a = j} → ι :=
    ((Equiv.sigmaFiberEquiv p).arrowCongr (.refl ι)).symm.trans (Equiv.piCurry fun _ _ => ι)
  calc #{f : α → ι | ∀ j i, #{a | p a = j ∧ f a = i} = d j i}
      = #(Fintype.piFinset fun j => {g : {a // p a = j} → ι | ∀ i, #{a | g a = i} = d j i}) := by
        refine card_equiv e fun f => ?_
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        refine forall₂_congr fun j i => ?_
        have he (a : {a // p a = j}) : e f j a = f a := by simp [e, Sigma.curry]
        simp only [he, ← Fintype.card_subtype,
          Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (p · = j) (f · = i))]
    _ = ∏ j, Nat.multinomial univ (d j) := by
        rw [Fintype.card_piFinset]
        refine prod_congr rfl fun j _ => ?_
        rw [← Nat.card_subtype_card_fiber_eq_multinomial
          ((hd j).trans (Fintype.card_subtype _).symm), Nat.card_eq_fintype_card,
          Fintype.card_subtype]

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

/-- The `m + 1` parts `d - |j|, j₁, …, jₘ` of a multi-index `j` of degree at most `d`, indexed by
`Option (Fin m)` with `none` for `d - |j|`, sum to `d`. -/
theorem MultiIndex.sum_option_elim'_eq {m d : ℕ} (j : MultiIndex m d) :
    ∑ i : Option (Fin m), (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ)) i = d := by
  simpa [Fintype.sum_option] using Nat.sub_add_cancel j.property

/-- **The multinomial theorem** indexed by multi-indices of degree at most `d`, in a commutative
semiring: with `wⱼ` the multinomial coefficient of `d - |j|, j₁, …, jₘ`,
`∑ⱼ wⱼ x₁ ^ j₁ ⋯ xₘ ^ jₘ = (1 + x₁ + ⋯ + xₘ)^d`. -/
theorem sum_multinomial_mul_prod_pow {R : Type*} [CommSemiring R] {m d : ℕ} (x : Fin m → R) :
    ∑ j : MultiIndex m d,
      (Nat.multinomial univ (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ)) : R) *
        ∏ k, x k ^ (j.val k : ℕ) = (1 + ∑ k, x k) ^ d := by
  have h1 : 1 + ∑ k, x k = ∑ i : Fin (m + 1), (Fin.cons 1 x : Fin (m + 1) → R) i := by
    simp [Fin.sum_univ_succ]
  rw [h1, Finset.sum_pow_eq_sum_piAntidiag, piAntidiag_univ_fin_eq_antidiagonalTuple,
    ← Finset.sum_coe_sort (Nat.antidiagonalTuple _ _)]
  -- Pass to the exponent vectors of degree `≤ d`, then add the slack `d - |j|` as a coordinate.
  refine Fintype.sum_equiv ((MultiIndex.equivDegreeLE m d).trans
    (Nat.antidiagonalTupleEquivDegreeLE m d).symm) _ _ fun j ↦ ?_
  simp [Nat.multinomial, Finsupp.degree_eq_sum, Fintype.sum_option, Fintype.prod_option,
    Fin.sum_univ_succ, Fin.prod_univ_succ]

end TauCeti
