/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Enumerative.PPartition
import TauCeti.Combinatorics.Enumerative.PPartition.Cone
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# The generating function of P-partitions

For a finite poset `P` with a labelling `γ : P → L`, the natural-number valued `(P, γ)`-partitions
`f : P → ℕ` with a given size `|f| = ∑ s, f s` are finitely many. Their generating function
`∑_f q^|f|` is the power series `TauCeti.pPartitionGenFun R γ` in `R⟦q⟧`. It is the coefficientwise
limit of the principal specializations `x_i = q^i` of the P-partition enumerator `K_(P,γ)` in the
alphabets `Fin d` (`TauCeti.coeff_aeval_pow_pPartitionEnumerator`).

**Stanley's theorem.** For an injective labelling and `n = |P|`,

`(∑_f q^|f|) · ∏_(k=1)^n (1 - q^k) = ∑_w q^(comaj(γ ∘ w))`,

the sum over the linear extensions `w` of `P`. Here the comajor index of a word `u` of length `n`
is `comaj(u) = ∑_i (n - 1 - i)` over its descents `i`, the positions with `u (i + 1) < u i`
(`TauCeti.descentSet`), counted from `0` (`TauCeti.comaj`).

By the fundamental theorem of P-partitions the generating function of `P` is the sum of those of
the chains `Fin n` labelled by the words `γ ∘ w`. The partitions of such a chain are the weakly
increasing sequences `f : Fin n → ℕ` that increase strictly from `i` to `i + 1` at each descent `i`
of the word. For any set `D` of positions, the weakly increasing sequences that increase strictly
after each `i ∈ D` correspond to their increments beyond the forced ones
(`TauCeti.monotoneStrictAtEquiv`), and their generating
function is `q^(∑_(i ∈ D) (n - 1 - i)) / ∏_(k=1)^n (1 - q^k)`. In the language of quasisymmetric
functions, this is the principal specialization `x_i = q^i` of the fundamental quasisymmetric
function `F_D`, the sum of the monomials `x_(f 0) ⋯ x_(f (n - 1))` over the same sequences `f`.

## Main definitions

* `TauCeti.pPartitionGenFun R γ`: the generating function `∑_f q^|f|` of the natural-number valued
  `(P, γ)`-partitions.

## Main results

* `TauCeti.mk_card_monotone_mul_prod_one_sub_X_pow`: the generating function of the weakly
  increasing sequences of length `n` that increase strictly after each position in `D`.
* `TauCeti.pPartitionGenFun_fin_mul_prod_one_sub_X_pow`: the case of a labelled chain.
* `TauCeti.pPartitionGenFun_eq_sum_pPartitionGenFun_comp`: the generating function of `P` is the
  sum of those of the chains of its linear extensions.
* `TauCeti.pPartitionGenFun_mul_prod_one_sub_X_pow`: Stanley's theorem.
* `TauCeti.pPartitionGenFun_orderDual_mul_prod_one_sub_X_pow`: Stanley's theorem for the dual
  poset, with the major index in place of the comajor index.

## References

* R. P. Stanley, *Ordered structures and partitions*, Memoirs of the AMS 119 (1972).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15, where the
  P-partitions are order-reversing and the comajor index becomes the major index.
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
-/

public section

namespace TauCeti

open Finset PowerSeries

section GenFun

variable (R : Type*) [Semiring R] {P L : Type*} [PartialOrder P] [Fintype P]

/-- The **generating function of the P-partitions**: the power series whose coefficient of `q^m`
is the number of `(P, γ)`-partitions `f : P → ℕ` of size `∑ s, f s = m`. -/
noncomputable def pPartitionGenFun [LT L] (γ : P → L) : R⟦X⟧ :=
  open Classical in
  mk fun m => (#{f ∈ piAntidiag univ m | IsPPartition γ f} : R)

/-- The coefficient of `q^m` in the generating function of the P-partitions is the number of
`(P, γ)`-partitions `f : P → ℕ` of size `m`. -/
@[simp]
theorem coeff_pPartitionGenFun [LT L] [DecidableEq P] (γ : P → L)
    [DecidablePred (IsPPartition (σ := ℕ) γ)] (m : ℕ) :
    coeff m (pPartitionGenFun R γ) = (#{f ∈ piAntidiag univ m | IsPPartition γ f} : R) := by
  rw [pPartitionGenFun, coeff_mk]
  congr
  exact Subsingleton.elim _ _

variable {R}

open Classical in
/-- **The generating function of `P` is the sum of those of its linear extensions**: for an
injective labelling `γ` and `n = |P|`, `∑_f q^|f|` over the `(P, γ)`-partitions is the sum, over
the linear extensions `w : Fin n ≃ P`, of the generating functions of the chains `Fin n` labelled
by `γ ∘ w`. -/
theorem pPartitionGenFun_eq_sum_pPartitionGenFun_comp [LinearOrder L] {γ : P → L}
    (hγ : Function.Injective γ) {n : ℕ} (hn : Fintype.card P = n) :
    pPartitionGenFun R γ =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm}, pPartitionGenFun R (γ ∘ w.val) := by
  classical
  subst hn
  ext m
  simp only [coeff_pPartitionGenFun, map_sum]
  rw [card_eq_sum_ones, sum_filter_isPPartition_eq_sum_comp hγ, Nat.cast_sum]
  refine sum_congr rfl fun w _ => congrArg _ ?_
  rw [← card_eq_sum_ones]
  -- composing with `w` matches the functions on `P` with the functions on `Fin n`, preserving
  -- the size
  refine card_nbij' (· ∘ w.val) (· ∘ w.val.symm) (fun f hf => ?_) (fun g hg => ?_)
    (fun f _ => by simp [Function.comp_assoc]) (fun g _ => by simp [Function.comp_assoc])
  · rw [mem_coe, mem_filter, mem_piAntidiag] at hf ⊢
    exact ⟨⟨(Equiv.sum_comp w.val f).trans hf.1.1, by simp⟩, hf.2⟩
  · rw [mem_coe, mem_filter, mem_piAntidiag] at hg ⊢
    refine ⟨⟨(Equiv.sum_comp w.val.symm g).trans hg.1.1, by simp⟩, ?_⟩
    simpa [Function.comp_assoc] using hg.2

end GenFun

section Monotone

variable {n : ℕ} (D : Finset ℕ)

open Classical in
/-- The weakly increasing sequences of size `m` that increase strictly after each position in `D`
correspond to their increments `e` beyond the forced increases, which satisfy
`comaj(D) + ∑ j, (n - j) * e j = m`. -/
private theorem card_filter_monotone (m : ℕ) :
    #{f ∈ piAntidiag (univ : Finset (Fin n)) m | Monotone f ∧
      ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j} =
      Nat.card {e : Fin n → ℕ // comaj D n + ∑ j : Fin n, (n - j) * e j = m} := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (.trans (.trans (Equiv.subtypeEquivRight fun f => ?_)
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun f => ∑ i, f i = m).symm)
    ((monotoneStrictAtEquiv D).subtypeEquiv fun e => ?_).symm)
  · simp [and_comm]
  · rw [sum_monotoneStrictAtEquiv_apply]

variable (R : Type*) [CommRing R]

open Classical in
/-- **The generating function of the weakly increasing sequences strict at `D`**: the series whose
coefficient of `q^m` is the number of monotone `f : Fin n → ℕ` of size `m` with `f i < f (i + 1)`
for each `i ∈ D` satisfies

`(∑_f q^|f|) · ∏_(k=1)^n (1 - q^k) = q^(comaj(D))`,

where `comaj(D) = ∑_(i ∈ D) (n - 1 - i)` is the comajor index (`TauCeti.comaj`). -/
theorem mk_card_monotone_mul_prod_one_sub_X_pow :
    mk (fun m => (#{f ∈ piAntidiag (univ : Finset (Fin n)) m | Monotone f ∧
        ∀ i j : Fin n, (i : ℕ) ∈ D → (j : ℕ) = i + 1 → f i < f j} : R)) *
      ∏ i ∈ range n, (1 - X ^ (i + 1)) = X ^ comaj D n := by
  have hprod : ∏ i ∈ range n, (1 - X ^ (i + 1) : R⟦X⟧) =
      ∏ j : Fin n, (1 - X ^ (n - (j : ℕ))) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => (1 - X ^ (n - j) : R⟦X⟧)), ← prod_range_reflect]
    exact prod_congr rfl fun i hi => by
      rw [mem_range] at hi
      congr 2
      omega
  -- the increments are counted by their weight for the weights `n - j`, shifted by the forced
  -- increases
  calc _ = X ^ comaj D n * mk (fun k => (Nat.card {e : Fin n →₀ ℕ //
            Finsupp.weight (fun j : Fin n => n - (j : ℕ)) e = k} : R)) *
          ∏ j : Fin n, (1 - X ^ (n - (j : ℕ))) := by
        rw [hprod]
        congr 1
        ext m
        rw [coeff_mk, coeff_X_pow_mul', card_filter_monotone]
        split_ifs with hm
        · rw [coeff_mk]
          congr 1
          refine Nat.card_congr (Finsupp.equivFunOnFinite.subtypeEquiv fun e => ?_).symm
          rw [Finsupp.weight_apply,
            Finsupp.sum_fintype e (fun i c => c • (n - (i : ℕ))) fun _ => zero_smul ℕ _]
          simp only [smul_eq_mul, Finsupp.equivFunOnFinite_apply, mul_comm]
          omega
        · have : IsEmpty {e : Fin n → ℕ // comaj D n + ∑ j : Fin n, (n - j) * e j = m} :=
            ⟨fun e => by have := e.prop; omega⟩
          rw [Nat.card_of_isEmpty, Nat.cast_zero]
    _ = X ^ comaj D n := by
        rw [mul_assoc,
          PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow fun j : Fin n => by omega, mul_one]

end Monotone

section Stanley

variable {R : Type*} [CommRing R] {L : Type*} [LinearOrder L]

/-- **The generating function of a labelled chain**: the `(Fin n, u)`-partitions `f : Fin n → ℕ`
satisfy `(∑_f q^|f|) · ∏_(k=1)^n (1 - q^k) = q^(comaj(u))`, where the comajor index `comaj(u)` is
`∑ (n - 1 - i)` over the descents `i` of `u` (`TauCeti.comaj`, `TauCeti.descentSet`). -/
theorem pPartitionGenFun_fin_mul_prod_one_sub_X_pow {n : ℕ} (u : Fin n → L) :
    pPartitionGenFun R u * ∏ i ∈ range n, (1 - X ^ (i + 1)) = X ^ comaj (descentSet u) n := by
  classical
  rw [← mk_card_monotone_mul_prod_one_sub_X_pow (descentSet u) R]
  congr 1
  ext m
  rw [coeff_pPartitionGenFun, coeff_mk]
  exact congrArg _ (congrArg _ (filter_congr fun f _ => isPPartition_fin_iff_monotone_descentSet))

open Classical in
/-- **Stanley's theorem on the generating function of P-partitions**: for a finite poset `P` with
an injective labelling `γ` and `n = |P|`, the `(P, γ)`-partitions `f : P → ℕ` satisfy

`(∑_f q^|f|) · ∏_(k=1)^n (1 - q^k) = ∑_w q^(comaj(γ ∘ w))`,

the sum over the linear extensions `w : Fin n ≃ P` of `P`, where the comajor index of the word
`γ ∘ w` is `∑ (n - 1 - i)` over its descents `i` (`TauCeti.comaj`). -/
theorem pPartitionGenFun_mul_prod_one_sub_X_pow {P : Type*} [PartialOrder P] [Fintype P]
    {γ : P → L} (hγ : Function.Injective γ) {n : ℕ} (hn : Fintype.card P = n) :
    pPartitionGenFun R γ * ∏ i ∈ range n, (1 - X ^ (i + 1)) =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm}, X ^ comaj (descentSet (γ ∘ w.val)) n := by
  rw [pPartitionGenFun_eq_sum_pPartitionGenFun_comp hγ hn, sum_mul]
  exact sum_congr rfl fun w _ => pPartitionGenFun_fin_mul_prod_one_sub_X_pow _

open Classical in
/-- **Stanley's theorem for the dual poset**: for a finite poset `P` with an injective labelling `γ`
and `n = |P|`, the partitions `f : P → ℕ` of the dual poset `Pᵒᵈ`, with the labels compared in the
reversed order, satisfy

`(∑_f q^|f|) · ∏_(k=1)^n (1 - q^k) = ∑_w q^(maj(γ ∘ w))`,

the sum over the linear extensions `w : Fin n ≃ P` of `P`, where the major index of the word
`γ ∘ w` is `∑ (i + 1)` over its descents `i` (`TauCeti.maj`). These `f` are the order-reversing maps
that strictly decrease along the pairs `s < t` with `γ t < γ s`. -/
theorem pPartitionGenFun_orderDual_mul_prod_one_sub_X_pow {P : Type*} [PartialOrder P] [Fintype P]
    {γ : P → L} (hγ : Function.Injective γ) {n : ℕ} (hn : Fintype.card P = n) :
    pPartitionGenFun R (OrderDual.toDual ∘ γ ∘ OrderDual.ofDual : Pᵒᵈ → Lᵒᵈ) *
        ∏ i ∈ range n, (1 - X ^ (i + 1)) =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm}, X ^ maj (descentSet (γ ∘ w.val)) := by
  rw [pPartitionGenFun_mul_prod_one_sub_X_pow
    (OrderDual.toDual.injective.comp (hγ.comp OrderDual.ofDual.injective))
    ((Fintype.card_orderDual P).trans hn)]
  -- reading a linear extension of `P` backwards gives one of `Pᵒᵈ`
  refine (Fintype.sum_equiv ((Equiv.equivCongr Fin.revPerm OrderDual.toDual).subtypeEquiv
    fun w => ?_) _ _ fun w => ?_).symm
  · have hw : ⇑(Equiv.equivCongr Fin.revPerm OrderDual.toDual w).symm =
        Fin.rev ∘ w.symm ∘ OrderDual.ofDual :=
      funext fun s => (Equiv.symm_apply_eq _).mpr (by simp)
    rw [hw]
    exact ⟨fun h => Fin.rev_strictAnti.comp h.dual_left, fun h s t hst =>
      Fin.rev_lt_rev.mp (h (OrderDual.toDual_lt_toDual.mpr hst))⟩
  · rw [← comaj_descentSet_toDual_comp_rev]
    exact congrArg (fun u => (X : R⟦X⟧) ^ comaj (descentSet u) n) (funext fun i => by simp)

end Stanley

end TauCeti
