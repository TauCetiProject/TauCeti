/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.BinomialPoset.Segre
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Reduced
public import Mathlib.Data.Sigma.Interval
import TauCeti.Data.Finset.Powerset

/-!
# Counterexamples and examples for products of graded posets

The product `P × Q` of two graded posets, graded by the sum of the grades, need not be binomial
even when `P` and `Q` are. The equal-grade subposet `P ∗ Q` of `TauCeti.SegreProduct` is the
product that preserves binomiality. This file supplies the examples distinguishing the two
products and the failures of the binomial hypotheses that motivate them.

* `ℕ × ℕ` is not binomial with any factorial function: the intervals `[(0, 0), (1, 1)]` and
  `[(0, 0), (2, 0)]` both have length `2`, but the first has `2` maximal chains and the second has
  `1`. For the same reason the reduced incidence functions of `ℕ × ℕ` are not closed under
  multiplication: `ζ` is reduced, while `ζ ^ 2` takes the value `4` on the first interval and `3`
  on the second.
* The product order on `Finset α × Finset β` is not binomial with factorial function
  `n ↦ (n!) ^ 2`, whereas `isBinomialPoset_prod_finset` gives it factorial function `n ↦ n!`: an
  interval from `(∅, ∅)` to a pair of singletons has `2` maximal chains, whereas every `2`-interval
  of `Finset α ∗ Finset β` has `4`.
* `TauCeti.DisjointChainsPoset`, with a least element below disjoint finite chains of every length,
  has elements of every grade and only chain intervals, but no infinite chain. It therefore shows
  that having elements of every grade cannot replace the infinite-chain condition in the definition
  of a binomial poset.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18, Example 3.18.3 and
  the remarks on the reduced incidence algebra.
-/

public section

open Finset IncidenceAlgebra

namespace TauCeti

/-! ### Chains below a least element -/

/-- The poset with a least element `⊥` below disjoint chains `⊥ < (n, 0) < ⋯ < (n, n)` for
every `n : ℕ`, realised as `WithBot (Σ n : ℕ, Fin (n + 1))`. Its elements of grade `k` are the
`k`-th elements of the chains of length at least `k`. -/
abbrev DisjointChainsPoset : Type := WithBot (Σ n : ℕ, Fin (n + 1))

namespace DisjointChainsPoset

/-- `DisjointChainsPoset` is graded by `⊥ ↦ 0` and `(n, i) ↦ i + 1`. -/
instance : GradeMinOrder ℕ DisjointChainsPoset :=
  GradeMinOrder.ofCovBy
    (WithBot.recBotCoe 0 fun a => a.2.val + 1)
    (fun a ha => by rw [isMin_iff_eq_bot.1 ha]; rfl)
    fun a b h => by
      let fiberEmb (n : ℕ) : Fin (n + 1) ↪o (Σ n : ℕ, Fin (n + 1)) :=
        OrderEmbedding.ofMapLEIff (fun i => (⟨n, i⟩ : Σ n : ℕ, Fin (n + 1))) (by
          intro i j
          rw [Sigma.mk_le_mk_iff])
      cases a using WithBot.recBotCoe with
      | bot =>
        cases b using WithBot.recBotCoe with
        | bot => exact (lt_irrefl _ h.lt).elim
        | coe c =>
          have hmin : IsMin c := WithBot.bot_covBy_coe.1 h
          rcases c with ⟨n, j⟩
          have hj : IsMin j :=
            (fiberEmb n).strictMono.isMin_of_apply (by simpa [fiberEmb] using hmin)
          have hj0 : j = 0 := by simpa [bot_eq_zero] using hj
          simp [hj0]
      | coe a =>
        cases b using WithBot.recBotCoe with
        | bot => exact (WithBot.not_coe_le_bot a h.lt.le).elim
        | coe b =>
          have hab : a ⋖ b := WithBot.coe_covBy_coe.1 h
          rcases a with ⟨n, i⟩
          rcases b with ⟨m, j⟩
          have hlt := hab.lt
          rw [Sigma.lt_def] at hlt
          simp only at hlt
          obtain ⟨rfl, -⟩ := hlt
          have hcov : i ⋖ j := CovBy.of_image (fiberEmb n) (by simpa [fiberEmb] using hab)
          have hnat : (i : ℕ) ⋖ (j : ℕ) := Fin.covBy_iff.1 hcov
          have hsucc : (i : ℕ) + 1 = (j : ℕ) := Nat.covBy_iff_add_one_eq.1 hnat
          simp only [WithBot.recBotCoe_coe]
          omega

/-- The element `(n, i)` of `DisjointChainsPoset` has grade `i + 1`. -/
theorem grade_coe (a : Σ n : ℕ, Fin (n + 1)) :
    grade ℕ (a : DisjointChainsPoset) = a.2.val + 1 := by
  simp only [GradeMinOrder.grade_ofCovBy, WithBot.recBotCoe_coe]

/-! ### The locally finite order -/

/-- `DisjointChainsPoset` is locally finite: every closed interval is finite. -/
noncomputable instance : LocallyFiniteOrder DisjointChainsPoset := by
  -- The principal ideal of `⊥` is a singleton, and the principal ideal of `(n, j)` is the finite
  -- principal ideal of `(n, j)` in its chain, together with `⊥`.
  refine LocallyFiniteOrder.ofFiniteIcc fun _ b => ?_
  have hb : (Set.Iic b).Finite := by
    cases b using WithBot.recBotCoe with
    | bot =>
      refine (Set.finite_singleton (⊥ : DisjointChainsPoset)).subset ?_
      intro x hx
      rw [Set.mem_singleton_iff]
      exact le_antisymm hx bot_le
    | coe c =>
      rw [WithBot.Iic_coe]
      exact ((Set.finite_Iic c).image _).union (Set.finite_singleton _)
  exact hb.subset Set.Icc_subset_Iic_self

/-- There are elements of `ℕ`-grade `k` for every `k`. -/
theorem exists_grade_eq (k : ℕ) : ∃ x : DisjointChainsPoset, grade ℕ x = k := by
  cases k with
  | zero => exact ⟨⊥, by simp⟩
  | succ k =>
    exact ⟨((⟨k, Fin.last k⟩ : Σ n : ℕ, Fin (n + 1)) : DisjointChainsPoset), by
      rw [grade_coe]
      simp⟩

/-- Every interval of `DisjointChainsPoset` is a chain. -/
theorem isChain_Icc (a b : DisjointChainsPoset) :
    IsChain (· ≤ ·) (Set.Icc a b) := by
  rintro x ⟨hax, hxb⟩ y ⟨hay, hyb⟩ _
  cases b using WithBot.recBotCoe with
  | bot =>
    have hx : x = ⊥ := le_antisymm hxb bot_le
    have hy : y = ⊥ := le_antisymm hyb bot_le
    rw [hx, hy]
    exact Or.inl le_rfl
  | coe b =>
    rcases b with ⟨n, j⟩
    cases x using WithBot.recBotCoe with
    | bot =>
      cases y using WithBot.recBotCoe with
      | bot => exact Or.inl le_rfl
      | coe c => exact Or.inl bot_le
    | coe c =>
      cases y using WithBot.recBotCoe with
      | bot => exact Or.inr bot_le
      | coe d =>
        rcases c with ⟨m, i⟩
        rcases d with ⟨l, k⟩
        rw [WithBot.coe_le_coe, Sigma.le_def] at hxb hyb
        simp only at hxb hyb
        obtain ⟨rfl, -⟩ := hxb
        obtain ⟨rfl, -⟩ := hyb
        simp only [WithBot.coe_le_coe, Sigma.mk_le_mk_iff]
        exact le_total i k

/-- There is no order embedding of `ℕ` into `DisjointChainsPoset`: there is no infinite chain. -/
theorem not_nonempty_nat_orderEmbedding : ¬ Nonempty (ℕ ↪o DisjointChainsPoset) :=
  fun ⟨f⟩ => not_strictMono_of_wellFoundedGT f f.strictMono

/-- `DisjointChainsPoset` is not a binomial poset with any factorial function: it has elements of
every grade and every interval is a chain, but it has no infinite chain. -/
theorem not_isBinomialPoset (B : ℕ → ℕ) :
    ¬ IsBinomialPoset DisjointChainsPoset B :=
  fun h => not_nonempty_nat_orderEmbedding h.infinite_chain

end DisjointChainsPoset

/-! ### Product orders and reduced functions -/

/-- In `ℕ × ℕ` with the product order, the interval `[(0, 0), (1, 1)]` has two maximal chains:
through `(1, 0)` or through `(0, 1)`. -/
theorem natCard_flag_Icc_prod_nat_diag :
    Nat.card (Flag (Set.Icc ((0, 0) : ℕ × ℕ) (1, 1))) = 2 := by
  rw [(by simp : ((0, 0) : ℕ × ℕ) ≤ (1, 1)).natCard_flag_Icc_eq_card_filter_grade
    (by simp [Prod.grade_eq_add])]
  have hIcc : Finset.Icc ((0, 0) : ℕ × ℕ) (1, 1) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
    rw [Finset.Icc_prod_def]
    decide
  rw [hIcc]
  decide

/-- In `ℕ × ℕ` with the product order, the interval `[(0, 0), (2, 0)]` has one maximal
chain. -/
theorem natCard_flag_Icc_prod_nat_axis :
    Nat.card (Flag (Set.Icc ((0, 0) : ℕ × ℕ) (2, 0))) = 1 := by
  rw [(by simp : ((0, 0) : ℕ × ℕ) ≤ (2, 0)).natCard_flag_Icc_eq_card_filter_grade
    (by simp [Prod.grade_eq_add])]
  have hIcc : Finset.Icc ((0, 0) : ℕ × ℕ) (2, 0) = {(0, 0), (1, 0), (2, 0)} := by
    rw [Finset.Icc_prod_def]
    decide
  rw [hIcc]
  decide

/-- `ℕ × ℕ` with the product order is not a binomial poset with any factorial function: its
intervals `[(0, 0), (1, 1)]` and `[(0, 0), (2, 0)]` have the same length but different numbers of
maximal chains. -/
theorem not_isBinomialPoset_prod_nat (B : ℕ → ℕ) :
    ¬ IsBinomialPoset (ℕ × ℕ) B := by
  intro h
  have hdiag := h.card_flag (0, 0) (1, 1) (by simp)
  have haxis := h.card_flag (0, 0) (2, 0) (by simp)
  rw [natCard_flag_Icc_prod_nat_diag] at hdiag
  rw [natCard_flag_Icc_prod_nat_axis] at haxis
  have hgrade : grade ℕ ((1, 1) : ℕ × ℕ) - grade ℕ (0, 0) =
      grade ℕ ((2, 0) : ℕ × ℕ) - grade ℕ (0, 0) := by
    simp [Prod.grade_eq_add]
  rw [hgrade] at hdiag
  omega

/-- Over any semiring `K`, the square of the zeta function of `ℕ × ℕ` takes the value `4` on
`[(0, 0), (1, 1)]`. -/
theorem zeta_sq_prod_nat_diag (K : Type*) [Semiring K] :
    ((zeta K ^ 2 : IncidenceAlgebra K (ℕ × ℕ)) (0, 0) (1, 1)) = 4 := by
  rw [sq, zeta_mul_zeta]
  have h : #(Finset.Icc ((0, 0) : ℕ × ℕ) (1, 1)) = 4 := by
    rw [Finset.Icc_prod_def]
    decide
  rw [h]
  norm_num

/-- Over any semiring `K`, the square of the zeta function of `ℕ × ℕ` takes the value `3` on
`[(0, 0), (2, 0)]`. -/
theorem zeta_sq_prod_nat_axis (K : Type*) [Semiring K] :
    ((zeta K ^ 2 : IncidenceAlgebra K (ℕ × ℕ)) (0, 0) (2, 0)) = 3 := by
  rw [sq, zeta_mul_zeta]
  have h : #(Finset.Icc ((0, 0) : ℕ × ℕ) (2, 0)) = 3 := by
    rw [Finset.Icc_prod_def]
    decide
  rw [h]
  norm_num

/-- Over any nontrivial ring `K`, on `ℕ × ℕ` with the product order, `ζ ^ 2` is not a reduced
incidence function. Since `ζ` is reduced (`IncidenceAlgebra.isReducedFun_zeta`), the reduced
incidence functions of `ℕ × ℕ` are not closed under multiplication. -/
theorem not_isReducedFun_zeta_sq_prod_nat (K : Type*) [Ring K] [Nontrivial K] :
    ¬ (zeta K ^ 2 : IncidenceAlgebra K (ℕ × ℕ)).IsReducedFun := by
  intro h
  rw [IncidenceAlgebra.isReducedFun_def] at h
  have hgr : grade ℕ ((1, 1) : ℕ × ℕ) - grade ℕ (0, 0) =
      grade ℕ ((2, 0) : ℕ × ℕ) - grade ℕ (0, 0) := by
    simp [Prod.grade_eq_add]
  have heq := h (s := ((0, 0) : ℕ × ℕ)) (t := (1, 1)) (s' := ((0, 0) : ℕ × ℕ))
    (t' := (2, 0)) (by simp) (by simp) hgr
  rw [zeta_sq_prod_nat_diag, zeta_sq_prod_nat_axis] at heq
  have h1 : (1 : K) = 0 := by
    calc (1 : K) = (4 : K) - 3 := by norm_num
      _ = (3 : K) - 3 := by rw [heq]
      _ = 0 := by norm_num
  exact one_ne_zero h1

/-! ### Products and Segre products of finite subsets -/

/-- For every pair of types `α` and `β`, the product order on `Finset α × Finset β`, graded by the
sum of cardinalities, is not binomial with factorial function `n ↦ (n!) ^ 2` (compare
`isBinomialPoset_prod_finset`, which gives factorial function `n ↦ n!`). -/
theorem not_isBinomialPoset_prod_finset_factorial_sq (α β : Type*) [DecidableEq α]
    [DecidableEq β] :
    ¬ IsBinomialPoset (Finset α × Finset β) fun n => n.factorial ^ 2 := by
  intro hs
  by_cases hαβ : Infinite (α ⊕ β)
  · -- When `α ⊕ β` is infinite, the product is binomial with factorial function `n ↦ n!`, and
    -- `2! ≠ (2!) ^ 2`.
    have hfun := (isBinomialPoset_prod_finset α β).unique hs
    have h2 := congrFun hfun 2
    norm_num at h2
  · -- When `α ⊕ β` is finite, the product is finite and has no infinite chain.
    have hfin : Finite (α ⊕ β) := not_infinite_iff_finite.1 hαβ
    have hα : Finite α := hfin.of_injective Sum.inl Sum.inl_injective
    have hβ : Finite β := hfin.of_injective Sum.inr Sum.inr_injective
    let : Fintype α := Fintype.ofFinite α
    let : Fintype β := Fintype.ofFinite β
    obtain ⟨f⟩ := hs.infinite_chain
    exact not_injective_infinite_finite f f.injective

/-- In the product order on `Finset α × Finset β`, the interval from `(∅, ∅)` to a pair of
singletons `({a}, {b})` has two maximal chains, through `({a}, ∅)` and through `(∅, {b})`. -/
theorem natCard_flag_Icc_prod_finset_singleton (α β : Type*) (a : α) (b : β) :
    Nat.card (Flag (Set.Icc ((∅, ∅) : Finset α × Finset β) ({a}, {b}))) = 2 := by
  classical
  rw [(by simp : ((∅, ∅) : Finset α × Finset β) ≤ ({a}, {b}))
    |>.natCard_flag_Icc_eq_card_filter_grade (by simp [Prod.grade_eq_add])]
  rw [Finset.Icc_prod_def]
  have h₁ : (Finset.Icc (∅ : Finset α) {a}) = {∅, {a}} := by
    ext s
    simp [Finset.Icc_eq_filter_powerset]
  have h₂ : (Finset.Icc (∅ : Finset β) {b}) = {∅, {b}} := by
    ext s
    simp [Finset.Icc_eq_filter_powerset]
  rw [h₁, h₂]
  simp only [Prod.grade_eq_add, Finset.grade_eq, Finset.card_empty, zero_add]
  have hfilt : {u ∈ ({∅, {a}} : Finset (Finset α)) ×ˢ ({∅, {b}} : Finset (Finset β)) |
      #u.1 + #u.2 = 1} = {(∅, {b}), ({a}, ∅)} := by
    ext ⟨S, T⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, h⟩
      · simp at h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · simp at h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hfilt, Finset.card_insert_of_notMem, Finset.card_singleton]
  simp

/-- Every interval of length two in the Segre product `Finset α ∗ Finset β` of two types has four
maximal chains, one for each pair of a middle element in each component. -/
theorem natCard_flag_Icc_segreProduct_finset_length_two (α β : Type*)
    {s t : SegreProduct (Finset α) (Finset β)}
    (hst : s ≤ t) (hgrade : grade ℕ t = grade ℕ s + 2) :
    Nat.card (Flag (Set.Icc s t)) = 4 := by
  classical
  rw [hst.natCard_flag_Icc_eq_card_filter_grade hgrade]
  let P := Finset α × Finset β
  have hs : #(s : P).1 = #(s : P).2 := by
    simpa only [Finset.grade_eq] using s.property
  have ht : #(t : P).1 = #(t : P).2 := by
    simpa only [Finset.grade_eq] using t.property
  let A := (Finset.Icc (s : P).1 (t : P).1).filter (fun U => #U = #(s : P).1 + 1)
  let B := (Finset.Icc (s : P).2 (t : P).2).filter (fun V => #V = #(s : P).2 + 1)
  have hcardAB : #{u ∈ Finset.Icc s t | grade ℕ u = grade ℕ s + 1} = #(A ×ˢ B) := by
    refine Finset.card_bij (fun u _ => ((u : P).1, (u : P).2)) ?_ ?_ ?_
    · intro u hu
      have hgu : #(u : P).1 = #(u : P).2 := by
        simpa only [Finset.grade_eq] using u.property
      simp only [Finset.mem_filter, Finset.mem_product, A, B, Finset.mem_Icc,
        SegreProduct.le_iff, SegreProduct.grade_eq_fst, Finset.grade_eq] at hu ⊢
      rcases hu with ⟨⟨⟨hs1, hs2⟩, ht1, ht2⟩, hg⟩
      exact ⟨⟨⟨hs1, ht1⟩, hg⟩, ⟨⟨hs2, ht2⟩, by omega⟩⟩
    · intro u₁ _ u₂ _ heq
      exact Subtype.ext (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq))
    · intro y hy
      rcases y with ⟨U, V⟩
      simp only [Finset.mem_product, Finset.mem_filter, A, B, Finset.mem_Icc,
        Finset.grade_eq] at hy
      rcases hy with ⟨⟨⟨hs1, ht1⟩, hgU⟩, ⟨⟨hs2, ht2⟩, hgV⟩⟩
      have hUV : #U = #V := by omega
      have hgradeUV : grade ℕ U = grade ℕ V := by
        simpa only [Finset.grade_eq] using hUV
      refine ⟨⟨(U, V), hgradeUV⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_Icc]
          constructor
          · rw [SegreProduct.le_iff]; exact ⟨hs1, hs2⟩
          · rw [SegreProduct.le_iff]; exact ⟨ht1, ht2⟩
        · simp only [SegreProduct.grade_eq_fst, Finset.grade_eq]
          exact hgU
      · rfl
  rw [hcardAB, Finset.card_product]
  have hst1 : (s : P).1 ⊆ (t : P).1 := (SegreProduct.le_iff.1 hst).1
  have ht1 : #(t : P).1 = #(s : P).1 + 2 := by
    simpa only [Finset.grade_eq, SegreProduct.grade_eq_fst] using hgrade
  have hst2 : (s : P).2 ⊆ (t : P).2 := (SegreProduct.le_iff.1 hst).2
  have ht2 : #(t : P).2 = #(s : P).2 + 2 := by omega
  rw [show #A = 2 from by
      rw [Finset.card_filter_Icc_card_eq hst1 (Nat.le_succ _), ht1]
      simp,
    show #B = 2 from by
      rw [Finset.card_filter_Icc_card_eq hst2 (Nat.le_succ _), ht2]
      simp]

end TauCeti
