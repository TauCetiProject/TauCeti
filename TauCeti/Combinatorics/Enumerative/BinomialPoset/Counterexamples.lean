/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.BinomialPoset.Segre
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Reduced
public import Mathlib.Data.Sigma.Interval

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
  interval of length `n` has `n!` maximal chains (`natCard_flag_Icc_prod_finset`), whereas every
  interval of length `n` of `Finset α ∗ Finset β` has `(n!) ^ 2`
  (`natCard_flag_Icc_segreProduct_finset`); in particular the length-two intervals have `2` and
  `4` maximal chains.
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
  refine IsChain.mono Set.Icc_subset_Iic_self ?_
  cases b using WithBot.recBotCoe with
  | bot =>
    rw [Set.Iic_bot]
    exact IsChain.singleton
  | coe c =>
    rw [WithBot.Iic_coe]
    obtain ⟨n, j⟩ := c
    let e := Function.Embedding.sigmaMk (β := fun m : ℕ => Fin (m + 1)) n
    have hfin : IsChain (· ≤ ·) (Set.Iic j : Set (Fin (n + 1))) :=
      isChain_of_trichotomous _
    have himg : IsChain (· ≤ ·) (e '' (Set.Iic j : Set (Fin (n + 1)))) := by
      refine IsChain.image_of_map_rel (· ≤ ·) (· ≤ ·) e ?_ hfin
      intro x y hxy
      change (⟨n, x⟩ : Σ m : ℕ, Fin (m + 1)) ≤ ⟨n, y⟩
      rw [Sigma.mk_le_mk_iff]
      exact hxy
    have hset : Set.Iic (⟨n, j⟩ : Σ n : ℕ, Fin (n + 1)) =
        e '' (Set.Iic j : Set (Fin (n + 1))) := by
      rw [← Finset.coe_Iic, Sigma.Iic_mk, Finset.coe_map, Finset.coe_Iic]
    rw [← hset] at himg
    have hsome : IsChain (· ≤ ·)
        (WithBot.some '' Set.Iic (⟨n, j⟩ : Σ n : ℕ, Fin (n + 1))) := by
      refine IsChain.image_of_map_rel (· ≤ ·) (· ≤ ·) WithBot.some ?_ himg
      intro x y hxy
      exact WithBot.coe_le_coe.2 hxy
    have hins : IsChain (· ≤ ·)
        (insert (⊥ : DisjointChainsPoset)
          (WithBot.some '' Set.Iic (⟨n, j⟩ : Σ n : ℕ, Fin (n + 1)))) :=
      hsome.insert fun _ _ _ => Or.inl bot_le
    have hgoal : insert (⊥ : DisjointChainsPoset)
        (WithBot.some '' Set.Iic (⟨n, j⟩ : Σ n : ℕ, Fin (n + 1))) =
        WithBot.some '' Set.Iic (⟨n, j⟩ : Σ n : ℕ, Fin (n + 1)) ∪ {⊥} := by
      rw [Set.insert_eq, Set.union_comm]
    rw [hgoal] at hins
    exact hins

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

/-- Over any semiring `K` in which `4 ≠ 3`, on `ℕ × ℕ` with the product order, `ζ ^ 2` is not a
reduced incidence function. Since `ζ` is reduced (`IncidenceAlgebra.isReducedFun_zeta`), the
reduced incidence functions of `ℕ × ℕ` are not closed under multiplication. -/
theorem not_isReducedFun_zeta_sq_prod_nat (K : Type*) [Semiring K] (h43 : (4 : K) ≠ 3) :
    ¬ (zeta K ^ 2 : IncidenceAlgebra K (ℕ × ℕ)).IsReducedFun := by
  intro h
  rw [IncidenceAlgebra.isReducedFun_def] at h
  have hgr : grade ℕ ((1, 1) : ℕ × ℕ) - grade ℕ (0, 0) =
      grade ℕ ((2, 0) : ℕ × ℕ) - grade ℕ (0, 0) := by
    simp [Prod.grade_eq_add]
  have heq := h (s := ((0, 0) : ℕ × ℕ)) (t := (1, 1)) (s' := ((0, 0) : ℕ × ℕ))
    (t' := (2, 0)) (by simp) (by simp) hgr
  rw [zeta_sq_prod_nat_diag, zeta_sq_prod_nat_axis] at heq
  exact h43 heq

/-! ### Products and Segre products of finite subsets -/

/-- In the product order on `Finset α × Finset β`, every interval `[s, t]` has
`(grade ℕ t - grade ℕ s)!` maximal chains. -/
theorem natCard_flag_Icc_prod_finset (α β : Type*)
    {s t : Finset α × Finset β} (hst : s ≤ t) :
    Nat.card (Flag (Set.Icc s t)) = (grade ℕ t - grade ℕ s).factorial := by
  classical
  let e := Finset.sumEquiv (α := α) (β := β)
  rw [← OrderIso.natCard_flag_Icc e.symm s t,
    Finset.natCard_flag_Icc (e.symm.monotone hst)]
  congr 1
  have ht : #(e.symm t) = grade ℕ t := by
    rw [← Finset.grade_eq, ← e.grade_apply (e.symm t), e.apply_symm_apply]
  have hs : #(e.symm s) = grade ℕ s := by
    rw [← Finset.grade_eq, ← e.grade_apply (e.symm s), e.apply_symm_apply]
  rw [ht, hs]

/-- For every pair of types `α` and `β`, the product order on `Finset α × Finset β`, graded by the
sum of cardinalities, is not binomial with factorial function `n ↦ (n!) ^ 2` (compare
`isBinomialPoset_prod_finset`, which gives factorial function `n ↦ n!`). -/
theorem not_isBinomialPoset_prod_finset_factorial_sq (α β : Type*) [DecidableEq α]
    [DecidableEq β] :
    ¬ IsBinomialPoset (Finset α × Finset β) fun n => n.factorial ^ 2 := by
  intro hs
  have h : IsBinomialPoset (Finset α × Finset β) Nat.factorial :=
    ⟨hs.infinite_chain, fun _ _ hst => natCard_flag_Icc_prod_finset α β hst⟩
  have h2 := congrFun (h.unique hs) 2
  norm_num at h2

/-- In the product order on `Finset α × Finset β`, every interval of length two has two maximal
chains: one in which the first component grows first, and one in which the second component does. -/
theorem natCard_flag_Icc_prod_finset_length_two (α β : Type*)
    {s t : Finset α × Finset β} (hst : s ≤ t)
    (hgrade : grade ℕ t = grade ℕ s + 2) :
    Nat.card (Flag (Set.Icc s t)) = 2 := by
  rw [natCard_flag_Icc_prod_finset α β hst, hgrade, Nat.add_sub_cancel_left]
  decide

/-- Every interval `[s, t]` in the Segre product `Finset α ∗ Finset β` of two types has
`(grade ℕ t - grade ℕ s)! ^ 2` maximal chains. -/
theorem natCard_flag_Icc_segreProduct_finset (α β : Type*)
    {s t : SegreProduct (Finset α) (Finset β)} (hst : s ≤ t) :
    Nat.card (Flag (Set.Icc s t)) = (grade ℕ t - grade ℕ s).factorial ^ 2 := by
  classical
  rw [SegreProduct.natCard_flag_Icc_eq_mul hst]
  have hst₁ : (s : Finset α × Finset β).1 ≤ (t : Finset α × Finset β).1 :=
    (SegreProduct.le_iff.1 hst).1
  have hst₂ : (s : Finset α × Finset β).2 ≤ (t : Finset α × Finset β).2 :=
    (SegreProduct.le_iff.1 hst).2
  rw [Finset.natCard_flag_Icc hst₁, Finset.natCard_flag_Icc hst₂]
  have hgr₁ : grade ℕ t - grade ℕ s =
      #((t : Finset α × Finset β).1) - #((s : Finset α × Finset β).1) := by
    simp only [Finset.grade_eq, SegreProduct.grade_eq_fst]
  have hgr₂ : grade ℕ t - grade ℕ s =
      #((t : Finset α × Finset β).2) - #((s : Finset α × Finset β).2) := by
    simp only [Finset.grade_eq, SegreProduct.grade_eq_snd]
  rw [← hgr₁, ← hgr₂, sq]

/-- Every interval of length two in the Segre product `Finset α ∗ Finset β` of two types has four
maximal chains, one for each pair of a middle element in each component. -/
theorem natCard_flag_Icc_segreProduct_finset_length_two (α β : Type*)
    {s t : SegreProduct (Finset α) (Finset β)}
    (hst : s ≤ t) (hgrade : grade ℕ t = grade ℕ s + 2) :
    Nat.card (Flag (Set.Icc s t)) = 4 := by
  rw [natCard_flag_Icc_segreProduct_finset α β hst, hgrade, Nat.add_sub_cancel_left]
  decide

end TauCeti
