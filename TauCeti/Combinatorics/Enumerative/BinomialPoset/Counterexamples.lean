/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.BinomialPoset.Segre
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MaximalChains
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Reduced
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.ZetaPolynomial
public import Mathlib.Data.Sigma.Interval
import Mathlib.Data.Finset.Sum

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
* The product order on `Finset α × Finset α` is binomial with factorial function `n ↦ n!`, not
  `n ↦ (n!) ^ 2`: the map `(S, T) ↦ S ⊕ T` is an order isomorphism with `Finset (α ⊕ α)`,
  and the interval from `(∅, ∅)` to a pair of singletons has `2` maximal chains, whereas a
  `2`-interval of `Finset α ∗ Finset α` has `4`.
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

/-- `⊥` has grade `0`, and the element `(n, i)` has grade `i + 1`. -/
instance : GradeMinOrder ℕ DisjointChainsPoset :=
  GradeMinOrder.ofCovBy
    (fun x => match x with | none => 0 | some a => a.2.val + 1)
    (fun a ha => by rw [isMin_iff_eq_bot.1 ha])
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
          simp only [Nat.add_assoc]
          omega

/-! ### The locally finite order -/

/-- A principal ideal is finite: the principal ideal of `⊥` is a singleton, and the principal
ideal of `(n, j)` is the image of the finite principal ideal of `(n, j)` in its chain, together
with `⊥`. -/
noncomputable instance : LocallyFiniteOrder DisjointChainsPoset := by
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
    exact ⟨((⟨k, Fin.last k⟩ : Σ n : ℕ, Fin (n + 1)) : DisjointChainsPoset), by simp⟩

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

/-- The square of the zeta function of `ℕ × ℕ` takes the value `4` on `[(0, 0), (1, 1)]`. -/
theorem zeta_sq_prod_nat_diag :
    ((zeta ℤ ^ 2 : IncidenceAlgebra ℤ (ℕ × ℕ)) (0, 0) (1, 1)) = 4 := by
  rw [sq, zeta_mul_zeta, Finset.Icc_prod_def]
  decide

/-- The square of the zeta function of `ℕ × ℕ` takes the value `3` on `[(0, 0), (2, 0)]`. -/
theorem zeta_sq_prod_nat_axis :
    ((zeta ℤ ^ 2 : IncidenceAlgebra ℤ (ℕ × ℕ)) (0, 0) (2, 0)) = 3 := by
  rw [sq, zeta_mul_zeta, Finset.Icc_prod_def]
  decide

/-- On `ℕ × ℕ` with the product order, the reduced incidence functions are not closed under
multiplication: `ζ` is reduced, but `ζ ^ 2` has different values `4` and `3` on the two intervals
`[(0, 0), (1, 1)]` and `[(0, 0), (2, 0)]` of length two. -/
theorem not_isReducedFun_zeta_sq_prod_nat :
    ¬ (zeta ℤ ^ 2 : IncidenceAlgebra ℤ (ℕ × ℕ)).IsReducedFun := by
  intro h
  rw [IncidenceAlgebra.isReducedFun_def] at h
  have hgr : grade ℕ ((1, 1) : ℕ × ℕ) - grade ℕ (0, 0) =
      grade ℕ ((2, 0) : ℕ × ℕ) - grade ℕ (0, 0) := by
    simp [Prod.grade_eq_add]
  have heq := h (s := ((0, 0) : ℕ × ℕ)) (t := (1, 1)) (s' := ((0, 0) : ℕ × ℕ))
    (t' := (2, 0)) (by simp) (by simp) hgr
  rw [zeta_sq_prod_nat_diag, zeta_sq_prod_nat_axis] at heq
  norm_num at heq

/-! ### Products and Segre products of finite subsets -/

/-- The product order on `Finset α × Finset α`, graded by the sum of cardinalities, is binomial
with factorial function `n ↦ n!`: the map `(S, T) ↦ S ⊕ T` is an order isomorphism with the
finite subsets of `α ⊕ α`. -/
theorem isBinomialPoset_prod_finset (α : Type*) [DecidableEq α] [Infinite α] :
    IsBinomialPoset (Finset α × Finset α) Nat.factorial :=
  (Finset.sumEquiv (α := α) (β := α)).isBinomialPoset (isBinomialPoset_finset (α ⊕ α))

/-- The product order on `Finset α × Finset α` is not binomial with factorial function
`n ↦ (n!) ^ 2`: when `α` is infinite it is binomial with factorial function `n ↦ n!`, and
`2! ≠ (2!) ^ 2`; when `α` is finite there is no infinite chain. -/
theorem not_isBinomialPoset_prod_finset_sq (α : Type*) [DecidableEq α] :
    ¬ IsBinomialPoset (Finset α × Finset α) fun n => n.factorial ^ 2 := by
  intro hs
  by_cases hα : Infinite α
  · have hfun := (isBinomialPoset_prod_finset α).unique hs
    have h2 := congrFun hfun 2
    norm_num at h2
  · have hfin : Finite α := not_infinite_iff_finite.1 hα
    let _ : Fintype α := Fintype.ofFinite α
    obtain ⟨f⟩ := hs.infinite_chain
    exact not_injective_infinite_finite f f.injective

/-- The product-order interval `[(∅, ∅), ({0}, {1})]` of `Finset ℕ × Finset ℕ` has two
maximal chains, through `({0}, ∅)` and through `(∅, {1})`. -/
theorem natCard_flag_Icc_prod_finset_example :
    Nat.card (Flag (Set.Icc ((∅, ∅) : Finset ℕ × Finset ℕ) ({0}, {1}))) = 2 := by
  rw [(isBinomialPoset_prod_finset ℕ).card_flag _ _ (by simp)]
  simp [Prod.grade_eq_add]

/-- The two-step interval of the Segre product `Finset ℕ ∗ Finset ℕ` from `(∅, ∅)` to
`({0, 1}, {0, 1})` has four maximal chains, one for each pair of singletons inside `{0, 1}`. -/
theorem natCard_flag_Icc_segreProduct_finset_example :
    Nat.card (Flag (Set.Icc (⟨(∅, ∅), by simp⟩ : SegreProduct (Finset ℕ) (Finset ℕ))
      ⟨({0, 1}, {0, 1}), by simp⟩)) = 4 := by
  let s : SegreProduct (Finset ℕ) (Finset ℕ) := ⟨(∅, ∅), by simp⟩
  let t : SegreProduct (Finset ℕ) (Finset ℕ) := ⟨({0, 1}, {0, 1}), by simp⟩
  have hle : s ≤ t := by
    rw [SegreProduct.le_iff]
    simp [s, t]
  change Nat.card (Flag (Set.Icc s t)) = 4
  rw [(isBinomialPoset_segreProduct_finset ℕ ℕ).card_flag s t hle]
  have hgrs : grade ℕ s = 0 := by
    rw [SegreProduct.grade_eq_fst]
    simp [s]
  have hgrt : grade ℕ t = 2 := by
    rw [SegreProduct.grade_eq_fst]
    simp [t]
  rw [hgrs, hgrt]
  norm_num

/-- The Segre product `ℕ ∗ ℕ` of two copies of `ℕ` is isomorphic to `ℕ`. -/
def segreProductNatOrderIso : TauCeti.SegreProduct ℕ ℕ ≃o ℕ :=
  (StrictMono.orderIsoOfRightInverse
    (fun n : ℕ => (⟨(n, n), by simp⟩ : TauCeti.SegreProduct ℕ ℕ))
    (fun _ _ h => TauCeti.SegreProduct.lt_iff.2 ⟨h, h⟩)
    (fun x => x.val.1) fun x => by
      rcases x with ⟨⟨a, b⟩, hab⟩
      simp only [grade_self] at hab
      subst hab
      rfl).symm

end TauCeti
