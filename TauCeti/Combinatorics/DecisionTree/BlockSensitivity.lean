/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.BooleanFunction.Degree
public import TauCeti.Combinatorics.DecisionTree.Sensitivity
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Pairwise
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.IntegerPointBound
import TauCeti.Combinatorics.BooleanFunction.Symmetrization
import TauCeti.Combinatorics.DecisionTree.Huang
import TauCeti.Data.Fintype.BoolFun

/-!
# Block sensitivity is polynomially bounded in the degree and in the sensitivity

For a Boolean function `f` let `bs(f)` be its block sensitivity, `deg(f)` its exact degree and
`s(f)` its sensitivity. This file proves the inequality of Nisan and Szegedy, `bs(f) ≤ 2 deg(f)²`,
by the polynomial method. With the sensitivity theorem `deg(f) ≤ s(f)²` it gives
`bs(f) ≤ 2 s(f)⁴`. Since `s(f) ≤ bs(f)`, sensitivity and block sensitivity are polynomially
related.

Suppose first that a function `g` of `m` variables changes its value at the all-false input when
any single variable is flipped, say from `false` to `true`. The symmetrization `r` of a
representing polynomial of `g` has `r(0) = 0`, `r(1) = 1` and `0 ≤ r(k) ≤ 1` for the integers
`0 ≤ k ≤ m`. So `r′` takes the value `1` between `0` and `1`, and the bound for polynomials bounded
at integer points gives `m ≤ 2 deg(r)² ≤ 2 deg(g)²`.

In general let `B₁, …, B_m` be disjoint sensitive blocks of `f` at an input `a`. The function `g` of
`m` variables that flips in `a` the blocks whose variable is `true` and then applies `f` is of the
first kind. Each variable of `f` is replaced by a constant, a variable or the negation of a
variable, so `deg(g) ≤ deg(f)`.

## Main statements

* `TauCeti.blockSensitivity_le_two_mul_exactDegree_sq`: the Nisan–Szegedy inequality,
  `bs(f) ≤ 2 deg(f)²`.
* `TauCeti.blockSensitivity_le_two_mul_sensitivity_pow_four`: `bs(f) ≤ 2 s(f)⁴`.

## References

* Noam Nisan and Mario Szegedy, *On the degree of Boolean functions as real polynomials*,
  Computational Complexity 4 (1994), 301–313.
* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Theorem 4, p. 11 of the authors'
  preprint, whose proof is followed here.
* Hao Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Annals of Mathematics 190 (2019), 949–955; arXiv:1907.00847, version 1, Theorem 1.5, p. 3.
-/

public section

open Finset MvPolynomial

open scoped Polynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetrization of a Boolean function `g`: a polynomial in one variable of degree at most
`deg(g)` whose value at `k` is the proportion of the points of weight `k` at which `g` is `true`. -/
private theorem exists_natDegree_le_exactDegree_eval_mul_choose (g : (ι → Bool) → Bool) :
    ∃ r : ℝ[X], r.natDegree ≤ exactDegree g ∧ ∀ k : ℕ,
      r.eval (k : ℝ) * ((Fintype.card ι).choose k : ℝ) =
        #{x : ι → Bool | #{i | x i = true} = k ∧ g x = true} := by
  obtain ⟨p, hp, hpg⟩ := exists_totalDegree_eq_exactDegree g
  obtain ⟨r, hr, hrk⟩ := exists_natDegree_le_eval_mul_choose p
  refine ⟨r, hr.trans_eq hp, fun k ↦ (hrk k).trans ?_⟩
  simp only [hpg.eval_bit]
  rw [← filter_filter, natCast_card_filter]

/-- If flipping any single variable changes the value of `g` at the all-false input from `false` to
`true`, then `g` has at most `2 deg(g)²` variables. -/
private theorem card_le_two_mul_exactDegree_sq {g : (ι → Bool) → Bool}
    (h₀ : g (fun _ ↦ false) = false) (h₁ : ∀ i, g (bitFlip i fun _ ↦ false) = true) :
    Fintype.card ι ≤ 2 * exactDegree g ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm | hm
  · simp [hm]
  obtain ⟨r, hr, hrk⟩ := exists_natDegree_le_exactDegree_eval_mul_choose g
  have hcard (k : ℕ) : #{x : ι → Bool | #{i | x i = true} = k} = (Fintype.card ι).choose k := by
    simpa using Fintype.card_filter_card_eq_true_and_forall_mem (∅ : Finset ι) k.zero_le
  have hr₀ : r.eval 0 = 0 := by
    have hempty : ({x : ι → Bool | #{i | x i = true} = 0 ∧ g x = true} : Finset _) = ∅ := by
      refine filter_eq_empty_iff.2 fun x _ hx ↦ ?_
      have hx₀ : x = fun _ ↦ false := by
        funext i
        simpa using filter_eq_empty_iff.1 (card_eq_zero.1 hx.1) (mem_univ i)
      simp [hx₀, h₀] at hx
    have h := hrk 0
    rw [hempty] at h
    simpa using h
  have hr₁ : r.eval 1 = 1 := by
    have hall : ({x : ι → Bool | #{i | x i = true} = 1 ∧ g x = true} : Finset _) =
        ({x : ι → Bool | #{i | x i = true} = 1} : Finset _) := by
      refine filter_congr fun x _ ↦ and_iff_left_of_imp fun hx ↦ ?_
      obtain ⟨i, hi⟩ := card_eq_one.1 hx
      convert h₁ i
      funext j
      have hj : x j = true ↔ j = i := by simpa using Finset.ext_iff.1 hi j
      by_cases hji : j = i <;> simp_all [bitFlip_apply]
    have h := hrk 1
    rw [hall, hcard, Nat.cast_one] at h
    exact (mul_eq_right₀ (by simpa using hm.ne')).1 h
  have hr_mem : ∀ k ≤ Fintype.card ι, r.eval (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
    have hpos : (0 : ℝ) < (Fintype.card ι).choose k := by exact_mod_cast Nat.choose_pos hk
    rw [eq_div_of_mul_eq hpos.ne' (hrk k)]
    refine ⟨by positivity, (div_le_one hpos).2 ?_⟩
    rw [← hcard k, ← filter_filter]
    exact_mod_cast card_filter_le _ _
  -- The derivative of `r` takes the value `1` between `0` and `1`.
  obtain ⟨x, hx, hslope⟩ := exists_deriv_eq_slope (fun t ↦ r.eval t) zero_lt_one
    (Polynomial.continuous r).continuousOn (Polynomial.differentiable r).differentiableOn
  rw [Polynomial.deriv, hr₀, hr₁, sub_zero, div_one] at hslope
  have hm₁ : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  have h := Polynomial.mul_le_natDegree_sq_mul hr_mem ⟨hx.1.le, hx.2.le.trans hm₁⟩ zero_le_one
    (by rw [hslope, abs_one])
  have h' : Fintype.card ι ≤ 2 * r.natDegree ^ 2 := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith
  exact h'.trans (by gcongr)

variable {n : ℕ}

/-- For pairwise disjoint blocks `B`, flipping in `a` those blocks `B` with `y B = true` and then
applying `f` gives a function of `y` of degree at most `deg(f)`. -/
private theorem exactDegree_flipBlock_biUnion_le (f : (Fin n → Bool) → Bool) (a : Fin n → Bool)
    {𝓑 : Finset (Finset (Fin n))} (h𝓑 : (𝓑 : Set (Finset (Fin n))).PairwiseDisjoint id) :
    exactDegree (fun y : 𝓑 → Bool ↦
      f (flipBlock a (({B | y B = true} : Finset 𝓑).biUnion (·.val)))) ≤ exactDegree f := by
  refine exactDegree_comp_le f fun i ↦ ?_
  by_cases hi : ∃ B : 𝓑, i ∈ B.val
  · obtain ⟨B, hB⟩ := hi
    -- The variable `i` is flipped exactly when `y B` is `true`.
    have hmem (y : 𝓑 → Bool) :
        i ∈ ({B | y B = true} : Finset 𝓑).biUnion (·.val) ↔ y B = true := by
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨C, hC, hiC⟩ ↦ ?_, fun hy ↦ ⟨B, hy, hB⟩⟩
      rwa [Subtype.ext (h𝓑.elim_finset B.property C.property i hB hiC)]
    have hX : ExactlyRepresents (X B : MvPolynomial 𝓑 ℝ) fun y ↦ y B :=
      exactlyRepresents_iff.2 fun y ↦ by rw [eval_X, bit_def]
    have hval (y : 𝓑 → Bool) :
        flipBlock a (({B | y B = true} : Finset 𝓑).biUnion (·.val)) i =
          if y B then !a i else a i := by
      rw [flipBlock_apply]
      exact if_congr (hmem y) rfl rfl
    simp only [hval]
    cases a i
    · exact ⟨X B, (totalDegree_X B).le, by simpa using hX⟩
    · exact ⟨1 - X B, (totalDegree_sub _ _).trans (by simp), by simpa using hX.one_sub⟩
  · have hval (y : 𝓑 → Bool) :
        flipBlock a (({B | y B = true} : Finset 𝓑).biUnion (·.val)) i = a i :=
      flipBlock_apply_of_notMem fun h ↦ hi ((mem_biUnion.1 h).imp fun _ ↦ And.right)
    simp only [hval]
    exact ⟨_, (totalDegree_C _).trans_le zero_le_one, exactlyRepresents_C_ite (a i)⟩

/-- **The Nisan–Szegedy inequality.** The block sensitivity of a Boolean function is at most twice
the square of its degree. -/
theorem blockSensitivity_le_two_mul_exactDegree_sq (f : (Fin n → Bool) → Bool) :
    blockSensitivity f ≤ 2 * exactDegree f ^ 2 := by
  refine blockSensitivity_le_iff.2 fun a ↦ ?_
  obtain ⟨𝓑, hd, hs, hcard⟩ := exists_card_eq_blockSensitivityAt f a
  have key (g : (Fin n → Bool) → Bool) (ha : g a = false)
      (hg : ∀ B ∈ 𝓑, g (flipBlock a B) = true) : #𝓑 ≤ 2 * exactDegree g ^ 2 := by
    have hsingle (B : 𝓑) : ({C | bitFlip B (fun _ ↦ false) C = true} : Finset 𝓑) = {B} := by
      ext C
      by_cases h : C = B <;> simp [bitFlip_apply, h]
    have h := card_le_two_mul_exactDegree_sq (g := fun y : 𝓑 → Bool ↦
      g (flipBlock a (({B | y B = true} : Finset 𝓑).biUnion (·.val)))) (by simpa using ha)
      fun B ↦ by simpa only [hsingle, singleton_biUnion] using hg B.val B.property
    rw [Fintype.card_coe] at h
    exact h.trans (by gcongr; exact exactDegree_flipBlock_biUnion_le g a hd)
  rw [← hcard]
  -- Negating `f` changes neither its degree nor its sensitive blocks.
  cases ha : f a
  · exact key f ha fun B hB ↦ by simpa [ha] using hs B hB
  · rw [← exactDegree_not f]
    exact key _ (by simp [ha]) fun B hB ↦ by simpa [ha] using hs B hB

/-- **Block sensitivity is polynomially bounded in sensitivity**: `bs(f) ≤ 2 s(f)⁴`. -/
theorem blockSensitivity_le_two_mul_sensitivity_pow_four (f : (Fin n → Bool) → Bool) :
    blockSensitivity f ≤ 2 * sensitivity f ^ 4 :=
  calc blockSensitivity f ≤ 2 * exactDegree f ^ 2 := blockSensitivity_le_two_mul_exactDegree_sq f
    _ ≤ 2 * (sensitivity f ^ 2) ^ 2 := by
      gcongr
      exact exactDegree_le_sensitivity_sq f
    _ = 2 * sensitivity f ^ 4 := by rw [← pow_mul]

end TauCeti
