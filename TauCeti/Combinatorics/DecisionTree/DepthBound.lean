/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecisionTree.Nisan

/-!
# Decision-tree complexity from certificates and block sensitivity

Let `f : (Fin n → Bool) → Bool` be a Boolean function and `b : Bool`. This file proves that the
decision-tree complexity is at most the `b`-certificate complexity times the block sensitivity,
`D(f) ≤ C^(b)(f) · bs(f)`, and derives `D(f) ≤ s(f) · bs(f)² ≤ bs(f)³` and
`D(f) ≤ C^(0)(f) · C^(1)(f)`. So decision-tree complexity, certificate complexity, sensitivity and
block sensitivity are polynomially related, up to the question of bounding `bs(f)` by `s(f)`.

The tree behind the bound queries the variables of a certificate `S` at an input `x` with
`f x = b`. If the answers agree with `x`, the value is `b`. If they do not, the function left by
the answers has, at each input `y` where its value is not `b`, block sensitivity smaller than
that of `f` at the input agreeing with the answers on `S` and with `y` elsewhere: the variables of
`S` where the answers differ from `x` form one more sensitive block for `f`, disjoint from the
sensitive blocks of the restriction, which may be taken outside `S`. Fixing variables does not
raise `C^(b)`, so induction on the largest block sensitivity at an input where the value is not
`b` gives the bound.

## Main results

* `TauCeti.blockSensitivityAt_piecewise_lt`: fixing the variables of a certificate at `x` to
  values on which `f` differs from `f x` lowers the block sensitivity.
* `TauCeti.decisionTreeDepth_le_certComplexityOn_mul_of_forall_blockSensitivityAt_le`: `D(f)` is
  at most `C^(b)(f)` times any bound on the block sensitivity at the inputs where `f` does not
  take the value `b`.
* `TauCeti.decisionTreeDepth_le_certComplexityOn_mul_blockSensitivity`:
  `D(f) ≤ C^(b)(f) · bs(f)`.
* `TauCeti.decisionTreeDepth_le_sensitivity_mul_blockSensitivity_sq`: `D(f) ≤ s(f) · bs(f)²`.
* `TauCeti.decisionTreeDepth_le_blockSensitivity_pow_three`: `D(f) ≤ bs(f)³`.
* `TauCeti.decisionTreeDepth_le_certComplexityOn_mul`: `D(f) ≤ C^(0)(f) · C^(1)(f)`.

## References

* Robert Beals, Harry Buhrman, Richard Cleve, Michele Mosca and Ronald de Wolf, *Quantum lower
  bounds by polynomials*, Journal of the ACM 48 (2001), 778–797, Lemma 5.3.
* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Theorem 11 and Corollaries 1 and 2.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ} {f : (Fin n → Bool) → Bool}

/-- Let `S` be a certificate for `f` at `x`, and let `y'` be the input `S.piecewise a y`, which
agrees with `a` on `S` and with `y` elsewhere. If `f y' ≠ f x`, then the function obtained from
`f` by fixing the variables of `S` to the values of `a` has smaller block sensitivity at `y` than
`f` has at `y'`. -/
theorem blockSensitivityAt_piecewise_lt {x a y : Fin n → Bool} {S : Finset (Fin n)}
    (hS : IsCertificate f x S) (hy : f (S.piecewise a y) ≠ f x) :
    blockSensitivityAt (fun z => f (S.piecewise a z)) y <
      blockSensitivityAt f (S.piecewise a y) := by
  classical
  obtain ⟨𝓑, h𝓑, hg, hcard⟩ := exists_card_eq_blockSensitivityAt (fun z => f (S.piecewise a z)) y
  -- A sensitive block `B` of the restriction at `y` gives the sensitive block `B \ S` of `f`.
  have hflip (B : Finset (Fin n)) :
      flipBlock (S.piecewise a y) (B \ S) = S.piecewise a (flipBlock y B) := by
    ext i
    by_cases hiS : i ∈ S <;> by_cases hiB : i ∈ B <;> simp [hiS, hiB]
  have hsens (B) (hB : B ∈ 𝓑) :
      f (flipBlock (S.piecewise a y) (B \ S)) ≠ f (S.piecewise a y) := by
    rw [hflip]
    exact hg B hB
  have hinj : Set.InjOn (· \ S) (𝓑 : Set (Finset (Fin n))) := fun B hB C hC hBC => by
    by_contra h
    have : Disjoint (B \ S) (C \ S) := (h𝓑 hB hC h).mono sdiff_subset sdiff_subset
    rw [show B \ S = C \ S from hBC, disjoint_self] at this
    exact (nonempty_of_flipBlock_ne (hsens C hC)).ne_empty this
  -- The variables of `S` where `y'` differs from `x` form one more sensitive block.
  have hlt := card_lt_blockSensitivityAt (f := f) (x := S.piecewise a y) (𝓑 := 𝓑.image (· \ S))
    (D := {i ∈ S | S.piecewise a y i ≠ x i}) ?_ ?_ ?_ ?_
  · rwa [card_image_of_injOn hinj, hcard] at hlt
  · rw [coe_image]
    rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ hBC
    exact (h𝓑 hB hC (ne_of_apply_ne (· \ S) hBC)).mono sdiff_subset sdiff_subset
  · simpa using hsens
  · rw [hS.apply_eq fun i hi => ?_]
    · exact hy.symm
    cases h₁ : S.piecewise a y i <;> cases h₂ : x i <;> simp [flipBlock_apply, hi, h₂]
  · simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun B _ => disjoint_sdiff.mono_left (filter_subset _ _)

/-- The decision-tree complexity is at most `C^(b)(f)` times `k` when the block sensitivity of
`f` is at most `k` at every input where `f` does not take the value `b`. -/
theorem decisionTreeDepth_le_certComplexityOn_mul_of_forall_blockSensitivityAt_le {b : Bool}
    {k : ℕ} (hk : ∀ y, f y ≠ b → blockSensitivityAt f y ≤ k) :
    decisionTreeDepth f ≤ certComplexityOn f b * k := by
  induction k generalizing f with
  | zero =>
    -- `f` is constant.
    refine (decisionTreeDepth_eq_zero_iff.2 ?_).trans_le (Nat.zero_le _)
    by_cases h : ∃ y, f y ≠ b
    · obtain ⟨y, hy⟩ := h
      exact ⟨f y, funext (blockSensitivityAt_eq_zero_iff.1 (Nat.le_zero.1 (hk y hy)))⟩
    · push Not at h
      exact ⟨b, funext h⟩
  | succ k ih =>
    by_cases h : ∃ x, f x = b
    · -- Query a smallest certificate at an input with the value `b`, then use induction.
      obtain ⟨x, hx⟩ := h
      obtain ⟨S, hS, hcard⟩ := exists_isCertificate_card_eq f x
      refine (decisionTreeDepth_le_card_add S (d := certComplexityOn f b * k) fun a => ?_).trans ?_
      · refine (ih fun y hy => Nat.lt_succ_iff.1 ?_).trans
          (Nat.mul_le_mul_right k certComplexityOn_piecewise_le)
        exact (blockSensitivityAt_piecewise_lt hS (hx ▸ hy)).trans_le (hk _ hy)
      · rw [hcard, Nat.mul_succ, Nat.add_comm]
        exact Nat.add_le_add_left (certComplexityAt_le_certComplexityOn hx) _
    · -- `f` is constant.
      push Not at h
      refine (decisionTreeDepth_eq_zero_iff.2 ⟨!b, funext fun x => ?_⟩).trans_le (Nat.zero_le _)
      cases b <;> simpa using h x

variable (f) in
/-- **Depth from certificates and block sensitivity.** For each value `b`, the decision-tree
complexity is at most the `b`-certificate complexity times the block sensitivity:
`D(f) ≤ C^(b)(f) · bs(f)`. -/
theorem decisionTreeDepth_le_certComplexityOn_mul_blockSensitivity (b : Bool) :
    decisionTreeDepth f ≤ certComplexityOn f b * blockSensitivity f :=
  decisionTreeDepth_le_certComplexityOn_mul_of_forall_blockSensitivityAt_le fun y _ =>
    blockSensitivityAt_le_blockSensitivity f y

variable (f) in
/-- The decision-tree complexity is at most sensitivity times the square of block sensitivity:
`D(f) ≤ s(f) · bs(f)²`. -/
theorem decisionTreeDepth_le_sensitivity_mul_blockSensitivity_sq :
    decisionTreeDepth f ≤ sensitivity f * blockSensitivity f ^ 2 := by
  refine (decisionTreeDepth_le_certComplexityOn_mul_blockSensitivity f true).trans ?_
  rw [sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((certComplexityOn_le_certComplexity f true).trans
    (certComplexity_le_sensitivity_mul_blockSensitivity f))

variable (f) in
/-- The decision-tree complexity is at most the cube of block sensitivity: `D(f) ≤ bs(f)³`. -/
theorem decisionTreeDepth_le_blockSensitivity_pow_three :
    decisionTreeDepth f ≤ blockSensitivity f ^ 3 := by
  refine (decisionTreeDepth_le_sensitivity_mul_blockSensitivity_sq f).trans ?_
  rw [pow_succ' _ 2]
  exact Nat.mul_le_mul_right _ (sensitivity_le_blockSensitivity f)

variable (f) in
/-- The decision-tree complexity is at most the product of the certificate complexities on the
two values: `D(f) ≤ C^(0)(f) · C^(1)(f)`. -/
theorem decisionTreeDepth_le_certComplexityOn_mul :
    decisionTreeDepth f ≤ certComplexityOn f false * certComplexityOn f true := by
  -- `bs(f) ≤ C(f)`, which is the larger of `C^(0)(f)` and `C^(1)(f)`.
  rcases le_max_iff.1 ((blockSensitivity_le_certComplexity f).trans_eq
      (certComplexity_eq_max f)) with h | h
  · rw [Nat.mul_comm]
    exact (decisionTreeDepth_le_certComplexityOn_mul_blockSensitivity f true).trans
      (Nat.mul_le_mul_left _ h)
  · exact (decisionTreeDepth_le_certComplexityOn_mul_blockSensitivity f false).trans
      (Nat.mul_le_mul_left _ h)

end TauCeti
