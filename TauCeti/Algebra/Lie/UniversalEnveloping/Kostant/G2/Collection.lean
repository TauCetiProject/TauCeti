/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.RingTheory.DividedPowers.RootString.G2.ShortPair
public import TauCeti.RingTheory.DividedPowers.RootString.G2.Signed
public import Mathlib.Algebra.Lie.BaseChange
import TauCeti.Algebra.Lie.Chevalley.G2
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootCollection
import TauCeti.Algebra.Ring.Opposite
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.Coordinates

/-!
# Collection of Chevalley root divided powers in G₂ configurations

This file proves the two collection formulas for divided powers of Chevalley root vectors that
occur only in type G₂. They hold in the rational enveloping algebra of the integral Chevalley
Lie algebra on the full cocharacter lattice, for a supplied table of structure constants.

* In the triple string, `α` is short, `β` is long, and the corrections lie at `α + β`,
  `2α + β`, `3α + β` and `3α + 2β`. The formulas for both orders of the factors are given.
* In the short pair, `α` and `β` are short with short sum, and the corrections lie at `α + β`,
  `2α + β` and `α + 2β`. This configuration is symmetric in `α` and `β`, so exchanging the two
  roots gives the formula for the other order.

The hypotheses are the equations between the roots that occur. The string lengths, the absolute
values of the structure constants and the vanishing of the remaining brackets follow from them,
so the root datum may have other components and its coroots need not span the cocharacter
lattice. All coefficients are integers: products of table entries and their signs and, for the
short pair, powers of two and three. They include a separate sign for the bracket at the highest
root.

The versions with `eq_swap_add` in their names isolate the swapped product. The remaining terms
have strictly smaller total divided-power degree by `TauCeti.Associative.chainG2Index_degree_lt`,
`TauCeti.Associative.chainG2Index_reverse_degree_lt` and
`TauCeti.Associative.g2ShortPairIndex_degree_lt`. The remaining pairs of independent roots
are treated in `TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootCollection`.

The associative identities are `TauCeti.Associative.dividedPower_mul_dividedPower_of_g2_zsmul` and
`TauCeti.Associative.dividedPower_mul_dividedPower_of_g2_short_pair`. The bracket relations in the
enveloping algebra and the passage to the opposite algebra for the reversed order follow
`TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootCollection`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2 and Theorem 5.2.2.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4--6, Plate IX.
-/

public section

open scoped TensorProduct
open TauCeti.Associative Finset

namespace RootPairing.ChevalleyLieAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

local notation "Lℚ" => ℚ ⊗[ℤ] ChevalleyLieAlgebra c
local notation "e" => (fun i : ι ↦ _root_.UniversalEnvelopingAlgebra.ι ℚ
  ((1 : ℚ) ⊗ₜ[ℤ] root c i))

variable {α β γ δ ε ζ : ι}

section TripleString

variable (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
  (hε : P.root ε = P.root α + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ)
include hγ hδ hε hζ

private theorem g2_triple_brackets :
    (e α * e β = e β * e α + c.structConst α β • e γ) ∧
      (e α * e γ = e γ * e α + 2 • ((c.structConst α γ).sign • e δ)) ∧
      (e α * e δ = e δ * e α + 3 • ((c.structConst α δ).sign • e ε)) ∧
      (e δ * e γ = e γ * e δ + 3 • ((c.structConst δ γ).sign • e ζ)) := by
  have h := three_le_chainTopCoeff_of_root_eq_add hγ hδ hε
  exact ⟨ι_root_mul_ι_root_of_root_eq_add c hγ,
    ι_root_mul_ι_root_of_natAbs_structConst_eq c hδ
      (c.natAbs_structConst_eq_two_of_three_le_chainTopCoeff h hγ hδ),
    ι_root_mul_ι_root_of_natAbs_structConst_eq c hε
      (c.natAbs_structConst_eq_three_of_three_le_chainTopCoeff h hγ hδ),
    ι_root_mul_ι_root_of_natAbs_structConst_eq c hζ
      (c.natAbs_structConst_eq_three_of_three_le_chainTopCoeff' h hγ hδ)⟩

private theorem g2_triple_commute :
    Commute (e α) (e ε) ∧ Commute (e α) (e ζ) ∧ Commute (e β) (e γ) ∧
      Commute (e δ) (e ε) ∧ Commute (e γ) (e ζ) ∧ Commute (e δ) (e ζ) ∧
      Commute (e ε) (e ζ) := by
  let := c.isReduced
  let g := EmbeddedG2.ofThreeLeChainTopCoeff P β α
    (three_le_chainTopCoeff_of_root_eq_add hγ hδ hε)
  -- The sum of the two roots is a combination of `α` and `β` outside the G₂ table, and it is
  -- nonzero because `α` and `β` are independent.
  have hc (i j : ι) (a b : ℤ) (hab : ![a, b] ∉ EmbeddedG2.allCoeffs) (hb : b ≠ 0)
      (hs : P.root i + P.root j = a • P.root α + b • P.root β) : Commute (e i) (e j) := by
    refine commute_ι_root_ι_root c ?_ fun h ↦ hb ?_
    · have hmem := EmbeddedG2.smul_shortRoot_add_smul_longRoot_mem_range_root_iff P a b
      simp only [g, EmbeddedG2.shortRoot, EmbeddedG2.longRoot,
        EmbeddedG2.ofThreeLeChainTopCoeff_short, EmbeddedG2.ofThreeLeChainTopCoeff_long] at hmem
      rwa [hs, hmem]
    · exact ((P.linearIndependent_of_root_eq_add_of_root_eq_add hγ hδ).eq_zero_of_pair
        (hs.symm.trans h)).2
  exact ⟨hc α ε 4 1 (by decide) (by decide) (by rw [hε, hδ, hγ]; module),
    hc α ζ 4 2 (by decide) (by decide) (by rw [hζ, hδ, hγ]; module),
    hc β γ 1 2 (by decide) (by decide) (by rw [hγ]; module),
    hc δ ε 5 2 (by decide) (by decide) (by rw [hε, hδ, hγ]; module),
    hc γ ζ 4 3 (by decide) (by decide) (by rw [hζ, hδ, hγ]; module),
    hc δ ζ 5 3 (by decide) (by decide) (by rw [hζ, hδ, hγ]; module),
    hc ε ζ 6 3 (by decide) (by decide) (by rw [hζ, hε, hδ, hγ]; module)⟩

/-- Collection for a short root `α` and a long root `β` in a triple string. The correction
factors lie at `γ = α + β`, `δ = 2α + β`, `ε = 3α + β` and `ζ = 3α + 2β`. The last coefficient
contains the sign of the table entry at `(δ, γ)`. -/
theorem dividedPower_root_mul_dividedPower_root_of_g2_triple (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e β) =
      ∑ p ∈ chainG2Index m n,
        (c.structConst α β ^ p.1 *
          (c.structConst α β * (c.structConst α γ).sign) ^ p.2.1 *
          (c.structConst α β * (c.structConst α γ).sign * (c.structConst α δ).sign) ^ p.2.2.1 *
          (c.structConst α β ^ 2 * (c.structConst α γ).sign *
            (c.structConst δ γ).sign) ^ p.2.2.2) •
          (dividedPower (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) (e β) *
            dividedPower p.1 (e γ) * dividedPower p.2.1 (e δ) *
            dividedPower p.2.2.1 (e ε) * dividedPower p.2.2.2 (e ζ) *
            dividedPower (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2) (e α)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := g2_triple_brackets c hγ hδ hε hζ
  obtain ⟨h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := g2_triple_commute c hγ hδ hε hζ
  exact dividedPower_mul_dividedPower_of_g2_zsmul _ _ _ _
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ m n

/-- Collection for a long root `β` and a short root `α` in a triple string. Compared with
`dividedPower_root_mul_dividedPower_root_of_g2_triple`, the factors occur in the opposite order,
and the coefficient bases at `γ = α + β` and `ε = 3α + β` are negated. -/
theorem dividedPower_root_mul_dividedPower_root_of_g2_reverse_triple (m n : ℕ) :
    dividedPower n (e β) * dividedPower m (e α) =
      ∑ p ∈ chainG2Index m n,
        ((-c.structConst α β) ^ p.1 *
          (c.structConst α β * (c.structConst α γ).sign) ^ p.2.1 *
          (-(c.structConst α β * (c.structConst α γ).sign *
            (c.structConst α δ).sign)) ^ p.2.2.1 *
          (c.structConst α β ^ 2 * (c.structConst α γ).sign *
            (c.structConst δ γ).sign) ^ p.2.2.2) •
          (dividedPower (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2) (e α) *
            dividedPower p.2.2.2 (e ζ) * dividedPower p.2.2.1 (e ε) *
            dividedPower p.2.1 (e δ) * dividedPower p.1 (e γ) *
            dividedPower (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) (e β)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := g2_triple_brackets c hγ hδ hε hζ
  obtain ⟨h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := g2_triple_commute c hγ hδ hε hζ
  replace h₁ := MulOpposite.op_mul_op_eq_op_mul_op_add_neg_op h₁
  replace h₂ := MulOpposite.op_mul_op_eq_op_mul_op_add_neg_op h₂
  replace h₃ := MulOpposite.op_mul_op_eq_op_mul_op_add_neg_op h₃
  replace h₄ := MulOpposite.op_mul_op_eq_op_mul_op_add_neg_op h₄
  simp only [MulOpposite.op_smul] at h₁ h₂ h₃ h₄
  rw [← neg_smul] at h₁
  rw [← smul_neg, ← neg_smul] at h₂ h₃ h₄
  have h := dividedPower_mul_dividedPower_of_g2_zsmul
    (-c.structConst α β) (-(c.structConst α γ).sign)
    (-(c.structConst α δ).sign) (-(c.structConst δ γ).sign)
    h₁ h₂ h₃ h₄ h₅.op h₆.op h₇.op h₈.op h₉.op h₁₀.op h₁₁.op m n
  -- Opposite multiplication reverses every factor; its powers and scalar action are unchanged.
  simpa only [MulOpposite.unop_mul, Finset.unop_sum, MulOpposite.unop_smul,
    MulOpposite.unop_op, MulOpposite.unop_dividedPower, mul_assoc, neg_mul_neg, mul_neg,
    neg_mul, neg_sq, neg_neg] using congrArg MulOpposite.unop h

/-- Isolate the swapped leading product in the collection of a triple string. The remaining terms
have smaller total degree by `TauCeti.Associative.chainG2Index_degree_lt`. -/
theorem dividedPower_root_mul_dividedPower_root_eq_swap_add_of_g2_triple (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e β) =
      dividedPower n (e β) * dividedPower m (e α) +
        ∑ p ∈ (chainG2Index m n).erase 0,
          (c.structConst α β ^ p.1 *
            (c.structConst α β * (c.structConst α γ).sign) ^ p.2.1 *
            (c.structConst α β * (c.structConst α γ).sign * (c.structConst α δ).sign) ^ p.2.2.1 *
            (c.structConst α β ^ 2 * (c.structConst α γ).sign *
              (c.structConst δ γ).sign) ^ p.2.2.2) •
            (dividedPower (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) (e β) *
              dividedPower p.1 (e γ) * dividedPower p.2.1 (e δ) *
              dividedPower p.2.2.1 (e ε) * dividedPower p.2.2.2 (e ζ) *
              dividedPower (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2) (e α)) := by
  rw [dividedPower_root_mul_dividedPower_root_of_g2_triple c hγ hδ hε hζ,
    ← add_sum_erase (chainG2Index m n) _ (a := 0) (by simp)]
  simp only [Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one, mul_zero, tsub_zero,
    dividedPower_zero, one_smul]

/-- Isolate the swapped leading product in the reversed collection of a triple string. The
remaining terms have smaller total degree by
`TauCeti.Associative.chainG2Index_reverse_degree_lt`. -/
theorem dividedPower_root_mul_dividedPower_root_eq_swap_add_of_g2_reverse_triple (m n : ℕ) :
    dividedPower n (e β) * dividedPower m (e α) =
      dividedPower m (e α) * dividedPower n (e β) +
        ∑ p ∈ (chainG2Index m n).erase 0,
          ((-c.structConst α β) ^ p.1 *
            (c.structConst α β * (c.structConst α γ).sign) ^ p.2.1 *
            (-(c.structConst α β * (c.structConst α γ).sign *
              (c.structConst α δ).sign)) ^ p.2.2.1 *
            (c.structConst α β ^ 2 * (c.structConst α γ).sign *
              (c.structConst δ γ).sign) ^ p.2.2.2) •
            (dividedPower (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2) (e α) *
              dividedPower p.2.2.2 (e ζ) * dividedPower p.2.2.1 (e ε) *
              dividedPower p.2.1 (e δ) * dividedPower p.1 (e γ) *
              dividedPower (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) (e β)) := by
  rw [dividedPower_root_mul_dividedPower_root_of_g2_reverse_triple c hγ hδ hε hζ,
    ← add_sum_erase (chainG2Index m n) _ (a := 0) (by simp)]
  simp only [Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one, mul_zero, tsub_zero,
    dividedPower_zero, one_smul]

/-- The short-pair formula at the roots `α` and `γ = α + β` of a triple string. -/
private theorem g2_short_pair_in_triple (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e γ) =
      ∑ p ∈ g2ShortPairIndex m n,
        ((2 ^ p.1 * 3 ^ (p.2.1 + p.2.2) : ℤ) *
          (c.structConst α γ).sign ^ p.1 *
          ((c.structConst α γ).sign * (c.structConst α δ).sign) ^ p.2.1 *
          ((c.structConst α γ).sign * (c.structConst δ γ).sign) ^ p.2.2) •
          (dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) (e γ) *
            dividedPower p.1 (e δ) * dividedPower p.2.1 (e ε) *
            dividedPower p.2.2 (e ζ) *
            dividedPower (m - p.1 - 2 * p.2.1 - p.2.2) (e α)) := by
  obtain ⟨_, h₂, h₃, h₄⟩ := g2_triple_brackets c hγ hδ hε hζ
  obtain ⟨h₅, h₆, _, h₈, h₉, h₁₀, h₁₁⟩ := g2_triple_commute c hγ hδ hε hζ
  -- Rescale the root vectors at `δ`, `ε` and `ζ` so that the brackets have coefficients 2, 3, 3.
  set b := (c.structConst α γ).sign
  set d := (c.structConst α δ).sign
  set f := (c.structConst δ γ).sign
  have hxz : e α * (b • e δ) = (b • e δ) * e α + 3 • ((b * d) • e ε) := by
    rw [mul_smul_comm, h₃, smul_add, smul_mul_assoc, smul_comm b 3, smul_smul]
  have hzy : (b • e δ) * e γ = e γ * (b • e δ) + 3 • ((b * f) • e ζ) := by
    rw [smul_mul_assoc, h₄, smul_add, mul_smul_comm, smul_comm b 3, smul_smul]
  rw [dividedPower_mul_dividedPower_of_g2_short_pair h₂ hxz hzy
    (h₅.smul_right (b * d)) (h₆.smul_right (b * f)) (h₉.smul_right (b * f))
    ((h₈.smul_left b).smul_right (b * d))
    ((h₁₀.smul_left b).smul_right (b * f))
    ((h₁₁.smul_left (b * d)).smul_right (b * f)) m n]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [dividedPower_zsmul, mul_smul_comm, smul_mul_assoc,
    ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  ring

end TripleString

section ShortPair

variable (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
  (hε : P.root ε = P.root γ + P.root β)
include hγ hδ hε

/-- Collection for two short roots `α` and `β` with short sum. The correction factors lie at
`γ = α + β`, `δ = 2α + β` and `ε = α + 2β`. The formula for the other order of the factors is
obtained by exchanging `α` and `β`, which also exchanges `δ` and `ε`. -/
theorem dividedPower_root_mul_dividedPower_root_of_g2_short_pair (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e β) =
      ∑ p ∈ g2ShortPairIndex m n,
        ((2 ^ p.1 * 3 ^ (p.2.1 + p.2.2) : ℤ) *
          (c.structConst α β).sign ^ p.1 *
          ((c.structConst α β).sign * (c.structConst α γ).sign) ^ p.2.1 *
          ((c.structConst α β).sign * (c.structConst γ β).sign) ^ p.2.2) •
          (dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) (e β) *
            dividedPower p.1 (e γ) * dividedPower p.2.1 (e δ) *
            dividedPower p.2.2 (e ε) *
            dividedPower (m - p.1 - 2 * p.2.1 - p.2.2) (e α)) := by
  -- The root `η = β - α` starts a triple string through `β`, `γ` and `δ`.
  obtain ⟨η, hη⟩ := root_sub_root_mem_range_root_of_two_le_chainTopCoeff
    (P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add hγ hδ)
    (P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add (hγ.trans (add_comm _ _))
      (hε.trans (add_comm _ _)))
  exact g2_short_pair_in_triple c (by rw [hη, add_sub_cancel]) hγ hδ hε m n

/-- Isolate the swapped leading product in the collection of a short pair. The remaining terms
have smaller total degree by `TauCeti.Associative.g2ShortPairIndex_degree_lt`. -/
theorem dividedPower_root_mul_dividedPower_root_eq_swap_add_of_g2_short_pair (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e β) =
      dividedPower n (e β) * dividedPower m (e α) +
        ∑ p ∈ (g2ShortPairIndex m n).erase 0,
          ((2 ^ p.1 * 3 ^ (p.2.1 + p.2.2) : ℤ) *
            (c.structConst α β).sign ^ p.1 *
            ((c.structConst α β).sign * (c.structConst α γ).sign) ^ p.2.1 *
            ((c.structConst α β).sign * (c.structConst γ β).sign) ^ p.2.2) •
            (dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) (e β) *
              dividedPower p.1 (e γ) * dividedPower p.2.1 (e δ) *
              dividedPower p.2.2 (e ε) *
              dividedPower (m - p.1 - 2 * p.2.1 - p.2.2) (e α)) := by
  rw [dividedPower_root_mul_dividedPower_root_of_g2_short_pair c hγ hδ hε,
    ← add_sum_erase (g2ShortPairIndex m n) _ (a := 0) (by simp)]
  simp only [Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one, zero_add, mul_zero, tsub_zero,
    dividedPower_zero, one_smul]

end ShortPair

end RootPairing.ChevalleyLieAlgebra
