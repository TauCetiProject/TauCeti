/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootCollection.Basic
public import TauCeti.RingTheory.DividedPowers.RootString.G2.Signed
public import TauCeti.RingTheory.DividedPowers.RootString.G2.ShortPair
import TauCeti.Algebra.Ring.Opposite
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.StructureConstants

/-!
# Collection of Chevalley root divided powers in G₂ configurations

In the rational enveloping algebra of the integral Chevalley Lie algebra on the full cocharacter
lattice, this file collects divided powers of two root vectors in the two configurations where
the root string is too long for `Kostant.RootCollection.Basic`:

* the triple string: `α` short, `β` long, with correction roots `α + β`, `2α + β`, `3α + β` and
  `3α + 2β`, in both orientations;
* the short pair: `α + β`, `2α + β` and `α + 2β` are all roots, and they are the correction roots.
  Here `α` and `β` are short roots of a G₂. The configuration is symmetric in `α` and `β`, so the
  reverse orientation is the same theorem.

The hypotheses are the displayed root sums only. The root pairing may have other components and
the coroots need not span. All coefficients are integers and keep the signs of the supplied
Chevalley table. In particular the sign of the highest root in the triple string comes from the
bracket of `2α + β` with `α + β`. The versions with `eq_swap_add` in their names isolate the
leading swapped product; `TauCeti.Associative.chainG2Index_degree_lt` and
`TauCeti.Associative.g2ShortPairIndex_degree_lt` bound the total degree of every other term
strictly below the input degree.

The associative identities are `TauCeti.Associative.dividedPower_mul_dividedPower_of_g2_zsmul` and
`TauCeti.Associative.dividedPower_mul_dividedPower_of_g2_short_pair`. The bracket relations, and
the passage to the opposite algebra for the reversed triple string, follow the double-chain
formulas in `Kostant.RootCollection.Basic`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2 and Theorem 5.2.2.
* Tau Ceti pull request [#47453](https://github.com/TauCetiProject/TauCeti/pull/47453), from which
  the statements of the triple-string and short-pair collection formulas are adapted.
-/

public section

open scoped TensorProduct
open TauCeti.Associative Finset

namespace RootPairing.ChevalleyLieAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) {α β γ δ ε ζ : ι}

local notation "e" => (fun i : ι ↦ _root_.UniversalEnvelopingAlgebra.ι ℚ
  ((1 : ℚ) ⊗ₜ[ℤ] root c i))

private theorem commute_ι_root_of_triple_chain (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root α + P.root δ)
    (hζ : P.root ζ = P.root δ + P.root γ) :
    Commute (e α) (e ε) ∧ Commute (e α) (e ζ) ∧ Commute (e β) (e γ) ∧ Commute (e δ) (e ε) ∧
      Commute (e γ) (e ζ) ∧ Commute (e δ) (e ζ) ∧ Commute (e ε) (e ζ) := by
  have hcomm {i j : ι} := commute_ι_root_ι_root c (α := i) (β := j)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    root_add_root_notMem_range_root_and_ne_zero_of_triple_chain hγ hδ hε hζ
  exact ⟨hcomm h₁.1 h₁.2, hcomm h₂.1 h₂.2, hcomm h₃.1 h₃.2, hcomm h₄.1 h₄.2, hcomm h₅.1 h₅.2,
    hcomm h₆.1 h₆.2, hcomm h₇.1 h₇.2⟩

private theorem commute_ι_root_of_g2_short_pair (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root γ + P.root β) :
    Commute (e α) (e δ) ∧ Commute (e α) (e ε) ∧ Commute (e β) (e δ) ∧ Commute (e β) (e ε) ∧
      Commute (e γ) (e δ) ∧ Commute (e γ) (e ε) ∧ Commute (e δ) (e ε) := by
  have hcomm {i j : ι} := commute_ι_root_ι_root c (α := i) (β := j)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    root_add_root_notMem_range_root_and_ne_zero_of_g2_short_pair hγ hδ hε
  exact ⟨hcomm h₁.1 h₁.2, hcomm h₂.1 h₂.2, hcomm h₃.1 h₃.2, hcomm h₄.1 h₄.2, hcomm h₅.1 h₅.2,
    hcomm h₆.1 h₆.2, hcomm h₇.1 h₇.2⟩

private theorem ι_root_mul_ι_root_of_triple_chain (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root α + P.root δ)
    (hζ : P.root ζ = P.root δ + P.root γ) :
    (e α * e γ = e γ * e α + 2 • ((c.structConst α γ).sign • e δ)) ∧
      (e α * e δ = e δ * e α + 3 • ((c.structConst α δ).sign • e ε)) ∧
      (e δ * e γ = e γ * e δ + 3 • ((c.structConst δ γ).sign • e ζ)) := by
  obtain ⟨_, h₂, h₃, h₄⟩ := natAbs_of_triple_chain c.natAbs_structConst hγ hδ hε
  exact ⟨ι_root_mul_ι_root_of_natAbs_eq c hδ h₂, ι_root_mul_ι_root_of_natAbs_eq c hε h₃,
    ι_root_mul_ι_root_of_natAbs_eq c hζ h₄⟩

/-- Collection along the triple string `β, α + β, 2α + β, 3α + β`. The correction factors are at
`α + β`, `2α + β`, `3α + β` and `3α + 2β`, and the coefficient at `3α + 2β` uses the sign of the
bracket of `2α + β` with `α + β`. -/
theorem dividedPower_root_mul_dividedPower_root_of_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e β) =
      ∑ p ∈ chainG2Index m n,
        (c.structConst α β ^ p.1 *
          (c.structConst α β * (c.structConst α γ).sign) ^ p.2.1 *
          (c.structConst α β * (c.structConst α γ).sign *
            (c.structConst α δ).sign) ^ p.2.2.1 *
          (c.structConst α β ^ 2 * (c.structConst α γ).sign *
            (c.structConst δ γ).sign) ^ p.2.2.2) •
          (dividedPower (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) (e β) *
            dividedPower p.1 (e γ) * dividedPower p.2.1 (e δ) *
            dividedPower p.2.2.1 (e ε) * dividedPower p.2.2.2 (e ζ) *
            dividedPower (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2) (e α)) := by
  obtain ⟨h₂, h₃, h₄⟩ := ι_root_mul_ι_root_of_triple_chain c hγ hδ hε hζ
  obtain ⟨h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := commute_ι_root_of_triple_chain c hγ hδ hε hζ
  exact dividedPower_mul_dividedPower_of_g2_zsmul _ _ _ _
    (ι_root_mul_ι_root_of_root_eq_add c hγ) h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ m n

/-- Isolate the swapped leading product in triple-string collection.
The corrections' degree decrease is given by `TauCeti.Associative.chainG2Index_degree_lt`. -/
theorem dividedPower_root_mul_dividedPower_root_eq_swap_add_of_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e β) =
      dividedPower n (e β) * dividedPower m (e α) +
        ∑ p ∈ (chainG2Index m n).erase 0,
          (c.structConst α β ^ p.1 *
            (c.structConst α β * (c.structConst α γ).sign) ^ p.2.1 *
            (c.structConst α β * (c.structConst α γ).sign *
              (c.structConst α δ).sign) ^ p.2.2.1 *
            (c.structConst α β ^ 2 * (c.structConst α γ).sign *
              (c.structConst δ γ).sign) ^ p.2.2.2) •
            (dividedPower (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) (e β) *
              dividedPower p.1 (e γ) * dividedPower p.2.1 (e δ) *
              dividedPower p.2.2.1 (e ε) * dividedPower p.2.2.2 (e ζ) *
              dividedPower (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2) (e α)) := by
  rw [dividedPower_root_mul_dividedPower_root_of_triple_chain c hγ hδ hε hζ,
    ← add_sum_erase (chainG2Index m n) _ (a := 0) (by simp)]
  simp only [Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one, mul_zero, tsub_zero,
    dividedPower_zero, one_smul]

/-- Collection of the triple string in the reversed orientation, with the long root `β` first.
The coefficient bases at `α + β` and `3α + β` are negated, so the scalar coefficient of a summand is
multiplied by `-1` to the sum of those two exponents. Separately, the product of divided powers in
each summand is taken in the reversed order. -/
theorem dividedPower_root_mul_dividedPower_root_of_reverse_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) (m n : ℕ) :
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
  obtain ⟨h₂, h₃, h₄⟩ := ι_root_mul_ι_root_of_triple_chain c hγ hδ hε hζ
  obtain ⟨h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := commute_ι_root_of_triple_chain c hγ hδ hε hζ
  -- The four relations in the opposite ring, in the shape `x * y = y * x + n • (a • z)` of
  -- `dividedPower_mul_dividedPower_of_g2_zsmul`, with each negation in the integer coefficient.
  have h₁' : MulOpposite.op (e α) * MulOpposite.op (e β) =
      MulOpposite.op (e β) * MulOpposite.op (e α) +
        (-c.structConst α β) • MulOpposite.op (e γ) := by
    simpa only [MulOpposite.op_smul, neg_smul] using
      TauCeti.op_mul_op_eq_add_neg_op (ι_root_mul_ι_root_of_root_eq_add c hγ)
  have h₂' : MulOpposite.op (e α) * MulOpposite.op (e γ) =
      MulOpposite.op (e γ) * MulOpposite.op (e α) +
        2 • ((-(c.structConst α γ).sign) • MulOpposite.op (e δ)) := by
    simpa only [MulOpposite.op_smul, neg_smul, smul_neg] using
      TauCeti.op_mul_op_eq_add_neg_op h₂
  have h₃' : MulOpposite.op (e α) * MulOpposite.op (e δ) =
      MulOpposite.op (e δ) * MulOpposite.op (e α) +
        3 • ((-(c.structConst α δ).sign) • MulOpposite.op (e ε)) := by
    simpa only [MulOpposite.op_smul, neg_smul, smul_neg] using
      TauCeti.op_mul_op_eq_add_neg_op h₃
  have h₄' : MulOpposite.op (e δ) * MulOpposite.op (e γ) =
      MulOpposite.op (e γ) * MulOpposite.op (e δ) +
        3 • ((-(c.structConst δ γ).sign) • MulOpposite.op (e ζ)) := by
    simpa only [MulOpposite.op_smul, neg_smul, smul_neg] using
      TauCeti.op_mul_op_eq_add_neg_op h₄
  have h := dividedPower_mul_dividedPower_of_g2_zsmul
    (-c.structConst α β) (-(c.structConst α γ).sign)
    (-(c.structConst α δ).sign) (-(c.structConst δ γ).sign)
    h₁' h₂' h₃' h₄' h₅.op h₆.op h₇.op h₈.op h₉.op h₁₀.op h₁₁.op m n
  -- Opposite multiplication reverses every factor; its powers and scalar action are unchanged.
  simpa only [MulOpposite.unop_mul, Finset.unop_sum, MulOpposite.unop_smul,
    MulOpposite.unop_op, MulOpposite.unop_dividedPower, mul_assoc, neg_mul_neg, mul_neg,
    neg_mul, neg_sq, neg_neg] using congrArg MulOpposite.unop h

/-- Isolate the swapped leading product in reversed triple-string collection. The total degrees
are those of `TauCeti.Associative.chainG2Index_degree_lt`, with the summands reordered. -/
theorem dividedPower_root_mul_dividedPower_root_eq_swap_add_of_reverse_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) (m n : ℕ) :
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
  rw [dividedPower_root_mul_dividedPower_root_of_reverse_triple_chain c hγ hδ hε hζ,
    ← add_sum_erase (chainG2Index m n) _ (a := 0) (by simp)]
  simp only [Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one, mul_zero, tsub_zero,
    dividedPower_zero, one_smul]

/-- Collection for roots `α` and `β` such that `α + β`, `2α + β` and `α + 2β` are all roots; this
makes `α` and `β` short roots of a G₂. The correction factors are at these three roots. The
structure constants of `(α, β)`, `(α, α + β)` and `(α + β, β)` have absolute values `2`, `3` and
`3`, whose powers contribute to the coefficient of each summand. Exchanging `α` with `β` and
`2α + β` with `α + 2β` gives the reversed orientation. -/
theorem dividedPower_root_mul_dividedPower_root_of_g2_short_pair
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) (m n : ℕ) :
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
  obtain ⟨h₂, h₃, h₄⟩ := natAbs_of_g2_short_pair c.natAbs_structConst hγ hδ hε
  obtain ⟨h₅, h₆, _, h₉, h₈, h₁₀, h₁₁⟩ := commute_ι_root_of_g2_short_pair c hγ hδ hε
  -- Rescale the correction root vectors by the actual signs.
  let a := (c.structConst α β).sign
  let b := (c.structConst α γ).sign
  let d := (c.structConst γ β).sign
  have hxz : e α * (a • e γ) = (a • e γ) * e α + 3 • ((a * b) • e δ) := by
    simpa only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm a (3 : ℕ),
      smul_smul] using congrArg (a • ·) (ι_root_mul_ι_root_of_natAbs_eq c hδ h₃)
  have hzy : (a • e γ) * e β = e β * (a • e γ) + 3 • ((a * d) • e ε) := by
    simpa only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm a (3 : ℕ),
      smul_smul] using congrArg (a • ·) (ι_root_mul_ι_root_of_natAbs_eq c hε h₄)
  rw [dividedPower_mul_dividedPower_of_g2_short_pair
    (ι_root_mul_ι_root_of_natAbs_eq c hγ h₂) hxz hzy
    (h₅.smul_right (a * b)) (h₆.smul_right (a * d)) (h₉.smul_right (a * d))
    ((h₈.smul_left a).smul_right (a * b))
    ((h₁₀.smul_left a).smul_right (a * d))
    ((h₁₁.smul_left (a * b)).smul_right (a * d)) m n]
  apply sum_congr rfl
  intro p _
  simp only [dividedPower_zsmul, mul_smul_comm, smul_mul_assoc,
    ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    a, b, d]
  congr 1
  ring

/-- Isolate the swapped leading product in short-pair collection.
The corrections' degree decrease is given by `TauCeti.Associative.g2ShortPairIndex_degree_lt`. -/
theorem dividedPower_root_mul_dividedPower_root_eq_swap_add_of_g2_short_pair
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) (m n : ℕ) :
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
  simp only [Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one, add_zero, mul_zero, tsub_zero,
    dividedPower_zero, one_smul]

end RootPairing.ChevalleyLieAlgebra
