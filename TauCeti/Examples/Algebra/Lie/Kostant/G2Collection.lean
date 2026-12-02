/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.G2.Collection
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Rational
public import TauCeti.LinearAlgebra.RootSystem.Finite.G2.Coordinates

/-!
# G₂ collection calculations

For a supplied integral Chevalley table of the pinned G₂ root datum, the two exceptional
collection formulas are evaluated in the smallest degrees in which the highest root occurs.
In the triple string this is `(3, 2)`, and in the short pair it is `(1, 2)`. The last two
examples apply the formulas to the distinguished roots of an arbitrary `RootPairing.EmbeddedG2`,
whose ambient root pairing may have other components.

The indices are those of `TauCeti.DynkinType.g2Root`, following Bourbaki, *Lie Groups and Lie
Algebras*, Chapters 4--6, Plate IX: the entries `0, …, 5` are the roots `α`, `β`, `α + β`,
`2α + β`, `3α + β` and `3α + 2β`, with `α` short and `β` long.
-/

public section

open scoped TensorProduct
open RootPairing RootPairing.ChevalleyLieAlgebra TauCeti.Associative

namespace TauCeti.Examples.KostantG2Collection

open DynkinType

section Pinned

variable (c : (G2.simplyConnectedRootDatum valid_G2).ChevalleyConstants)

local notation "e" => (fun i : Fin 6 ↦ _root_.UniversalEnvelopingAlgebra.ι ℚ
  ((1 : ℚ) ⊗ₜ[ℤ] root c (Fin.castAdd 6 i)))
local notation "N" => (fun i j : Fin 6 ↦ c.structConst (Fin.castAdd 6 i) (Fin.castAdd 6 j))

/-- The triple string in degree `(3, 2)`. The coefficient at the highest root contains the sign of
the bracket of `2α + β` with `α + β`. -/
theorem short_three_mul_long_two :
    dividedPower 3 (e 0) * dividedPower 2 (e 1) =
      dividedPower 2 (e 1) * dividedPower 3 (e 0) +
        (N 0 1 ^ 2 * (N 0 2).sign * (N 3 2).sign) • e 5 +
        (N 0 1 * (N 0 2).sign * (N 0 3).sign) • (e 1 * e 4) +
        (N 0 1 * (N 0 2).sign) • (e 1 * e 3 * e 0) +
        N 0 1 • (e 1 * e 2 * dividedPower 2 (e 0)) +
        (N 0 1 ^ 2 * (N 0 2).sign) • (e 2 * e 3) +
        N 0 1 ^ 2 • (dividedPower 2 (e 2) * e 0) := by
  obtain ⟨h₂, h₃, h₄, h₅, _⟩ := root_castAdd_eq_add_g2 valid_G2
  have hi : (chainG2Index 3 2).erase 0 =
      {(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0), (1, 1, 0, 0), (2, 0, 0, 0)} := by
    ext ⟨i, j, k, l⟩
    simp only [Finset.mem_erase, mem_chainG2Index, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, ne_eq, Prod.mk_eq_zero]
    omega
  rw [dividedPower_root_mul_dividedPower_root_eq_swap_add_of_g2_triple c h₂ h₃ h₄ h₅, hi]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num only [pow_zero, pow_one, tsub_zero, tsub_self, mul_zero,
    dividedPower_zero, dividedPower_one, one_mul, mul_one, add_assoc, mul_assoc, pow_two]

/-- The short pair `α`, `α + β` in degree `(1, 2)`. The coefficient at the highest root is three
times the product of two bracket signs. -/
theorem short_mul_short_two :
    e 0 * dividedPower 2 (e 2) =
      dividedPower 2 (e 2) * e 0 + (3 * ((N 0 2).sign * (N 3 2).sign)) • e 5 +
        (2 * (N 0 2).sign) • (e 2 * e 3) := by
  obtain ⟨_, h₃, h₄, h₅, _⟩ := root_castAdd_eq_add_g2 valid_G2
  have hi : (g2ShortPairIndex 1 2).erase 0 = {(0, 0, 1), (1, 0, 0)} := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_erase, mem_g2ShortPairIndex, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, ne_eq, Prod.mk_eq_zero]
    omega
  have h := dividedPower_root_mul_dividedPower_root_eq_swap_add_of_g2_short_pair c h₃ h₄ h₅ 1 2
  rw [hi] at h
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h
  norm_num only [pow_zero, pow_one, add_zero, zero_add, tsub_zero, tsub_self, mul_zero,
    dividedPower_zero, dividedPower_one, one_mul, mul_one, ← add_assoc] at h
  exact h

end Pinned

section Embedded

open EmbeddedG2

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  (P : RootPairing ι ℤ X Y) [P.EmbeddedG2] (c : P.ChevalleyConstants)

local notation "e" => (fun i : ι ↦ _root_.UniversalEnvelopingAlgebra.ι ℚ
  ((1 : ℚ) ⊗ₜ[ℤ] root c i))
local notation "N" => c.structConst
local notation "α" => short P
local notation "β" => long P
local notation "γ" => shortAddLong P
local notation "δ" => twoShortAddLong P
local notation "ε" => threeShortAddLong P
local notation "ζ" => threeShortAddTwoLong P

-- The distinguished short and long roots form a triple string.
example (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e β) =
      ∑ p ∈ chainG2Index m n,
        (N α β ^ p.1 * (N α β * (N α γ).sign) ^ p.2.1 *
          (N α β * (N α γ).sign * (N α δ).sign) ^ p.2.2.1 *
          (N α β ^ 2 * (N α γ).sign * (N δ γ).sign) ^ p.2.2.2) •
          (dividedPower (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) (e β) *
            dividedPower p.1 (e γ) * dividedPower p.2.1 (e δ) *
            dividedPower p.2.2.1 (e ε) * dividedPower p.2.2.2 (e ζ) *
            dividedPower (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2) (e α)) :=
  dividedPower_root_mul_dividedPower_root_of_g2_triple c (shortAddLongRoot_eq P)
    (twoShortAddLongRoot_eq_add P) (threeShortAddLongRoot_eq_add P)
    (threeShortAddTwoLongRoot_eq_add P) m n

-- The short roots `α` and `α + β` form a short pair.
example (m n : ℕ) :
    dividedPower m (e α) * dividedPower n (e γ) =
      ∑ p ∈ g2ShortPairIndex m n,
        ((2 ^ p.1 * 3 ^ (p.2.1 + p.2.2) : ℤ) * (N α γ).sign ^ p.1 *
          ((N α γ).sign * (N α δ).sign) ^ p.2.1 *
          ((N α γ).sign * (N δ γ).sign) ^ p.2.2) •
          (dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) (e γ) *
            dividedPower p.1 (e δ) * dividedPower p.2.1 (e ε) *
            dividedPower p.2.2 (e ζ) *
            dividedPower (m - p.1 - 2 * p.2.1 - p.2.2) (e α)) :=
  dividedPower_root_mul_dividedPower_root_of_g2_short_pair c (twoShortAddLongRoot_eq_add P)
    (threeShortAddLongRoot_eq_add P) (threeShortAddTwoLongRoot_eq_add P) m n

end Embedded

end TauCeti.Examples.KostantG2Collection
