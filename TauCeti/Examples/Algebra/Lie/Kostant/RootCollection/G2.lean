/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootCollection.G2
public import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly

/-!
# G₂ collection calculations

For a supplied integral Chevalley table of the pinned G₂ root datum, collect the triple string in
degrees three and two and the short pair in degrees one and two. Both results contain the highest
root vector, so both detect its sign. The roots are numbered as in `TauCeti.DynkinType.g2Root`,
following Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Plate IX: the entries `0` to `5`
are `α`, `β`, `α + β`, `2α + β`, `3α + β` and `3α + 2β`, with `α` short and `β` long.

The last two examples apply the collection formulas to the distinguished roots of an embedded G₂
in an arbitrary finite integral root pairing.

The pinned calculations `short_three_mul_long_two` and `short_mul_short_two` and the two embedded
examples are adapted from the examples of Tau Ceti pull request
[#47453](https://github.com/TauCetiProject/TauCeti/pull/47453).
-/

public section

open scoped TensorProduct
open RootPairing RootPairing.ChevalleyLieAlgebra TauCeti.Associative

namespace TauCeti.Examples.KostantRootCollection

open DynkinType

section Pinned

variable {ht : G2.Valid} (c : (G2.simplyConnectedRootDatum ht).ChevalleyConstants)

local notation "r" => (Fin.castAdd 6 : Fin 6 → Fin G2.numRoots)
local notation "e" => (fun k : Fin 6 ↦ _root_.UniversalEnvelopingAlgebra.ι ℚ
  ((1 : ℚ) ⊗ₜ[ℤ] root c (r k)))
local notation "N" => (fun i j : Fin 6 ↦ c.structConst (r i) (r j))

/-- The triple-string calculation in degrees three and two. The coefficient of the highest root
vector uses the sign of the bracket of `2α + β` with `α + β`. -/
theorem short_three_mul_long_two :
    dividedPower 3 (e 0) * dividedPower 2 (e 1) =
      dividedPower 2 (e 1) * dividedPower 3 (e 0) +
        (N 0 1 ^ 2 * (N 0 2).sign * (N 3 2).sign) • e 5 +
        (N 0 1 * (N 0 2).sign * (N 0 3).sign) • (e 1 * e 4) +
        (N 0 1 * (N 0 2).sign) • (e 1 * e 3 * e 0) +
        N 0 1 • (e 1 * e 2 * dividedPower 2 (e 0)) +
        (N 0 1 ^ 2 * (N 0 2).sign) • (e 2 * e 3) +
        N 0 1 ^ 2 • (dividedPower 2 (e 2) * e 0) := by
  obtain ⟨h₂, h₃, h₄, h₅, -⟩ := root_castAdd_eq_add_g2 ht
  have hi : chainG2Index 3 2 =
      {(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0),
        (1, 0, 0, 0), (1, 1, 0, 0), (2, 0, 0, 0)} := by
    ext ⟨i, j, k, l⟩
    simp only [mem_chainG2Index, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [dividedPower_root_mul_dividedPower_root_of_triple_chain c h₂ h₃ h₄ h₅, hi]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num only [pow_zero, pow_one, tsub_zero, tsub_self, mul_zero,
    dividedPower_zero, dividedPower_one, one_mul, mul_one, add_assoc, mul_assoc, pow_two]
  module

/-- The short-pair calculation for `α` and `α + β` in degrees one and two. The coefficient of the
highest root vector is three times the product of two bracket signs. -/
theorem short_mul_short_two :
    e 0 * dividedPower 2 (e 2) =
      dividedPower 2 (e 2) * e 0 + (2 * (N 0 2).sign) • (e 2 * e 3) +
        (3 * ((N 0 2).sign * (N 3 2).sign)) • e 5 := by
  obtain ⟨-, h₃, h₄, h₅, -⟩ := root_castAdd_eq_add_g2 ht
  have hi : g2ShortPairIndex 1 2 = {(0, 0, 0), (0, 0, 1), (1, 0, 0)} := by
    ext ⟨i, j, k⟩
    simp only [mem_g2ShortPairIndex, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have h := dividedPower_root_mul_dividedPower_root_of_g2_short_pair c h₃ h₄ h₅ 1 2
  rw [dividedPower_one, hi] at h
  rw [h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num only [pow_zero, pow_one, add_zero, zero_add, tsub_zero, tsub_self,
    mul_zero, dividedPower_zero, dividedPower_one, one_mul, mul_one, mul_assoc, add_assoc]
  abel

end Pinned

section Embedded

open EmbeddedG2

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  (P : RootPairing ι ℤ X Y) [P.EmbeddedG2] (c : P.ChevalleyConstants)

local notation "E" => (fun i : ι ↦ _root_.UniversalEnvelopingAlgebra.ι ℚ
  ((1 : ℚ) ⊗ₜ[ℤ] root c i))

example (m n : ℕ) :
    dividedPower m (E (short P)) * dividedPower n (E (long P)) =
      ∑ p ∈ chainG2Index m n,
        (c.structConst (short P) (long P) ^ p.1 *
          (c.structConst (short P) (long P) *
            (c.structConst (short P) (shortAddLong P)).sign) ^ p.2.1 *
          (c.structConst (short P) (long P) * (c.structConst (short P) (shortAddLong P)).sign *
            (c.structConst (short P) (twoShortAddLong P)).sign) ^ p.2.2.1 *
          (c.structConst (short P) (long P) ^ 2 *
            (c.structConst (short P) (shortAddLong P)).sign *
            (c.structConst (twoShortAddLong P) (shortAddLong P)).sign) ^ p.2.2.2) •
          (dividedPower (n - p.1 - p.2.1 - p.2.2.1 - 2 * p.2.2.2) (E (long P)) *
            dividedPower p.1 (E (shortAddLong P)) *
            dividedPower p.2.1 (E (twoShortAddLong P)) *
            dividedPower p.2.2.1 (E (threeShortAddLong P)) *
            dividedPower p.2.2.2 (E (threeShortAddTwoLong P)) *
            dividedPower (m - p.1 - 2 * p.2.1 - 3 * p.2.2.1 - 3 * p.2.2.2) (E (short P))) :=
  dividedPower_root_mul_dividedPower_root_of_triple_chain c (shortAddLongRoot_eq P)
    (twoShortAddLongRoot_eq_shortRoot_add P) (threeShortAddLongRoot_eq_shortRoot_add P)
    (threeShortAddTwoLongRoot_eq_twoShortAddLongRoot_add P) m n

example (m n : ℕ) :
    dividedPower m (E (short P)) * dividedPower n (E (shortAddLong P)) =
      ∑ p ∈ g2ShortPairIndex m n,
        ((2 ^ p.1 * 3 ^ (p.2.1 + p.2.2) : ℤ) *
          (c.structConst (short P) (shortAddLong P)).sign ^ p.1 *
          ((c.structConst (short P) (shortAddLong P)).sign *
            (c.structConst (short P) (twoShortAddLong P)).sign) ^ p.2.1 *
          ((c.structConst (short P) (shortAddLong P)).sign *
            (c.structConst (twoShortAddLong P) (shortAddLong P)).sign) ^ p.2.2) •
          (dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) (E (shortAddLong P)) *
            dividedPower p.1 (E (twoShortAddLong P)) *
            dividedPower p.2.1 (E (threeShortAddLong P)) *
            dividedPower p.2.2 (E (threeShortAddTwoLong P)) *
            dividedPower (m - p.1 - 2 * p.2.1 - p.2.2) (E (short P))) :=
  dividedPower_root_mul_dividedPower_root_of_g2_short_pair c
    (twoShortAddLongRoot_eq_shortRoot_add P) (threeShortAddLongRoot_eq_shortRoot_add P)
    (threeShortAddTwoLongRoot_eq_twoShortAddLongRoot_add P) m n

end Embedded

end TauCeti.Examples.KostantRootCollection
