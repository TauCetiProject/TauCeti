/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CongruentNumber.Model
public import TauCeti.NumberTheory.ArithmeticStatistics.Goldfeld
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny

/-!
# Counting congruent-number twists in discriminant order

In the even Goldfeld question for `y² = x³ - x` (Burungale and Tian, *A rank zero
p-converse to a theorem of Gross–Zagier, Kolyvagin and Rubin*, §1.0.2), the signed
radicands `m` and `-m` give the same model but may have different heights. Multiplying
a parameter by four preserves the full L-function, so one may evaluate nonvanishing
on the displayed model at either the discriminant or its squarefree radicand.

The two characterizations below keep the discriminant height in both formulations.
They identify the limits that would establish even Goldfeld, without asserting them.
-/

public section

open WeierstrassCurve Filter Topology

namespace Int

/-- Removing the square factor four preserves every Dirichlet coefficient, including
those at bad primes. At zero the two displayed equations coincide. -/
@[simp] theorem congruentTwist_four_mul_LFunction (n : ℤ) :
    (congruentTwist (4 * n)).LFunction = (congruentTwist n).LFunction := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨C, hC⟩ := exists_smul_congruentTwist_four_mul n
  have := (isElliptic_congruentTwist_iff (4 * n)).mpr (by simp [hn])
  exact (variableChange_LFunction C (congruentTwist (4 * n))).symm.trans
    (congrArg LFunction hC)

/-- Nonvanishing is unchanged when passing from a radicand to four times that radicand. -/
@[simp] theorem congruentTwist_four_mul_lNonvanishingAtOne_iff (n : ℤ) :
    (congruentTwist (4 * n)).LNonvanishingAtOne ↔ (congruentTwist n).LNonvanishingAtOne :=
  lNonvanishingAtOne_congr (congruentTwist_four_mul_LFunction n)

end Int

namespace TauCeti

open _root_.Int (congruentTwist quadraticTwistOf_zero_neg_congruentTwist
  congruentTwist_four_mul_lNonvanishingAtOne_iff)

open scoped Classical in
/-- Even Goldfeld for the congruent-number curve as a count of the signed models at
fundamental discriminants, including the trivial character. -/
theorem congruentTwist_one_evenGoldfeld_iff_tendsto :
    (congruentTwist 1).EvenGoldfeld ↔ Tendsto (fun X : ℕ ↦
      (((Finset.Icc (-(X : ℤ)) X).filter fun d : ℤ ↦ d.IsFundamentalDiscr ∧
        (congruentTwist d).LNonvanishingAtOne).card : ℝ) /
      ((Finset.Icc (-(X : ℤ)) X).filter Int.IsFundamentalDiscr).card) atTop (𝓝 (1 / 2)) := by
  simp only [evenGoldfeld_iff_tendsto, quadraticTwistOf_zero_neg_congruentTwist, mul_one,
    congruentTwist_four_mul_lNonvanishingAtOne_iff]

open ArithmeticFamily Multiquadratic in
/-- Equivalently, test the model at each signed squarefree radicand `m`, using height
`|m|` for `m ≡ 1 mod 4` and `4|m|` otherwise. -/
theorem congruentTwist_one_evenGoldfeld_iff_squarefree :
    (congruentTwist 1).EvenGoldfeld ↔
      ((ofNat Int.natAbs).comap fundamentalDiscriminant).HasDensity
        {m : ℤ | (congruentTwist m).LNonvanishingAtOne}
        {m : ℤ | Squarefree m} (1 / 2) := by
  simp only [evenGoldfeld_iff_squarefree, quadraticTwistOf_zero_neg_congruentTwist, mul_one,
    congruentTwist_four_mul_lNonvanishingAtOne_iff]

end TauCeti
