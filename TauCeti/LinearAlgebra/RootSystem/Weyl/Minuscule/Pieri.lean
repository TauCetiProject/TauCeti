/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.Basic
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain

/-!
# The Pieri formula for a minuscule weight of a root datum

Let `P` be a root datum, a root pairing over `ℤ`, with a base `b`, weight lattice `M` and Weyl group
`W`. Let `χ(λ)` be the Weyl character of `P` (`RootPairing.weylCharacter`), which is defined for
every weight `λ`, dominant or not, and let `m_x = ∑_{ν ∈ W x} e^ν` be the orbit sum
(`RootPairing.weightOrbitSum`). For a dominant weight `λ` and a minuscule weight `ν`
(`RootPairing.IsMinuscule`), the weight `λ + ν` is dominant or pairs to `-1` with a simple coroot
(`RootPairing.IsMinuscule.add_mem_dominantChamber_or`), and in the second case `χ(λ + ν)` is zero
(`RootPairing.weylCharacter_eq_zero_of_coroot'_eq_neg_one`).

* For a dominant minuscule weight `x`, the orbit sum `m_x` is the Weyl character `χ(x)`
  (`RootPairing.IsMinuscule.weylCharacter_eq_weightOrbitSum`).
* **The Pieri formula**: for a dominant weight `λ` and a minuscule weight `x`,
  `χ(λ) m_x = ∑_ν χ(λ + ν)`, the sum over the `ν` in the orbit of `x` with `λ + ν` dominant
  (`RootPairing.IsMinuscule.weylCharacter_mul_weightOrbitSum`).

For modules over a semisimple Lie algebra the Pieri formula is in
`TauCeti.Algebra.Lie.HighestWeight.Pieri`. Here there are no modules, `P` need not be semisimple,
and the Weyl vector need not be a weight.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Ch. VIII, §7, no. 3, and §9, Exercise 2.
-/

public section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [P.IsReduced] [Finite P.weylGroup] {b : P.Base} {x lam : M}

/-- The product of a Weyl character and an orbit sum: `χ(λ) m_x = ∑_{ν ∈ W x} χ(λ + ν)`, for
arbitrary weights `λ` and `x`. -/
theorem weylCharacter_mul_weightOrbitSum (b : P.Base) (lam x : M) :
    weylCharacter P b lam * P.weightOrbitSum x =
      ∑ ν ∈ P.weylWeightOrbit x, weylCharacter P b (lam + ν) := by
  let _ := Fintype.ofFinite P.weylGroup
  refine (isRegular_weylDenominator P b).left ?_
  simp only
  rw [← mul_assoc, weylDenominator_mul_weylCharacter, mul_comm,
    ← dotAlternatization_mul_of_isWeylInvariant P b (isWeylInvariant_weightOrbitSum (P := P) x),
    weightOrbitSum_def, Finset.sum_mul, map_sum, Finset.mul_sum]
  simp only [single_mul_single, mul_one, add_comm lam, weylDenominator_mul_weylCharacter]

/-- **The Pieri formula for a minuscule weight**: if `λ` is dominant and `x` is minuscule, then
`χ(λ) m_x = ∑_ν χ(λ + ν)`, the sum over the weights `ν` in the orbit of `x` such that `λ + ν` is
dominant. -/
theorem IsMinuscule.weylCharacter_mul_weightOrbitSum [DecidablePred (· ∈ dominantChamber P b)]
    (hx : P.IsMinuscule x) (hlam : lam ∈ dominantChamber P b) :
    weylCharacter P b lam * P.weightOrbitSum x =
      ∑ ν ∈ P.weylWeightOrbit x with lam + ν ∈ dominantChamber P b,
        weylCharacter P b (lam + ν) := by
  rw [RootPairing.weylCharacter_mul_weightOrbitSum b lam x]
  refine (Finset.sum_filter_of_ne fun ν hν hne ↦ ?_).symm
  obtain hdom | ⟨i, hi, hi'⟩ := (hx.of_mem_weylWeightOrbit hν).add_mem_dominantChamber_or hlam
  · exact hdom
  · exact absurd (weylCharacter_eq_zero_of_coroot'_eq_neg_one P b hi hi') hne

/-- **The Weyl character of a dominant minuscule weight is its orbit sum**: `χ(x) = m_x`. -/
theorem IsMinuscule.weylCharacter_eq_weightOrbitSum (hx : P.IsMinuscule x)
    (hdom : x ∈ dominantChamber P b) : weylCharacter P b x = P.weightOrbitSum x := by
  classical
  have h := hx.weylCharacter_mul_weightOrbitSum (b := b) (lam := 0)
    ((mem_dominantChamber P b 0).mpr fun i _ ↦ by simp)
  rw [weylCharacter_zero, one_mul] at h
  rw [h, Finset.sum_eq_single_of_mem x]
  · rw [zero_add]
  · exact Finset.mem_filter.mpr ⟨P.self_mem_weylWeightOrbit x, by rwa [zero_add]⟩
  · intro ν hν hne
    rw [Finset.mem_filter, zero_add] at hν
    obtain ⟨w, rfl⟩ := mem_weylWeightOrbit.mp hν.1
    exact absurd (smul_eq_self_of_smul_mem_dominantChamber P b w hdom hν.2) hne

end RootPairing
