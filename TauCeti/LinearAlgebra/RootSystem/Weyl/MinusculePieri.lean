/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.WeightOrbitSum
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain

/-!
# The Pieri formula for a minuscule weight of a root datum

Let `P` be a root datum, a root pairing over `ℤ`, with a base `b`, weight lattice `M` and Weyl group
`W`. A weight `x` is **minuscule** when it pairs with every coroot to `-1`, `0` or `1`
(`RootPairing.IsMinuscule`). For a dominant weight `λ` and a minuscule weight `ν`, the weight
`λ + ν` is dominant or pairs to `-1` with a simple coroot
(`RootPairing.IsMinuscule.add_mem_dominantChamber_or`), and in the second case the Weyl
character `χ(λ + ν)` is zero (`RootPairing.weylCharacter_eq_zero_of_coroot'_eq_neg_one`). Here
`χ(λ)` is the Weyl character of `P` (`RootPairing.weylCharacter`), which is defined for every weight
`λ`, dominant or not. Let `m_x = ∑_{ν ∈ W x} e^ν` be the orbit sum (`RootPairing.weightOrbitSum`).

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

/-! ### Minuscule weights -/

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

variable (P) in
/-- A weight is **minuscule** when it pairs with every coroot to a value between `-1` and `1`. The
weight `0`, and every weight killed by all coroots, is minuscule. -/
def IsMinuscule (x : M) : Prop := ∀ i, |P.coroot' i x| ≤ 1

variable {b : P.Base} {x lam : M}

/-- The defining property of a minuscule weight. -/
theorem isMinuscule_iff : P.IsMinuscule x ↔ ∀ i, |P.coroot' i x| ≤ 1 := Iff.rfl

/-- The Weyl translates of a minuscule weight are minuscule. -/
theorem IsMinuscule.smul (hx : P.IsMinuscule x) (w : P.weylGroup) : P.IsMinuscule (w • x) :=
  fun i ↦ by
    rw [← coroot'_weylGroupToPerm_smul P w⁻¹ i (w • x), inv_smul_smul]
    exact hx _

/-- The weights in the orbit of a minuscule weight are minuscule. -/
theorem IsMinuscule.of_mem_weylWeightOrbit [Finite P.weylGroup] (hx : P.IsMinuscule x) {y : M}
    (hy : y ∈ P.weylWeightOrbit x) : P.IsMinuscule y := by
  obtain ⟨w, rfl⟩ := mem_weylWeightOrbit.mp hy
  exact hx.smul w

/-- **A dominant weight plus a minuscule weight is dominant, or pairs to `-1` with a simple
coroot.** -/
theorem IsMinuscule.add_mem_dominantChamber_or (hx : P.IsMinuscule x)
    (hlam : lam ∈ dominantChamber P b) :
    lam + x ∈ dominantChamber P b ∨ ∃ i ∈ b.support, P.coroot' i (lam + x) = -1 := by
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  obtain ⟨i, hi, hlt⟩ : ∃ i ∈ b.support, P.coroot' i (lam + x) < 0 := by
    simpa only [mem_dominantChamber, not_forall, not_le, exists_prop] using h
  refine ⟨i, hi, ?_⟩
  have h1 := (mem_dominantChamber P b lam).mp hlam i hi
  have h2 := abs_le.mp (hx i)
  rw [map_add] at hlt ⊢
  omega

variable [Finite ι] [P.IsReduced]

/-- **The dot alternatization of `e^x` vanishes when `x` pairs to `-1` with a simple coroot**, since
the simple reflection fixes `x` for the dot action. -/
theorem dotAlternatization_single_eq_zero_of_coroot'_eq_neg_one [Fintype P.weylGroup] {i : ι}
    (hi : i ∈ b.support) (hx : P.coroot' i x = -1) :
    dotAlternatization P b (single x 1) = 0 := by
  have h := dotAlternatization_single_reflection_sub_root P b hi x
  rw [reflection_apply, hx, neg_one_smul, sub_neg_eq_add, add_sub_cancel_right] at h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun y ↦ ?_)
  have h' := congrArg (fun f ↦ f.coeff y) h
  simp only [coeff_neg, neg_apply] at h'
  simp only [coeff_zero, zero_apply]
  omega

/-- **The Weyl character of a weight that pairs to `-1` with a simple coroot is zero.** -/
theorem weylCharacter_eq_zero_of_coroot'_eq_neg_one {i : ι} (hi : i ∈ b.support)
    (hx : P.coroot' i x = -1) : weylCharacter P b x = 0 := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  refine ((eq_weylCharacter_iff P b).mpr ?_).symm
  rw [mul_zero, dotAlternatization_single_eq_zero_of_coroot'_eq_neg_one hi hx]

variable [Finite P.weylGroup]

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
  · exact absurd (weylCharacter_eq_zero_of_coroot'_eq_neg_one hi hi') hne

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
