/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral
public import TauCeti.LinearAlgebra.RootSystem.Weyl.WeightOrbitSum
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain

/-!
# The Pieri formula for a minuscule weight of a root datum

Let `P` be a root datum, a root pairing over `ℤ`, with a base `b`, weight lattice `M` and Weyl group
`W`. A weight `x` is **minuscule** when it pairs with every coroot to `-1`, `0` or `1`
(`RootPairing.IsMinuscule`). For a dominant weight `λ` and a minuscule weight `ν`, the weight
`λ + ν` is dominant or pairs to `-1` with a simple coroot
(`RootPairing.IsMinuscule.add_mem_dominantChamber_or`), and in the second case the dot
alternatization `J(e^{λ + ν})` is zero
(`RootPairing.dotAlternatization_single_eq_zero_of_coroot'_eq_neg_one`).

Two statements about characters follow. A Weyl character of a weight `λ` is an element `χ` of `ℤ[M]`
with `Δ χ = J(e^λ)`, for the Weyl denominator `Δ`; and `m_x = ∑_{ν ∈ W x} e^ν` is the orbit sum
(`RootPairing.weightOrbitSum`).

* For a dominant minuscule weight `x`, the orbit sum `m_x` is the Weyl character of `x`
  (`RootPairing.IsMinuscule.weylDenominator_mul_weightOrbitSum`).
* **The Pieri formula**: for a Weyl character `χ` of a dominant weight `λ` and a minuscule weight
  `x`, `Δ χ m_x = ∑_ν J(e^{λ + ν})`, the sum over the `ν` in the orbit of `x` with `λ + ν` dominant
  (`RootPairing.IsMinuscule.weylDenominator_mul_mul_weightOrbitSum`). So `χ m_x` is the sum of the
  Weyl characters of these `λ + ν`, each with multiplicity one.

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

section Minuscule

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- A weight is **minuscule** when it pairs with every coroot to a value between `-1` and `1`. The
weight `0`, and every weight killed by all coroots, is minuscule. -/
def IsMinuscule (x : M) : Prop := ∀ i, |P.coroot' i x| ≤ 1

variable {P} {x : M}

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

end Minuscule

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {x lam : M}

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

variable [Finite ι] [P.IsReduced] [Fintype P.weylGroup]

/-- **The dot alternatization of `e^x` vanishes when `x` pairs to `-1` with a simple coroot**, since
the simple reflection fixes `x` for the dot action. -/
theorem dotAlternatization_single_eq_zero_of_coroot'_eq_neg_one {i : ι} (hi : i ∈ b.support)
    (hx : P.coroot' i x = -1) : dotAlternatization P b (single x 1) = 0 := by
  have h := dotAlternatization_single_reflection_sub_root P b hi x
  rw [reflection_apply, hx, neg_one_smul, sub_neg_eq_add, add_sub_cancel_right] at h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun y ↦ ?_)
  have h' := congrArg (fun f ↦ f.coeff y) h
  simp only [coeff_neg, neg_apply] at h'
  simp only [coeff_zero, zero_apply]
  omega

omit [Finite ι] [P.IsReduced] [Fintype P.weylGroup] in
/-- The orbit sum is the sum of the `e^y` for `y` in the orbit. -/
private theorem weightOrbitSum_eq_sum [Finite P.weylGroup] (x : M) :
    P.weightOrbitSum x = ∑ y ∈ P.weylWeightOrbit x, single y (1 : ℤ) := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun y ↦ ?_)
  rw [coeff_weightOrbitSum, coeff_sum, sum_apply]
  simp [coeff_single, Finsupp.single_apply]

/-- The product of a Weyl character of `λ` and an orbit sum:
`Δ χ m_x = ∑_{ν ∈ W x} J(e^{λ + ν})`. -/
theorem weylDenominator_mul_mul_weightOrbitSum {χ : AddMonoidAlgebra ℤ M}
    (h : weylDenominator P b * χ = dotAlternatization P b (single lam 1)) (x : M) :
    weylDenominator P b * (χ * P.weightOrbitSum x) =
      ∑ ν ∈ P.weylWeightOrbit x, dotAlternatization P b (single (lam + ν) 1) := by
  rw [← mul_assoc, h, mul_comm,
    ← dotAlternatization_mul_of_isWeylInvariant P b (isWeylInvariant_weightOrbitSum (P := P) x),
    weightOrbitSum_eq_sum, Finset.sum_mul, map_sum]
  simp only [single_mul_single, mul_one, add_comm lam]

/-- **The Pieri formula for a minuscule weight**: if `χ` is a Weyl character of a dominant weight
`λ`, that is `Δ χ = J(e^λ)`, and `x` is minuscule, then `Δ χ m_x = ∑_ν J(e^{λ + ν})`, the sum over
the weights `ν` in the orbit of `x` such that `λ + ν` is dominant. -/
theorem IsMinuscule.weylDenominator_mul_mul_weightOrbitSum
    [DecidablePred (· ∈ dominantChamber P b)] (hx : P.IsMinuscule x)
    (hlam : lam ∈ dominantChamber P b) {χ : AddMonoidAlgebra ℤ M}
    (h : weylDenominator P b * χ = dotAlternatization P b (single lam 1)) :
    weylDenominator P b * (χ * P.weightOrbitSum x) =
      ∑ ν ∈ P.weylWeightOrbit x with lam + ν ∈ dominantChamber P b,
        dotAlternatization P b (single (lam + ν) 1) := by
  rw [RootPairing.weylDenominator_mul_mul_weightOrbitSum h x]
  refine (Finset.sum_filter_of_ne fun ν hν hne ↦ ?_).symm
  obtain hdom | ⟨i, hi, hi'⟩ := (hx.of_mem_weylWeightOrbit hν).add_mem_dominantChamber_or hlam
  · exact hdom
  · exact absurd (dotAlternatization_single_eq_zero_of_coroot'_eq_neg_one hi hi') hne

/-- **The Weyl character of a dominant minuscule weight is its orbit sum**: `Δ m_x = J(e^x)`. -/
theorem IsMinuscule.weylDenominator_mul_weightOrbitSum (hx : P.IsMinuscule x)
    (hdom : x ∈ dominantChamber P b) :
    weylDenominator P b * P.weightOrbitSum x = dotAlternatization P b (single x 1) := by
  classical
  have h := hx.weylDenominator_mul_mul_weightOrbitSum (b := b) (lam := 0) (χ := 1)
    ((mem_dominantChamber P b 0).mpr fun i _ ↦ by simp)
    (by rw [mul_one, ← one_def, dotAlternatization_one])
  rw [one_mul] at h
  rw [h, Finset.sum_eq_single_of_mem x]
  · rw [zero_add]
  · exact Finset.mem_filter.mpr ⟨P.self_mem_weylWeightOrbit x, by rwa [zero_add]⟩
  · intro ν hν hne
    rw [Finset.mem_filter, zero_add] at hν
    obtain ⟨w, rfl⟩ := mem_weylWeightOrbit.mp hν.1
    exact absurd (smul_eq_self_of_smul_mem_dominantChamber P b w hdom hν.2) hne

end RootPairing
