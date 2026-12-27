/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.TensorMultiplicity

/-!
# Projecting characters to a set of weights

Let `P` be a finite reduced root datum with base `b`, weight lattice `M` and Weyl group `W`. A
Weyl-invariant `f ∈ ℤ[M]` is a combination of the Weyl characters `χ(ν)` of the dominant weights
`ν`. For a set `O` of weights, the **projection** of `f` to `O` keeps the terms with `ν ∈ O`
(`RootPairing.weylCharacterProj`). Suppose that `O` is stable under the dot action of `W`. Then the
projection sends `χ(x)` to itself for every weight `x ∈ O`, dominant or not, and to `0` for every
other weight (`RootPairing.weylCharacterProj_weylCharacter`). So the Brauer–Klimyk formula for
`χ(μ) f` gives a formula for its projection.

In representation theory, `O` is a linkage class and the projection is the effect on characters of
the projection of modules to the summand belonging to `O`. The product with a character followed by
this projection is the effect of a translation functor. This file has no modules.

## Main definitions

* `RootPairing.weylCharacterProj`: the projection to a set of weights.

## Main results

* `RootPairing.weylCharacterProj_weylCharacter`: the projection of a Weyl character.
* `TauCeti.IsWeylInvariant.weylCharacterProj_weylCharacter_mul`: the projection of `χ(μ) f` is the
  sum of the `[e^y] f · χ(μ + y)` over the weights `y` of `f` with `μ + y ∈ O`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, 7.3, 7.5 and 7.8.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base) [P.IsReduced] [Fintype P.weylGroup]

/-- The **projection to a set `O` of weights** of an element `f` of `ℤ[M]`: the combination of the
Weyl characters `χ(ν)`, for the dominant weights `ν ∈ O`, with the coefficients at `ν` of the dot
alternatization of `f`. For a Weyl-invariant `f` these are the multiplicities of the `χ(ν)` in `f`,
by `TauCeti.IsWeylInvariant.eq_sum_coeff_dotAlternatization_smul_weylCharacter`. -/
def weylCharacterProj (O : Set M) : AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ M :=
  Finsupp.linearCombination ℤ ((dominantChamber P b ∩ O).indicator (weylCharacter P b)) ∘ₗ
    (coeffLinearEquiv ℤ).toLinearMap ∘ₗ dotAlternatization P b

open scoped Classical in
/-- The projection to `O` as a sum over the dominant weights in `O`. -/
theorem weylCharacterProj_apply (O : Set M) (f : AddMonoidAlgebra ℤ M) :
    weylCharacterProj P b O f =
      ∑ ν ∈ (dotAlternatization P b f).coeff.support with ν ∈ dominantChamber P b ∧ ν ∈ O,
        (dotAlternatization P b f).coeff ν • weylCharacter P b ν := by
  simp [weylCharacterProj, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_filter,
    Set.indicator_apply]

/-- The projection to a set of weights has Weyl-invariant values. -/
theorem isWeylInvariant_weylCharacterProj (O : Set M) (f : AddMonoidAlgebra ℤ M) :
    IsWeylInvariant P (weylCharacterProj P b O f) := by
  classical
  rw [weylCharacterProj_apply]
  exact sum_mem fun ν _ ↦ zsmul_mem (isWeylInvariant_weylCharacter P b ν) _

variable {P b} {O : Set M} {f : AddMonoidAlgebra ℤ M}

/-- If the dominant weights at which the dot alternatization of a Weyl-invariant `f` is not zero all
lie in `O`, then `f` is its own projection to `O`. -/
theorem _root_.TauCeti.IsWeylInvariant.weylCharacterProj_eq_self (hf : IsWeylInvariant P f)
    (h : ∀ ν ∈ dominantChamber P b, (dotAlternatization P b f).coeff ν ≠ 0 → ν ∈ O) :
    weylCharacterProj P b O f = f := by
  classical
  conv_rhs => rw [hf.eq_sum_coeff_dotAlternatization_smul_weylCharacter (b := b)]
  rw [weylCharacterProj_apply]
  refine Finset.sum_congr (Finset.filter_congr fun ν hν ↦ ?_) fun _ _ ↦ rfl
  exact and_iff_left_of_imp fun hdom ↦ h ν hdom (Finsupp.mem_support_iff.mp hν)

/-- If no dominant weight at which the dot alternatization of `f` is not zero lies in `O`, then the
projection of `f` to `O` is zero. -/
theorem weylCharacterProj_eq_zero
    (h : ∀ ν ∈ dominantChamber P b, (dotAlternatization P b f).coeff ν ≠ 0 → ν ∉ O) :
    weylCharacterProj P b O f = 0 := by
  classical
  rw [weylCharacterProj_apply, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  exact fun ν hν hdom ↦ h ν hdom.1 (Finsupp.mem_support_iff.mp hν) hdom.2

/-- The projection to the set of all weights is the identity on the Weyl-invariant elements. -/
theorem _root_.TauCeti.IsWeylInvariant.weylCharacterProj_univ (hf : IsWeylInvariant P f) :
    weylCharacterProj P b Set.univ f = f :=
  hf.weylCharacterProj_eq_self fun _ _ _ ↦ Set.mem_univ _

/-- A weight at which the dot alternatization of `χ(x)` is not zero is a translate of `x` under the
dot action. -/
private theorem exists_latticeDotAction_eq_of_coeff_ne_zero {x ν : M}
    (h : (dotAlternatization P b (weylCharacter P b x)).coeff ν ≠ 0) :
    ∃ w : P.weylGroup, latticeDotAction P b w x = ν := by
  classical
  rw [(isWeylInvariant_weylCharacter P b x).dotAlternatization_eq_weylDenominator_mul,
    weylDenominator_mul_weylCharacter, coeff_dotAlternatization] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hx : x = latticeDotAction P b w ν := by
    by_contra hne
    exact right_ne_zero_of_mul hw (by rw [coeff_single, Finsupp.single_eq_of_ne' hne])
  exact ⟨w⁻¹, by rw [hx, latticeDotAction_inv_latticeDotAction]⟩

variable (hO : ∀ (w : P.weylGroup), ∀ x ∈ O, latticeDotAction P b w x ∈ O)
include hO

open scoped Classical in
/-- **The projection of a Weyl character** `χ(x)`, for any weight `x`, to a set `O` of weights
stable under the dot action of the Weyl group: it is `χ(x)` if `x ∈ O`, and `0` otherwise. -/
theorem weylCharacterProj_weylCharacter (x : M) :
    weylCharacterProj P b O (weylCharacter P b x) = if x ∈ O then weylCharacter P b x else 0 := by
  split_ifs with hx
  · refine (isWeylInvariant_weylCharacter P b x).weylCharacterProj_eq_self fun ν _ hν ↦ ?_
    obtain ⟨w, rfl⟩ := exists_latticeDotAction_eq_of_coeff_ne_zero hν
    exact hO w x hx
  · refine weylCharacterProj_eq_zero fun ν _ hν hνO ↦ hx ?_
    obtain ⟨w, rfl⟩ := exists_latticeDotAction_eq_of_coeff_ne_zero hν
    simpa using hO w⁻¹ _ hνO

open scoped Classical in
/-- **The projection of the product of a Weyl character and a Weyl-invariant element** `f` to a set
`O` of weights stable under the dot action of the Weyl group: it is the sum of the
`[e^y] f · χ(μ + y)`, over the weights `y` in the support of `f` with `μ + y ∈ O`. The weights `μ`
and `μ + y` need not be dominant. -/
theorem _root_.TauCeti.IsWeylInvariant.weylCharacterProj_weylCharacter_mul
    (hf : IsWeylInvariant P f) (μ : M) :
    weylCharacterProj P b O (weylCharacter P b μ * f) =
      ∑ y ∈ f.coeff.support with μ + y ∈ O, f.coeff y • weylCharacter P b (μ + y) := by
  rw [hf.weylCharacter_mul_eq_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, weylCharacterProj_weylCharacter hO, smul_ite, smul_zero]

end RootPairing
