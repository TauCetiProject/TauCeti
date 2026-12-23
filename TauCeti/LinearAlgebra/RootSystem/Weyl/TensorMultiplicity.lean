/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement

/-!
# Tensor multiplicities for a root datum

Let `P` be a root datum, a root pairing over `ℤ`, with a base `b` and weight lattice `M`. The
Weyl vector `ρ` need not lie in `M`, but `ρ - w ρ` is a sum of roots for every `w` in the Weyl
group `W`, so the dot action `w ⬝ x = w(x + ρ) - ρ = w x - (ρ - w ρ)` is defined on `M`
(`RootPairing.latticeDotAction`). This file reads multiplicities off the dot alternatization
`J(f) = ∑_w sgn(w) e^{-(ρ - w ρ)} w(f)` of `ℤ[M]` (`RootPairing.dotAlternatization`).

The coefficient of `J(f)` at a weight `ν` is `∑_w sgn(w) [e^{w ⬝ ν}] f`
(`RootPairing.coeff_dotAlternatization`). The dominant weights are a fundamental domain for the dot
action on the weights with trivial stabilizer, and `J(f)` vanishes at the others, so
`J(f) = ∑_ν [e^ν] J(f) · J(e^ν)`, the sum over dominant `ν`
(`RootPairing.dotAlternatization_eq_sum`). The Weyl character `χ(λ)` (`RootPairing.weylCharacter`)
is the element with `Δ χ(λ) = J(e^λ)`, for the Weyl denominator `Δ`. Hence a Weyl-invariant `f` is
the combination `∑_ν [e^ν] J(f) · χ(ν)` of the Weyl characters of dominant weights
(`TauCeti.IsWeylInvariant.eq_sum_coeff_dotAlternatization_smul_weylCharacter`): for dominant `ν` the
coefficient of `J(f)` at `ν` is the multiplicity of `χ(ν)` in `f`.

For a product `χ(λ) g`, with `g` Weyl invariant, this gives

* the **Brauer–Klimyk formula** `χ(λ) g = ∑_y [e^y] g · χ(λ + y)`
  (`TauCeti.IsWeylInvariant.weylCharacter_mul_eq_sum`), and
* the **Racah–Speiser formula** `[e^ν] J(χ(λ) g) = ∑_w sgn(w) [e^{w ⬝ ν - λ}] g`
  (`TauCeti.IsWeylInvariant.coeff_dotAlternatization_weylCharacter_mul`), which for dominant `ν` is
  the multiplicity of `χ(ν)` in `χ(λ) g`.

The file `TauCeti.Algebra.Lie.HighestWeight.RacahSpeiser` has related formulas for modules over a
semisimple Lie algebra over an algebraically closed field of characteristic zero: for dominant
integral `λ` and `ν`, the multiplicity of `L(ν)` in the tensor product of `L(λ)` and a
finite-dimensional module is a signed sum over the Weyl group of weight multiplicities of that
module. It does not state an expansion of the whole character, like the first formula above. Here
there are no modules, `P` need not be semisimple, and `ρ` need not be a weight.

The expansion in Weyl characters of dominant weights follows the argument for alternating elements
of a root system over a ring in which `2` is invertible, so that `ρ` lies in `M`:
`TauCeti.IsDotAlternating.eq_sum_weylNumerator` in
`TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating`.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Ch. VIII, §9, Exercise 2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Ch. VI, §24,
  Exercise 9.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base) [P.IsReduced]

variable [Fintype P.weylGroup] {P b} {f g : AddMonoidAlgebra ℤ M}

open scoped Classical in
/-- **A Weyl-invariant element is a combination of Weyl characters of dominant weights**, and the
multiplicity of `χ(ν)` in `f` is the coefficient of `J(f)` at `ν`. -/
theorem _root_.TauCeti.IsWeylInvariant.eq_sum_coeff_dotAlternatization_smul_weylCharacter
    (hf : IsWeylInvariant P f) :
    f = ∑ ν ∈ (dotAlternatization P b f).coeff.support with ν ∈ dominantChamber P b,
      (dotAlternatization P b f).coeff ν • weylCharacter P b ν := by
  refine (isRegular_weylDenominator P b).left ?_
  simp only
  rw [← hf.dotAlternatization_eq_weylDenominator_mul, Finset.mul_sum]
  refine (dotAlternatization_eq_sum P b f).trans ?_
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [mul_smul_comm, weylDenominator_mul_weylCharacter]

/-- If `g` is Weyl invariant, then `J(χ(λ) g) = J(e^λ g)`: in the alternatization, the
Weyl character `χ(λ)` may be replaced by `e^λ`. Here `λ` is any weight, dominant or not. -/
theorem _root_.TauCeti.IsWeylInvariant.dotAlternatization_weylCharacter_mul
    (hg : IsWeylInvariant P g) (lam : M) :
    dotAlternatization P b (weylCharacter P b lam * g) =
      dotAlternatization P b (single lam 1 * g) := by
  rw [mul_comm (single lam 1), dotAlternatization_mul_of_isWeylInvariant P b hg,
    ← weylDenominator_mul_weylCharacter, IsWeylInvariant.dotAlternatization_eq_weylDenominator_mul
      (mul_mem (isWeylInvariant_weylCharacter P b lam) hg), mul_comm g, mul_assoc]

omit [Fintype P.weylGroup] in
/-- **The Brauer–Klimyk formula**: if `g` is Weyl invariant, then
`χ(λ) g = ∑_y [e^y] g · χ(λ + y)`. The weights `λ + y` need not be dominant. -/
theorem _root_.TauCeti.IsWeylInvariant.weylCharacter_mul_eq_sum
    (hg : IsWeylInvariant P g) (lam : M) :
    weylCharacter P b lam * g = g.coeff.sum fun y c ↦ c • weylCharacter P b (lam + y) := by
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  refine (isRegular_weylDenominator P b).left ?_
  simp only
  rw [← mul_assoc, weylDenominator_mul_weylCharacter, mul_comm,
    ← dotAlternatization_mul_of_isWeylInvariant P b hg]
  have hsum : g * single lam 1 = g.coeff.sum fun y c ↦ c • single (lam + y) 1 := by
    conv_lhs => rw [← sum_coeff_single g]
    rw [Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by
      simp [single_mul_single, add_comm]
  rw [hsum, map_finsuppSum, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [map_zsmul, mul_smul_comm, weylDenominator_mul_weylCharacter]

/-- **The Racah–Speiser formula**: if `g` is Weyl invariant, then the coefficient
of `J(χ(λ) g)` at `ν` is `∑_w sgn(w) [e^{w ⬝ ν - λ}] g`. For dominant `ν` this is the multiplicity
of `χ(ν)` in `χ(λ) g`
(`TauCeti.IsWeylInvariant.eq_sum_coeff_dotAlternatization_smul_weylCharacter`). -/
theorem _root_.TauCeti.IsWeylInvariant.coeff_dotAlternatization_weylCharacter_mul
    (hg : IsWeylInvariant P g) (lam ν : M) :
    (dotAlternatization P b (weylCharacter P b lam * g)).coeff ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) * g.coeff (latticeDotAction P b w ν - lam) := by
  rw [hg.dotAlternatization_weylCharacter_mul, coeff_dotAlternatization]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [coeff_single_mul_apply, one_mul, neg_add_eq_sub]

end RootPairing
