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
(`RootPairing.eq_sum_coeff_dotAlternatization_smul`): for dominant `ν` the coefficient of
`J(f)` at `ν` is the multiplicity of `χ(ν)` in `f`.

For a product `χ(λ) g`, with `g` Weyl invariant, this gives

* the **Brauer–Klimyk formula** `χ(λ) g = ∑_y [e^y] g · χ(λ + y)`
  (`RootPairing.weylCharacter_mul_eq_sum`), and
* the **Racah–Speiser formula** `[e^ν] J(χ(λ) g) = ∑_w sgn(w) [e^{w ⬝ ν - λ}] g`
  (`RootPairing.coeff_dotAlternatization_weylCharacter_mul`), which for dominant `ν` is the
  multiplicity of `χ(ν)` in `χ(λ) g`.

For the root system of a semisimple Lie algebra these are the statements of
`TauCeti.Algebra.Lie.HighestWeight.RacahSpeiser`, about modules. Here there are no modules, `P` need
not be semisimple, and `ρ` need not be a weight.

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

/-! ### Coefficients of the dot alternatization -/

variable [Fintype P.weylGroup]

/-- **The coefficients of the dot alternatization**: `[e^ν] J(f) = ∑_w sgn(w) [e^{w ⬝ ν}] f`. -/
theorem coeff_dotAlternatization (f : AddMonoidAlgebra ℤ M) (ν : M) :
    (dotAlternatization P b f).coeff ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) * f.coeff (latticeDotAction P b w ν) := by
  have key (w : P.weylGroup) :
      (single (-∑ i ∈ inversionsFinset P b w⁻¹, P.root i) 1 * mapDomain (w • ·) f).coeff ν =
        f.coeff (latticeDotAction P b w⁻¹ ν) := by
    rw [← comapSMul_eq_mapDomain, coeff_single_mul_apply, one_mul, coeff_comapSMul]
    congr 1
    rw [inv_smul_eq_iff]
    have h := latticeDotAction_latticeDotAction_inv P b w ν
    rw [latticeDotAction_def, sub_eq_iff_eq_add] at h
    rw [h, neg_neg, add_comm]
  rw [dotAlternatization_apply, coeff_sum, sum_apply]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun w ↦ ?_
  rw [coeff_smul_apply, key, smul_eq_mul, Equiv.inv_apply, map_inv, Int.units_inv_eq_self]

/-- The coefficients of the dot alternatization transform by the sign under the dot action. -/
theorem coeff_dotAlternatization_latticeDotAction (f : AddMonoidAlgebra ℤ M) (w : P.weylGroup)
    (ν : M) : (dotAlternatization P b f).coeff (latticeDotAction P b w ν) =
      (weylSign P b w : ℤ) * (dotAlternatization P b f).coeff ν := by
  rw [coeff_dotAlternatization, coeff_dotAlternatization, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun v ↦ ?_
  rw [Equiv.coe_mulRight, latticeDotAction_mul, map_mul, Units.val_mul]
  linear_combination (-(weylSign P b v : ℤ) * f.coeff (latticeDotAction P b v
    (latticeDotAction P b w ν))) * Int.units_coe_mul_self (weylSign P b w)

/-- `J(e^{w ⬝ x}) = sgn(w) J(e^x)`. -/
theorem dotAlternatization_single_latticeDotAction (w : P.weylGroup) (x : M) :
    dotAlternatization P b (single (latticeDotAction P b w x) 1) =
      (weylSign P b w : ℤ) • dotAlternatization P b (single x 1) := by
  simp only [dotAlternatization_single, ← latticeDotAction_def, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun v ↦ ?_
  rw [Equiv.coe_mulRight, latticeDotAction_mul, map_mul, Units.val_mul, mul_left_comm,
    Int.units_coe_mul_self, mul_one]

/-- **For dominant `λ` and `ν`, the coefficient of `J(e^λ)` at `ν` is `1` if `λ = ν` and `0`
otherwise.** -/
theorem coeff_dotAlternatization_single_of_mem_dominantChamber {lam ν : M}
    (hlam : lam ∈ dominantChamber P b) (hν : ν ∈ dominantChamber P b) :
    (dotAlternatization P b (single lam 1)).coeff ν = (single lam (1 : ℤ)).coeff ν := by
  rw [coeff_dotAlternatization, Fintype.sum_eq_single 1 fun w hw ↦ ?_]
  · simp
  · rw [coeff_single, Finsupp.single_eq_of_ne, mul_zero]
    rintro rfl
    exact hw (P.eq_one_of_latticeDotAction_mem_dominantChamber b hν hlam)

open scoped Classical in
/-- **The dot alternatization is a combination of those of dominant weights**:
`J(f) = ∑_ν [e^ν] J(f) · J(e^ν)`, the sum over the dominant weights `ν` in the support of `J(f)`. -/
theorem dotAlternatization_eq_sum (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b f =
      ∑ ν ∈ (dotAlternatization P b f).coeff.support with ν ∈ dominantChamber P b,
        (dotAlternatization P b f).coeff ν • dotAlternatization P b (single ν 1) := by
  rw [← sub_eq_zero]
  refine P.eq_zero_of_forall_coeff_latticeDotAction b (fun w x ↦ ?_) fun ν hν ↦ ?_
  · simp only [coeff_sub, sub_apply, coeff_sum, sum_apply, coeff_smul_apply,
      coeff_dotAlternatization_latticeDotAction, smul_eq_mul, mul_sub, Finset.mul_sum,
      mul_left_comm]
  · rw [coeff_sub, sub_apply, coeff_sum, sum_apply, sub_eq_zero]
    symm
    calc _ = ∑ κ ∈ (dotAlternatization P b f).coeff.support with κ ∈ dominantChamber P b,
          if κ = ν then (dotAlternatization P b f).coeff ν else 0 := by
          refine Finset.sum_congr rfl fun κ hκ ↦ ?_
          rw [coeff_smul_apply, coeff_dotAlternatization_single_of_mem_dominantChamber P b
            (Finset.mem_filter.mp hκ).2 hν, coeff_single]
          obtain rfl | h := eq_or_ne κ ν
          · simp
          · simp [h, h.symm]
      _ = _ := by
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, hν, and_true]
          split_ifs with h
          · rfl
          · exact (not_not.mp h).symm

/-! ### Multiplicities of Weyl characters -/

variable {P b} {f g : AddMonoidAlgebra ℤ M}

/-- For Weyl-invariant `f`, `J(f) = Δ f`. -/
theorem dotAlternatization_eq_weylDenominator_mul (hf : IsWeylInvariant P f) :
    dotAlternatization P b f = weylDenominator P b * f := by
  rw [← dotAlternatization_one, mul_comm, ← dotAlternatization_mul_of_isWeylInvariant P b hf,
    mul_one]

open scoped Classical in
/-- **A Weyl-invariant element is a combination of Weyl characters of dominant weights**, and the
multiplicity of `χ(ν)` in `f` is the coefficient of `J(f)` at `ν`. -/
theorem eq_sum_coeff_dotAlternatization_smul (hf : IsWeylInvariant P f) :
    f = ∑ ν ∈ (dotAlternatization P b f).coeff.support with ν ∈ dominantChamber P b,
      (dotAlternatization P b f).coeff ν • weylCharacter P b ν := by
  refine (isRegular_weylDenominator P b).left ?_
  simp only
  rw [← dotAlternatization_eq_weylDenominator_mul hf, Finset.mul_sum]
  refine (dotAlternatization_eq_sum P b f).trans ?_
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [mul_smul_comm, weylDenominator_mul_weylCharacter]

/-- If `g` is Weyl invariant, then `J(χ(λ) g) = J(e^λ g)`: in the alternatization, the
Weyl character `χ(λ)` may be replaced by `e^λ`. Here `λ` is any weight, dominant or not. -/
theorem dotAlternatization_weylCharacter_mul (hg : IsWeylInvariant P g) (lam : M) :
    dotAlternatization P b (weylCharacter P b lam * g) =
      dotAlternatization P b (single lam 1 * g) := by
  rw [mul_comm (single lam 1), dotAlternatization_mul_of_isWeylInvariant P b hg,
    ← weylDenominator_mul_weylCharacter, dotAlternatization_eq_weylDenominator_mul
      (mul_mem (isWeylInvariant_weylCharacter P b lam) hg), mul_comm g, mul_assoc]

omit [Fintype P.weylGroup] in
/-- **The Brauer–Klimyk formula**: if `g` is Weyl invariant, then
`χ(λ) g = ∑_y [e^y] g · χ(λ + y)`. The weights `λ + y` need not be dominant. -/
theorem weylCharacter_mul_eq_sum (hg : IsWeylInvariant P g) (lam : M) :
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
of `χ(ν)` in `χ(λ) g` (`RootPairing.eq_sum_coeff_dotAlternatization_smul`). -/
theorem coeff_dotAlternatization_weylCharacter_mul (hg : IsWeylInvariant P g) (lam ν : M) :
    (dotAlternatization P b (weylCharacter P b lam * g)).coeff ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) * g.coeff (latticeDotAction P b w ν - lam) := by
  rw [dotAlternatization_weylCharacter_mul hg, coeff_dotAlternatization]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [coeff_single_mul_apply, one_mul, neg_add_eq_sub]

end RootPairing
