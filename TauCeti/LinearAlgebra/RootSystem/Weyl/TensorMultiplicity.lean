/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral
public import TauCeti.LinearAlgebra.RootSystem.Weyl.LatticeDotAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement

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
(`RootPairing.dotAlternatization_eq_sum`). A **Weyl character** of a weight `λ` is an element `χ` of
`ℤ[M]` with `Δ χ = J(e^λ)`, for the Weyl denominator `Δ`; there is exactly one
(`RootPairing.exists_isWeylInvariant_weylDenominator_mul_eq`), and it is Weyl invariant
(`RootPairing.isWeylInvariant_of_weylDenominator_mul_eq`). Hence a Weyl-invariant `f`
is the combination `∑_ν [e^ν] J(f) · χ(ν)` of the Weyl characters of dominant weights
(`RootPairing.eq_sum_coeff_dotAlternatization_smul`): the coefficient of `J(f)` at `ν` is the
multiplicity of `χ(ν)` in `f`.

For a product `χ g`, with `χ` a Weyl character of `λ` and `g` Weyl invariant, this gives

* the **Brauer–Klimyk formula** `Δ χ g = ∑_y [e^y] g · J(e^{λ + y})`
  (`RootPairing.weylDenominator_mul_mul_eq_sum`), and
* the **Racah–Speiser formula**: the multiplicity of `χ(ν)` in `χ g` is
  `∑_w sgn(w) [e^{w ⬝ ν - λ}] g` (`RootPairing.coeff_dotAlternatization_mul`).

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

/-- **Every weight has a Weyl character**: for every weight `λ`, dominant or not, there is a
Weyl-invariant `χ` with `Δ χ = J(e^λ)`. It is unique, since `Δ` is not a zero divisor, and
Demazure's formula constructs it. -/
theorem exists_isWeylInvariant_weylDenominator_mul_eq (lam : M) :
    ∃ χ, IsWeylInvariant P χ ∧
      weylDenominator P b * χ = dotAlternatization P b (single lam 1) := by
  obtain ⟨ω, hω, hdesc⟩ := P.exists_isReduced_forall_isLeftDescent b
  exact ⟨_, isWeylInvariant_prod_map_demazureOperator P b hω hdesc _,
    weylDenominator_mul_prod_map_demazureOperator P b hω hdesc _⟩

variable {P b} {f g χ : AddMonoidAlgebra ℤ M} {lam : M}

/-- **A Weyl character is Weyl invariant**: if `Δ χ = J(e^λ)`, then `χ` is Weyl invariant. -/
theorem isWeylInvariant_of_weylDenominator_mul_eq
    (h : weylDenominator P b * χ = dotAlternatization P b (single lam 1)) :
    IsWeylInvariant P χ := by
  obtain ⟨χ', hχ', h'⟩ := exists_isWeylInvariant_weylDenominator_mul_eq P b lam
  rwa [(isRegular_weylDenominator P b).left (h.trans h'.symm)]

/-- For Weyl-invariant `f`, `J(f) = Δ f`. -/
theorem dotAlternatization_eq_weylDenominator_mul (hf : IsWeylInvariant P f) :
    dotAlternatization P b f = weylDenominator P b * f := by
  rw [← dotAlternatization_one, mul_comm, ← dotAlternatization_mul_of_isWeylInvariant P b hf,
    mul_one]

open scoped Classical in
/-- **A Weyl-invariant element is a combination of Weyl characters of dominant weights**, and the
multiplicity of the Weyl character of `ν` in `f` is the coefficient of `J(f)` at `ν`. Here `χ ν` is
any family with `Δ · χ ν = J(e^ν)`. -/
theorem eq_sum_coeff_dotAlternatization_smul (hf : IsWeylInvariant P f)
    {χ : M → AddMonoidAlgebra ℤ M}
    (hχ : ∀ ν ∈ dominantChamber P b,
      weylDenominator P b * χ ν = dotAlternatization P b (single ν 1)) :
    f = ∑ ν ∈ (dotAlternatization P b f).coeff.support with ν ∈ dominantChamber P b,
      (dotAlternatization P b f).coeff ν • χ ν := by
  refine (isRegular_weylDenominator P b).left ?_
  simp only
  rw [← dotAlternatization_eq_weylDenominator_mul hf, Finset.mul_sum]
  refine (dotAlternatization_eq_sum P b f).trans ?_
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [mul_smul_comm, hχ ν (Finset.mem_filter.mp hν).2]

/-- If `Δ χ = J(e^λ)` and `g` is Weyl invariant, then `J(χ g) = J(e^λ g)`: in the alternatization,
a Weyl character may be replaced by its highest weight. -/
theorem dotAlternatization_mul_eq_dotAlternatization_single_mul
    (h : weylDenominator P b * χ = dotAlternatization P b (single lam 1))
    (hg : IsWeylInvariant P g) :
    dotAlternatization P b (χ * g) = dotAlternatization P b (single lam 1 * g) := by
  rw [mul_comm (single lam 1), dotAlternatization_mul_of_isWeylInvariant P b hg, ← h,
    dotAlternatization_eq_weylDenominator_mul
      (mul_mem (isWeylInvariant_of_weylDenominator_mul_eq h) hg), mul_comm g, mul_assoc]

/-- **The Brauer–Klimyk formula**: if `Δ χ = J(e^λ)` and `g` is Weyl invariant, then
`Δ χ g = ∑_y [e^y] g · J(e^{λ + y})`. -/
theorem weylDenominator_mul_mul_eq_sum
    (h : weylDenominator P b * χ = dotAlternatization P b (single lam 1))
    (hg : IsWeylInvariant P g) :
    weylDenominator P b * (χ * g) =
      g.coeff.sum fun y c ↦ c • dotAlternatization P b (single (lam + y) 1) := by
  rw [← mul_assoc, h, mul_comm, ← dotAlternatization_mul_of_isWeylInvariant P b hg]
  have hsum : g * single lam 1 = g.coeff.sum fun y c ↦ c • single (lam + y) 1 := by
    conv_lhs => rw [← sum_coeff_single g]
    rw [Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by
      simp [single_mul_single, add_comm]
  rw [hsum, map_finsuppSum]
  simp only [map_zsmul]

/-- **The Racah–Speiser formula**: if `Δ χ = J(e^λ)` and `g` is Weyl invariant, then the
multiplicity `[e^ν] J(χ g)` of the Weyl character of `ν` in `χ g` is
`∑_w sgn(w) [e^{w ⬝ ν - λ}] g`. -/
theorem coeff_dotAlternatization_mul
    (h : weylDenominator P b * χ = dotAlternatization P b (single lam 1))
    (hg : IsWeylInvariant P g) (ν : M) : (dotAlternatization P b (χ * g)).coeff ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) * g.coeff (latticeDotAction P b w ν - lam) := by
  rw [dotAlternatization_mul_eq_dotAlternatization_single_mul h hg, coeff_dotAlternatization]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [coeff_single_mul_apply, one_mul, neg_add_eq_sub]

end RootPairing
