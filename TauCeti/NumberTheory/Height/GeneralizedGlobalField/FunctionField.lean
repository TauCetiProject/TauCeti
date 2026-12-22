/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.Basic
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.AbsoluteValue
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

/-!
# The absolute values of a function field of one variable

Let `F` be an algebraic function field of one variable over a field `k`, the function field of a
normal projective curve `C` over `k`. The places `P` of `F / k` are the closed points of `C`, and
their absolute values `|f|_P = exp (- deg P * ord_P f)` (`TauCeti.Place.absVal`) form an admissible
family on `F` (`Height.AdmissibleAbsValues.ofIsFunctionField`): the product formula
`∏_P |f|_P = 1` says that the principal divisor of `f` has degree zero. All members are
nonarchimedean. The elements on which every member is `1` are the nonzero elements algebraic over
`k`: the field of constants `k` need not be algebraically closed in `F`.

This is the case of curves of the family attached to a polarized variety over `k`: the weight of a
prime divisor of a polarized normal projective variety is its degree with respect to the
polarization, and on a curve this is the degree of the closed point, for every polarization.

Enlarging `k` to a finite extension `k₁` inside `F` does not change the places, but divides their
degrees by `[k₁ : k]`; so the family over `k` consists of the `[k₁ : k]`-th powers of the family
over `k₁` (`Height.AdmissibleAbsValues.mem_nonarchAbsVal_ofIsFunctionField_iff_exists_pow`).

## Main definitions

* `Height.AdmissibleAbsValues.ofIsFunctionField hF`: the admissible family of the absolute values
  of the places of `F / k`.

## Main results

* `Height.AdmissibleAbsValues.finprod_nonarchAbsVal_ofIsFunctionField`: products over the family
  are products over the places.
* `Height.AdmissibleAbsValues.forall_mem_nonarchAbsVal_ofIsFunctionField_eq_one_iff`: a nonzero
  element has absolute value `1` at every member exactly when it is algebraic over `k`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), Example 8.4 and Lemma 8.6.
-/

public section

noncomputable section

namespace Height.AdmissibleAbsValues

open TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The absolute values of a function field of one variable**: the admissible family on `F` whose
members are the absolute values `exp (- deg P * ord_P f)` of the places `P` of `F / k`. There are no
archimedean members. -/
@[instance_reducible]
def ofIsFunctionField (hF : IsFunctionField k F) : AdmissibleAbsValues F where
  archAbsVal := 0
  nonarchAbsVal := Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ)
  isNonarchimedean := by
    rintro _ ⟨P, rfl⟩
    exact P.isNonarchimedean_absVal
  hasFiniteMulSupport {f} hf := by
    refine ((Place.hasFiniteMulSupport_absVal hF hf).image fun P ↦
      (⟨P.absVal, P, rfl⟩ : Set.range Place.absVal)).subset ?_
    rintro ⟨_, P, rfl⟩ hP
    exact ⟨P, hP, rfl⟩
  product_formula {f} hf := by
    let e := Equiv.ofInjective _ (Place.absVal_injective (k := k) hF)
    rw [Multiset.map_zero, Multiset.prod_zero, one_mul, ← finprod_comp_equiv e]
    exact Place.finprod_absVal_eq_one hF hf

variable (hF : IsFunctionField k F)

@[simp]
theorem archAbsVal_ofIsFunctionField : (ofIsFunctionField hF).archAbsVal = 0 :=
  (rfl)

@[simp]
theorem nonarchAbsVal_ofIsFunctionField :
    (ofIsFunctionField hF).nonarchAbsVal =
      Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ) :=
  (rfl)

/-- Products over the members of the family of a function field are products over the places. -/
theorem finprod_nonarchAbsVal_ofIsFunctionField {M : Type*} [CommMonoid M]
    (g : AbsoluteValue F ℝ → M) :
    ∏ᶠ v : (ofIsFunctionField hF).nonarchAbsVal, g v = ∏ᶠ P : Place k F, g P.absVal :=
  (finprod_comp_equiv (Equiv.ofInjective _ (Place.absVal_injective hF))).symm

/-- Sums over the members of the family of a function field are sums over the places. -/
theorem finsum_nonarchAbsVal_ofIsFunctionField {M : Type*} [AddCommMonoid M]
    (g : AbsoluteValue F ℝ → M) :
    ∑ᶠ v : (ofIsFunctionField hF).nonarchAbsVal, g v = ∑ᶠ P : Place k F, g P.absVal :=
  (finsum_comp_equiv (Equiv.ofInjective _ (Place.absVal_injective hF))).symm

/-- The family of a function field has infinitely many members. -/
theorem infinite_nonarchAbsVal_ofIsFunctionField :
    (ofIsFunctionField hF).nonarchAbsVal.Infinite :=
  have := Place.infinite hF
  Set.infinite_range_of_injective (Place.absVal_injective hF)

/-- **The common unit kernel.** A nonzero function has absolute value `1` at every member of the
family exactly when it is algebraic over `k`. -/
theorem forall_mem_nonarchAbsVal_ofIsFunctionField_eq_one_iff {f : F} (hf : f ≠ 0) :
    (∀ v ∈ (ofIsFunctionField hF).nonarchAbsVal, v f = 1) ↔ IsAlgebraic k f := by
  simp only [nonarchAbsVal_ofIsFunctionField, Set.forall_mem_range]
  refine ⟨fun h ↦ ?_, fun h P ↦ Place.absVal_eq_one_of_isAlgebraic h hf⟩
  by_contra htr
  obtain ⟨P, hP⟩ := Place.exists_ord_pos hF htr
  exact hP.ne' ((Place.absVal_eq_one_iff hF hf).mp (h P))

/-- If `k` is algebraically closed in `F`, a nonzero function has absolute value `1` at every member
of the family exactly when it is a constant. -/
theorem forall_mem_nonarchAbsVal_ofIsFunctionField_eq_one_iff_mem_range [IsIntegrallyClosedIn k F]
    {f : F} (hf : f ≠ 0) :
    (∀ v ∈ (ofIsFunctionField hF).nonarchAbsVal, v f = 1) ↔ f ∈ Set.range (algebraMap k F) := by
  rw [forall_mem_nonarchAbsVal_ofIsFunctionField_eq_one_iff hF hf, isAlgebraic_iff_isIntegral]
  exact IsIntegrallyClosedIn.isIntegral_iff

/-- **Change of the field of constants.** For a finite extension `k₁` of `k` inside `F`, the members
of the family of `F / k` are the `[k₁ : k]`-th powers of the members of the family of `F / k₁`. -/
theorem mem_nonarchAbsVal_ofIsFunctionField_iff_exists_pow {k₁ : Type*} [Field k₁] [Algebra k k₁]
    [Algebra k₁ F] [IsScalarTower k k₁ F] [FiniteDimensional k k₁] {v : AbsoluteValue F ℝ} :
    v ∈ (ofIsFunctionField hF).nonarchAbsVal ↔
      ∃ w ∈ (ofIsFunctionField (hF.of_isAlgebraic (k' := k₁))).nonarchAbsVal,
        ∀ f, v f = w f ^ Module.finrank k k₁ := by
  simp only [nonarchAbsVal_ofIsFunctionField, Set.exists_range_iff]
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨Place.constantsEquiv k k₁ F P, fun f ↦ ?_⟩
    rw [← Place.absVal_restrictConstants, ← Place.constantsEquiv_symm_apply, Equiv.symm_apply_apply]
  · rintro ⟨P₁, h⟩
    exact ⟨P₁.restrictConstants k,
      AbsoluteValue.ext fun f ↦ (P₁.absVal_restrictConstants f).trans (h f).symm⟩

end Height.AdmissibleAbsValues
