/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Data.Int.WithZero
public import TauCeti.Analysis.AbsoluteValue.Discrete
public import TauCeti.Analysis.AbsoluteValue.ResidueField
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.RingTheory.Valuation.AbsoluteValue
import TauCeti.Data.Int.WithZero
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField
import TauCeti.FieldTheory.FunctionField.Place.Zeros

/-!
# The absolute value of a place of a function field

Let `F` be an algebraic function field of one variable over a field `k`. A place `P` of `F / k`
has the absolute value

`|f|_P = exp (- deg P * ord_P f)`,

where `deg P = [k(P) : k]`: the valuation of `P` realized in `ℝ` with base `exp (deg P)`. These
absolute values are nonarchimedean, discrete and pairwise inequivalent, and the product formula
`∏_P |f|_P = 1` says that the principal divisor of `f` has degree zero.

Enlarging `k` to a finite extension `k₁` inside `F` does not change the places, but divides their
degrees by `[k₁ : k]`; so the absolute value over `k` of a place is the `[k₁ : k]`-th power of its
absolute value over `k₁` (`TauCeti.Place.absVal_restrict_self`).

## Main definitions

* `TauCeti.Place.absVal P`: the absolute value `exp (- deg P * ord_P f)` of a place `P`.

## Main results

* `TauCeti.Place.absVal_le_one_iff`: the closed unit ball is the valuation ring of the place.
* `TauCeti.Place.absVal_isEquiv_absVal_iff`: different places have inequivalent absolute values.
* `TauCeti.Place.exists_forall_absVal_eq_zpow`, `TauCeti.Place.isDiscrete_absVal`: the absolute
  value of a place is discrete.
* `TauCeti.Place.valuationSubring_absVal`: its valuation subring is the valuation ring of the place.
* `TauCeti.Place.hasFiniteResidueField_absVal`: over a finite field `k`, it has finite residue
  field.
* `TauCeti.Place.finprod_absVal_eq_one`: the product formula.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), Example 8.4 and Lemma 8.6.
-/

public section

noncomputable section

open scoped NNReal WithZero

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P Q : Place k F)

/-- The absolute value `|f|_P = exp (- deg P * ord_P f)` of a place `P` of a function field `F / k`,
with weight the degree of `P` over `k`: the valuation of `P` realized in `ℝ` with base
`exp (deg P)`. -/
def absVal : AbsoluteValue F ℝ :=
  P.valuation.toAbsoluteValue
    (WithZeroMulInt.toReal (Real.toNNReal_pos.mpr (Real.exp_pos P.degree)).ne')
    (WithZeroMulInt.toReal_monotone _ (Real.one_le_toNNReal.mpr (Real.one_le_exp (by positivity))))
    (fun _ ↦ map_eq_zero _) fun _ ↦ P.valuation.zero_iff

variable {P Q}

/-- The formula for the absolute value of a place at a nonzero function. -/
theorem absVal_apply {f : F} (hf : f ≠ 0) :
    P.absVal f = Real.exp (-(P.degree * P.ord f)) := by
  rw [absVal, Valuation.toAbsoluteValue_apply,
    WithZeroMulInt.toReal_apply_of_ne_zero _ (P.valuation.ne_zero_iff.mpr hf),
    Real.coe_toNNReal _ (Real.exp_pos _).le, ord_def, ← Real.exp_intCast_mul]
  push_cast
  ring_nf

variable (P) in
/-- The absolute value of a place is nonarchimedean. -/
theorem isNonarchimedean_absVal : IsNonarchimedean P.absVal :=
  Valuation.isNonarchimedean_toAbsoluteValue _ _ _ _ _

/-- Constants, and more generally functions algebraic over the base field, have absolute value `1`
at every place. -/
theorem absVal_eq_one_of_isAlgebraic {f : F} (hf : IsAlgebraic k f) (hf0 : f ≠ 0) :
    P.absVal f = 1 := by
  simp [absVal_apply hf0, P.ord_eq_zero_of_isAlgebraic hf]

/-- **Change of the field of constants.** For a finite extension `k₁` of `k` inside `F`, the
absolute value over `k` of a place `P` over `k₁`, that is of its restriction along the identity
extension of `F`, is the `[k₁ : k]`-th power of its absolute value over `k₁`. -/
@[simp]
theorem absVal_restrict_self {k₁ : Type*} [Field k₁] [Algebra k k₁] [Algebra k₁ F]
    [IsScalarTower k k₁ F] [FiniteDimensional k k₁] (P : Place k₁ F) (f : F) :
    (P.restrict k F).absVal f = P.absVal f ^ Module.finrank k k₁ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [Module.finrank_pos.ne']
  rw [absVal_apply hf, absVal_apply hf, ord_def, ord_def, valuation_restrict_self,
    degree_restrict_self, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

section IsFunctionField

variable (hF : IsFunctionField k F)

include hF

/-- The absolute value of a place is less than `1` exactly at the functions vanishing there. -/
theorem absVal_lt_one_iff {f : F} (hf : f ≠ 0) : P.absVal f < 1 ↔ 0 < P.ord f := by
  have hd : (0 : ℝ) < P.degree := mod_cast P.one_le_degree_of_isFunctionField hF
  rw [absVal_apply hf, Real.exp_lt_one_iff, neg_lt_zero, mul_pos_iff_of_pos_left hd, Int.cast_pos]

/-- **The closed unit ball is the valuation ring**: the absolute value of a place is at most `1`
exactly at the functions without a pole there. -/
theorem absVal_le_one_iff {f : F} : P.absVal f ≤ 1 ↔ f ∈ P.integers := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [zero_mem]
  have hd : (0 : ℝ) < P.degree := mod_cast P.one_le_degree_of_isFunctionField hF
  rw [absVal_apply hf, Real.exp_le_one_iff, neg_nonpos, mul_nonneg_iff_of_pos_left hd,
    Int.cast_nonneg_iff, mem_integers_iff_ord_nonneg]

/-- The absolute value of a place is `1` exactly at the functions with neither a zero nor a pole
there. -/
theorem absVal_eq_one_iff {f : F} (hf : f ≠ 0) : P.absVal f = 1 ↔ P.ord f = 0 := by
  have hd : P.degree ≠ 0 := Nat.one_le_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF)
  simp [absVal_apply hf, hd]

/-- Two places with equivalent absolute values are equal. -/
theorem absVal_isEquiv_absVal_iff : P.absVal.IsEquiv Q.absVal ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .rfl⟩
  by_contra hPQ
  obtain ⟨f, hP, hQ⟩ := exists_ord_pos_and_ord_neg hPQ
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hP
  have hlt := h.lt_one_iff.mp ((absVal_lt_one_iff hF hf).mpr hP)
  exact hQ.not_gt ((absVal_lt_one_iff hF hf).mp hlt)

/-- A place is determined by its absolute value. -/
theorem absVal_injective : Function.Injective (absVal : Place k F → AbsoluteValue F ℝ) :=
  fun _ _ h ↦ (absVal_isEquiv_absVal_iff hF).mp (h ▸ .rfl)

variable (P) in
/-- The absolute value of a place is discrete: its nonzero values are the integral powers of its
value `exp (- deg P) < 1` at a uniformizer. -/
theorem exists_forall_absVal_eq_zpow :
    ∃ t : F, P.absVal t = Real.exp (-P.degree) ∧ P.absVal t < 1 ∧
      ∀ f : F, f ≠ 0 → ∃ n : ℤ, P.absVal f = P.absVal t ^ n := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ne_zero_ord_eq 1
  have h : P.absVal t = Real.exp (-P.degree) := by simp [absVal_apply ht0, ht]
  refine ⟨t, h, (absVal_lt_one_iff hF ht0).mpr (by simp [ht]), fun f hf ↦ ⟨P.ord f, ?_⟩⟩
  rw [h, absVal_apply hf, ← Real.exp_intCast_mul]
  ring_nf

variable (P) in
/-- The absolute value of a place is nontrivial: it is `exp (- deg P) ≠ 1` at a uniformizer. -/
theorem isNontrivial_absVal : P.absVal.IsNontrivial := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ne_zero_ord_eq 1
  exact ⟨t, ht0, ((absVal_eq_one_iff hF ht0).not).2 (by simp [ht])⟩

variable (P) in
/-- The absolute value of a place is discrete (`AbsoluteValue.IsDiscrete`): its values below `1`
are at most `exp (- deg P)`. -/
theorem isDiscrete_absVal : P.absVal.IsDiscrete := by
  have hd : (1 : ℝ) ≤ P.degree := mod_cast P.one_le_degree_of_isFunctionField hF
  refine AbsoluteValue.isDiscrete_iff.2
    ⟨Real.exp (-P.degree), Real.exp_lt_one_iff.2 (by linarith), fun f hf ↦ ?_⟩
  rcases eq_or_ne f 0 with rfl | hf0
  · simpa using (Real.exp_pos _).le
  have hord : (1 : ℝ) ≤ P.ord f := mod_cast (absVal_lt_one_iff hF hf0).1 hf
  rw [absVal_apply hf0, Real.exp_le_exp, neg_le_neg_iff]
  nlinarith

variable (P) in
/-- The valuation subring `{f | |f|_P ≤ 1}` of the absolute value of a place is the valuation ring
of the place. -/
@[simp]
theorem valuationSubring_absVal :
    P.absVal.valuationSubring (isNonarchimedean_absVal P) = P.integers := by
  ext
  rw [AbsoluteValue.mem_valuationSubring_iff, absVal_le_one_iff hF]

variable (P) in
/-- Over a finite field `k`, the absolute value of a place has finite residue field
(`AbsoluteValue.HasFiniteResidueField`): the residue field of the place is finite over `k`. -/
theorem hasFiniteResidueField_absVal [Finite k] : P.absVal.HasFiniteResidueField := by
  rw [AbsoluteValue.hasFiniteResidueField_iff_finite_residueField (isNonarchimedean_absVal P),
    P.valuationSubring_absVal hF]
  have := P.finiteDimensional_residueField hF
  exact Module.finite_of_finite k (M := P.ResidueField)

/-- A nonzero function has absolute value `1` at all but finitely many places. -/
theorem hasFiniteMulSupport_absVal {f : F} (hf : f ≠ 0) :
    (fun P : Place k F ↦ P.absVal f).HasFiniteMulSupport :=
  (finite_setOf_ord_ne_zero hF f).subset fun _ hP h ↦ hP ((absVal_eq_one_iff hF hf).mpr h)

/-- **The product formula for a function field**: `∏_P |f|_P = 1` for a nonzero function `f`. -/
theorem finprod_absVal_eq_one {f : F} (hf : f ≠ 0) : ∏ᶠ P : Place k F, P.absVal f = 1 := by
  have hfin := finite_setOf_ord_ne_zero hF f
  have hsum := Divisor.finsum_ord_mul_degree hF (Units.mk0 f hf)
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _
    fun P hP ↦ by simpa using left_ne_zero_of_mul hP] at hsum
  rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset) _
    fun P hP ↦ by simpa using fun h ↦ hP ((absVal_eq_one_iff hF hf).mpr h)]
  simp_rw [absVal_apply hf]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Real.exp_eq_one_iff, neg_eq_zero]
  have h := congrArg (Int.cast : ℤ → ℝ) hsum
  push_cast at h
  rw [← h]
  exact Finset.sum_congr rfl fun P _ ↦ mul_comm _ _

end IsFunctionField

end TauCeti.Place
