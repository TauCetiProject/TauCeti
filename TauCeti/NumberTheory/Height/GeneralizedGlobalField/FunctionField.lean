/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.NumberTheory.Height.Basic
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Zeros

/-!
# The absolute values of a function field of one variable

Let `F` be an algebraic function field of one variable over a field `k`, the function field of a
normal projective curve `C` over `k`. The places `P` of `F / k` are the closed points of `C`, and
`P` has the absolute value

`|f|_P = exp (- deg P * ord_P f)`,

where `deg P = [k(P) : k]`. The product formula `∏_P |f|_P = 1` says that the principal divisor of
`f` has degree zero. These absolute values form an admissible family on `F`
(`Height.AdmissibleAbsValues.ofIsFunctionField`), all of whose members are nonarchimedean, discrete
and pairwise inequivalent. The elements on which every member is `1` are the nonzero elements
algebraic over `k`: the field of constants `k` need not be algebraically closed in `F`.

This is the case of curves of the family attached to a polarized variety over `k`: the weight of a
prime divisor of a polarized normal projective variety is its degree with respect to the
polarization, and on a curve this is the degree of the closed point, for every polarization.

Enlarging `k` to a finite extension `k₁` inside `F` does not change the places, but divides their
degrees by `[k₁ : k]`; so the family over `k` consists of the `[k₁ : k]`-th powers of the family
over `k₁` (`TauCeti.Place.absVal_restrictConstants`,
`Height.AdmissibleAbsValues.mem_nonarchAbsVal_ofIsFunctionField_iff_exists_pow`).

## Main definitions

* `TauCeti.Place.absVal P`: the absolute value `exp (- deg P * ord_P f)` of a place `P`.
* `Height.AdmissibleAbsValues.ofIsFunctionField hF`: the admissible family formed by these.

## Main results

* `TauCeti.Place.absVal_isEquiv_absVal_iff`: different places have inequivalent absolute values.
* `TauCeti.Place.exists_forall_absVal_eq_zpow`: the absolute value of a place is discrete.
* `TauCeti.Place.finprod_absVal`: the product formula.
* `Height.AdmissibleAbsValues.forall_mem_nonarchAbsVal_ofIsFunctionField_eq_one_iff`: a nonzero
  element has absolute value `1` at every member exactly when it is algebraic over `k`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), Example 8.4 and Lemma 8.6.
-/

public section

noncomputable section

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P Q : Place k F)

/-- The absolute value `|f|_P = exp (- deg P * ord_P f)` of a place `P` of a function field `F / k`,
with weight the degree of `P` over `k`. -/
def absVal : AbsoluteValue F ℝ where
  toFun f := open Classical in if f = 0 then 0 else Real.exp (-(P.degree * P.ord f))
  map_mul' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    simp only [mul_ne_zero hf hg, hf, hg, ite_false]
    rw [P.ord_mul hf hg, ← Real.exp_add]
    push_cast
    ring_nf
  nonneg' f := by
    split_ifs <;> positivity
  eq_zero' f := by
    split_ifs with h <;> simp [h, Real.exp_ne_zero]
  add_le' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · rw [zero_add]
      simp
    rcases eq_or_ne g 0 with rfl | hg
    · rw [add_zero]
      simp
    rcases eq_or_ne (f + g) 0 with hfg | hfg
    · simp only [hfg, hf, hg, ite_true, ite_false]
      positivity
    simp only [hfg, hf, hg, ite_false]
    have h : (min (P.ord f) (P.ord g) : ℝ) ≤ P.ord (f + g) := mod_cast P.min_ord_le_ord_add hfg
    have hd : (0 : ℝ) ≤ P.degree := P.degree.cast_nonneg
    rcases min_le_iff.mp h with h | h
    · refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      exact neg_le_neg (mul_le_mul_of_nonneg_left h hd)
    · refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      exact neg_le_neg (mul_le_mul_of_nonneg_left h hd)

variable {P Q}

/-- The formula for the absolute value of a place at a nonzero function. -/
theorem absVal_apply {f : F} (hf : f ≠ 0) :
    P.absVal f = Real.exp (-(P.degree * P.ord f)) :=
  ite_eq_right hf

variable (P) in
/-- The absolute value of a place is nonarchimedean. -/
theorem isNonarchimedean_absVal : IsNonarchimedean P.absVal := fun f g ↦ by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rcases eq_or_ne (f + g) 0 with hfg | hfg
  · rw [hfg, map_zero]
    exact le_max_of_le_left (P.absVal.nonneg f)
  rw [absVal_apply hf, absVal_apply hg, absVal_apply hfg]
  have h : (min (P.ord f) (P.ord g) : ℝ) ≤ P.ord (f + g) := mod_cast P.min_ord_le_ord_add hfg
  have hd : (0 : ℝ) ≤ P.degree := P.degree.cast_nonneg
  refine le_max_iff.mpr ((min_le_iff.mp h).imp (fun h ↦ ?_) fun h ↦ ?_) <;>
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h hd))

/-- Constants, and more generally functions algebraic over the base field, have absolute value `1`
at every place. -/
theorem absVal_eq_one_of_isAlgebraic {f : F} (hf : IsAlgebraic k f) (hf0 : f ≠ 0) :
    P.absVal f = 1 := by
  simp [absVal_apply hf0, P.ord_eq_zero_of_isAlgebraic hf]

/-- **Change of the field of constants.** For a finite extension `k₁` of `k` inside `F`, the
absolute value over `k` of a place is the `[k₁ : k]`-th power of its absolute value over `k₁`. -/
theorem absVal_restrictConstants {k₁ : Type*} [Field k₁] [Algebra k k₁] [Algebra k₁ F]
    [IsScalarTower k k₁ F] [FiniteDimensional k k₁] (P : Place k₁ F) (f : F) :
    (P.restrictConstants k).absVal f = P.absVal f ^ Module.finrank k k₁ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [Module.finrank_pos.ne']
  rw [absVal_apply hf, absVal_apply hf, ord_restrictConstants, degree_restrictConstants,
    ← Real.exp_natCast_mul]
  push_cast
  ring_nf

section IsFunctionField

variable (hF : IsFunctionField k F)

include hF

/-- The absolute value of a place is less than `1` exactly at the functions vanishing there. -/
theorem absVal_lt_one_iff {f : F} (hf : f ≠ 0) : P.absVal f < 1 ↔ 0 < P.ord f := by
  have hd : (0 : ℝ) < P.degree := mod_cast P.one_le_degree_of_isFunctionField hF
  rw [absVal_apply hf, Real.exp_lt_one_iff, neg_lt_zero, mul_pos_iff_of_pos_left hd, Int.cast_pos]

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

/-- A nonzero function has absolute value `1` at all but finitely many places. -/
theorem hasFiniteMulSupport_absVal {f : F} (hf : f ≠ 0) :
    (fun P : Place k F ↦ P.absVal f).HasFiniteMulSupport :=
  (finite_setOf_ord_ne_zero hF f).subset fun _ hP h ↦ hP ((absVal_eq_one_iff hF hf).mpr h)

/-- **The product formula for a function field**: `∏_P |f|_P = 1` for a nonzero function `f`. -/
theorem finprod_absVal {f : F} (hf : f ≠ 0) : ∏ᶠ P : Place k F, P.absVal f = 1 := by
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
    exact Place.finprod_absVal hF hf

variable (hF : IsFunctionField k F)

@[simp]
theorem archAbsVal_ofIsFunctionField : (ofIsFunctionField hF).archAbsVal = 0 :=
  (rfl)

@[simp]
theorem nonarchAbsVal_ofIsFunctionField :
    (ofIsFunctionField hF).nonarchAbsVal =
      Set.range (Place.absVal : Place k F → AbsoluteValue F ℝ) :=
  (rfl)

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
    [Algebra k₁ F] [IsScalarTower k k₁ F] [FiniteDimensional k k₁] (hF₁ : IsFunctionField k₁ F)
    {v : AbsoluteValue F ℝ} :
    v ∈ (ofIsFunctionField hF).nonarchAbsVal ↔
      ∃ w ∈ (ofIsFunctionField hF₁).nonarchAbsVal, ∀ f, v f = w f ^ Module.finrank k k₁ := by
  simp only [nonarchAbsVal_ofIsFunctionField, Set.exists_range_iff]
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨P₁, rfl⟩ := (Place.restrictConstants_bijective (k₁ := k₁) k).surjective P
    exact ⟨P₁, P₁.absVal_restrictConstants⟩
  · rintro ⟨P₁, h⟩
    exact ⟨P₁.restrictConstants k,
      AbsoluteValue.ext fun f ↦ (P₁.absVal_restrictConstants f).trans (h f).symm⟩

end Height.AdmissibleAbsValues
