/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.FunctionField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Examples: the absolute values of a rational function field

On the projective line over `k`, the coordinate `t` of `k(t)` has absolute value `e⁻¹` at `0` and
`e` at `∞`, and every nonzero constant has absolute value `1` at every place. The family of
`ℚ(i)(t)` over `ℚ` shows the effect of a field of constants that is not algebraically closed in the
function field: `t` has absolute value `e⁻²` at `0`, and `i` has absolute value `1` at every place
although it is not in `ℚ`.
-/

public section

open TauCeti Height AdmissibleAbsValues Polynomial

namespace TauCeti.Examples.HeightFunctionField

section Line

variable (k : Type*) [Field k]

/-- **Check.** On `ℙ¹`, the coordinate `t` has absolute value `e⁻¹` at `0`. -/
theorem absVal_adicOfIrreducible_X_self :
    (Place.adicOfIrreducible (irreducible_X (R := k))).absVal RatFunc.X = Real.exp (-1) := by
  rw [Place.absVal_apply RatFunc.X_ne_zero, Place.degree_adicOfIrreducible,
    Place.ord_adicOfIrreducible_X_self, natDegree_X]
  simp

/-- **Check.** On `ℙ¹`, the coordinate `t` has absolute value `e` at `∞`. -/
theorem absVal_infty_X : (Place.infty k).absVal RatFunc.X = Real.exp 1 := by
  rw [Place.absVal_apply RatFunc.X_ne_zero, Place.degree_infty, Place.ord_infty,
    RatFunc.intDegree_X]
  simp

/-- **Check.** The nonzero constants have absolute value `1` at every member of the family of
`k(t)`. -/
example {c : k} (hc : c ≠ 0) :
    ∀ v ∈ (ofIsFunctionField (IsFunctionField.ratFunc k)).nonarchAbsVal, v (RatFunc.C c) = 1 := by
  have hc' : RatFunc.C c ≠ 0 := by simpa using hc
  rw [forall_mem_nonarchAbsVal_ofIsFunctionField_eq_one_iff _ hc', ← RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap c

end Line

section Gaussian

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- **Check.** Over `ℚ`, the coordinate `t` of `ℚ(i)(t)` has absolute value `e⁻²` at `0`: the
residue field `ℚ(i)` of this place has degree `2` over `ℚ`. Over `ℚ(i)` it has absolute value
`e⁻¹`, by `absVal_adicOfIrreducible_X_self`. -/
theorem absVal_restrictConstants_adicOfIrreducible_X_self_of_isCyclotomicExtension_four :
    ((Place.adicOfIrreducible (irreducible_X (R := K))).restrictConstants ℚ).absVal RatFunc.X =
      Real.exp (-2) := by
  have h : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 4 K]
    decide
  rw [Place.absVal_restrictConstants, absVal_adicOfIrreducible_X_self, h, ← Real.exp_natCast_mul]
  norm_num

omit [IsCyclotomicExtension {4} ℚ K] in
/-- **Check.** The element `i` of `ℚ(i)(t)` has absolute value `1` at every member of the family
over `ℚ`, although it is not in `ℚ`. -/
theorem forall_mem_nonarchAbsVal_eq_one_and_C_notMem_range_of_sq_eq_neg_one {ζ : K}
    (hζ : ζ ^ 2 = -1) :
    (∀ v ∈ (ofIsFunctionField ((IsFunctionField.ratFunc K).of_finiteDimensional
      (k := ℚ))).nonarchAbsVal, v (RatFunc.C ζ) = 1) ∧
      RatFunc.C ζ ∉ Set.range (algebraMap ℚ (RatFunc K)) := by
  have h0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_⟩
  · rw [forall_mem_nonarchAbsVal_ofIsFunctionField_eq_one_iff _ (by simpa using h0),
      ← RatFunc.algebraMap_eq_C]
    exact (Algebra.IsAlgebraic.isAlgebraic ζ).algebraMap
  · rintro ⟨q, hq⟩
    rw [IsScalarTower.algebraMap_apply ℚ K (RatFunc K), ← RatFunc.algebraMap_eq_C] at hq
    have hq' : algebraMap ℚ K q = ζ := (algebraMap K (RatFunc K)).injective hq
    have : q ^ 2 = -1 := (algebraMap ℚ K).injective (by rw [map_pow, hq', hζ, map_neg, map_one])
    nlinarith [sq_nonneg q]

end Gaussian

end TauCeti.Examples.HeightFunctionField
