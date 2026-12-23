/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.DifferenceEquation
public import TauCeti.RingTheory.LaurentSeries.RatFunc

/-!
# Constant Laurent coefficients of infinitesimal rational difference systems

The constant Laurent coefficient at zero obstructs a rational solution of the additive
difference equation. Thus `1 + a ε` and `1 + b ε` for constant parameters are rationally
gauge equivalent precisely when `a = b`, including for dilations of finite order.
-/

public section

open scoped RatFunc DualNumber LaurentSeries
open HahnSeries TauCeti TauCeti.RatFunc

namespace RatFunc

variable {K : Type*} [Field K]

/-- Every additive rational coboundary has vanishing constant Laurent coefficient at zero. -/
theorem coeff_zero_rescale_sub_self (q : Kˣ) (f : RatFunc K) :
    (algebraMap (RatFunc K) K⸨X⸩ (rescale q f - f)).coeff 0 = 0 := by
  rw [map_sub, ← TauCeti.LaurentSeries.rescale_algebraMap_ratFunc,
    TauCeti.LaurentSeries.coeff_zero_rescale_sub_self]

/-- Rational gauge equivalence of first-order deformations preserves the constant
Laurent coefficient of the infinitesimal part. -/
theorem coeff_zero_eq_of_dualNumberMap_rescale_mul_eq_mul (q : Kˣ) (a b : RatFunc K)
    (g : (RatFunc K)[ε]) (hu : IsUnit g)
    (h : (rescale q).toAlgHom.dualNumberMap g * dualNumberUnit a = dualNumberUnit b * g) :
    (algebraMap (RatFunc K) K⸨X⸩ a).coeff 0 = (algebraMap (RatFunc K) K⸨X⸩ b).coeff 0 := by
  obtain ⟨f, hf⟩ := (AlgHom.exists_dualNumberMap_mul_eq_mul_iff (rescale q).toAlgHom a b).mp
    ⟨g, hu, h⟩
  rw [AlgEquiv.toAlgHom_apply] at hf
  have he := coeff_zero_rescale_sub_self q f
  rw [hf, map_sub, coeff_sub, sub_eq_zero] at he
  exact he.symm

/-- A constant rational function has its original value as constant Laurent coefficient. -/
theorem coeff_zero_algebraMap_algebraMap (a : K) :
    (algebraMap (RatFunc K) K⸨X⸩ (algebraMap K (RatFunc K) a)).coeff 0 = a := by
  rw [← IsScalarTower.algebraMap_apply, LaurentSeries.algebraMap_apply, C_apply]
  simp

/-- For constant parameters this invariant is complete for every nonzero dilation. -/
theorem exists_dualNumberMap_rescale_mul_eq_mul_iff (q : Kˣ) (a b : K) :
    (∃ g : (RatFunc K)[ε], IsUnit g ∧
      (rescale q).toAlgHom.dualNumberMap g * dualNumberUnit (algebraMap K (RatFunc K) a) =
        dualNumberUnit (algebraMap K (RatFunc K) b) * g) ↔ a = b := by
  constructor
  · rintro ⟨g, hu, h⟩
    have he := coeff_zero_eq_of_dualNumberMap_rescale_mul_eq_mul q _ _ g hu h
    simpa only [coeff_zero_algebraMap_algebraMap] using he
  · rintro rfl
    exact ⟨1, isUnit_one, by simp⟩

end RatFunc
