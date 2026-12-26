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

/-- Rational gauge equivalence of first-order deformations preserves the constant
Laurent coefficient of the infinitesimal part. -/
theorem coeff_zero_eq_of_dualNumberMap_rescale_mul_eq_mul {q : Kˣ} (a b : RatFunc K)
    (g : (RatFunc K)[ε]) (hu : IsUnit g)
    (h : (rescale q).toAlgHom.dualNumberMap g * dualNumberUnit a = dualNumberUnit b * g) :
    (algebraMap (RatFunc K) K⸨X⸩ a).coeff 0 = (algebraMap (RatFunc K) K⸨X⸩ b).coeff 0 := by
  refine AlgHom.map_eq_map_of_dualNumberMap_mul_eq_mul (rescale q).toAlgHom
    ((HahnSeries.coeff.addMonoidHom 0).comp
      (algebraMap (RatFunc K) K⸨X⸩).toAddMonoidHom) ?_ g hu h
  intro f
  simp only [AddMonoidHom.comp_apply, HahnSeries.coeff.addMonoidHom_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, AlgEquiv.toAlgHom_apply]
  rw [map_sub, ← TauCeti.LaurentSeries.rescale_algebraMap_ratFunc,
    TauCeti.LaurentSeries.coeff_zero_rescale_sub_self]

end RatFunc

namespace TauCeti.RatFunc
variable {K : Type*} [Field K]

/-- For constants `a, b` and any unit dilation `q`, the systems `1 + a ε` and `1 + b ε`
are gauge equivalent over the rational function field exactly when `a = b`. -/
theorem exists_dualNumberMap_rescale_mul_eq_mul_iff (q : Kˣ) (a b : K) :
    (∃ g : (RatFunc K)[ε], IsUnit g ∧
      (rescale q).toAlgHom.dualNumberMap g * dualNumberUnit (algebraMap K (RatFunc K) a) =
        dualNumberUnit (algebraMap K (RatFunc K) b) * g) ↔ a = b := by
  constructor
  · rintro ⟨g, hu, h⟩
    have he := _root_.RatFunc.coeff_zero_eq_of_dualNumberMap_rescale_mul_eq_mul _ _ g hu h
    simpa [RatFunc.algebraMap_eq_C, TauCeti.RatFunc.coe_C, C_apply] using he
  · rintro rfl
    exact ⟨1, isUnit_one, by simp⟩

end TauCeti.RatFunc
