/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Chevalley
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf

/-!
# The antipode of the specialized integral form is bijective

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form inside `U_v`, and let `U_R = R ⊗_A U_A`
for a commutative `A`-algebra `R` over which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D R`). The inverse of the antipode `S` of `U_q(D)` is `ω S ω`, where
`ω` is the Chevalley involution (`antipodeLinearEquiv_symm_apply`). Both `S` and `ω` preserve `U_A`,
so the same formula gives the inverse of the antipode of `U_R`. This holds for every Cartan datum.

## Main results

* `antipode_specializedChevalleyInvolution_antipode`: `S ω S = ω` on `U_R`.
* `antipode_bijective_integralFormBaseChange`: the antipode of `U_R` is bijective.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R] [IsIntegralFormTensorSeparated D R]

/-- `S ω S = ω` on `U_R`, where `S` is the antipode and `ω` is the Chevalley involution. -/
@[simp]
theorem antipode_specializedChevalleyInvolution_antipode (u : IntegralFormBaseChange D R) :
    HopfAlgebra.antipode R (specializedChevalleyInvolution D R (HopfAlgebra.antipode R u)) =
      specializedChevalleyInvolution D R u := by
  induction u using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, hu, hw]
  | tmul r x =>
    simp only [antipode_integralFormBaseChange_tmul, specializedChevalleyInvolution_tmul]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_antipode_integralForm, coe_integralFormChevalleyInvolution, coe_antipode_integralForm,
      coe_integralFormChevalleyInvolution, ← LinearEquiv.eq_symm_apply,
      antipodeLinearEquiv_symm_apply, chevalleyInvolution_chevalleyInvolution]

/-- **The antipode of `U_R` is bijective**, for every Cartan datum. Its inverse is `ω S ω`, where
`ω` is the Chevalley involution. -/
theorem antipode_bijective_integralFormBaseChange :
    Function.Bijective (HopfAlgebra.antipode R (A := IntegralFormBaseChange D R)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun u => specializedChevalleyInvolution D R
        (HopfAlgebra.antipode R (specializedChevalleyInvolution D R u)),
      fun u => by simp, fun u => by simp⟩

end QuantizedEnvelopingAlgebra

end TauCeti
