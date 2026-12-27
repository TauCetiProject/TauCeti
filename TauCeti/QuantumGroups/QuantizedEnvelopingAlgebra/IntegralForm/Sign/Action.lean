/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Sign.Action

/-!
# The sign action on Lusztig's integral form

Let `D` be a Cartan datum with coweight lattice `Y`. The action of `Y / 2Y` on the quantized
enveloping algebra by the signs `(-1)^⟨αᵢ, y⟩` (`signAut`) preserves Lusztig's integral form. The
class of `y` multiplies `Eᵢ^(n)` and `Fᵢ^(n)` by `(-1)^(n⟨αᵢ, y⟩)` and fixes the toral part.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignAut D K`: the action of `Y / 2Y` on the
  integral form. It is also an instance of `MulSemiringAction`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormInclusion D K`: the inclusion of the integral form
  as an equivariant ring homomorphism.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.coe_integralFormSignAut`,
  `TauCeti.QuantizedEnvelopingAlgebra.coe_signGroup_smul`: the action is the restriction of the one
  on the quantized enveloping algebra.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

variable (D K) in
/-- The action of `Y / 2Y` on the integral form by signs: the class of `y` multiplies `Eᵢ^(n)` and
`Fᵢ^(n)` by `(-1)^(n⟨αᵢ, y⟩)` and fixes the toral part. -/
def integralFormSignAut : SignGroup Y →* (integralForm D K ≃ₐ[ℤ[T;T⁻¹]] integralForm D K) where
  toFun g := integralFormRescale D K (rootSigns D ℤ[T;T⁻¹] g)
  map_one' := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [coe_integralFormRescale]
    simp only [map_rootSigns]
    rw [← signAut_apply, map_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
  map_mul' g h := AlgEquiv.ext fun x => Subtype.ext <| by
    rw [AlgEquiv.mul_apply]
    simp only [coe_integralFormRescale, map_rootSigns]
    rw [← signAut_apply, ← signAut_apply, ← signAut_apply, map_mul, AlgEquiv.mul_apply]

/-- The sign action on the integral form is a diagonal rescaling of the generators. -/
theorem integralFormSignAut_apply (g : SignGroup Y) (x : integralForm D K) :
    integralFormSignAut D K g x = integralFormRescale D K (rootSigns D ℤ[T;T⁻¹] g) x := (rfl)

/-- The sign action on the integral form is the restriction of `signAut`. -/
@[simp]
theorem coe_integralFormSignAut (g : SignGroup Y) (x : integralForm D K) :
    (integralFormSignAut D K g x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      signAut D (laurentParameter K) g x := by
  rw [integralFormSignAut_apply, coe_integralFormRescale, signAut_apply]
  simp only [map_rootSigns]

/-- The sign action of `Y / 2Y` on the integral form, `integralFormSignAut`. -/
instance integralFormSignGroupMulSemiringAction :
    MulSemiringAction (SignGroup Y) (integralForm D K) :=
  MulSemiringAction.compHom _ (integralFormSignAut D K)

theorem integralForm_signGroup_smul_def (g : SignGroup Y) (x : integralForm D K) :
    g • x = integralFormSignAut D K g x := (rfl)

/-- The inclusion of the integral form commutes with the sign actions. -/
@[simp]
theorem coe_signGroup_smul (g : SignGroup Y) (x : integralForm D K) :
    ((g • x : integralForm D K) : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      g • (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) := by
  rw [integralForm_signGroup_smul_def, coe_integralFormSignAut, signGroup_smul_def]

variable (D K) in
/-- The inclusion of the integral form, as a ring homomorphism equivariant for the sign actions. -/
def integralFormInclusion :
    integralForm D K →+*[SignGroup Y] QuantizedEnvelopingAlgebra D (laurentParameter K) where
  __ := (integralForm D K).subtype
  map_smul' := coe_signGroup_smul

@[simp]
theorem integralFormInclusion_apply (x : integralForm D K) : integralFormInclusion D K x = x :=
  (rfl)

theorem integralFormInclusion_injective : Function.Injective (integralFormInclusion D K) :=
  fun x y h => Subtype.ext (by simpa only [integralFormInclusion_apply] using h)

instance integralForm_signGroup_smulCommClass :
    SMulCommClass (SignGroup Y) ℤ[T;T⁻¹] (integralForm D K) :=
  SMul.comp.smulCommClass (integralFormSignAut D K)

end TauCeti.QuantizedEnvelopingAlgebra
