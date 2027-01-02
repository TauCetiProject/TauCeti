/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Invariant
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Sign.Action

import TauCeti.Algebra.Ring.Action.Invariant

/-!
# The sign action on Lusztig's integral form

Let `D` be a Cartan datum with coweight lattice `Y`. The action of `Y / 2Y` on the quantized
enveloping algebra by the signs `(-1)^⟨αᵢ, y⟩` (`signAut`) preserves Lusztig's integral form. The
class of `y` multiplies `Eᵢ^(n)` and `Fᵢ^(n)` by `(-1)^(n⟨αᵢ, y⟩)` and fixes the toral part. The
integral form is an invariant subring (`IsInvariantSubring`), and the action on it commutes with
`ℤ[v, v⁻¹]`, so `MulSemiringAction.toAlgAut` gives it as a homomorphism to the group of
`ℤ[v, v⁻¹]`-algebra automorphisms.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignGroupMulSemiringAction`: the action of
  `Y / 2Y` on the integral form.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormInclusion D K`: the inclusion of the integral form
  as an equivariant ring homomorphism.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isInvariantSubring_integralForm`: the integral form is
  invariant under the sign action.
* `TauCeti.QuantizedEnvelopingAlgebra.signGroup_smul_eq_integralFormRescale`: the action is by the
  diagonal rescalings `integralFormRescale`.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- Lusztig's integral form is invariant under the sign action of `Y / 2Y`. -/
instance isInvariantSubring_integralForm :
    IsInvariantSubring (SignGroup Y) (integralForm D K).toSubring where
  smul_mem g x hx := by
    rw [Subalgebra.mem_toSubring] at hx ⊢
    rw [signGroup_smul_def, signAut_apply]
    simpa only [map_rootSigns] using rescale_mem_integralForm (rootSigns D ℤ[T;T⁻¹] g) hx

/-- The sign action of `Y / 2Y` on the integral form: the restriction of the action on the quantized
enveloping algebra to an invariant subring. -/
instance integralFormSignGroupMulSemiringAction :
    MulSemiringAction (SignGroup Y) (integralForm D K) :=
  IsInvariantSubring.toMulSemiringAction (SignGroup Y) (integralForm D K).toSubring

/-- The inclusion of the integral form commutes with the sign actions. -/
@[simp]
theorem coe_signGroup_smul (g : SignGroup Y) (x : integralForm D K) :
    ((g • x : integralForm D K) : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      g • (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :=
  IsInvariantSubring.coe_smul (S := (integralForm D K).toSubring) g x

/-- The sign action on the integral form is a diagonal rescaling of the generators. -/
theorem signGroup_smul_eq_integralFormRescale (g : SignGroup Y) (x : integralForm D K) :
    g • x = integralFormRescale D K (rootSigns D ℤ[T;T⁻¹] g) x :=
  Subtype.ext <| by
    rw [coe_signGroup_smul, coe_integralFormRescale, signGroup_smul_def, signAut_apply]
    simp only [map_rootSigns]

variable (D K) in
/-- The inclusion of the integral form, as a ring homomorphism equivariant for the sign actions. -/
def integralFormInclusion :
    integralForm D K →+*[SignGroup Y] QuantizedEnvelopingAlgebra D (laurentParameter K) :=
  IsInvariantSubring.subtypeHom (SignGroup Y) (integralForm D K).toSubring

@[simp]
theorem integralFormInclusion_apply (x : integralForm D K) : integralFormInclusion D K x = x :=
  (rfl)

theorem integralFormInclusion_injective : Function.Injective (integralFormInclusion D K) :=
  Subtype.val_injective

/-- The sign action on the integral form is linear over `ℤ[v, v⁻¹]`. -/
instance integralForm_signGroup_smulCommClass :
    SMulCommClass (SignGroup Y) ℤ[T;T⁻¹] (integralForm D K) where
  smul_comm g a x := Subtype.ext <| by
    rw [coe_signGroup_smul, Subalgebra.coe_smul, Subalgebra.coe_smul, coe_signGroup_smul,
      ← algebraMap_smul K a, smul_comm, algebraMap_smul]

end TauCeti.QuantizedEnvelopingAlgebra
