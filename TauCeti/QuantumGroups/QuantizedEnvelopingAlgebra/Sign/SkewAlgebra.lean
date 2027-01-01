/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Sign.Action
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Sign.Comparison

/-!
# Sign operators in the skew group algebra

The group `Y / 2Y` acts on the quantized enveloping algebra `U_q` by signs (`signAut`). The skew
group algebra `U_q ⋊ Y / 2Y` contains `U_q` together with elements `s_y`, the classes of the
`y ∈ Y`. These are sign operators for the inclusion of `U_q`. So, for a chosen colouring of the
Dynkin diagram by two colours, and when `q` is nonzero and no `q^(dᵢ)` is a root of unity,
`signComparison` maps the algebra at `-q` to `U_q ⋊ Y / 2Y`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.skewSign D q`: the elements `s_y`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isSignAction_singleOneAlgHom`: the elements `s_y` are sign
  operators for the inclusion of `U_q`.
-/

public section

noncomputable section

open SkewMonoidAlgebra

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] {q : K}

variable (D q) in
/-- The elements `s_y` of the skew group algebra `U_q ⋊ Y / 2Y`. -/
def skewSign :
    Multiplicative Y →* SkewMonoidAlgebra (QuantizedEnvelopingAlgebra D q) (SignGroup Y) :=
  (SkewMonoidAlgebra.of _ _).comp (powerClassHom (Multiplicative Y) 2)

/-- The element `s_y` is the monomial of the class of `y` with coefficient `1`. -/
@[simp]
theorem skewSign_apply (y : Multiplicative Y) :
    skewSign D q y = single (y : SignGroup Y) 1 := by
  rw [skewSign, MonoidHom.comp_apply, powerClassHom_apply, of_apply]

private theorem skewSign_mul_single (y : Multiplicative Y) (x : QuantizedEnvelopingAlgebra D q) :
    skewSign D q y * single 1 x = single 1 (signAut D q y x) * skewSign D q y := by
  simp only [skewSign_apply, single_mul_single, signGroup_smul_def, one_mul, mul_one, map_one]

/-- The elements of `Y / 2Y` in the skew group algebra `U_q ⋊ Y / 2Y` are sign operators for the
inclusion of `U_q`. -/
theorem isSignAction_singleOneAlgHom :
    IsSignAction (singleOneAlgHom : QuantizedEnvelopingAlgebra D q →ₐ[K]
      SkewMonoidAlgebra (QuantizedEnvelopingAlgebra D q) (SignGroup Y)) (skewSign D q) where
  mul_self y := by
    rw [skewSign_apply, single_mul_single, signGroup_mul_self, smul_one, mul_one, one_def]
  signCommutes_e := signCommutes_iff.2 fun i y => by
    rw [singleOneAlgHom_apply, skewSign_mul_single, signAut_mk_e, toAdd_ofAdd, ← smul_single,
      smul_mul_assoc]
  signCommutes_f := signCommutes_iff.2 fun i y => by
    rw [singleOneAlgHom_apply, skewSign_mul_single, signAut_mk_f, toAdd_ofAdd, ← smul_single,
      smul_mul_assoc]
  commute_k y z := by
    rw [Commute, SemiconjBy, singleOneAlgHom_apply, skewSign_mul_single, signAut_k]

end TauCeti.QuantizedEnvelopingAlgebra
