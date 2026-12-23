/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Valuation.Discrete.TwistedConjClasses

/-!
# Frobenius-twisted conjugacy classes of units of `Breve E`

Let `E` be a nonarchimedean local field, let `Breve E` be the completion of its maximal unramified
extension, and let `σ` be the arithmetic Frobenius of `Breve E`. Two elements `a` and `b` of
`(Breve E)ˣ` are `σ`-conjugate when `a = x b σ(x)⁻¹` for some `x`. This file shows that the
valuation classifies these classes. The set of classes is the Kottwitz set `B(G)` for the split
torus `G = 𝔾ₘ`, so this is the bijection `B(𝔾ₘ) ≃ ℤ`.

The Frobenius preserves the valuation, so `σ`-conjugate elements have the same valuation.
Conversely, two elements of the same valuation differ by a unit of `𝒪[Breve E]`, and every such
unit has the form `σ(z) / z` by `TauCeti.MaxUnramifiedCompletion.exists_frobenius_pow_eq_mul`.
The statements are the case of `Breve E` of the general results in
`TauCeti/RingTheory/Valuation/Discrete/TwistedConjClasses.lean`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.twistedConjClassesEquivInt`: the bijection from the
  `σ`-conjugacy classes of `(Breve E)ˣ` to `ℤ` given by the normalized valuation.

## Main results

* `TauCeti.MaxUnramifiedCompletion.mk_unitsMap_frobenius_eq_mk_iff`: two elements of `(Breve E)ˣ`
  are `σ`-conjugate if and only if they have the same valuation.
* `TauCeti.MaxUnramifiedCompletion.twistedConjClassesEquivInt_symm_apply`: the class that
  corresponds to `m` is the class of `ϖ ^ m`, for every uniformizer `ϖ` of `Breve E`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, §2.1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition III.2.1 and Theorem III.2.2.
-/

public section
noncomputable section

open ValuativeRel MonoidHom

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **The valuation classifies `σ`-conjugacy classes.** Two elements of `(Breve E)ˣ` are conjugate
under `b ↦ x b σ(x)⁻¹`, for the arithmetic Frobenius `σ`, if and only if they have the same
valuation. -/
theorem mk_unitsMap_frobenius_eq_mk_iff {a b : (Breve E)ˣ} :
    TwistedConjClasses.mk (Units.map (frobenius E : Breve E →* Breve E)) a =
        TwistedConjClasses.mk (Units.map (frobenius E : Breve E →* Breve E)) b ↔
      valuation (Breve E) a = valuation (Breve E) b :=
  Valuation.mk_unitsMap_eq_mk_iff (frobenius_valuation_eq (E := E))
    fun _ ↦ exists_ne_zero_frobenius_eq_mul (E := E)

variable (E) in
/-- **The bijection `B(𝔾ₘ) ≃ ℤ`.** The normalized valuation, with value `1` on uniformizers,
identifies the `σ`-conjugacy classes of `(Breve E)ˣ` with the integers. -/
def twistedConjClassesEquivInt :
    (Units.map (frobenius E : Breve E →* Breve E)).TwistedConjClasses ≃ ℤ :=
  Valuation.twistedConjClassesEquivInt frobenius_valuation_eq
    fun _ ↦ exists_ne_zero_frobenius_eq_mul

/-- The integer attached to the class of `b` is the normalized order of `b`. -/
@[simp]
theorem twistedConjClassesEquivInt_mk {b : (Breve E)ˣ} :
    twistedConjClassesEquivInt E (TwistedConjClasses.mk _ b) =
      (valuation (Breve E)).discreteNormalization.ord (b : Breve E) :=
  Valuation.twistedConjClassesEquivInt_mk _ _ b

/-- The integer attached to the class of `b` is the normalized valuation of `b`, as an equality in
`WithTop ℤ`. -/
theorem coe_twistedConjClassesEquivInt_mk {b : (Breve E)ˣ} :
    (twistedConjClassesEquivInt E (TwistedConjClasses.mk _ b) : WithTop ℤ) =
      (valuation (Breve E)).intAddVal (b : Breve E) :=
  Valuation.coe_twistedConjClassesEquivInt_mk _ _ b

/-- The class of `a * b` corresponds to the sum of the integers of the classes of `a` and `b`. -/
theorem twistedConjClassesEquivInt_mk_mul {a b : (Breve E)ˣ} :
    twistedConjClassesEquivInt E (TwistedConjClasses.mk _ (a * b)) =
      twistedConjClassesEquivInt E (TwistedConjClasses.mk _ a) +
        twistedConjClassesEquivInt E (TwistedConjClasses.mk _ b) :=
  Valuation.twistedConjClassesEquivInt_mk_mul _ _ a b

/-- The class that corresponds to `m` is the class of `ϖ ^ m`, for every uniformizer `ϖ`. -/
theorem twistedConjClassesEquivInt_symm_apply {ϖ : (Breve E)ˣ}
    (hϖ : (valuation (Breve E)).IsUniformizer (ϖ : Breve E)) (m : ℤ) :
    (twistedConjClassesEquivInt E).symm m = TwistedConjClasses.mk _ (ϖ ^ m) :=
  Valuation.twistedConjClassesEquivInt_symm_apply _ _ hϖ m

end TauCeti.MaxUnramifiedCompletion
