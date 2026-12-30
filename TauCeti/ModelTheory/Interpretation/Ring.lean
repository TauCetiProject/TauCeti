/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import TauCeti.ModelTheory.Interpretation.Basic

/-!
# Ring structures on interpreted quotients

Given an interpretation `I : TauCeti.ModelTheory.Interpretation L_A Language.ring A B m` of a
non-associative ring `B` equipped with a compatible `FirstOrder.Language.ring` structure, this file
provides the canonical ring isomorphism `Quotient I.setoid ≃+* B` and establishes compatibility of
`I.quotientStructure` with the transported ring operations `I.equiv.nonAssocRing`. When `B` is a
`Ring` or `CommRing`, it also transports the `Ring` or `CommRing` instance to `Quotient I.setoid`.

## Main definitions

* `TauCeti.ModelTheory.Interpretation.quotientRingEquiv`: the canonical ring isomorphism
  `Quotient I.setoid ≃+* B`.
* `TauCeti.ModelTheory.Interpretation.quotientCompatibleRing`: compatibility of
  `I.quotientStructure` with the transported ring structure `I.equiv.nonAssocRing`.
* `TauCeti.ModelTheory.Interpretation.quotientRing`: the `Ring` structure on `Quotient I.setoid`
  transported from a ring `B` along `I.equiv`.
* `TauCeti.ModelTheory.Interpretation.quotientCommRing`: the `CommRing` structure on
  `Quotient I.setoid` transported from a commutative ring `B` along `I.equiv`.

## Main results

* `TauCeti.ModelTheory.Interpretation.quotientRingEquiv_apply` and
  `quotientRingEquiv_symm_apply`: `I.quotientRingEquiv` and its inverse agree with `I.equiv`
  and `I.equiv.symm`.
* `TauCeti.ModelTheory.Interpretation.toStructure_quotientCompatibleRing`: the underlying
  `Language.ring`-structure of `I.quotientCompatibleRing` is `I.quotientStructure`.

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §5.3 (interpretations and
  composition).
-/

public section

universe u₁ v₁ w₁ w₂

open FirstOrder FirstOrder.Language FirstOrder.Ring

namespace TauCeti.ModelTheory.Interpretation

section NonAssocRing

variable {L_A : Language.{u₁, v₁}} {A : Type w₁} {B : Type w₂}
  [L_A.Structure A] [NonAssocRing B] [CompatibleRing B]
  {m : ℕ} (I : Interpretation L_A Language.ring A B m)

/-- The canonical ring isomorphism between the interpretation quotient and `B`. -/
noncomputable def quotientRingEquiv :
    letI := I.equiv.nonAssocRing
    Quotient I.setoid ≃+* B :=
  letI := I.equiv.nonAssocRing
  I.equiv.ringEquiv

/-- The ring isomorphism `I.quotientRingEquiv` agrees with `I.equiv` on every quotient element. -/
@[simp low]
theorem quotientRingEquiv_apply (q : Quotient I.setoid) :
    letI := I.equiv.nonAssocRing
    I.quotientRingEquiv q = I.equiv q := by
  let : NonAssocRing (Quotient I.setoid) := I.equiv.nonAssocRing
  unfold quotientRingEquiv
  exact Equiv.ringEquiv_apply I.equiv q

/-- The inverse ring isomorphism `I.quotientRingEquiv.symm` agrees with `I.equiv.symm` on every
element of `B`. -/
@[simp low]
theorem quotientRingEquiv_symm_apply (b : B) :
    letI := I.equiv.nonAssocRing
    I.quotientRingEquiv.symm b = I.equiv.symm b := by
  let : NonAssocRing (Quotient I.setoid) := I.equiv.nonAssocRing
  unfold quotientRingEquiv
  exact Equiv.ringEquiv_symm_apply I.equiv b

/-- The quotient ring-language structure `I.quotientStructure` is compatible with the transported
ring structure `I.equiv.nonAssocRing`. -/
@[instance_reducible]
noncomputable def quotientCompatibleRing :
    letI := I.equiv.nonAssocRing
    CompatibleRing (Quotient I.setoid) :=
  letI : NonAssocRing (Quotient I.setoid) := I.equiv.nonAssocRing
  letI : Language.ring.Structure (Quotient I.setoid) := I.quotientStructure
  have hfun {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → _) :
      I.equiv (Structure.funMap f x) = Structure.funMap f (I.equiv ∘ x) := by
    simpa only [quotientEquiv_apply, Function.comp_def] using I.quotientEquiv.map_fun f x
  { toStructure := I.quotientStructure
    funMap_add := fun x => I.equiv.injective <| by
      simpa [Equiv.add_def] using hfun addFunc x
    funMap_mul := fun x => I.equiv.injective <| by
      simpa [Equiv.mul_def] using hfun mulFunc x
    funMap_neg := fun x => I.equiv.injective <| by
      simpa [Equiv.neg_def] using hfun negFunc x
    funMap_zero := fun x => I.equiv.injective <| by
      simpa [Equiv.zero_def] using hfun (zeroFunc : Language.ring.Constants) x
    funMap_one := fun x => I.equiv.injective <| by
      simpa [Equiv.one_def] using hfun (oneFunc : Language.ring.Constants) x }

/-- The underlying `Language.ring`-structure of `I.quotientCompatibleRing` is
`I.quotientStructure`. -/
@[simp]
theorem toStructure_quotientCompatibleRing :
    letI := I.equiv.nonAssocRing
    I.quotientCompatibleRing.toStructure = I.quotientStructure := (rfl)

end NonAssocRing

section Ring

variable {L_A : Language.{u₁, v₁}} {A : Type w₁} {B : Type w₂}
  [L_A.Structure A] [Ring B] [CompatibleRing B]
  {m : ℕ} (I : Interpretation L_A Language.ring A B m)

/-- The ring structure on the interpretation quotient, transported from `B` along `I.equiv`. -/
@[expose, instance_reducible]
noncomputable def quotientRing : Ring (Quotient I.setoid) :=
  I.equiv.ring

end Ring

section CommRing

variable {L_A : Language.{u₁, v₁}} {A : Type w₁} {B : Type w₂}
  [L_A.Structure A] [CommRing B] [CompatibleRing B]
  {m : ℕ} (I : Interpretation L_A Language.ring A B m)

/-- The commutative ring structure on the interpretation quotient, transported from `B` along
`I.equiv`. Its underlying `Ring` structure is definitionally `I.quotientRing`. -/
@[expose, instance_reducible]
noncomputable def quotientCommRing : CommRing (Quotient I.setoid) :=
  I.equiv.commRing

end CommRing

end TauCeti.ModelTheory.Interpretation
