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
commutative ring `B` equipped with a compatible `FirstOrder.Language.ring` structure, this file
transports the `CommRing` instance to `Quotient I.setoid`, provides the canonical ring isomorphism
to `B`, and establishes compatibility with `I.quotientStructure`.

## Main definitions

* `TauCeti.ModelTheory.Interpretation.quotientCommRing`: the `CommRing` structure on
  `Quotient I.setoid` transported from `B` along `I.equiv`.
* `TauCeti.ModelTheory.Interpretation.quotientRingEquiv`: the canonical ring isomorphism
  `Quotient I.setoid ≃+* B`.
* `TauCeti.ModelTheory.Interpretation.quotientCompatibleRing`: compatibility of
  `I.quotientStructure` with `I.quotientCommRing`.

## Main results

* `TauCeti.ModelTheory.Interpretation.quotientRingEquiv_apply`: `I.quotientRingEquiv` agrees with
  `I.equiv` on every quotient element.

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §5.3 (interpretations and
  composition).
-/

public section

universe u₁ v₁ w₁ w₂

open FirstOrder FirstOrder.Language FirstOrder.Ring

namespace TauCeti.ModelTheory.Interpretation

variable {L_A : Language.{u₁, v₁}} {A : Type w₁} {B : Type w₂}
  [L_A.Structure A] [CommRing B] [CompatibleRing B]
  {m : ℕ} (I : Interpretation L_A Language.ring A B m)

/-- The commutative ring structure on the interpretation quotient, transported from `B` along
`I.equiv`. -/
@[instance_reducible]
noncomputable def quotientCommRing : CommRing (Quotient I.setoid) :=
  I.equiv.commRing

/-- The canonical ring isomorphism between the interpretation quotient and `B`. -/
noncomputable def quotientRingEquiv :
    letI := I.quotientCommRing
    Quotient I.setoid ≃+* B :=
  letI := I.quotientCommRing
  I.equiv.ringEquiv

/-- The ring isomorphism `I.quotientRingEquiv` agrees with `I.equiv` on every quotient element. -/
@[simp]
theorem quotientRingEquiv_apply (q : Quotient I.setoid) :
    letI := I.quotientCommRing
    I.quotientRingEquiv q = I.equiv q := by
  let : CommRing (Quotient I.setoid) := I.quotientCommRing
  unfold quotientRingEquiv
  exact Equiv.ringEquiv_apply I.equiv q

/-- The quotient ring-language structure `I.quotientStructure` is compatible with the transported
commutative ring structure `I.quotientCommRing`. -/
@[instance_reducible]
noncomputable def quotientCompatibleRing :
    letI := I.quotientCommRing
    CompatibleRing (Quotient I.setoid) :=
  letI : CommRing (Quotient I.setoid) := I.quotientCommRing
  letI : Language.ring.Structure (Quotient I.setoid) := I.quotientStructure
  have hfun {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → _) :
      I.equiv (Structure.funMap f x) = Structure.funMap f (I.equiv ∘ x) := by
    have heq (q) : I.quotientEquiv q = I.equiv q :=
      congrArg (fun e : Quotient I.setoid ≃ B => e q) I.toEquiv_quotientEquiv
    have h := I.quotientEquiv.map_fun f x
    simpa only [heq, Function.comp_def] using h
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

end TauCeti.ModelTheory.Interpretation
