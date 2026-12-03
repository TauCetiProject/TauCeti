/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.TNilpotent.SingleObj
public import TauCeti.CategoryTheory.Preadditive.Semilocal
public import TauCeti.RingTheory.Jacobson.LeftPerfect

import TauCeti.CategoryTheory.Preadditive.Radical.SingleObj

/-!
# Left perfect preadditive categories

A preadditive category `C` is **left perfect** when it is semilocal (every endomorphism ring is
semilocal, equivalently `C ⧸ J(C)` has semisimple endomorphism rings) and its radical `J(C)` is
T-nilpotent as a left ideal: every sequence `c₀ ⟶ c₁ ⟶ ⋯` of radical morphisms has a vanishing
composite `f₀ ≫ ⋯ ≫ fₙ₋₁`. This is the categorical form of Bass's left perfect rings, in the
convention where modules over `C` are contravariant functors: the one-object category
`SingleObj Aᵐᵒᵖ`, whose modules are the left `A`-modules, is left perfect exactly when the ring
`A` is (`TauCeti.isLeftPerfectCategory_singleObj_iff`). Right perfectness of `C` is left
perfectness of `Cᵒᵖ`.

T-nilpotence of the radical makes every radical endomorphism nilpotent, so idempotents lift modulo
the radical of each endomorphism ring and every endomorphism ring of a left perfect category is
semiperfect (`TauCeti.IsLeftPerfectCategory.isSemiperfectRing_end`). A semilocal category whose
radical is nilpotent is left perfect (`TauCeti.IsLeftPerfectCategory.of_pow_eq_bot`); together with
`TauCeti.exists_jacobsonRadicalIdeal_pow_eq_bot` this covers, for instance, categories with an
additive generator whose endomorphism ring is Artinian.

## Main definitions

* `TauCeti.IsLeftPerfectCategory C`: `C` is semilocal and `J(C)` is T-nilpotent as a left ideal.

## Main results

* `TauCeti.IsLeftPerfectCategory.isSemiperfectRing_end`: the endomorphism rings of a left perfect
  category are semiperfect.
* `TauCeti.IsLeftPerfectCategory.of_pow_eq_bot`: a semilocal category with nilpotent radical is
  left perfect.
* `TauCeti.isLeftPerfectCategory_singleObj_iff`: `SingleObj Aᵐᵒᵖ` is left perfect iff `A` is a
  left perfect ring.

## References

* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, §5 (Lemma 5.3 and Theorem 5.4), stated there for covariant
  functors, so for `Cᵒᵖ`.
* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A preadditive category is **left perfect** if it is semilocal and its radical is T-nilpotent
as a left ideal: every sequence of radical morphisms `c₀ ⟶ c₁ ⟶ ⋯` has a vanishing initial
composite. -/
@[mk_iff]
class IsLeftPerfectCategory : Prop extends IsSemilocalCategory C where
  /-- The radical of a left perfect category is T-nilpotent as a left ideal. -/
  isTNilpotent_jacobsonRadicalIdeal :
    (jacobsonRadicalIdeal C).toLeftMorphismIdeal.IsTNilpotent

variable {C}

namespace IsLeftPerfectCategory

/-- Every radical endomorphism in a left perfect category is nilpotent. -/
theorem isNilpotent_of_mem_jacobson [IsLeftPerfectCategory C] {X : C} {f : End X}
    (hf : f ∈ Ring.jacobson (End X)) : IsNilpotent f :=
  isTNilpotent_jacobsonRadicalIdeal.isNilpotent
    (by simpa using mem_jacobsonRadical_self_iff_mem_jacobson.mpr hf)

/-- **The endomorphism rings of a left perfect category are semiperfect.** -/
instance isSemiperfectRing_end [IsLeftPerfectCategory C] (X : C) :
    IsSemiperfectRing (End X) :=
  .of_forall_isNilpotent fun _ ↦ isNilpotent_of_mem_jacobson

/-- **A semilocal category with nilpotent radical is left perfect.** -/
theorem of_pow_eq_bot [IsSemilocalCategory C] {n : ℕ} (h : jacobsonRadicalIdeal C ^ n = ⊥) :
    IsLeftPerfectCategory C where
  isTNilpotent_jacobsonRadicalIdeal := LeftMorphismIdeal.isTNilpotent_of_pow_eq_bot h

end IsLeftPerfectCategory

/-- **The one-object category `SingleObj Aᵐᵒᵖ`, whose modules are the left `A`-modules, is left
perfect exactly when the ring `A` is left perfect.** -/
@[simp]
theorem isLeftPerfectCategory_singleObj_iff (A : Type*) [Ring A] :
    IsLeftPerfectCategory (SingleObj Aᵐᵒᵖ) ↔ IsLeftPerfectRing A := by
  rw [isLeftPerfectCategory_iff, isLeftPerfectRing_iff, isSemilocalCategory_singleObj_iff,
    isSemilocalRing_mulOpposite_iff, ← LeftMorphismIdeal.singleObjOrderIso_jacobson,
    LeftMorphismIdeal.isTNilpotent_singleObjOrderIso_iff]

/-- The one-object category of the opposite of a left perfect ring is left perfect. -/
instance (A : Type*) [Ring A] [IsLeftPerfectRing A] :
    IsLeftPerfectCategory (SingleObj Aᵐᵒᵖ) :=
  (isLeftPerfectCategory_singleObj_iff A).2 ‹_›

end TauCeti
