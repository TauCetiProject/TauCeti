/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Field.Basic
public import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# The even-function parity projector

`TauCeti.evenPart` uses `TauCeti.halfOneAdd` to average a K-valued function with its
pullback by negation.
Its fixed functions are exactly the even functions, and it is idempotent when negation is
involutive. This is the projector onto the even part of the finite Weil representation
as in Neuhauser, *An explicit construction of the metaplectic representation over a finite field*,
Theorem 4.2.
-/

public section

namespace TauCeti

/-- The complex-linear average of a function and its pullback by negation. -/
noncomputable def evenPart (K X : Type*) [Field K] [Invertible (2 : K)] [Neg X] :
    Module.End K (X → K) :=
  halfOneAdd K (LinearMap.funLeft K K (fun x : X ↦ -x))

/-- The even part at `x` is the mean of the values at `x` and `-x`. -/
@[simp]
theorem evenPart_apply {K X : Type*} [Field K] [Invertible (2 : K)] [Neg X] (f : X → K) (x : X) :
    evenPart K X f x = (f x + f (-x)) / 2 := by
  rw [evenPart, halfOneAdd_def]
  simp only [invOf_eq_inv, LinearMap.smul_apply, Pi.smul_apply,
    LinearMap.add_apply, Pi.add_apply, one_apply_eq_self, LinearMap.funLeft_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- A function is fixed by `evenPart` exactly when it is even. -/
@[simp]
theorem evenPart_eq_self_iff {K X : Type*} [Field K] [Invertible (2 : K)] [Neg X]
    {f : X → K} : evenPart K X f = f ↔ f.Even := by
  have hfixed : evenPart K X f = f ↔ LinearMap.funLeft K K (fun x : X ↦ -x) f = f := by
    rw [evenPart]
    simpa only [Module.End.smul_def] using
      (halfOneAdd_smul_eq_self_iff K (ω := LinearMap.funLeft K K (fun x : X ↦ -x)) (m := f))
  simp only [hfixed, funext_iff, LinearMap.funLeft_apply, Function.Even]

/-- The endomorphism `evenPart` is idempotent when negation is involutive. -/
theorem isIdempotentElem_evenPart {K X : Type*} [Field K] [Invertible (2 : K)] [InvolutiveNeg X] :
    IsIdempotentElem (evenPart K X) := by
  let pullback : Module.End K (X → K) := LinearMap.funLeft K K (fun x : X ↦ -x)
  have hsq : pullback * pullback = 1 := by
    ext g x
    simp only [pullback, mul_apply_eq_comp, LinearMap.funLeft_apply, neg_neg, one_apply_eq_self]
  exact isIdempotentElem_halfOneAdd K hsq

/-- Applying `evenPart` twice is the same as applying it once when negation is involutive. -/
@[simp]
theorem evenPart_idempotent {K X : Type*} [Field K] [Invertible (2 : K)] [InvolutiveNeg X]
    (f : X → K) :
    evenPart K X (evenPart K X f) = evenPart K X f :=
  LinearMap.congr_fun (isIdempotentElem_evenPart (K := K) (X := X)).eq f

end TauCeti
