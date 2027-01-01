/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Module.Equiv.Basic
public import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# The parity projectors on functions

`TauCeti.evenPart` uses `TauCeti.halfOneAdd` to average a function with its pullback by
negation. The fixed functions are exactly the even functions (`TauCeti.evenPart_eq_self_iff`),
and the functions sent to zero are exactly the odd functions (`TauCeti.evenPart_eq_zero_iff`).
When negation is involutive, the average is idempotent and its outputs are even functions
(`TauCeti.isIdempotentElem_evenPart`, `TauCeti.even_evenPart`).

`TauCeti.oddPart` is the complement: half the difference of a function and its pullback. A function
is the sum of its two parts (`TauCeti.evenPart_add_oddPart`), the odd part fixes exactly the odd
functions and sends exactly the even ones to zero (`TauCeti.oddPart_eq_self_iff`,
`TauCeti.oddPart_eq_zero_iff`), and when negation is involutive its outputs are odd functions
(`TauCeti.odd_oddPart`).

The construction is motivated by the even–odd splitting of the finite Weil representation;
see Neuhauser, *An explicit construction of the metaplectic representation over a finite field*,
Theorem 4.2. No compatibility with a Weil action is proved here.
-/

public section

namespace TauCeti

/-- The `K`-linear average of an `M`-valued function and its pullback by negation. -/
noncomputable def evenPart (K X M : Type*) [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] : Module.End K (X → M) :=
  halfOneAdd K (LinearMap.funLeft K M (fun x : X ↦ -x))

/-- The even projector is the half-sum of the identity and pullback by negation. -/
theorem evenPart_def (K X M : Type*) [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] :
    evenPart K X M = halfOneAdd K (LinearMap.funLeft K M (fun x : X ↦ -x)) := by
  rfl

/-- The even part at `x` is the mean of the values at `x` and `-x`. -/
@[simp]
theorem evenPart_apply {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] (f : X → M) (x : X) :
    evenPart K X M f x = ⅟(2 : K) • (f x + f (-x)) := by
  rw [evenPart_def, halfOneAdd_def]
  simp only [LinearMap.smul_apply, Pi.smul_apply, LinearMap.add_apply, Pi.add_apply,
    one_apply_eq_self, LinearMap.funLeft_apply]

/-- A function is fixed by `evenPart` exactly when it is even. -/
@[simp]
theorem evenPart_eq_self_iff {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] {f : X → M} :
    evenPart K X M f = f ↔ f.Even := by
  have hfixed : evenPart K X M f = f ↔ LinearMap.funLeft K M (fun x : X ↦ -x) f = f := by
    rw [evenPart_def]
    simpa only [Module.End.smul_def] using
      (halfOneAdd_smul_eq_self_iff K (ω := LinearMap.funLeft K M (fun x : X ↦ -x)) (m := f))
  simp only [hfixed, funext_iff, LinearMap.funLeft_apply, Function.Even]

/-- A function is sent to zero by `evenPart` exactly when it is odd. -/
@[simp]
theorem evenPart_eq_zero_iff {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] {f : X → M} :
    evenPart K X M f = 0 ↔ f.Odd := by
  have hzero : evenPart K X M f = 0 ↔ LinearMap.funLeft K M (fun x : X ↦ -x) f = -f := by
    rw [evenPart_def]
    simpa only [Module.End.smul_def] using
      (halfOneAdd_smul_eq_zero_iff K (ω := LinearMap.funLeft K M (fun x : X ↦ -x)) (m := f))
  simp only [hzero, funext_iff, LinearMap.funLeft_apply, Pi.neg_apply, Function.Odd]

/-- The endomorphism `evenPart` is idempotent when negation is involutive. -/
theorem isIdempotentElem_evenPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [InvolutiveNeg X] :
    IsIdempotentElem (evenPart K X M) := by
  let pullback : Module.End K (X → M) := LinearMap.funLeft K M (fun x : X ↦ -x)
  have hsq : pullback * pullback = 1 := by
    ext g x
    simp only [pullback, mul_apply_eq_comp, LinearMap.funLeft_apply, neg_neg, one_apply_eq_self]
  rw [evenPart_def]
  exact isIdempotentElem_halfOneAdd K hsq

/-- Applying `evenPart` twice is the same as applying it once when negation is involutive. -/
@[simp]
theorem evenPart_evenPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [InvolutiveNeg X] (f : X → M) :
    evenPart K X M (evenPart K X M f) = evenPart K X M f :=
  LinearMap.congr_fun (isIdempotentElem_evenPart (K := K) (X := X) (M := M)).eq f

/-- The image of any function under `evenPart` is even when negation is involutive. -/
theorem even_evenPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [InvolutiveNeg X] (f : X → M) : (evenPart K X M f).Even :=
  evenPart_eq_self_iff.mp (evenPart_evenPart f)

/-- The `K`-linear map that sends an `M`-valued function to half the difference of the function and
its pullback by negation. -/
noncomputable def oddPart (K X M : Type*) [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] : Module.End K (X → M) :=
  halfOneAdd K (-LinearMap.funLeft K M (fun x : X ↦ -x))

/-- The odd projector is the half-difference of the identity and pullback by negation. -/
theorem oddPart_def (K X M : Type*) [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] :
    oddPart K X M = halfOneAdd K (-LinearMap.funLeft K M (fun x : X ↦ -x)) := by
  rfl

/-- The odd projector is the complement of the even one. -/
theorem oddPart_eq_one_sub (K X M : Type*) [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] : oddPart K X M = 1 - evenPart K X M := by
  rw [oddPart_def, halfOneAdd_neg_eq_one_sub, evenPart_def]

/-- The odd part at `x` is half the difference of the values at `x` and `-x`. -/
@[simp]
theorem oddPart_apply {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] (f : X → M) (x : X) :
    oddPart K X M f x = ⅟(2 : K) • (f x - f (-x)) := by
  rw [oddPart_def, halfOneAdd_def]
  simp only [LinearMap.smul_apply, Pi.smul_apply, LinearMap.add_apply, Pi.add_apply,
    LinearMap.neg_apply, Pi.neg_apply, one_apply_eq_self, LinearMap.funLeft_apply, sub_eq_add_neg]

/-- A function is the sum of its even part and its odd part. -/
@[simp]
theorem evenPart_add_oddPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] (f : X → M) :
    evenPart K X M f + oddPart K X M f = f := by
  rw [oddPart_eq_one_sub, LinearMap.sub_apply, one_apply_eq_self, add_sub_cancel]

/-- A function is fixed by `oddPart` exactly when it is odd. -/
@[simp]
theorem oddPart_eq_self_iff {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] {f : X → M} :
    oddPart K X M f = f ↔ f.Odd := by
  rw [oddPart_eq_one_sub, LinearMap.sub_apply, one_apply_eq_self, sub_eq_self, evenPart_eq_zero_iff]

/-- A function is sent to zero by `oddPart` exactly when it is even. -/
@[simp]
theorem oddPart_eq_zero_iff {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [Neg X] {f : X → M} :
    oddPart K X M f = 0 ↔ f.Even := by
  rw [oddPart_eq_one_sub, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm,
    evenPart_eq_self_iff]

/-- The endomorphism `oddPart` is idempotent when negation is involutive. -/
theorem isIdempotentElem_oddPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [InvolutiveNeg X] :
    IsIdempotentElem (oddPart K X M) := by
  rw [oddPart_eq_one_sub]
  exact isIdempotentElem_evenPart.one_sub

/-- Applying `oddPart` twice is the same as applying it once when negation is involutive. -/
@[simp]
theorem oddPart_oddPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [InvolutiveNeg X] (f : X → M) :
    oddPart K X M (oddPart K X M f) = oddPart K X M f :=
  LinearMap.congr_fun (isIdempotentElem_oddPart (K := K) (X := X) (M := M)).eq f

/-- The image of any function under `oddPart` is odd when negation is involutive. -/
theorem odd_oddPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [InvolutiveNeg X] (f : X → M) : (oddPart K X M f).Odd :=
  oddPart_eq_self_iff.mp (oddPart_oddPart f)

/-- The even part of the odd part of a function vanishes when negation is involutive. -/
@[simp]
theorem evenPart_oddPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [InvolutiveNeg X] (f : X → M) :
    evenPart K X M (oddPart K X M f) = 0 :=
  evenPart_eq_zero_iff.mpr (odd_oddPart f)

/-- The odd part of the even part of a function vanishes when negation is involutive. -/
@[simp]
theorem oddPart_evenPart {K X M : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup M] [Module K M] [InvolutiveNeg X] (f : X → M) :
    oddPart K X M (evenPart K X M f) = 0 :=
  oddPart_eq_zero_iff.mpr (even_evenPart f)

end TauCeti
