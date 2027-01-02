/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Action
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv

/-!
# Galois action on the geometric points of an affine group

Use a presentation of the scalar extension to transport the action on values of
functions defined over the ground field to the geometric points of the presentation.
-/

public section

noncomputable section

open CategoryTheory

namespace CategoryTheory.Iso

universe u v

variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{v} k}
  {H : _root_.CommHopfAlgCat.{max u v} (AlgebraicClosure k)}

/-- The absolute Galois group of `k` acts on the `AlgebraicClosure k`-points of `H`.
The identification `e` transports the action on values of functions defined over `k`. -/
def geometricAction (e : H ≅ TauCeti.CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G) :
    Field.absoluteGaloisGroup k →*
      MulAut (WithConv (H →ₐ[AlgebraicClosure k] AlgebraicClosure k)) :=
  (BialgEquiv.scalarActionOnPoints (k := k) (K := AlgebraicClosure k) (A := G)
    (_root_.CommHopfAlgCat.ofIso e.symm) (AlgebraicClosure k)).comp
      Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom

/-- The geometric action is the scalar action transported along the identification. -/
theorem geometricAction_def
    (e : H ≅ TauCeti.CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G) :
    e.geometricAction =
      (BialgEquiv.scalarActionOnPoints (k := k) (K := AlgebraicClosure k) (A := G)
        (_root_.CommHopfAlgCat.ofIso e.symm) (AlgebraicClosure k)).comp
          Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom :=
  (rfl)

/-- The geometric action fixes the coefficient and acts on the value of the base function. -/
@[simp↓ low]
theorem geometricAction_apply_tmul
    (e : H ≅ TauCeti.CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G)
    (σ : Field.absoluteGaloisGroup k) (x : WithConv (H →ₐ[AlgebraicClosure k] AlgebraicClosure k))
    (r : AlgebraicClosure k) (a : G) :
    (e.geometricAction σ x).ofConv (e.inv (TensorProduct.tmul k r a)) =
      r * Field.absoluteGaloisGroup.toAlgEquiv σ
        (x.ofConv (e.inv (TensorProduct.tmul k (1 : AlgebraicClosure k) a))) := by
  have he (s : AlgebraicClosure k) :
      _root_.CommHopfAlgCat.ofIso e.symm (TensorProduct.tmul k s a) =
        e.inv (TensorProduct.tmul k s a) :=
    _root_.CommHopfAlgCat.ofIso_apply e.symm _
  rw [← he r, ← he 1, geometricAction_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact BialgEquiv.scalarActionOnPoints_apply_tmul (k := k) (K := AlgebraicClosure k) (A := G)
    (_root_.CommHopfAlgCat.ofIso e.symm) (Field.absoluteGaloisGroup.toAlgEquiv σ) x r a

open scoped TensorProduct in
/-- The Galois action on geometric points is semilinear on all functions of the scalar
extension. Applying the same automorphism to the function and the point acts on the value. -/
@[simp↓]
theorem geometricAction_apply_smul
    (e : H ≅ TauCeti.CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G)
    (σ : Field.absoluteGaloisGroup k) (x : WithConv (H →ₐ[AlgebraicClosure k] AlgebraicClosure k))
    (a : AlgebraicClosure k ⊗[k] G) :
    (e.geometricAction σ x).ofConv (e.inv (Field.absoluteGaloisGroup.toAlgEquiv σ • a)) =
      Field.absoluteGaloisGroup.toAlgEquiv σ (x.ofConv (e.inv a)) := by
  have he (b : AlgebraicClosure k ⊗[k] G) :
      _root_.CommHopfAlgCat.ofIso e.symm b = e.inv b :=
    _root_.CommHopfAlgCat.ofIso_apply e.symm _
  rw [← he, ← he, geometricAction_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact BialgEquiv.scalarActionOnPoints_apply_smul (k := k) (K := AlgebraicClosure k) (A := G)
    (_root_.CommHopfAlgCat.ofIso e.symm) (Field.absoluteGaloisGroup.toAlgEquiv σ) x a

end CategoryTheory.Iso
