/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Center.Discrete

/-!
# Examples for the smooth centre

For the trivial group the smooth centre is the coefficient ring. For a finite discrete group it is
the centre of the group algebra, and for `ℤ` it is the ring of Laurent polynomials. The image of a
scalar acts on every smooth representation as that scalar, and on morphisms the centre acts from
either side. Under change of coefficients, scalars map by the coefficient homomorphism, so the
scalar `2` vanishes after reduction modulo `2`, and changing along the identity changes nothing.
-/

public section

open CategoryTheory Representation

namespace TauCeti

/-- For `G` trivial, `SmoothCenter A G ≅ A`. -/
noncomputable example (A : Type) [CommRing A] : A ≃ₐ[A] SmoothCenter.{0} A Unit :=
  SmoothCenter.algEquivOfSubsingleton A Unit

/-- For `G` finite discrete, `SmoothCenter A G` is the centre of `A[G]`. -/
noncomputable example (A G : Type) [CommRing A] [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] : Subalgebra.center A (MonoidAlgebra A G) ≃ₐ[A] SmoothCenter.{0} A G :=
  SmoothCenter.centerAlgEquiv A G

/-- For `G = ℤ` discrete and `A` a field, `SmoothCenter A G ≅ A[t, t⁻¹]`: the group algebra is
commutative, so it is its own centre. -/
noncomputable example (A : Type) [Field A] :
    LaurentPolynomial A ≃ₐ[A] SmoothCenter.{0} A (Multiplicative ℤ) :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv A A ℤ).trans <| Subalgebra.topEquiv.symm.trans <|
    (Subalgebra.equivOfEq _ _ (Subalgebra.center_eq_top A _).symm).trans <|
      SmoothCenter.centerAlgEquiv A (Multiplicative ℤ)

variable {A G : Type*} [CommRing A] [Group G] [TopologicalSpace G]

/-- The image of `a : A` in the smooth centre acts on the trivial representation `A` by `a`. -/
example (a b : A) :
    ((algebraMap A (SmoothCenter A G) a).app (SmoothRep.of (trivial A G A))).hom.hom b = a * b :=
  SmoothCenter.algebraMap_app_hom_hom_apply (V := SmoothRep.of (trivial A G A)) a b

/-- The centre acts on `Hom_G(V, W)` compatibly from both sides. -/
example (z : SmoothCenter A G) {V W : SmoothRep A G} (f : V ⟶ W) :
    z.app V ≫ f = f ≫ z.app W :=
  (z.naturality f).symm

/-- Changing coefficients along `A → A` leaves the action of `z` unchanged. -/
example (z : SmoothCenter A G) (V : SmoothRep A G) (v : V.obj) :
    ((SmoothCenter.extendScalars A z).app V).hom.hom v = (z.app V).hom.hom v := by
  rw [SmoothCenter.extendScalars_self_apply]

/-- The scalar `2` of the smooth centre over `ℤ` vanishes after reduction modulo `2`. -/
example {G : Type} [Group G] [TopologicalSpace G] :
    SmoothCenter.extendScalars (ZMod 2) (2 : SmoothCenter.{0} ℤ G) = 0 := by
  rw [map_ofNat, ← map_ofNat (algebraMap (ZMod 2) (SmoothCenter.{0} (ZMod 2) G)) 2,
    show (OfNat.ofNat 2 : ZMod 2) = 0 by decide, map_zero]

end TauCeti
