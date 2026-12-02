/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.EndpointBaseChange
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.SelfHom.Transport

/-!
# Checks for base change of the fibre morphism sheaves and endpoint transport

* The square for an identity source endpoint and an arbitrary target endpoint `d` keeps the
  pulled-back target endpoint `G(f) d` and the identity `F(f) (𝟙 x)` separately.
* The base-change comparison intertwines the inverse endpoint transports along `e⁻¹`, `d⁻¹` and
  along `F(f) e⁻¹`, `G(f) d⁻¹`.
* On a section, restricting the endpoint transport and then comparing agrees with comparing and
  then transporting along the pulled-back endpoints.
* On the diagonal `F = G`, `y = x`, `d = e`, the square is the self-morphism square for
  `selfHomSheafTransport`.
-/

public section

namespace TauCeti.Examples.EndpointBaseChange

open CategoryTheory CategoryTheory.Pseudofunctor Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open BandedMorphism

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat}
  {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}
  [G.IsPrestack J] {U V : C} {x x' : F.obj (.mk (op U))} {y y' : G.obj (.mk (op U))}

/-- With an identity source endpoint, the square keeps the target endpoint `G(f) d`. -/
example (f : V ⟶ U) (X : HomCategory bF bG) (d : y ≅ y') :
    (J.overMapPullback _ f).map (fiberHomEndpointTransport X (Iso.refl x) d) ≫
        (fiberHomBaseChangeIso f x y' X).hom =
      (fiberHomBaseChangeIso f x y X).hom ≫
        fiberHomEndpointTransport X ((F.map f.op.toLoc).toFunctor.mapIso (Iso.refl x))
          ((G.map f.op.toLoc).toFunctor.mapIso d) :=
  fiberHomEndpointBaseChange_square f X (Iso.refl x) d

/-- The comparison intertwines the inverse transports. -/
example (f : V ⟶ U) (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') :
    (J.overMapPullback _ f).map (fiberHomEndpointTransportIso X e d).inv ≫
        (fiberHomBaseChangeIso f x y X).hom =
      (fiberHomBaseChangeIso f x' y' X).hom ≫
        (fiberHomEndpointTransportIso X ((F.map f.op.toLoc).toFunctor.mapIso e)
          ((G.map f.op.toLoc).toFunctor.mapIso d)).inv := by
  rw [fiberHomEndpointTransportIso_inv, fiberHomEndpointTransportIso_inv,
    fiberHomEndpointBaseChange_square, Functor.mapIso_symm, Functor.mapIso_symm]

/-- On a section over `t ≫ f`, both paths of the square agree. -/
example (f : V ⟶ U) (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') (T : (Over V)ᵒᵖ)
    (p : ((J.overMapPullback _ f).obj ((fiberHomSheafFunctor bF bG J U x y).obj X)).obj.obj T) :
    (fiberHomBaseChangeIso f x' y' X).hom.hom.app T
        (((J.overMapPullback _ f).map (fiberHomEndpointTransport X e d)).hom.app T p) =
      (fiberHomEndpointTransport X ((F.map f.op.toLoc).toFunctor.mapIso e)
        ((G.map f.op.toLoc).toFunctor.mapIso d)).hom.app T
        ((fiberHomBaseChangeIso f x y X).hom.hom.app T p) :=
  congrArg (fun φ ↦ φ.hom.app T p) (fiberHomEndpointBaseChange_square f X e d)

/-- On the diagonal, the square is the self-morphism square. -/
example [F.IsPrestack J] {b : F.AbelianBanding J A} (f : V ⟶ U) (X : HomCategory b b)
    {z z' : F.obj (.mk (op U))} (e : z ≅ z') :
    (J.overMapPullback _ f).map (selfHomSheafTransport X e) ≫
        (fiberHomBaseChangeIso f z' z' X).hom =
      (fiberHomBaseChangeIso f z z X).hom ≫
        selfHomSheafTransport X ((F.map f.op.toLoc).toFunctor.mapIso e) := by
  simpa only [fiberHomEndpointTransport, fiberHomEndpointTransportIso_self] using
    fiberHomEndpointBaseChange_square f X e e

end TauCeti.Examples.EndpointBaseChange
