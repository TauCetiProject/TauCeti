/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.EndpointTransport

/-!
# Checks for the endpoint transport of the fibre morphism sheaves

* On every section, transport has exactly the inverse `y`-endpoint factor and the forward
  `X_U x`-endpoint factor.
* The inverse sends `p` to `t^* d ≫ p ≫ t^* (X_U e⁻¹)`: both endpoint factors reverse.
* If the sections over a slice object are empty before transport, they are empty after.
* On the diagonal `F = G`, `d = e`, the endpoint transport is the self transport.
-/

public section

namespace TauCeti.Examples.EndpointTransport

open CategoryTheory CategoryTheory.Pseudofunctor Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open BandedMorphism

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Sheaf J AddCommGrpCat}
  {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}
  [G.IsPrestack J] {U : C} {x x' : F.obj (.mk (op U))} {y y' : G.obj (.mk (op U))}

/-- The section formula keeps both endpoint factors. -/
example (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') (T : (Over U)ᵒᵖ)
    (p : ((fiberHomSheafFunctor bF bG J U x y).obj X).obj.obj T) :
    (fiberHomEndpointTransport X e d).hom.app T p =
      (G.map T.unop.hom.op.toLoc).toFunctor.map d.inv ≫ p ≫
        (G.map T.unop.hom.op.toLoc).toFunctor.map
          ((X.obj.app (.mk (op U))).toFunctor.map e.hom) :=
  fiberHomEndpointTransport_hom_app X e d T p

/-- The inverse reverses both endpoint factors. -/
example (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') (T : (Over U)ᵒᵖ)
    (q : ((fiberHomSheafFunctor bF bG J U x' y').obj X).obj.obj T) :
    (fiberHomEndpointTransportIso X e d).inv.hom.app T q =
      (G.map T.unop.hom.op.toLoc).toFunctor.map d.hom ≫ q ≫
        (G.map T.unop.hom.op.toLoc).toFunctor.map
          ((X.obj.app (.mk (op U))).toFunctor.map e.inv) := by
  rw [fiberHomEndpointTransportIso_inv]
  exact fiberHomEndpointTransport_hom_app X e.symm d.symm T q

/-- No section is created by transport: empty sections over a slice object stay empty. -/
example (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') (T : (Over U)ᵒᵖ)
    (h : IsEmpty (((fiberHomSheafFunctor bF bG J U x y).obj X).obj.obj T)) :
    IsEmpty (((fiberHomSheafFunctor bF bG J U x' y').obj X).obj.obj T) :=
  ⟨fun q ↦ h.false ((fiberHomEndpointTransportIso X e d).inv.hom.app T q)⟩

/-- On the diagonal, the endpoint transport is the self transport, with the same inverse. -/
example {b : F.AbelianBanding J A} [F.IsPrestack J] (X : HomCategory b b) (e : x ≅ x') :
    (fiberHomEndpointTransportIso X e e).inv = (selfHomSheafTransportIso X e).inv := by
  rw [fiberHomEndpointTransportIso_self]

end TauCeti.Examples.EndpointTransport
