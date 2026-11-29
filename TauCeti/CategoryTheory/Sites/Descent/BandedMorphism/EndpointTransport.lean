/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.FiberHomTransport
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.SelfHomTransport

/-!
# Transport of the fibre morphism sheaves along isomorphisms of both endpoints

Let `F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` carry `A`-bandings `bF`, `bG`, with `G` a prestack, and let
`X : F ⟶ G` be a band-preserving transformation. For `x` over `U` in `F` and `y` over `U` in `G`
write `H_U(x, y; X) = G.sheafHom J y (X_U x)` (`BandedMorphism.fiberHomSheafFunctor`). Isomorphisms
`e : x ≅ x'` and `d : y ≅ y'` transport `H_U(x, y; X)` to `H_U(x', y'; X)`: a section `p` over
`t : T ⟶ U` goes to `t^* d⁻¹ ≫ p ≫ t^* (X_U e)` (`BandedMorphism.fiberHomEndpointTransport`). This
is an isomorphism of sheaves with inverse the transport along `e⁻¹`, `d⁻¹`
(`BandedMorphism.fiberHomEndpointTransportIso`), compatible with identities and composites, with
the action of the band on sections, and with modifications, so that it is a natural isomorphism of
functors of `X` (`BandedMorphism.fiberHomEndpointTransportNatIso`). On the diagonal `F = G`,
`y = x`, `d = e` it is the self transport `BandedMorphism.selfHomSheafTransportIso`. When the
fibres of `G` are groupoids, it sends the isomorphism `q : G(t) y ≅ X_T (F(t) x)` of a section to
`G(t) d⁻¹ ≪≫ q ≪≫ X_T (F(t) e)` (`BandedMorphism.fiberHomEndpointTransport_transport`) (Olsson,
Lemmas 31.3 and 31.4, Remark 31.5).

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.BandedMorphism`:

* `fiberHomEndpointTransportIso X e d` and `fiberHomEndpointTransport X e d`, with
  `fiberHomEndpointTransport_hom`, `fiberHomEndpointTransport_hom_app`,
  `fiberHomEndpointTransportIso_inv`, `fiberHomEndpointTransportIso_refl`,
  `fiberHomEndpointTransportIso_trans`, `fiberHomEndpointTransport_id`,
  `fiberHomEndpointTransport_comp`, `fiberHomEndpointTransport_equivariant`,
  `fiberHomEndpointTransport_modification` and `fiberHomEndpointTransportIso_self`.
* `fiberHomEndpointTransportNatIso e d`, with `fiberHomEndpointTransportNatIso_app`,
  `fiberHomEndpointTransportNatIso_refl` and `fiberHomEndpointTransportNatIso_trans`.
* `fiberHomEndpointTransport_transport`, for groupoid fibres.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemmas 31.3 and 31.4, Remark 31.5
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A} [G.IsPrestack J] {U : C}
  {x x' x'' : F.obj (.mk (op U))} {y y' y'' : G.obj (.mk (op U))}

/-- **Transport of the fibre morphism sheaf along isomorphisms of both endpoints**: for
`e : x ≅ x'` and `d : y ≅ y'`, the isomorphism `H_U(x, y; X) ≅ H_U(x', y'; X)` sending a section
`p` over `t : T ⟶ U` to `t^* d⁻¹ ≫ p ≫ t^* (X_U e)`. -/
noncomputable def fiberHomEndpointTransportIso (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') :
    (fiberHomSheafFunctor bF bG J U x y).obj X ≅ (fiberHomSheafFunctor bF bG J U x' y').obj X :=
  G.sheafHomIso J d ((X.obj.app (.mk (op U))).toFunctor.mapIso e)

/-- The forward map `T_X(e, d)` of `fiberHomEndpointTransportIso X e d`. -/
noncomputable abbrev fiberHomEndpointTransport (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') :
    (fiberHomSheafFunctor bF bG J U x y).obj X ⟶ (fiberHomSheafFunctor bF bG J U x' y').obj X :=
  (fiberHomEndpointTransportIso X e d).hom

/-- The underlying morphism of presheaves of `T_X(e, d)` is `presheafHomMap d⁻¹ (X_U e)`. -/
theorem fiberHomEndpointTransport_hom (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') :
    (fiberHomEndpointTransport X e d).hom =
      G.presheafHomMap d.inv ((X.obj.app (.mk (op U))).toFunctor.map e.hom) :=
  G.sheafHomIso_hom_hom J _ _

/-- `T_X(e, d)` sends a section `p` over `t` to `t^* d⁻¹ ≫ p ≫ t^* (X_U e)`. -/
theorem fiberHomEndpointTransport_hom_app (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y')
    (T : (Over U)ᵒᵖ) (p : ((fiberHomSheafFunctor bF bG J U x y).obj X).obj.obj T) :
    (fiberHomEndpointTransport X e d).hom.app T p =
      (G.map T.unop.hom.op.toLoc).toFunctor.map d.inv ≫ p ≫
        (G.map T.unop.hom.op.toLoc).toFunctor.map
          ((X.obj.app (.mk (op U))).toFunctor.map e.hom) := by
  rw [fiberHomEndpointTransport_hom]
  exact G.presheafHomMap_app_apply _ _ T p

/-- The inverse of the transport along `e`, `d` is the transport along `e⁻¹`, `d⁻¹`. -/
@[simp]
theorem fiberHomEndpointTransportIso_inv (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') :
    (fiberHomEndpointTransportIso X e d).inv = fiberHomEndpointTransport X e.symm d.symm :=
  congrArg Iso.hom (G.sheafHomIso_symm J d _)

/-- **Transport along identities** is the identity isomorphism. -/
@[simp]
theorem fiberHomEndpointTransportIso_refl (X : HomCategory bF bG) (x : F.obj (.mk (op U)))
    (y : G.obj (.mk (op U))) :
    fiberHomEndpointTransportIso X (Iso.refl x) (Iso.refl y) = Iso.refl _ := by
  rw [fiberHomEndpointTransportIso, Functor.mapIso_refl]
  exact G.sheafHomIso_refl J _ _

/-- **Transport along composites** is the composite of the transport isomorphisms. -/
theorem fiberHomEndpointTransportIso_trans (X : HomCategory bF bG) (e : x ≅ x') (e' : x' ≅ x'')
    (d : y ≅ y') (d' : y' ≅ y'') :
    fiberHomEndpointTransportIso X (e ≪≫ e') (d ≪≫ d') =
      fiberHomEndpointTransportIso X e d ≪≫ fiberHomEndpointTransportIso X e' d' := by
  rw [fiberHomEndpointTransportIso, Functor.mapIso_trans]
  exact G.sheafHomIso_trans J _ _ _ _

/-- **Transport along identities** is the identity. -/
@[simp]
theorem fiberHomEndpointTransport_id (X : HomCategory bF bG) (x : F.obj (.mk (op U)))
    (y : G.obj (.mk (op U))) :
    fiberHomEndpointTransport X (Iso.refl x) (Iso.refl y) = 𝟙 _ := by
  rw [fiberHomEndpointTransport, fiberHomEndpointTransportIso_refl, Iso.refl_hom]

/-- **Transport along composites** is the composite of the transports. -/
theorem fiberHomEndpointTransport_comp (X : HomCategory bF bG) (e : x ≅ x') (e' : x' ≅ x'')
    (d : y ≅ y') (d' : y' ≅ y'') :
    fiberHomEndpointTransport X (e ≪≫ e') (d ≪≫ d') =
      fiberHomEndpointTransport X e d ≫ fiberHomEndpointTransport X e' d' := by
  rw [fiberHomEndpointTransport, fiberHomEndpointTransportIso_trans, Iso.trans_hom]

/-- **Transport commutes with the action of the band**: for a section `p` over `t : T ⟶ U`,
transporting `p` acted on by `a ∈ A(T)` is acting by `a` on the transport of `p`. -/
theorem fiberHomEndpointTransport_equivariant (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y')
    (T : (Over U)ᵒᵖ)
    (p : (G.map T.unop.hom.op.toLoc).toFunctor.obj y ⟶
      (G.map T.unop.hom.op.toLoc).toFunctor.obj ((componentFunctor bF bG U x).obj X))
    (a : Multiplicative (A.obj.obj (op T.unop.left))) :
    (fiberHomEndpointTransport X e d).hom.app T (bG.homAct p a) =
      bG.homAct ((fiberHomEndpointTransport X e d).hom.app T p) a := by
  -- The band automorphism commutes with the pullback of `X_U e`, which is an isomorphism.
  have h := bG.homAct_comp_hom p ((G.map T.unop.hom.op.toLoc).toFunctor.mapIso
    ((X.obj.app (.mk (op U))).toFunctor.mapIso e)) a
  -- As in `selfHomSheafTransport_equivariant`, the steps are chained by unification: the type of
  -- `p` mentions `componentFunctor`, which `rw` cannot see through.
  exact (fiberHomEndpointTransport_hom_app X e d T _).trans <| (congrArg _ h).trans <|
    (bG.comp_homAct _ _ a).trans
      (congrArg (bG.homAct · a) (fiberHomEndpointTransport_hom_app X e d T p).symm)

/-- **Transport is natural in the band-preserving transformation**: for a modification
`m : X ⟶ Y`, acting by `m` and then transporting is transporting and then acting by `m`. -/
theorem fiberHomEndpointTransport_modification {X Y : HomCategory bF bG} (m : X ⟶ Y)
    (e : x ≅ x') (d : y ≅ y') :
    (fiberHomSheafFunctor bF bG J U x y).map m ≫ fiberHomEndpointTransport Y e d =
      fiberHomEndpointTransport X e d ≫ (fiberHomSheafFunctor bF bG J U x' y').map m := by
  apply Sheaf.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    fiberHomSheafFunctor_map_hom, fiberHomSheafFunctor_map_hom, fiberHomEndpointTransport_hom,
    fiberHomEndpointTransport_hom, ← presheafHomMap_id_left, ← presheafHomMap_id_left]
  -- As in `selfHomSheafTransport_naturality`, both composites are merged by unification with
  -- `presheafHomMap_comp`, since the middle objects agree only after unfolding.
  refine ((presheafHomMap_comp G _ _ _ _).symm.trans ?_).trans (presheafHomMap_comp G _ _ _ _)
  rw [Category.comp_id, Category.id_comp, (m.hom.as.app (.mk (op U))).toNatTrans.naturality]

/-- **The endpoint transports form a natural isomorphism** `fiberHomSheafFunctor bF bG J U x y ≅
fiberHomSheafFunctor bF bG J U x' y'` of functors of the band-preserving transformation. -/
noncomputable def fiberHomEndpointTransportNatIso (e : x ≅ x') (d : y ≅ y') :
    fiberHomSheafFunctor bF bG J U x y ≅ fiberHomSheafFunctor bF bG J U x' y' :=
  NatIso.ofComponents (fun X ↦ fiberHomEndpointTransportIso X e d)
    (fun m ↦ fiberHomEndpointTransport_modification m e d)

@[simp]
theorem fiberHomEndpointTransportNatIso_app (e : x ≅ x') (d : y ≅ y') (X : HomCategory bF bG) :
    (fiberHomEndpointTransportNatIso (J := J) e d).app X = fiberHomEndpointTransportIso X e d :=
  NatIso.ofComponents.app _ _ X

@[simp]
theorem fiberHomEndpointTransportNatIso_refl (x : F.obj (.mk (op U))) (y : G.obj (.mk (op U))) :
    fiberHomEndpointTransportNatIso (bF := bF) (bG := bG) (J := J) (Iso.refl x) (Iso.refl y) =
      Iso.refl _ := by
  refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
  rw [← Iso.app_hom, fiberHomEndpointTransportNatIso_app, fiberHomEndpointTransportIso_refl,
    Iso.refl_hom, Iso.refl_hom, NatTrans.id_app]

theorem fiberHomEndpointTransportNatIso_trans (e : x ≅ x') (e' : x' ≅ x'') (d : y ≅ y')
    (d' : y' ≅ y'') :
    fiberHomEndpointTransportNatIso (bF := bF) (bG := bG) (J := J) (e ≪≫ e') (d ≪≫ d') =
      fiberHomEndpointTransportNatIso e d ≪≫ fiberHomEndpointTransportNatIso e' d' := by
  refine Iso.ext (NatTrans.ext (funext fun X ↦ ?_))
  rw [Iso.trans_hom, NatTrans.comp_app, ← Iso.app_hom, ← Iso.app_hom, ← Iso.app_hom,
    fiberHomEndpointTransportNatIso_app, fiberHomEndpointTransportNatIso_app,
    fiberHomEndpointTransportNatIso_app, fiberHomEndpointTransportIso_trans, Iso.trans_hom]

/-- **Endpoint transport on transported isomorphisms**: when the fibres of `G` are groupoids, the
isomorphism `G(t) y' ≅ X_T (F(t) x')` of `T_X(e, d)(p)` is `G(t) d⁻¹ ≪≫ q ≪≫ X_T (F(t) e)`,
where `q` is the isomorphism of `p`. -/
theorem fiberHomEndpointTransport_transport [∀ V : C, IsGroupoid (G.obj (.mk (op V)))]
    (X : HomCategory bF bG) (e : x ≅ x') (d : y ≅ y') (T : Over U)
    (p : ((fiberHomSheafFunctor bF bG J U x y).obj X).obj.obj (op T)) :
    fiberHomTransportIsoEquiv x' y' X T ((fiberHomEndpointTransport X e d).hom.app (op T) p) =
      ((G.map T.hom.op.toLoc).toFunctor.mapIso d).symm ≪≫ fiberHomTransportIsoEquiv x y X T p ≪≫
        (X.obj.app (.mk (op T.left))).toFunctor.mapIso
          ((F.map T.hom.op.toLoc).toFunctor.mapIso e) := by
  ext
  rw [fiberHomTransportIsoEquiv_apply_hom, Iso.trans_hom, Iso.trans_hom,
    fiberHomTransportIsoEquiv_apply_hom, fiberHomEndpointTransport_hom_app]
  simp only [Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom]
  -- Term mode: `p` is a morphism only after unfolding `presheafHom`, so `rw` cannot reassociate
  -- around it; the naturality of the restriction comparison closes the tail.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (p ≫ ·) (restrictionIso_hom_naturality T.hom X.obj e.hom)).trans
      (Category.assoc _ _ _).symm)))

section Self

variable {b : F.AbelianBanding J A} [F.IsPrestack J]

/-- **On the diagonal**, endpoint transport is the self transport. -/
theorem fiberHomEndpointTransportIso_self (X : HomCategory b b) (e : x ≅ x') :
    fiberHomEndpointTransportIso X e e = selfHomSheafTransportIso X e :=
  Iso.ext (Sheaf.hom_ext ((fiberHomEndpointTransport_hom X e e).trans
    (selfHomSheafTransport_hom X e).symm))

end Self

end CategoryTheory.Pseudofunctor.BandedMorphism
