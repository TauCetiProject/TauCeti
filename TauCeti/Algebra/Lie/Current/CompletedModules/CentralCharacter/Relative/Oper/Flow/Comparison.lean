/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Flow.Lift
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.LeftLinear

/-!
# First-order comparisons for lifts of the critical categories of opers

Let `K` be a field of characteristic zero and `S` a finite-dimensional commutative `K`-algebra. For
an oper `p` over `S`, for `PGL₂`, let `C(p)` be the category of discrete modules over the completed
enveloping algebra for `SL₂` at the critical level, with coefficients in `S`, on which the center
acts through the character of `p`. A *lift* of these categories over the gauge transformations
(`TauCeti.CurrentAlgebra.IsomonodromyOperLift`) is a coherent system of equivalences `C(p) ≌ C(q)`,
one for each gauge transformation `p ⟶ q` of opers over `S`, equivariant for the twists by loops of
`SL₂` with coefficients in `S`. The value over a local Artinian algebra `R` of a relative lift
(`TauCeti.CurrentAlgebra.ArtinianLift.operValue`) is one.

Let `e ∈ S` be a scalar of square zero. The flow of a continuous differential `ξ` for `e` gives a
gauge transformation, and also the derivation `D_ξ` of the completed enveloping algebra. A
*first-order comparison* for a lift at `e` is an isomorphism, over the groupoid of flows, of the
pullback of the lift with the coherent system of the restrictions of scalars along `1 + e D_ξ`
(`TauCeti.CurrentAlgebra.operFlowLift`). It identifies transport of the lift along the gauge
transformation of the flow of `ξ` with restriction of scalars along `1 + e D_ξ`, equivariantly and
compatibly with composition. A comparison is additional data. It is not claimed that one exists.

## Main definitions

* `TauCeti.CurrentAlgebra.IsomonodromyOperLift.flowRestriction`: the restriction of a lift to the
  flows for `e`.
* `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison`: first-order comparisons at `e`.
* `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison.isomonodromyTransportIso`: the
  identification of transport of the lift itself, along the images of the arrows of that groupoid.
* `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison.arrowTransportIso`: the identification
  of transport of the lift itself along the gauge transformation of a flow.

## Main results

* `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison.isLeftLinear_arrowTransportIso_hom`:
  the identification of transport along the gauge transformation of a flow is equivariant.
* `arrowTransportIso_hom_app_comp_transportId` and `arrowTransportIso_transportComp_hom_app`, in the
  same namespace: it is compatible with identities and with composition.
* `isomonodromyTransportIso_hom_app_comp_transportId` and
  `isomonodromyTransportIso_transportComp_hom_app`, in the same namespace: the identification of
  transport along the images of the arrows of the groupoid of flows is compatible with identities
  and with composition.

The identification of the transport functors over the groupoid of flows is the one given by any
morphism to the lift of a first-order cocycle,
`TauCeti.derivationLieAlgebra.FirstOrderCocycle.homTransportIso`, for the cocycle
`TauCeti.CurrentAlgebra.operFlowCocycle`. The results there show that it is equivariant and
compatible with identities and with composition.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §10.1 and §10.3, for the conjectural
  equivalences between the categories attached to gauge equivalent opers.
* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006 ([arXiv:math/0508382](https://arxiv.org/abs/math/0508382)), §7.4, for the action
  of the Lie algebroid of the isomonodromy groupoid of opers by outer derivations.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Derivation
open TauCeti.Deformation TauCeti.derivationLieAlgebra TauCeti.LaurentCoordinateAlgebra
  TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear
open scoped LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra
-- The Lie bracket of derivations is the commutator of endomorphisms.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

universe w v u

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦs : Φ.IsSymm} {a : K}
  {h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {S : Type v} [CommRing S] [Algebra K S] [Module.Finite K S]

attribute [local instance] specialLinearTwoLoopAction leftLinearOperFlowCocycleTransport

variable [Invertible (2 : K)] [Invertible (2 : S)] {e : S}

namespace IsomonodromyOperLift

variable (M : IsomonodromyOperLift.{w} hΦ hΦs h S)

/-- The restriction of a lift to the flows for a scalar `e` of square zero, by the functor
`TauCeti.ProjectiveGeneralLinear.OperFlowGroupoid.toIsomonodromyGroupoid`. -/
-- An abbreviation, so that the results on `EquivariantGroupoidLift.pullback` apply to it, for
-- instance the description of its transport by `pullbackActionTransportIso`.
abbrev flowRestriction (he : e * e = 0) :
    EquivariantGroupoidLift (SugawaraOperFlowGroupoid a he) fun p ↦
      MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer S⸨X⸩ Φ)
        (relativeDiscreteCentralCharacterModules.{w}
          (operFlowCharacter hΦ hΦs h he p)).FullSubcategory :=
  M.pullback (OperFlowGroupoid.toIsomonodromyGroupoid _ he)

/-- **First-order comparison data for a lift**, at a scalar `e` of square zero: an isomorphism of
equivariant lifts from the restriction of the lift to the flows for `e` to the coherent system
`TauCeti.CurrentAlgebra.operFlowLift` of the restrictions of scalars along `1 + e D_ξ`. -/
abbrev FlowComparison (he : e * e = 0) : Type _ :=
  (flowRestriction M he).Hom (operFlowLift.{w} hΦ hΦs h he)

namespace FlowComparison

variable {M} {he : e * e = 0} (φ : FlowComparison M he) {p q : SugawaraOperFlowGroupoid a he}

/-! ### The transport of the lift along the gauge transformations of flows -/

/-- The identification of the transport of the lift along the gauge transformation of an arrow of
the groupoid of flows, with differential `ξ`, with restriction of scalars along `1 + e D_ξ`. -/
def isomonodromyTransportIso (g : p ⟶ q) :
    M.actionTransport ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).map g) ≅
      ((operFlowCocycle hΦ hΦs h he).transport.{w} g).functor :=
  (M.pullbackActionTransportIso (OperFlowGroupoid.toIsomonodromyGroupoid _ he) g).symm ≪≫
    (operFlowCocycle hΦ hΦs h he).homTransportIso φ g

/-- The identification of the transport of the lift along the gauge transformation of an arrow is
the one of the transport of its restriction to the flows. -/
theorem isomonodromyTransportIso_eq (g : p ⟶ q) : φ.isomonodromyTransportIso g =
    (M.pullbackActionTransportIso (OperFlowGroupoid.toIsomonodromyGroupoid _ he) g).symm ≪≫
      (operFlowCocycle hΦ hΦs h he).homTransportIso φ g :=
  (rfl)

/-- The identification of the transport of the lift along the gauge transformation of an arrow is
equivariant. -/
instance isLeftLinear_isomonodromyTransportIso_hom (g : p ⟶ q) :
    NatTrans.IsLeftLinear (φ.isomonodromyTransportIso g).hom
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) := by
  have := (operFlowCocycle hΦ hΦs h he).isLeftLinear_homTransportIso_hom φ g
  rw [isomonodromyTransportIso_eq, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The identification of the transport of the lift along the gauge transformations of arrows is
compatible with identities. The functor to the isomonodromy groupoid sends the identity of `p` to an
identity by `CategoryTheory.Functor.map_id`, which gives the map `eqToHom`. -/
@[reassoc]
theorem isomonodromyTransportIso_hom_app_comp_transportId (p : SugawaraOperFlowGroupoid a he)
    (N : (relativeDiscreteCentralCharacterModules.{w}
      (operFlowCharacter hΦ hΦs h he p)).FullSubcategory) :
    (φ.isomonodromyTransportIso (𝟙 p)).hom.app N ≫
        ((operFlowCocycle hΦ hΦs h he).transportId p).hom.app N =
      eqToHom (by rw [CategoryTheory.Functor.map_id] :
        (M.actionTransport ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).map (𝟙 p))).obj N =
          (M.actionTransport (𝟙 ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).obj p))).obj N) ≫
        (M.actionTransportId ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).obj p)).hom.app N := by
  rw [isomonodromyTransportIso_eq, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    FirstOrderCocycle.homTransportIso_hom_app_comp_transportId, Iso.symm_hom,
    ← M.pullbackActionTransportIso_hom_app_comp_actionTransportId, Iso.inv_hom_id_app_assoc]

/-- **The identification of the transport of the lift along the gauge transformations of arrows is
compatible with composition.** -/
@[reassoc]
theorem isomonodromyTransportIso_transportComp_hom_app {r : SugawaraOperFlowGroupoid a he}
    (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r) (hfg : f ≫ g = fg)
    (N : (relativeDiscreteCentralCharacterModules.{w}
      (operFlowCharacter hΦ hΦs h he p)).FullSubcategory) :
    (M.actionTransportComp ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).map f)
          ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).map g)
          ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).map fg)
          (by rw [← hfg, Functor.map_comp])).hom.app N ≫
        (φ.isomonodromyTransportIso fg).hom.app N =
      (M.actionTransport ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).map g)).map
          ((φ.isomonodromyTransportIso f).hom.app N) ≫
        (φ.isomonodromyTransportIso g).hom.app
            (((operFlowCocycle hΦ hΦs h he).transport.{w} f).functor.obj N) ≫
          ((operFlowCocycle hΦ hΦs h he).transportComp f g fg hfg).hom.app N := by
  simp only [isomonodromyTransportIso_eq, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.map_comp, Category.assoc]
  rw [NatTrans.naturality_assoc, ← FirstOrderCocycle.homTransportIso_transportComp_hom_app,
    ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((M.pullbackActionTransportIso
    (OperFlowGroupoid.toIsomonodromyGroupoid _ he) fg).hom.app N)]
  simp only [Category.assoc, M.pullbackActionTransportIso_actionTransportComp_hom_app,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc, Category.comp_id, ← Functor.map_comp_assoc,
    CategoryTheory.Functor.map_id, Category.id_comp]

section Arrow

variable {x y : S⸨X⸩} (ξ : CompletedDifferential Unit K)
  (hxy : operFlow (-(6 / (a * Module.finrank K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))))) e ξ x = y)

/-- **Transport along the gauge transformation of a flow.** Let the flow of the differential `ξ`
carry the oper `x` to the oper `y`. A first-order comparison identifies the transport of the lift
along the gauge transformation `1 - e x_v : x ⟶ y`, for the label `v` of `ξ` at `x`, with
restriction of scalars along `1 + e D_ξ`. -/
def arrowTransportIso : M.actionTransport (operFlowArrow he ξ hxy) ≅
    (firstOrderTransportOper.{w} h he ξ
      (firstOrderCharacter_isomonodromyOperCharacter hΦ hΦs h he ξ hxy)).functor :=
  -- The arrow `homMk ξ hxy` of the groupoid of flows goes to the gauge transformation
  -- `operFlowArrow he ξ hxy`, by `OperFlowGroupoid.toIsomonodromyGroupoid_map_homMk`, and has the
  -- differential `ξ`, by `OperFlowGroupoid.differential_homMk`, so its transport in
  -- `operFlowCocycle` is restriction along `1 + e D_ξ`. These equalities hold by definition.
  φ.isomonodromyTransportIso (OperFlowGroupoid.homMk ξ hxy)

/-- The identification of transport along the gauge transformation of the flow of `ξ` is that of
`isomonodromyTransportIso` for the arrow of `ξ` in the groupoid of flows. -/
-- The types of the two sides agree by definition, as in `arrowTransportIso`.
theorem arrowTransportIso_eq :
    φ.arrowTransportIso ξ hxy = φ.isomonodromyTransportIso (OperFlowGroupoid.homMk ξ hxy) :=
  (rfl)

/-- The identification of transport along the gauge transformation of a flow is equivariant for the
loops of `SL₂` with coefficients in `S`, through the corrections `b (g, ξ)`. -/
theorem isLeftLinear_arrowTransportIso_hom :
    letI := leftLinearFirstOrderTransportOper.{w} h
      baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center he ξ
      (firstOrderCharacter_isomonodromyOperCharacter hΦ hΦs h he ξ hxy)
    NatTrans.IsLeftLinear (φ.arrowTransportIso ξ hxy).hom
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) := by
  rw [leftLinearFirstOrderTransportOper_eq, arrowTransportIso_eq]
  -- The functors agree by definition, as in `arrowTransportIso`, and the equivariant structure of
  -- `operFlowCocycle` is the one for the corrections `b (g, ξ)`, by `operFlowCocycle_correction`.
  exact φ.isLeftLinear_isomonodromyTransportIso_hom (OperFlowGroupoid.homMk ξ hxy)

/-- The identification of transport along the gauge transformations of flows is compatible with
identities: for the differential `0` it is the identification of transport along the identity with
the identity functor. The arrow of `0` is an identity by
`TauCeti.ProjectiveGeneralLinear.operFlowArrow_zero`, which gives the map `eqToHom`. -/
@[reassoc]
theorem arrowTransportIso_hom_app_comp_transportId (x : S⸨X⸩)
    (N : (relativeDiscreteCentralCharacterModules.{w}
      (isomonodromyOperCharacter hΦ hΦs h (IsomonodromyGroupoid.objEquiv _ _ x))).FullSubcategory) :
    (φ.arrowTransportIso 0 (operFlow_zero _ e x)).hom.app N ≫
        ((operFlowCocycle hΦ hΦs h he).transportId (OperFlowGroupoid.objEquiv _ he x)).hom.app N =
      eqToHom (by rw [operFlowArrow_zero] :
        (M.actionTransport (operFlowArrow he 0 (operFlow_zero _ e x))).obj N =
          (M.actionTransport (𝟙 (IsomonodromyGroupoid.objEquiv _ _ x))).obj N) ≫
        (M.actionTransportId (IsomonodromyGroupoid.objEquiv _ _ x)).hom.app N := by
  rw [arrowTransportIso_eq]
  -- The arrow `homMk 0 _` is the identity of the groupoid of flows by definition, and the functors
  -- agree by definition, as in `arrowTransportIso`.
  exact φ.isomonodromyTransportIso_hom_app_comp_transportId (OperFlowGroupoid.objEquiv _ he x) N

/-- **The identification of transport along the gauge transformations of flows is compatible with
composition.** The composite of the arrows of `ξ` and `η` is the arrow of `ξ + η`, by
`TauCeti.ProjectiveGeneralLinear.operFlowArrow_comp`, and restriction of scalars along `1 + e D_ξ`
and `1 + e D_η` composes to the one along `1 + e D_(ξ + η)`, by the composition isomorphism of
`TauCeti.CurrentAlgebra.operFlowCocycle`. -/
@[reassoc]
theorem arrowTransportIso_transportComp_hom_app (η : CompletedDifferential Unit K) {z : S⸨X⸩}
    (hyz : operFlow (-(6 / (a * Module.finrank K
      (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))))) e η y = z)
    (N : (relativeDiscreteCentralCharacterModules.{w}
      (isomonodromyOperCharacter hΦ hΦs h (IsomonodromyGroupoid.objEquiv _ _ x))).FullSubcategory) :
    (M.actionTransportComp (operFlowArrow he ξ hxy) (operFlowArrow he η hyz)
          _ (operFlowArrow_comp he ξ η hxy hyz)).hom.app N ≫
        (φ.arrowTransportIso (ξ + η) ((operFlow_add _ ξ η x he).trans (hxy ▸ hyz))).hom.app N =
      (M.actionTransport (operFlowArrow he η hyz)).map ((φ.arrowTransportIso ξ hxy).hom.app N) ≫
        (φ.arrowTransportIso η hyz).hom.app
            ((firstOrderTransportOper.{w} h he ξ
              (firstOrderCharacter_isomonodromyOperCharacter hΦ hΦs h he ξ hxy)).functor.obj N) ≫
          ((operFlowCocycle hΦ hΦs h he).transportComp (OperFlowGroupoid.homMk ξ hxy)
            (OperFlowGroupoid.homMk η hyz)
            (OperFlowGroupoid.homMk (ξ + η) ((operFlow_add _ ξ η x he).trans (hxy ▸ hyz)))
            (OperFlowGroupoid.hom_ext (by simp))).hom.app N := by
  rw [arrowTransportIso_eq, arrowTransportIso_eq, arrowTransportIso_eq]
  -- The functors and the gauge transformations agree by definition, as in `arrowTransportIso`.
  exact φ.isomonodromyTransportIso_transportComp_hom_app (OperFlowGroupoid.homMk ξ hxy)
    (OperFlowGroupoid.homMk η hyz) (OperFlowGroupoid.homMk (ξ + η) _) _ N

end Arrow

end FlowComparison

end IsomonodromyOperLift

end TauCeti.CurrentAlgebra
