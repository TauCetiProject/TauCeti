/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Action
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Flow.Lift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Lift
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.LeftLinear

/-!
# First-order comparisons for lifts of the critical categories of opers

Let `K` be a field of characteristic zero and `S` a finite-dimensional commutative `K`-algebra. For
an oper `p` over `S`, for `PGL₂`, let `C(p)` be the category of discrete modules over the completed
enveloping algebra for `SL₂` at the critical level, with coefficients in `S`, on which the center
acts through the character of `p`. A *lift* of these categories over the gauge transformations is a
coherent system of equivalences `C(p) ≌ C(q)`, one for each gauge transformation `p ⟶ q` of opers
over `S`, equivariant for the twists by loops of `SL₂` with coefficients in `S`. The value over a
local Artinian algebra `R` of a relative lift (`TauCeti.CurrentAlgebra.ArtinianOperLift`) is one.

Let `e ∈ S` be a scalar of square zero. The flow of a continuous differential `ξ` for `e` gives a
gauge transformation, and also the derivation `D_ξ` of the completed enveloping algebra. A
*first-order comparison* for a lift at `e` is an isomorphism, over the groupoid of flows, of the
pullback of the lift with the coherent system of the restrictions of scalars along `1 + e D_ξ`
(`TauCeti.CurrentAlgebra.operFlowLift`). It identifies transport of the lift along the gauge
transformation of the flow of `ξ` with restriction of scalars along `1 + e D_ξ`, equivariantly and
compatibly with composition. A comparison is additional data. It is not claimed that one exists.

## Main definitions

* `TauCeti.CurrentAlgebra.IsomonodromyOperLift`: lifts over all gauge transformations between opers
  over `S`.
* `TauCeti.CurrentAlgebra.ArtinianLift.operValue`: the value of a relative lift over `R`.
* `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison`: first-order comparisons at `e`.
* `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison.flowTransportIso`: the identification
  of the transport functors over the groupoid of flows.
* `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison.arrowTransportIso`: the identification
  of transport of the lift itself along the gauge transformation of a flow.

## Main results

The following are in the namespace `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison`.

* `flowTransportIso_hom_app_comp_transportId` and `flowTransportIso_transportComp_hom_app`: the
  identification is compatible with identities and with composition.
* `isLeftLinear_flowTransportIso_hom` and `isLeftLinear_arrowTransportIso_hom`: it is equivariant.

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

variable (hΦ hΦs h S) in
/-- **Lifts of the critical categories over all gauge transformations** between `PGL₂`-opers over
`S`: coherent systems of equivalences `C(p) ≌ C(q)` for the arrows `p ⟶ q` of the isomonodromy
groupoid, equivariant for the twists by loops of `SL₂` with coefficients in `S`. -/
abbrev IsomonodromyOperLift : Type _ :=
  EquivariantGroupoidLift
    (IsomonodromyGroupoid (relativeLaurentSeriesDerivation K S) (operTangent K))
    fun p ↦ MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer S⸨X⸩ Φ)
      (relativeDiscreteCentralCharacterModules.{w}
        (isomonodromyOperCharacter hΦ hΦs h p)).FullSubcategory

variable [Invertible (2 : K)] [Invertible (2 : S)] {e : S}

namespace IsomonodromyOperLift

variable (M : IsomonodromyOperLift.{w} hΦ hΦs h S)

/-- The restriction of a lift to the flows for a scalar `e` of square zero, by the functor
`TauCeti.ProjectiveGeneralLinear.OperFlowGroupoid.toIsomonodromyGroupoid`. -/
def flowRestriction (he : e * e = 0) :
    EquivariantGroupoidLift (SugawaraOperFlowGroupoid a he) fun p ↦
      MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer S⸨X⸩ Φ)
        (relativeDiscreteCentralCharacterModules.{w}
          (operFlowCharacter hΦ hΦs h he p)).FullSubcategory :=
  M.pullback (OperFlowGroupoid.toIsomonodromyGroupoid _ he)

/-- Transport in the restriction of a lift to the flows is transport of the lift along the gauge
transformations of the flows. -/
def flowRestrictionTransportIso {he : e * e = 0} {p q : SugawaraOperFlowGroupoid a he}
    (g : p ⟶ q) : (flowRestriction M he).actionTransport g ≅
      M.actionTransport ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).map g) :=
  M.pullbackActionTransportIso (OperFlowGroupoid.toIsomonodromyGroupoid _ he) g

/-- The identification of transport in the restriction to the flows is equivariant. -/
instance isLeftLinear_flowRestrictionTransportIso_hom {he : e * e = 0}
    {p q : SugawaraOperFlowGroupoid a he} (g : p ⟶ q) :
    NatTrans.IsLeftLinear (flowRestrictionTransportIso M g).hom
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) :=
  M.isLeftLinear_pullbackActionTransportIso_hom (OperFlowGroupoid.toIsomonodromyGroupoid _ he) g

/-- **First-order comparison data for a lift**, at a scalar `e` of square zero: an isomorphism of
equivariant lifts from the restriction of the lift to the flows for `e` to the coherent system
`TauCeti.CurrentAlgebra.operFlowLift` of the restrictions of scalars along `1 + e D_ξ`. -/
abbrev FlowComparison (he : e * e = 0) : Type _ :=
  (flowRestriction M he).Hom (operFlowLift.{w} hΦ hΦs h he)

namespace FlowComparison

variable {M} {he : e * e = 0} (φ : FlowComparison M he) {p q r : SugawaraOperFlowGroupoid a he}

/-- A first-order comparison identifies the transport of the restricted lift along the arrow of a
differential `ξ` with restriction of scalars along `1 + e D_ξ`. -/
def flowTransportIso (g : p ⟶ q) :
    (flowRestriction M he).actionTransport g ≅
      ((operFlowCocycle hΦ hΦs h he).transport.{w} g).functor :=
  φ.actionTransportIso g ≪≫ (operFlowCocycle hΦ hΦs h he).liftActionTransportIso _ _ _ g

/-- The identification of the transport functors is equivariant for the loops of `SL₂` with
coefficients in `S`. -/
instance isLeftLinear_flowTransportIso_hom (g : p ⟶ q) :
    NatTrans.IsLeftLinear (φ.flowTransportIso g).hom
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) := by
  have := (operFlowCocycle hΦ hΦs h he).isLeftLinear_liftActionTransportIso_hom.{w}
    isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
    baseChangeLoopCompletedEnvelopingRingAut_algebraMap
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center g
  rw [flowTransportIso, Iso.trans_hom]
  infer_instance

/-- The identification of the transport functors is compatible with identities. -/
@[reassoc]
theorem flowTransportIso_hom_app_comp_transportId (p : SugawaraOperFlowGroupoid a he)
    (N : (relativeDiscreteCentralCharacterModules.{w}
      (operFlowCharacter hΦ hΦs h he p)).FullSubcategory) :
    (φ.flowTransportIso (𝟙 p)).hom.app N ≫
        ((operFlowCocycle hΦ hΦs h he).transportId p).hom.app N =
      ((flowRestriction M he).actionTransportId p).hom.app N := by
  rw [flowTransportIso, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    (operFlowCocycle hΦ hΦs h he).liftActionTransportIso_hom_app_comp_transportId]
  exact φ.actionTransportIso_hom_app_comp_actionTransportId p N

/-- **The identification of the transport functors is compatible with composition.** -/
@[reassoc]
theorem flowTransportIso_transportComp_hom_app (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg) (N : (relativeDiscreteCentralCharacterModules.{w}
      (operFlowCharacter hΦ hΦs h he p)).FullSubcategory) :
    ((flowRestriction M he).actionTransportComp f g fg hfg).hom.app N ≫
        (φ.flowTransportIso fg).hom.app N =
      ((flowRestriction M he).actionTransport g).map ((φ.flowTransportIso f).hom.app N) ≫
        (φ.flowTransportIso g).hom.app
            (((operFlowCocycle hΦ hΦs h he).transport.{w} f).functor.obj N) ≫
          ((operFlowCocycle hΦ hΦs h he).transportComp f g fg hfg).hom.app N := by
  simp only [flowTransportIso, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [φ.actionTransportIso_actionTransportComp_hom_app_assoc,
    (operFlowCocycle hΦ hΦs h he).liftActionTransportIso_transportComp_hom_app]
  simp only [NatTrans.naturality_assoc]

/-! ### The transport of the lift along the gauge transformations of flows -/

/-- The identification of the transport of the lift along the gauge transformation of an arrow of
the groupoid of flows with restriction of scalars along `1 + e D_ξ`. -/
private def valueTransportIso (g : p ⟶ q) :
    M.actionTransport ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).map g) ≅
      ((operFlowCocycle hΦ hΦs h he).transport.{w} g).functor :=
  (flowRestrictionTransportIso M g).symm ≪≫ φ.flowTransportIso g

private theorem isLeftLinear_valueTransportIso_hom (g : p ⟶ q) :
    NatTrans.IsLeftLinear (φ.valueTransportIso g).hom
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) := by
  rw [valueTransportIso, Iso.trans_hom, Iso.symm_hom]
  infer_instance

section Arrow

variable {x y : S⸨X⸩} (ξ : CompletedDifferential Unit K)
  (hxy : operFlow (-(6 / (a * Module.finrank K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))))) e ξ x = y)

/-- **Transport along the gauge transformation of a flow.** Let the flow of the differential `ξ`
carry the oper `x` to the oper `y`. A first-order comparison identifies the transport of the lift
along the gauge transformation `1 - e x_v : x ⟶ y`, for the label `v` of `ξ` at `x`, with
restriction of scalars along `1 + e D_ξ`. -/
def arrowTransportIso : M.actionTransport (operFlowArrow he ξ hxy) ≅
    (firstOrderTransportOperSpecialLinear.{w} h he ξ
      (firstOrderCharacter_isomonodromyOperCharacter hΦ hΦs h he ξ hxy)).functor :=
  φ.valueTransportIso (OperFlowGroupoid.homMk ξ hxy)

/-- The identification of transport along the gauge transformation of a flow is equivariant for the
loops of `SL₂` with coefficients in `S`, through the corrections `b (g, ξ)`. -/
theorem isLeftLinear_arrowTransportIso_hom :
    letI := leftLinearFirstOrderTransportOperSpecialLinear.{w} h he ξ
      (firstOrderCharacter_isomonodromyOperCharacter hΦ hΦs h he ξ hxy)
    NatTrans.IsLeftLinear (φ.arrowTransportIso ξ hxy).hom
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) :=
  φ.isLeftLinear_valueTransportIso_hom (OperFlowGroupoid.homMk ξ hxy)

end Arrow

end FlowComparison

end IsomonodromyOperLift

/-! ### Relative lifts over Artinian coefficients -/

/-- **The value over `R` of a relative lift**, as a lift of the critical categories `C_R(p)` over
the gauge transformations between opers over `R`, for the twists by loops of `SL₂` with coefficients
in `R`. -/
def ArtinianLift.operValue (L : ArtinianOperLift hΦ hΦs h) (R : ArtinLocalAlg K K) :
    IsomonodromyOperLift.{u} hΦ hΦs h ((ArtinLocalAlg.forget K K).obj R) :=
  -- The characters `artinianOperCharacter` are by definition those of `isomonodromyOperCharacter`,
  -- and the twisting actions of the relative lift are those by loops of `SL₂`.
  L.val.twistLift R

/-- The value over `R` of a relative lift is linear over `R`. -/
instance ArtinianLift.isLinear_operValue (L : ArtinianOperLift hΦ hΦs h) (R : ArtinLocalAlg K K) :
    (L.operValue R).IsLinear ((ArtinLocalAlg.forget K K).obj R) :=
  (L.val.isLinear_twistLift_iff R ((ArtinLocalAlg.forget K K).obj R)).2 (L.isLinear.isLinear_lift R)

end TauCeti.CurrentAlgebra
