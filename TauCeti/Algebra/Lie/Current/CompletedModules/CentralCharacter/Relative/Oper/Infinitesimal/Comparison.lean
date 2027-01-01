/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Action
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Infinitesimal.Lift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Lift

/-!
# First-order comparison data for lifts of the critical categories of opers

Let `K` be a field of characteristic zero, and let `C_R(q)` be the critical category for `SL₂` of a
`PGL₂`-oper `q` over a local Artinian `K`-algebra `R` with residue field `K`. A relative lift
(`TauCeti.CurrentAlgebra.ArtinianOperLift`) consists of coherent equivariant functors
`C_R(q) ⥤ C_R(q')` for all gauge transformations between opers over `R`. Over the dual numbers
`R = K[ε]`, there is an explicit coherent system of this kind for the *infinitesimal* gauge
transformations, those which are the identity modulo `ε`: restriction of scalars along `1 + ε D_f`,
for derivations `D_f` of the completed enveloping algebra `Û`
(`TauCeti.CurrentAlgebra.infinitesimalOperLift`).

The definition of a relative lift does not relate the two. This file defines the data which do: a
*first-order comparison* for a relative lift `L` is an isomorphism of coherent equivariant systems
between the restriction of `L` to the infinitesimal arrows over `K[ε]` and the explicit system. It
identifies the transport of this restriction along each infinitesimal arrow `f` with restriction of
scalars along `1 + ε D_f`, equivariantly for the loops of `SL₂` with coefficients in `K[ε]` and
compatibly with composition.

These are data on a given lift. It is not claimed that a lift exists, nor that a given lift has a
comparison. A comparison is also not required here to be compatible with reduction modulo `ε`: this
condition, and its consequence for the self-extensions given by outer derivations of `Û`, are the
subject of
`TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison.IsCompatibleWithReduction`. The inner
and central automorphisms of the self-extensions, and commutators over `K[ε, η]/(ε², η²)`, are not
treated.

## Main definitions

* `TauCeti.CurrentAlgebra.ArtinianLift.infinitesimalRestriction`: the restriction of a lift to the
  infinitesimal arrows over `K[ε]`, the pullback of its value
  `TauCeti.RelativeEquivariantLift.twistLift` for the twisting action.
* `TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison`: the first-order comparisons.
* `TauCeti.CurrentAlgebra.ArtinianLift.InfinitesimalComparison.firstOrderTransportIso`: the
  resulting equivariant isomorphisms of transport functors.

## Main results

* `TauCeti.CurrentAlgebra.artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom`: infinitesimal
  arrows reduce to identities modulo `ε`.
* `firstOrderTransportIso_transportComp_hom_app`, in the namespace of `InfinitesimalComparison`:
  these isomorphisms are compatible with composition. Compatibility with identities is
  `firstOrderTransportIso_hom_app_comp_transportId`, in the same namespace.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4, for the action of the Lie algebroid of the isomonodromy groupoid of opers
  by outer derivations.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §10.1 and §10.3, for the conjectural
  equivalences between the categories attached to gauge equivalent opers.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TrivSqZeroExt Derivation
open TauCeti.Deformation TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear TauCeti.HopfAlgebra
open scoped DualNumber LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe u

/-- **The inclusion of the infinitesimal arrows** into the groupoid of all gauge transformations
between `PGL₂`-opers over the dual numbers. -/
-- Exposed so that pulling back a family of categories along it computes its values.
@[expose] def infinitesimalOperInclusion (K : Type u) [Field K] : InfinitesimalOperGroupoid K K ⥤
    (artinianOperGroupoid K).obj (ArtinLocalAlg.dualNumbers K K) :=
  -- The groupoid over the coefficient object `dualNumbers K K` is that of `K[ε]`, by definition.
  wideSubcategoryInclusion (infinitesimalGauge K K)

/-- The inclusion sends an oper over the dual numbers to itself. -/
@[simp]
theorem infinitesimalOperInclusion_obj {K : Type u} [Field K] (p : InfinitesimalOperGroupoid K K) :
    (infinitesimalOperInclusion K).obj p = p.obj :=
  rfl

/-- The inclusion sends an infinitesimal arrow to its gauge transformation. -/
@[simp]
theorem infinitesimalOperInclusion_map {K : Type u} [Field K] {p q : InfinitesimalOperGroupoid K K}
    (f : p ⟶ q) : (infinitesimalOperInclusion K).map f = f.hom :=
  rfl

/-! ### Reduction of infinitesimal arrows -/

section Arrows

variable {K : Type u} [Field K]

/-- The reduction modulo `ε` of the oper `p` over `K[ε]`, in the groupoid of opers over the residue
field, is the oper with coordinate `p.reduction`. -/
theorem artinianOperGroupoid_map_toResidue_obj (p : InfinitesimalOperGroupoid K K) :
    ((artinianOperGroupoid K).map
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K))).toFunctor.obj p.obj =
      artinianOper (R := ArtinLocalAlg.residue K K) p.reduction := by
  obtain ⟨p, rfl⟩ := (InfinitesimalOperGroupoid.objEquiv K K).surjective p
  rw [InfinitesimalOperGroupoid.reduction_objEquiv]
  refine (artinianOperGroupoid_map_obj_artinianOper
    (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)) p).trans ?_
  -- The algebras underlying `dualNumbers K K` and `residue K K` are `K[ε]` and `K`, by definition.
  exact congrArg (fun φ : K[ε] →ₐ[K] K ↦
    artinianOper (R := ArtinLocalAlg.residue K K) (HahnSeries.mapAlgHom φ p))
      (ArtinLocalAlg.forget_map_toResidue_dualNumbers_hom K K)

variable {p q : InfinitesimalOperGroupoid K K}

/-- The gauge transformation of an infinitesimal arrow is an isomorphism of families of opers over
the dual numbers, as coefficients in `TauCeti.Deformation.ArtinLocalAlg`. -/
-- Instance search does not derive this from `isGroupoid_artinianOperGroupoid_obj`, as the category
-- of `f.hom` is the value of `artinianOperGroupoid` at `dualNumbers K K` by definition only.
instance isIso_infinitesimalOperGroupoid_hom (f : p ⟶ q) :
    IsIso (C := (artinianOperGroupoid K).obj (ArtinLocalAlg.dualNumbers K K)) f.hom :=
  IsGroupoid.all_isIso f.hom

/-- The source and the target of an infinitesimal arrow have the same reduction modulo `ε`. -/
theorem artinianOperGroupoid_map_toResidue_obj_eq_of_hom (f : p ⟶ q) :
    ((artinianOperGroupoid K).map
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K))).toFunctor.obj q.obj =
      ((artinianOperGroupoid K).map
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K))).toFunctor.obj p.obj := by
  rw [artinianOperGroupoid_map_toResidue_obj, artinianOperGroupoid_map_toResidue_obj,
    InfinitesimalOperGroupoid.reduction_eq_of_hom f]

/-- The gauge transformation of an infinitesimal arrow reduces to `1` modulo `ε`. -/
theorem gauge_artinianOperGroupoid_map_toResidue_map_hom (f : p ⟶ q) :
    IsomonodromyGroupoid.gauge (((artinianOperGroupoid K).map
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K))).toFunctor.map f.hom) = 1 := by
  -- The values and maps of `artinianOperGroupoid` are those of the isomonodromy groupoids of opers,
  -- by definition only, so the equations are composed as terms.
  refine (gauge_operTangentIsomonodromyGroupoidFunctor_map _ _).trans
    ((loopGroup_map_apply ..).trans (Eq.trans ?_
      (mem_loopTangentKer_iff.1 (InfinitesimalOperGroupoid.gauge_hom_mem f))))
  -- The algebras underlying `dualNumbers K K` and `residue K K` are `K[ε]` and `K`, by definition.
  exact congrArg (fun φ : K[ε] →ₐ[K] K ↦ AlgHom.mapValue (HahnSeries.mapAlgHom φ)
    (IsomonodromyGroupoid.gauge f.hom)) (ArtinLocalAlg.forget_map_toResidue_dualNumbers_hom K K)

/-- **Infinitesimal arrows reduce to identities modulo `ε`**, for the identification
`TauCeti.CurrentAlgebra.artinianOperGroupoid_map_toResidue_obj_eq_of_hom` of the reductions of the
source and the target. -/
theorem artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom (f : p ⟶ q) :
    ((artinianOperGroupoid K).map
        (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K))).toFunctor.map f.hom ≫
          eqToHom (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) = eqToHom rfl := by
  -- The values of `artinianOperGroupoid` are the isomonodromy groupoids of opers, by definition
  -- only, so the lemmas on gauge transformations are composed as terms.
  refine IsomonodromyGroupoid.hom_ext ((IsomonodromyGroupoid.gauge_comp _ _).trans ?_)
  rw [gauge_artinianOperGroupoid_map_toResidue_map_hom]
  exact (mul_one _).trans ((IsomonodromyGroupoid.gauge_eqToHom _).trans
    (IsomonodromyGroupoid.gauge_eqToHom _).symm)

end Arrows

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦs : Φ.IsSymm} {a : K}
  {h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}

attribute [local instance] infinitesimalOperLoopAction leftLinearInfinitesimalOperCocycleTransport

/-- Over the dual numbers, the character of the family of opers underlying an object `p` of the
groupoid of infinitesimal arrows is the central character `χ_p`. -/
theorem artinianOperCharacter_infinitesimalOperInclusion_obj (p : InfinitesimalOperGroupoid K K) :
    artinianOperCharacter hΦ hΦs h (ArtinLocalAlg.dualNumbers K K)
      ((infinitesimalOperInclusion K).obj p) = infinitesimalOperCharacter hΦ hΦs h p :=
  rfl

namespace ArtinianLift

/-- **The restriction of a relative lift to the infinitesimal arrows over `K[ε]`**, as an
equivariant lift of the critical categories `C(p)` with the twists by loops of `SL₂` with
coefficients in `K[ε]`. It is the pullback of the value of the lift over `K[ε]` along the inclusion
of the infinitesimal arrows. -/
-- Exposed so that the equality with this pullback holds by unfolding. It is not a theorem because
-- the types of its two sides agree only after unfolding the coefficient object `dualNumbers K K`.
@[expose] def infinitesimalRestriction (L : ArtinianOperLift hΦ hΦs h) :
    EquivariantGroupoidLift (InfinitesimalOperGroupoid K K) fun p ↦
      MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)
        (relativeDiscreteCentralCharacterModules.{u}
          (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory :=
  -- The pullback is a lift of the twisting actions of the relative lift over the coefficient object
  -- `dualNumbers K K`. They are the actions in the statement by definition: the underlying algebra
  -- of `dualNumbers K K` is `K[ε]`, so both groups are the loops of `SL₂` with coefficients in
  -- `K[ε]`, acting by `baseChangeLoopCompletedEnvelopingRingAut`, and the characters agree by
  -- `artinianOperCharacter_infinitesimalOperInclusion_obj`.
  letI M := L.val.twistLift (ArtinLocalAlg.dualNumbers K K)
  M.pullback (infinitesimalOperInclusion K)

/-- The restriction to the infinitesimal arrows is linear over `K[ε]`. -/
instance isLinear_infinitesimalRestriction (L : ArtinianOperLift hΦ hΦs h) :
    L.infinitesimalRestriction.IsLinear K[ε] :=
  -- The algebra underlying `dualNumbers K K` is `K[ε]`, by definition.
  have := (L.val.isLinear_twistLift_iff (ArtinLocalAlg.dualNumbers K K)
    ((ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))).2
      (L.isLinear.isLinear_lift (ArtinLocalAlg.dualNumbers K K))
  EquivariantGroupoidLift.isLinear_pullback
    ((ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))
    (L.val.twistLift (ArtinLocalAlg.dualNumbers K K)) (infinitesimalOperInclusion K)

variable [Invertible (2 : K)]

/-- **First-order comparison data for a relative lift `L`**: an isomorphism of equivariant lifts
from the restriction of `L` to the infinitesimal arrows over `K[ε]` to the coherent system
`TauCeti.CurrentAlgebra.infinitesimalOperLift` of the restrictions of scalars along `1 + ε D_f`.
Every morphism of equivariant lifts is an equivalence, so there is no further condition. -/
abbrev InfinitesimalComparison (L : ArtinianOperLift hΦ hΦs h) : Type _ :=
  L.infinitesimalRestriction.Hom (infinitesimalOperLift.{u} hΦ hΦs h)

namespace InfinitesimalComparison

variable {L : ArtinianOperLift hΦ hΦs h} (φ : InfinitesimalComparison L)
  {p q r : InfinitesimalOperGroupoid K K} (f : p ⟶ q)

/-- **A first-order comparison identifies the transport of the lift along an infinitesimal arrow `f`
with restriction of scalars along `1 + ε D_f`.** -/
def firstOrderTransportIso : L.infinitesimalRestriction.actionTransport f ≅
    ((infinitesimalOperCocycle hΦ hΦs h).transport.{u} f).functor :=
  φ.actionTransportIso f ≪≫ infinitesimalOperLiftTransportIso hΦ hΦs h f

/-- The identification given by a comparison `φ` is the one of the transport functors of the two
lifts by `φ`, followed by the description of transport in
`TauCeti.CurrentAlgebra.infinitesimalOperLift`. -/
theorem firstOrderTransportIso_eq : firstOrderTransportIso φ f =
    φ.actionTransportIso f ≪≫ infinitesimalOperLiftTransportIso hΦ hΦs h f :=
  (rfl)

/-- The identification of the transport functors is equivariant for the loops of `SL₂` with
coefficients in `K[ε]`. -/
instance isLeftLinear_firstOrderTransportIso_hom :
    NatTrans.IsLeftLinear (firstOrderTransportIso φ f).hom
      (Discrete (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)) := by
  rw [firstOrderTransportIso_eq, Iso.trans_hom]
  infer_instance

/-- The identification of the transport functors is compatible with identities. -/
@[reassoc]
theorem firstOrderTransportIso_hom_app_comp_transportId (p : InfinitesimalOperGroupoid K K)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (firstOrderTransportIso φ (𝟙 p)).hom.app M ≫
        ((infinitesimalOperCocycle hΦ hΦs h).transportId p).hom.app M =
      (L.infinitesimalRestriction.actionTransportId p).hom.app M := by
  rw [firstOrderTransportIso_eq, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    infinitesimalOperLiftTransportIso_hom_app_comp_transportId]
  exact φ.actionTransportIso_hom_app_comp_actionTransportId p M

/-- **The identification of the transport functors is compatible with composition.** -/
@[reassoc]
theorem firstOrderTransportIso_transportComp_hom_app (g : q ⟶ r) (fg : p ⟶ r) (hfg : f ≫ g = fg)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (L.infinitesimalRestriction.actionTransportComp f g fg hfg).hom.app M ≫
        (firstOrderTransportIso φ fg).hom.app M =
      (L.infinitesimalRestriction.actionTransport g).map ((firstOrderTransportIso φ f).hom.app M) ≫
        (firstOrderTransportIso φ g).hom.app
            (((infinitesimalOperCocycle hΦ hΦs h).transport.{u} f).functor.obj M) ≫
          ((infinitesimalOperCocycle hΦ hΦs h).transportComp f g fg hfg).hom.app M := by
  simp only [firstOrderTransportIso_eq, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp,
    Category.assoc]
  rw [φ.actionTransportIso_actionTransportComp_hom_app_assoc,
    infinitesimalOperLiftTransportIso_transportComp_hom_app]
  simp only [NatTrans.naturality_assoc]

end InfinitesimalComparison

end ArtinianLift

end TauCeti.CurrentAlgebra
