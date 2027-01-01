/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Pullback
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Infinitesimal.Lift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Lift
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Transport.Cocone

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

The definition of a relative lift does not relate the two. This file defines the data which do.

The part of a relative lift which matters here is its *infinitesimal system*
(`TauCeti.CurrentAlgebra.InfinitesimalOperSystem`): the coherent equivariant transport functors
along the infinitesimal arrows over `K[ε]`, which are linear, and the isomorphisms between the
reductions modulo `ε` of a family and of its transport, which come from the compatibility of the
lift with base change along `K[ε] → K`. A lift over jets of order `n ≠ 0`, the algebras whose
maximal ideal has `(n + 1)`-st power zero, also has an infinitesimal system, as `K[ε]` and `K` are
such algebras. That of the restriction to jets of a lift over all Artinian coefficients is
identified with that of the lift.

A *first-order comparison* for an infinitesimal system is an isomorphism of coherent equivariant
systems from its transport functors to the explicit system. It identifies the transport along each
infinitesimal arrow `f` with restriction of scalars along `1 + ε D_f`, equivariantly for the loops
of `SL₂` with coefficients in `K[ε]` and compatibly with composition.

These are data on a given lift. It is not claimed that a lift exists, nor that a given lift has a
comparison. A comparison is also not required here to be compatible with reduction modulo `ε`: this
condition, and its consequence for the self-extensions given by outer derivations of `Û`, are the
subject of
`TauCeti.CurrentAlgebra.InfinitesimalOperSystem.Comparison.IsCompatibleWithReduction`. The inner and
central automorphisms of the self-extensions, and commutators over `K[ε, η]/(ε², η²)`, are not
treated.

## Main definitions

* `TauCeti.CurrentAlgebra.InfinitesimalOperSystem`: the infinitesimal systems, and
  `TauCeti.CurrentAlgebra.InfinitesimalOperSystem.Hom`: their morphisms.
* `TauCeti.CurrentAlgebra.ArtinianLift.infinitesimalSystem`,
  `TauCeti.CurrentAlgebra.JetLift.infinitesimalSystem`: the infinitesimal systems of lifts over all
  Artinian coefficients and over jets.
* `TauCeti.CurrentAlgebra.ArtinianLift.toJetLiftInfinitesimalHom`: the identification of the
  infinitesimal systems of a lift and of its restriction to jets.
* `TauCeti.CurrentAlgebra.InfinitesimalOperSystem.Comparison`: the first-order comparisons.
* `TauCeti.CurrentAlgebra.InfinitesimalOperSystem.Comparison.firstOrderTransportIso`: the resulting
  equivariant isomorphisms of transport functors.

## Main results

* `TauCeti.CurrentAlgebra.artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom`: infinitesimal
  arrows reduce to identities modulo `ε`.
* `TauCeti.CurrentAlgebra.ArtinianLift.toJetLiftInfinitesimalHom_hom_actionTransportIso_hom_app`:
  the identification of the infinitesimal systems of a lift and of its restriction to jets is the
  identity on the transport functors.
* `firstOrderTransportIso_transportComp_hom_app`, in the namespace of
  `InfinitesimalOperSystem.Comparison`: these isomorphisms are compatible with composition.
  Compatibility with identities is `firstOrderTransportIso_hom_app_comp_transportId`, in the same
  namespace.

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

/-! ### Infinitesimal systems -/

variable (hΦ hΦs h) in
/-- **Reduction modulo `ε`** of the families of `Û`-modules over `K[ε]` in the critical category
`C(p)`: the functor `M ↦ K ⊗[K[ε]] M` to discrete `Û`-modules. -/
-- The source consists of modules over `K[ε] ⊗[K] Û`, as the algebra underlying
-- `ArtinLocalAlg.dualNumbers K K` is `K[ε]` by definition.
abbrev infinitesimalOperReduction (p : InfinitesimalOperGroupoid K K) :
    (relativeDiscreteCentralCharacterModules.{u}
        (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory ⥤
      (discreteModules.{u} (CompletedEnveloping Φ hΦ hΦs a)).FullSubcategory :=
  relativeDiscreteCentralCharacterModulesInclusion (infinitesimalOperCharacter hΦ hΦs h p) ⋙
    CommAlgCat.discreteReduction (CompletedEnveloping Φ hΦ hΦs a)
      ((ArtinLocalAlg.forget K K).map (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)))

variable (hΦ hΦs h) in
/-- **Infinitesimal systems for the critical categories of opers**: the part of a relative lift
which concerns first-order deformations. An infinitesimal system consists of coherent equivariant
functors `C(p) ⥤ C(q)` for the infinitesimal arrows `p ⟶ q` between opers over `K[ε]`, which are
`K[ε]`-linear, and of coherent isomorphisms between the reductions modulo `ε` of a family and of its
transport. -/
structure InfinitesimalOperSystem where
  /-- The equivariant lift of the categories `C(p)` over the infinitesimal arrows. -/
  lift : EquivariantGroupoidLift (InfinitesimalOperGroupoid K K) fun p ↦
    MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)
      (relativeDiscreteCentralCharacterModules.{u}
        (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory
  /-- The transport functors are linear over `K[ε]`. -/
  isLinear : lift.IsLinear K[ε]
  /-- Transport along infinitesimal arrows does not change the reduction modulo `ε`. -/
  reduction : lift.TransportCocone (infinitesimalOperReduction hΦ hΦs h)

attribute [instance] InfinitesimalOperSystem.isLinear

variable (hΦ hΦs h) in
/-- The central character `χ_p : Z → K[ε]` of an oper `p` over `K[ε]`, as an object of
`TauCeti.CurrentAlgebra.artinianOperGroupoid`. -/
abbrev dualNumberOperCharacter
    (p : (artinianOperGroupoid K).obj (ArtinLocalAlg.dualNumbers K K)) :
    Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K[ε] :=
  -- The algebra underlying `dualNumbers K K` is `K[ε]`, by definition.
  artinianOperCharacter hΦ hΦs h (ArtinLocalAlg.dualNumbers K K) p

variable (hΦ hΦs h) in
/-- The twisting action of the loops of `SL₂` with coefficients in `K[ε]` on the critical category
of an oper `p` over `K[ε]`, for the character `TauCeti.CurrentAlgebra.dualNumberOperCharacter`. -/
abbrev dualNumberOperLoopAction
    (p : (artinianOperGroupoid K).obj (ArtinLocalAlg.dualNumbers K K)) :
    MonoidalLeftAction (Discrete (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ))
      (relativeDiscreteCentralCharacterModules.{u}
        (dualNumberOperCharacter hΦ hΦs h p)).FullSubcategory :=
  relativeDiscreteCentralCharacterMonoidalLeftActionLoop.{u} (dualNumberOperCharacter hΦ hΦs h p)
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center

attribute [local instance] dualNumberOperLoopAction

/-- The infinitesimal system given by a linear equivariant lift `M` over all gauge transformations
between opers over `K[ε]`, and by coherent isomorphisms of the reductions for the transport of `M`
along infinitesimal arrows. -/
-- Exposed so that the value of the lift holds by unfolding. It is not a theorem because the types
-- of its two sides agree only after unfolding the coefficient object `dualNumbers K K`.
@[expose] def InfinitesimalOperSystem.ofLift
    (M : EquivariantGroupoidLift ((artinianOperGroupoid K).obj (ArtinLocalAlg.dualNumbers K K))
      fun p ↦ MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)
        (relativeDiscreteCentralCharacterModules.{u}
          (dualNumberOperCharacter hΦ hΦs h p)).FullSubcategory)
    (hM : M.IsLinear K[ε])
    (ρ : ∀ {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q),
      M.transport f.hom ⋙ infinitesimalOperReduction hΦ hΦs h q ≅
        infinitesimalOperReduction hΦ hΦs h p)
    (hρ : ∀ {p q r : InfinitesimalOperGroupoid K K} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
      (hfg : f ≫ g = fg) (N : (relativeDiscreteCentralCharacterModules.{u}
        (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory),
      (infinitesimalOperReduction hΦ hΦs h r).map
          ((M.transportComp f.hom g.hom fg.hom (congrArg (·.hom) hfg)).hom.app N) ≫
            (ρ fg).hom.app N =
        (ρ g).hom.app ((M.transport f.hom).obj N) ≫ (ρ f).hom.app N) :
    InfinitesimalOperSystem hΦ hΦs h where
  lift := M.pullback (infinitesimalOperInclusion K)
  isLinear :=
    have := hM
    EquivariantGroupoidLift.isLinear_pullback K[ε] M (infinitesimalOperInclusion K)
  reduction := .ofPullback M (infinitesimalOperInclusion K) ρ hρ

/-- The isomorphisms of the reductions of `InfinitesimalOperSystem.ofLift` are the given ones. -/
@[simp]
theorem InfinitesimalOperSystem.ofLift_reduction_iso_hom_app
    (M : EquivariantGroupoidLift ((artinianOperGroupoid K).obj (ArtinLocalAlg.dualNumbers K K))
      fun p ↦ MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)
        (relativeDiscreteCentralCharacterModules.{u}
          (dualNumberOperCharacter hΦ hΦs h p)).FullSubcategory)
    (hM : M.IsLinear K[ε])
    (ρ : ∀ {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q),
      M.transport f.hom ⋙ infinitesimalOperReduction hΦ hΦs h q ≅
        infinitesimalOperReduction hΦ hΦs h p)
    (hρ : ∀ {p q r : InfinitesimalOperGroupoid K K} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
      (hfg : f ≫ g = fg) (N : (relativeDiscreteCentralCharacterModules.{u}
        (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory),
      (infinitesimalOperReduction hΦ hΦs h r).map
          ((M.transportComp f.hom g.hom fg.hom (congrArg (·.hom) hfg)).hom.app N) ≫
            (ρ fg).hom.app N =
        (ρ g).hom.app ((M.transport f.hom).obj N) ≫ (ρ f).hom.app N)
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (N : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    ((ofLift M hM ρ hρ).reduction.iso f).hom.app N = (ρ f).hom.app N :=
  EquivariantGroupoidLift.TransportCocone.ofPullback_iso_hom_app M (infinitesimalOperInclusion K)
    ρ hρ f N

/-- **The infinitesimal system of a relative lift over all Artinian coefficients.** Its lift is the
restriction of the value of the relative lift over `K[ε]` to the infinitesimal arrows. Its
isomorphisms of the reductions are the compatibility with base change along `K[ε] → K`, where the
infinitesimal arrows become identities. -/
-- Exposed as `InfinitesimalOperSystem.ofLift`.
@[expose] def ArtinianLift.infinitesimalSystem (L : ArtinianOperLift hΦ hΦs h) :
    InfinitesimalOperSystem hΦ hΦs h :=
  -- The underlying algebra of `dualNumbers K K` is `K[ε]` by definition, so the twisting actions of
  -- the relative lift over this coefficient object are those of the loops of `SL₂` with
  -- coefficients in `K[ε]`.
  .ofLift (L.val.twistLift (ArtinLocalAlg.dualNumbers K K))
    ((L.val.isLinear_twistLift_iff (ArtinLocalAlg.dualNumbers K K)
      ((ArtinLocalAlg.forget K K).obj (ArtinLocalAlg.dualNumbers K K))).2
        (L.isLinear.isLinear_lift (ArtinLocalAlg.dualNumbers K K)))
    (fun {p q} f ↦ L.val.twistTransportReductionIso (R := ArtinLocalAlg.dualNumbers K K)
      (p := p.obj) (p' := q.obj) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f))
    fun {p q r} f g fg hfg M ↦ L.val.twistTransportReductionIso_comp_hom_app
      (R := ArtinLocalAlg.dualNumbers K K)
      (f := ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers K K)) (p := p.obj) (p' := q.obj)
      (p'' := r.obj) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f) g.hom fg.hom
      (congrArg (·.hom) hfg) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom g)
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom g)
      (artinianOperGroupoid_map_toResidue_obj_eq_of_hom fg)
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom fg) M

/-- The isomorphisms of the reductions of the infinitesimal system of `L` are those of the value of
`L` over `K[ε]`. -/
theorem ArtinianLift.infinitesimalSystem_reduction_iso_hom_app (L : ArtinianOperLift hΦ hΦs h)
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (L.infinitesimalSystem.reduction.iso f).hom.app M =
      (L.val.twistTransportReductionIso (R := ArtinLocalAlg.dualNumbers K K)
        (p := p.obj) (p' := q.obj) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
          (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)).hom.app M :=
  (rfl)

/-- **The infinitesimal system of a lift over jets of order `n ≠ 0`**, as in
`TauCeti.CurrentAlgebra.ArtinianLift.infinitesimalSystem`: the dual numbers and the residue field
are among the coefficients of these jets. -/
-- Exposed as `InfinitesimalOperSystem.ofLift`.
@[expose] def JetLift.infinitesimalSystem {n : ℕ} [NeZero n] (L : JetOperLift hΦ hΦs h n) :
    InfinitesimalOperSystem hΦ hΦs h :=
  -- As for `ArtinianLift.infinitesimalSystem`.
  .ofLift (L.val.twistLiftPre (ArtinLocalAlg.jetDualNumbers K K n))
    (L.val.isLinear_twistLiftPre (hM := L.isLinear)
      (ArtinLocalAlg.jetDualNumbers K K n))
    (fun {p q} f ↦ L.val.twistTransportReductionIsoPre
      (ArtinLocalAlg.jetDualNumbersToResidue K K n) (p := p.obj) (p' := q.obj) rfl
        (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f))
    fun {p q r} f g fg hfg M ↦ L.val.twistTransportReductionIsoPre_comp_hom_app
      (ArtinLocalAlg.jetDualNumbersToResidue K K n) (p := p.obj) (p' := q.obj)
      (p'' := r.obj) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f) g.hom fg.hom
      (congrArg (·.hom) hfg) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom g)
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom g)
      (artinianOperGroupoid_map_toResidue_obj_eq_of_hom fg)
      (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom fg) M

/-- The isomorphisms of the reductions of the infinitesimal system of a lift `L` over jets are those
of the value of `L` over `K[ε]`. -/
theorem JetLift.infinitesimalSystem_reduction_iso_hom_app {n : ℕ} [NeZero n]
    (L : JetOperLift hΦ hΦs h n) {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (L.infinitesimalSystem.reduction.iso f).hom.app M =
      (L.val.twistTransportReductionIsoPre (ArtinLocalAlg.jetDualNumbersToResidue K K n)
        (p := p.obj) (p' := q.obj) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
          (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f)).hom.app M :=
  (rfl)

/-- A morphism of infinitesimal systems is a morphism of equivariant lifts which respects the
isomorphisms of the reductions modulo `ε`. -/
@[ext]
structure InfinitesimalOperSystem.Hom (S S' : InfinitesimalOperSystem hΦ hΦs h) where
  /-- The morphism of equivariant lifts. -/
  hom : S.lift.Hom S'.lift
  /-- The identification of the transport functors respects the isomorphisms of the reductions. -/
  map_hom_comp_iso {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (infinitesimalOperReduction hΦ hΦs h q).map ((hom.actionTransportIso f).hom.app M) ≫
      (S'.reduction.iso f).hom.app M = (S.reduction.iso f).hom.app M

/-- The morphism between the values over `K[ε]` of the restriction of `L` to jets and of `L`, pulled
back to the infinitesimal arrows. -/
private def toJetLiftInfinitesimalLiftHom (L : ArtinianOperLift hΦ hΦs h) (n : ℕ) [NeZero n] :
    (L.toJetLift n).infinitesimalSystem.lift.Hom L.infinitesimalSystem.lift :=
  (RelativeEquivariantLift.twistLiftPreHom (ArtinLocalAlg.maximalIdealPowEqBot K K (n + 1)) L.val
    (ArtinLocalAlg.jetDualNumbers K K n)).pullback (infinitesimalOperInclusion K)

private theorem toJetLiftInfinitesimalLiftHom_actionTransportIso_hom_app
    (L : ArtinianOperLift hΦ hΦs h) (n : ℕ) [NeZero n] {p q : InfinitesimalOperGroupoid K K}
    (f : p ⟶ q) (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    ((toJetLiftInfinitesimalLiftHom L n).actionTransportIso f).hom.app M = 𝟙 _ := by
  let φ := RelativeEquivariantLift.twistLiftPreHom
    (ArtinLocalAlg.maximalIdealPowEqBot K K (n + 1)) L.val (ArtinLocalAlg.jetDualNumbers K K n)
  let ψ : (L.toJetLift n).infinitesimalSystem.lift.Hom L.infinitesimalSystem.lift :=
    φ.pullback (infinitesimalOperInclusion K)
  -- The values over `jetDualNumbers K K n` and over `dualNumbers K K` are lifts of the same
  -- actions by definition only, so the equations are composed as terms.
  have h₁ : (ψ.actionTransportIso f).hom.app M = (φ.transportIso f.hom).hom.app M :=
    (congrArg (·.hom.app M) (ψ.actionTransportIso_eq_transportIso f)).trans
      (φ.pullback_transportIso_hom_app (infinitesimalOperInclusion K) f M)
  exact h₁.trans (RelativeEquivariantLift.twistLiftPreHom_transportIso_hom_app
    (ArtinLocalAlg.maximalIdealPowEqBot K K (n + 1)) L.val
    (ArtinLocalAlg.jetDualNumbers K K n) f.hom M)

/-- **The infinitesimal system of the restriction of `L` to jets is that of `L`**, by the canonical
morphism `TauCeti.RelativeEquivariantLift.twistLiftPreHom` between the values over `K[ε]`. -/
def ArtinianLift.toJetLiftInfinitesimalHom (L : ArtinianOperLift hΦ hΦs h) (n : ℕ) [NeZero n] :
    (L.toJetLift n).infinitesimalSystem.Hom L.infinitesimalSystem where
  hom := toJetLiftInfinitesimalLiftHom L n
  map_hom_comp_iso {p q} f M := by
    -- As above, the equations are composed as terms.
    have h₁ := (toJetLiftInfinitesimalLiftHom_actionTransportIso_hom_app L n f M).trans
      (RelativeEquivariantLift.twistLiftPreHom_transportIso_hom_app
        (ArtinLocalAlg.maximalIdealPowEqBot K K (n + 1)) L.val
        (ArtinLocalAlg.jetDualNumbers K K n) f.hom M).symm
    exact (congrArg (fun t ↦ (infinitesimalOperReduction hΦ hΦs h q).map t ≫ _) h₁).trans
      (RelativeEquivariantLift.map_twistLiftPreHom_transportIso_comp_reductionIso
        (ArtinLocalAlg.maximalIdealPowEqBot K K (n + 1)) L.val
        (ArtinLocalAlg.jetDualNumbersToResidue K K n)
        (p := p.obj) (p' := q.obj) rfl (artinianOperGroupoid_map_toResidue_obj_eq_of_hom f) f.hom
        (artinianOperGroupoid_map_toResidue_map_hom_comp_eqToHom f) M)

/-- **The identification of the infinitesimal systems of `L` and of its restriction to jets is the
identity on the transport functors**, which agree by definition. -/
@[simp]
theorem ArtinianLift.toJetLiftInfinitesimalHom_hom_actionTransportIso_hom_app
    (L : ArtinianOperLift hΦ hΦs h) (n : ℕ) [NeZero n] {p q : InfinitesimalOperGroupoid K K}
    (f : p ⟶ q) (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    ((L.toJetLiftInfinitesimalHom n).hom.actionTransportIso f).hom.app M = 𝟙 _ :=
  toJetLiftInfinitesimalLiftHom_actionTransportIso_hom_app L n f M

variable [Invertible (2 : K)]

/-- **First-order comparison data for an infinitesimal system `S`**: an isomorphism of equivariant
lifts from that of `S` to the coherent system `TauCeti.CurrentAlgebra.infinitesimalOperLift` of the
restrictions of scalars along `1 + ε D_f`. Every morphism of equivariant lifts is an equivalence, so
there is no further condition. -/
abbrev InfinitesimalOperSystem.Comparison (S : InfinitesimalOperSystem hΦ hΦs h) : Type _ :=
  S.lift.Hom (infinitesimalOperLift.{u} hΦ hΦs h)

namespace InfinitesimalOperSystem.Comparison

variable {S : InfinitesimalOperSystem hΦ hΦs h} (φ : S.Comparison)
  {p q r : InfinitesimalOperGroupoid K K} (f : p ⟶ q)

/-- **A first-order comparison identifies the transport of the system along an infinitesimal arrow
`f` with restriction of scalars along `1 + ε D_f`.** -/
def firstOrderTransportIso : S.lift.actionTransport f ≅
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
      (S.lift.actionTransportId p).hom.app M := by
  rw [firstOrderTransportIso_eq, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    infinitesimalOperLiftTransportIso_hom_app_comp_transportId]
  exact φ.actionTransportIso_hom_app_comp_actionTransportId p M

/-- **The identification of the transport functors is compatible with composition.** -/
@[reassoc]
theorem firstOrderTransportIso_transportComp_hom_app (g : q ⟶ r) (fg : p ⟶ r) (hfg : f ≫ g = fg)
    (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (S.lift.actionTransportComp f g fg hfg).hom.app M ≫
        (firstOrderTransportIso φ fg).hom.app M =
      (S.lift.actionTransport g).map ((firstOrderTransportIso φ f).hom.app M) ≫
        (firstOrderTransportIso φ g).hom.app
            (((infinitesimalOperCocycle hΦ hΦs h).transport.{u} f).functor.obj M) ≫
          ((infinitesimalOperCocycle hΦ hΦs h).transportComp f g fg hfg).hom.app M := by
  simp only [firstOrderTransportIso_eq, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp,
    Category.assoc]
  rw [φ.actionTransportIso_actionTransportComp_hom_app_assoc,
    infinitesimalOperLiftTransportIso_transportComp_hom_app]
  simp only [NatTrans.naturality_assoc]

/-- The identification of the transport functors given by the composite of a morphism `ψ` between
the equivariant lifts of two infinitesimal systems and of a comparison `φ` is the composite of those
of `ψ` and of `φ`. The morphism need not respect the isomorphisms of the reductions. -/
theorem firstOrderTransportIso_comp_hom_app {S' : InfinitesimalOperSystem hΦ hΦs h}
    (ψ : S'.lift.Hom S.lift) (M : (relativeDiscreteCentralCharacterModules.{u}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (firstOrderTransportIso (S := S') (ψ.comp φ) f).hom.app M =
      (ψ.actionTransportIso f).hom.app M ≫ (firstOrderTransportIso φ f).hom.app M := by
  simp only [firstOrderTransportIso_eq,
    EquivariantGroupoidLift.Hom.actionTransportIso_eq_transportIso]
  rw [EquivariantGroupoidLift.Hom.comp_transportIso]
  exact Category.assoc _ _ _

end InfinitesimalOperSystem.Comparison

end TauCeti.CurrentAlgebra
