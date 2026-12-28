/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Isomonodromy
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Lift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.SlTwo

/-!
# The critical categorical-lift conjecture for `SL₂`

Let `K` be a field of characteristic zero and let `Û` be the completed enveloping algebra of the
residue central extension of `sl₂⸨t⸩` at the critical level. A `PGL₂`-oper on the punctured disc, in
canonical form `d + [[0, q], [1, 0]] dt` with `q ∈ K⸨t⸩`, gives a character `χ_q` of the center of
`Û` and the category `C(q)` of discrete `Û`-modules with central character `χ_q`, the critical fiber
`TauCeti.CurrentAlgebra.slTwoCriticalModules`. The group `SL₂(K⸨t⸩)` acts on `C(q)`.

Different opers can have isomorphic underlying connections, and the critical fibers of different
opers have only zero modules in common. Frenkel and Gaitsgory propose that `C(q)`, as a category
with an action of `SL₂(K⸨t⸩)`, nevertheless depends only on the connection. This file states their
conjecture in a coherent form, and derives consequences from it. The conjecture is neither proved
nor assumed.

The parameters are the objects of the isomonodromy groupoid of opers
(`TauCeti.ProjectiveGeneralLinear.OperTangentIsomonodromyGroupoid`): an arrow `q ⟶ q'` is any gauge
transformation in `PGL₂(K⸨t⸩)` between the connections, which need not preserve the oper structure.
A critical lift (`TauCeti.CurrentAlgebra.SlTwoCriticalLift`) gives a `K`-linear functor
`C(q) ⥤ C(q')`, equivariant for `SL₂(K⸨t⸩)`, for each such arrow, compatibly with composition up to
coherent isomorphisms. The conjecture (`TauCeti.CurrentAlgebra.SlTwoCategoricalLiftConjecture`) is
that a critical lift exists. The case considered by Frenkel and Gaitsgory is `K = ℂ`.

## Main definitions

* `TauCeti.CurrentAlgebra.SlTwoCriticalLift`: the type of critical lifts.
* `TauCeti.CurrentAlgebra.SlTwoCategoricalLiftConjecture`: the conjecture that this type is
  nonempty.
* `TauCeti.CurrentAlgebra.SlTwoCriticalLift.regularOperAction`: for an oper without a pole, the
  action of `PGL₂(K)` on `C(q)`, commuting with `SL₂(K⸨t⸩)`, which a critical lift gives.
* `TauCeti.CurrentAlgebra.SlTwoCriticalLift.descent`: the family of categories over the groupoid of
  all connections given by a critical lift, and
  `TauCeti.CurrentAlgebra.SlTwoCriticalLift.descentFiberEquivalence`, its fibers.

## Main results

* `TauCeti.CurrentAlgebra.SlTwoCategoricalLiftConjecture.exists_equivalence`: the conjecture
  implies that opers with isomorphic connections have equivalent critical fibers, by a linear
  equivariant equivalence.
* `TauCeti.CurrentAlgebra.SlTwoCategoricalLiftConjecture.exists_equivalence_ofPowerSeries`: in
  particular this holds for any two opers without a pole.
* `TauCeti.CurrentAlgebra.slTwoCategoricalLiftConjecture_iff`: the conjecture in terms of families
  over the groupoid of all connections.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §10.1, Conjecture 10.1.2, for the equivalences between critical fibers, and §10.3, Conjecture
  10.3.10, for their coherence and the action of the automorphism group at opers without a pole.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §0.5.
-/

public section

noncomputable section

universe v

open CategoryTheory Bicategory Derivation Matrix MonoidalCategory
open LieAlgebra.SpecialLinear (sl)
open TauCeti.ProjectiveGeneralLinear
open scoped LaurentSeries MatrixGroups ModuleCat.Algebra PowerSeries Pseudofunctor.StrongTrans

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops used for the isomonodromy groupoid of opers.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {K : Type*} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K (sl (Fin 2) K)}
  {hΦ : Φ.lieInvariant (sl (Fin 2) K)} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K (sl (Fin 2) K))

-- The derivation `d/dt`, the isomonodromy groupoid of opers in canonical form on the punctured
-- disc, and its objects as Laurent series.
local notation "∂ₜ" => relativeLaurentSeriesDerivation K K
local notation "Op" => OperTangentIsomonodromyGroupoid (relativeLaurentSeriesDerivation K K)
local notation "oper" =>
  IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation K K) (operTangent K)

/-! ### The conjecture -/

/-- **Critical lifts for `SL₂`**: the coherent systems of `K`-linear functors `C(q) ⥤ C(q')`,
equivariant for `SL₂(K⸨t⸩)`, for all isomorphisms between the connections underlying the
`PGL₂`-opers with coordinates `q` and `q'`. -/
abbrev SlTwoCriticalLift :=
  ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs
    a).DiscreteCentralCharacterLift.{v}
      (fun p : Op ↦ slTwoCentralCharacter h ((oper).symm p))
      ((matrixLoopMaurerCartanAction hΦ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
      fun _ ↦ comp_centerCongr_matrixLoopMaurerCartanAction_symm _

/-- **The critical categorical-lift conjecture for `SL₂`**: a critical lift exists. -/
def SlTwoCategoricalLiftConjecture : Prop :=
  Nonempty (SlTwoCriticalLift.{v} (hΦ := hΦ) (hΦs := hΦs) h)

theorem slTwoCategoricalLiftConjecture_def :
    SlTwoCategoricalLiftConjecture.{v} (hΦ := hΦ) (hΦs := hΦs) h ↔
      Nonempty (SlTwoCriticalLift.{v} (hΦ := hΦ) (hΦs := hΦs) h) :=
  Iff.rfl

namespace SlTwoCriticalLift

variable {h} (L : SlTwoCriticalLift.{v} (hΦ := hΦ) (hΦs := hΦs) h)

/-! ### Opers without a pole -/

/-- **The action of `PGL₂(K)` at an oper without a pole.** The automorphism group of the oper with
coordinate `q ∈ K⟦t⟧` in the isomonodromy groupoid is isomorphic to `PGL₂(K)`
(`TauCeti.ProjectiveGeneralLinear.nonempty_mulEquiv_aut_ofPowerSeries`). For an isomorphism `e` of
these groups, a critical lift makes `PGL₂(K)` act on the critical fiber at `q` by functors which
commute with the action of `SL₂(K⸨t⸩)`, up to coherent isomorphisms. -/
-- Exposed so that the functor by which an element acts has the type of a transport functor of `L`,
-- as the statement of `regularOperAction_map_app_toFunctor` requires.
@[expose] def regularOperAction (q : K⟦X⟧)
    (e : WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K) ≃* Aut (oper (q : K⸨X⸩))) :
    LocallyDiscrete (SingleObj (WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K))) ⥤ᵖ
      (LocallyDiscrete (SingleObj SL(2, K⸨X⸩)) ⥤ᵖ Cat) :=
  L.actionOfHom (Aut.toEnd.comp e.toMonoidHom)

/-- The group `PGL₂(K)` acts on the critical fiber at `q` with its action of `SL₂(K⸨t⸩)`. -/
@[simp]
theorem regularOperAction_obj (q : K⟦X⟧)
    (e : WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K) ≃* Aut (oper (q : K⸨X⸩)))
    (x : LocallyDiscrete (SingleObj (WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K)))) :
    (L.regularOperAction q e).obj x =
      slTwoCriticalPseudofunctor.{v} (hΦ := hΦ) (hΦs := hΦs) h q :=
  (L.actionOfHom_obj (Aut.toEnd.comp e.toMonoidHom) x).trans
    (congrArg (slTwoCriticalPseudofunctor.{v} h) ((oper).symm_apply_apply (q : K⸨X⸩)))

/-- An element of `PGL₂(K)` acts by transport along the corresponding automorphism of the oper. -/
@[simp]
theorem regularOperAction_map_app_toFunctor (q : K⟦X⟧)
    (e : WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K) ≃* Aut (oper (q : K⸨X⸩)))
    {x y : LocallyDiscrete (SingleObj (WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K)))}
    (g : x ⟶ y) (b : LocallyDiscrete (SingleObj SL(2, K⸨X⸩))) :
    (((L.regularOperAction q e).map g).app b).toFunctor = L.transport (e g.as).asIso.hom :=
  -- By definition `L.regularOperAction q e` is `L.actionOfHom (Aut.toEnd.comp e.toMonoidHom)`.
  L.actionOfHom_map_app_toFunctor (Aut.toEnd.comp e.toMonoidHom) g b

/-- The unit comparison of the action of `PGL₂(K)` is the identity isomorphism of transport, after
identifying the automorphism `e 1` with the identity. -/
@[simp]
theorem regularOperAction_mapId_hom_as_app_toNatTrans_app (q : K⟦X⟧)
    (e : WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K) ≃* Aut (oper (q : K⸨X⸩)))
    (x : LocallyDiscrete (SingleObj (WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K))))
    (b : LocallyDiscrete (SingleObj SL(2, K⸨X⸩)))
    (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h
      ((oper).symm (oper (q : K⸨X⸩)))).FullSubcategory) :
    (((L.regularOperAction q e).mapId x).hom.as.app b).toNatTrans.app M =
      eqToHom (congrArg (fun f : Aut (oper (q : K⸨X⸩)) ↦ (L.transport f.asIso.hom).obj M)
          e.map_one) ≫
        (L.transportId _).hom.app M :=
  -- By definition `L.regularOperAction q e` is `L.actionOfHom (Aut.toEnd.comp e.toMonoidHom)`.
  L.actionOfHom_mapId_hom_as_app_toNatTrans_app (Aut.toEnd.comp e.toMonoidHom) x b M

/-- The inverse of the unit comparison of the action of `PGL₂(K)` is the inverse of the identity
isomorphism of transport, after identifying the identity with the automorphism `e 1`. -/
@[simp]
theorem regularOperAction_mapId_inv_as_app_toNatTrans_app (q : K⟦X⟧)
    (e : WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K) ≃* Aut (oper (q : K⸨X⸩)))
    (x : LocallyDiscrete (SingleObj (WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K))))
    (b : LocallyDiscrete (SingleObj SL(2, K⸨X⸩)))
    (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h
      ((oper).symm (oper (q : K⸨X⸩)))).FullSubcategory) :
    (((L.regularOperAction q e).mapId x).inv.as.app b).toNatTrans.app M =
      (L.transportId _).inv.app M ≫
        eqToHom (congrArg (fun f : Aut (oper (q : K⸨X⸩)) ↦ (L.transport f.asIso.hom).obj M)
          e.map_one.symm) :=
  -- By definition `L.regularOperAction q e` is `L.actionOfHom (Aut.toEnd.comp e.toMonoidHom)`.
  L.actionOfHom_mapId_inv_as_app_toNatTrans_app (Aut.toEnd.comp e.toMonoidHom) x b M

/-- The composition comparison of the action of `PGL₂(K)` at `g ≫ g'`, which is the product
`g' * g`, is the inverse of the composition isomorphism of transport. -/
@[simp]
theorem regularOperAction_mapComp_hom_as_app_toNatTrans_app (q : K⟦X⟧)
    (e : WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K) ≃* Aut (oper (q : K⸨X⸩)))
    {x y z : LocallyDiscrete (SingleObj (WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K)))}
    (g : x ⟶ y) (g' : y ⟶ z)
    (b : LocallyDiscrete (SingleObj SL(2, K⸨X⸩)))
    (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h
      ((oper).symm (oper (q : K⸨X⸩)))).FullSubcategory) :
    (((L.regularOperAction q e).mapComp g g').hom.as.app b).toNatTrans.app M =
      (L.transportComp (e g.as).asIso.hom (e g'.as).asIso.hom (e (g ≫ g').as).asIso.hom
        (congrArg (fun f ↦ f.asIso.hom) (e.map_mul g'.as g.as)).symm).inv.app M :=
  -- By definition `L.regularOperAction q e` is `L.actionOfHom (Aut.toEnd.comp e.toMonoidHom)`.
  L.actionOfHom_mapComp_hom_as_app_toNatTrans_app (Aut.toEnd.comp e.toMonoidHom) g g' b M

/-- The inverse of the composition comparison of the action of `PGL₂(K)` at `g ≫ g'`, which is the
product `g' * g`, is the composition isomorphism of transport. -/
@[simp]
theorem regularOperAction_mapComp_inv_as_app_toNatTrans_app (q : K⟦X⟧)
    (e : WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K) ≃* Aut (oper (q : K⸨X⸩)))
    {x y z : LocallyDiscrete (SingleObj (WithConv (coordinateHopfAlgebra 2 K →ₐ[K] K)))}
    (g : x ⟶ y) (g' : y ⟶ z)
    (b : LocallyDiscrete (SingleObj SL(2, K⸨X⸩)))
    (M : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h
      ((oper).symm (oper (q : K⸨X⸩)))).FullSubcategory) :
    (((L.regularOperAction q e).mapComp g g').inv.as.app b).toNatTrans.app M =
      (L.transportComp (e g.as).asIso.hom (e g'.as).asIso.hom (e (g ≫ g').as).asIso.hom
        (congrArg (fun f ↦ f.asIso.hom) (e.map_mul g'.as g.as)).symm).hom.app M :=
  -- By definition `L.regularOperAction q e` is `L.actionOfHom (Aut.toEnd.comp e.toMonoidHom)`.
  L.actionOfHom_mapComp_inv_as_app_toNatTrans_app (Aut.toEnd.comp e.toMonoidHom) g g' b M

end SlTwoCriticalLift

namespace SlTwoCategoricalLiftConjecture

variable {h} (hc : SlTwoCategoricalLiftConjecture.{v} (hΦ := hΦ) (hΦs := hΦs) h)

include hc

/-- **The critical fiber depends only on the connection**, if the critical categorical-lift
conjecture holds: opers with isomorphic connections have equivalent critical fibers, by a `K`-linear
equivalence that is equivariant for `SL₂(K⸨t⸩)`. -/
theorem exists_equivalence {q q' : K⸨X⸩}
    (hq : ∃ g, (∂ₜ).pointGauge g (operTangent K q) = operTangent K q') :
    letI := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q
    letI := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q'
    ∃ E : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory ≌
        (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q').FullSubcategory,
      E.functor.Linear K ∧ Nonempty (E.functor.LeftLinear (Discrete SL(2, K⸨X⸩))) := by
  obtain ⟨L⟩ := (slTwoCategoricalLiftConjecture_def h).1 hc
  obtain ⟨g⟩ := IsomonodromyGroupoid.isIsomorphic_objEquiv_iff.2 hq
  obtain ⟨p, rfl⟩ := (oper).symm.surjective q
  obtain ⟨p', rfl⟩ := (oper).symm.surjective q'
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at g
  exact L.exists_equivalence g

/-- **Any two opers without a pole have equivalent critical fibers**, if the critical
categorical-lift conjecture holds, by a `K`-linear equivalence that is equivariant for
`SL₂(K⸨t⸩)`. -/
theorem exists_equivalence_ofPowerSeries (q q' : K⟦X⟧) :
    letI := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q
    letI := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q'
    ∃ E : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q).FullSubcategory ≌
        (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h q').FullSubcategory,
      E.functor.Linear K ∧ Nonempty (E.functor.LeftLinear (Discrete SL(2, K⸨X⸩))) :=
  hc.exists_equivalence
    (IsomonodromyGroupoid.isIsomorphic_objEquiv_iff.1 (isIsomorphic_objEquiv_ofPowerSeries q q'))

end SlTwoCategoricalLiftConjecture

/-! ### Descent to connections -/

section Descent

local notation "Loc" =>
  GaugeGroupoid (relativeLaurentSeriesDerivation K K) (coordinateHopfAlgebra 2 K)

/-- **Critical lifts over the groupoid of connections**: the coherent systems as in
`TauCeti.CurrentAlgebra.SlTwoCriticalLift`, but over the gauge groupoid of all connections on the
trivial `PGL₂`-torsor over the punctured disc. The category at a connection is the critical fiber at
the oper which the quasi-inverse of
`TauCeti.ProjectiveGeneralLinear.laurentOperGaugeEquivalence` chooses for it. -/
abbrev SlTwoConnectionLift :=
  ((matrixLoopMaurerCartanAction hΦ).completedEnvelopingAut hΦ hΦs
    a).DiscreteCentralCharacterLift.{v}
      (fun d : Loc ↦ slTwoCentralCharacter h
        ((oper).symm ((laurentOperGaugeEquivalence K K).inverse.obj d)))
      ((matrixLoopMaurerCartanAction hΦ).continuous_completedEnvelopingAut_symm hΦ hΦs a)
      fun _ ↦ comp_centerCongr_matrixLoopMaurerCartanAction_symm _

namespace SlTwoCriticalLift

variable {h} (L : SlTwoCriticalLift.{v} (hΦ := hΦ) (hΦs := hΦs) h)

/-- **The descent of a critical lift to connections.** Every connection on the trivial
`PGL₂`-torsor over the punctured disc is isomorphic to that of an oper, so a critical lift gives a
coherent family of `K`-linear categories with an action of `SL₂(K⸨t⸩)` over the gauge groupoid of
all connections. -/
abbrev descent : SlTwoConnectionLift.{v} (hΦ := hΦ) (hΦs := hΦs) h :=
  L.pullback (laurentOperGaugeEquivalence K K).inverse

/-- **The fibers of the descent.** An isomorphism from the connection of an oper `p` to the
connection `d` identifies the category of the descent at `d` with the critical fiber at `p`. -/
def descentFiberEquivalence {p : Op} {d : Loc}
    (g : (laurentOperGaugeEquivalence K K).functor.obj p ≅ d) :
    (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h
        ((oper).symm ((laurentOperGaugeEquivalence K K).inverse.obj d))).FullSubcategory ≌
      (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h ((oper).symm p)).FullSubcategory :=
  L.transportEquivalence ((laurentOperGaugeEquivalence K K).inverse.mapIso g.symm ≪≫
    ((laurentOperGaugeEquivalence K K).unitIso.app p).symm)

/-- The functor from the category of the descent at `d` to the critical fiber at `p` is a transport
functor of `L`. So it is `K`-linear and equivariant for `SL₂(K⸨t⸩)`. -/
@[simp]
theorem descentFiberEquivalence_functor {p : Op} {d : Loc}
    (g : (laurentOperGaugeEquivalence K K).functor.obj p ≅ d) :
    (L.descentFiberEquivalence g).functor =
      L.transport ((laurentOperGaugeEquivalence K K).inverse.map g.inv ≫
        (laurentOperGaugeEquivalence K K).unitInv.app p) :=
  (rfl)

/-- The inverse functor, from the critical fiber at `p` to the category of the descent at `d`, is a
transport functor of `L`. -/
@[simp]
theorem descentFiberEquivalence_inverse {p : Op} {d : Loc}
    (g : (laurentOperGaugeEquivalence K K).functor.obj p ≅ d) :
    (L.descentFiberEquivalence g).inverse =
      L.transport ((laurentOperGaugeEquivalence K K).unit.app p ≫
        (laurentOperGaugeEquivalence K K).inverse.map g.hom) :=
  (rfl)

end SlTwoCriticalLift

/-- **The critical categorical-lift conjecture over the groupoid of connections**: a critical lift
exists exactly when there is a coherent family of critical fibers over the gauge groupoid of all
connections, whose category at the connection of an oper `p` is equivalent to the critical fiber at
`p`, by a `K`-linear equivalence that is equivariant for `SL₂(K⸨t⸩)`. -/
theorem slTwoCategoricalLiftConjecture_iff :
    letI (q : K⸨X⸩) := slTwoCriticalMonoidalLeftAction.{v} (hΦ := hΦ) (hΦs := hΦs) h q
    SlTwoCategoricalLiftConjecture.{v} (hΦ := hΦ) (hΦs := hΦs) h ↔
      Nonempty (SlTwoConnectionLift.{v} (hΦ := hΦ) (hΦs := hΦs) h) ∧
        ∀ p : Op, ∃ E : (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h ((oper).symm
            ((laurentOperGaugeEquivalence K K).inverse.obj
              ((laurentOperGaugeEquivalence K K).functor.obj p)))).FullSubcategory ≌
            (slTwoCriticalModules.{v} (hΦ := hΦ) (hΦs := hΦs) h ((oper).symm p)).FullSubcategory,
          E.functor.Linear K ∧ Nonempty (E.functor.LeftLinear (Discrete SL(2, K⸨X⸩))) :=
  (slTwoCategoricalLiftConjecture_def h).trans
    (MonoidHom.nonempty_discreteCentralCharacterLift_iff _ _ _ _ (laurentOperGaugeEquivalence K K))

end Descent

end TauCeti.CurrentAlgebra
