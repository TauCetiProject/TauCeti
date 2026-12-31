/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation

/-!
# Geometric normal-subgroup-freeness properties

This file packages the common construction behind the reductive and semisimple predicates. Given
an isomorphism-invariant property `P` of finite-type commutative Hopf algebras over an algebraic
closure, `geometricNormalSubgroupFreeCommHopfAlgProperty k P` says that the ambient group is
smooth and geometrically connected and that every connected normal closed subgroup satisfying
`P` is trivial.

The construction is invariant under isomorphism and can be established using an isomorphic
coordinate model of the geometric fibre. Its shared API also shows that, when the whole
geometric fibre satisfies `P`, its zero Hopf ideal is the augmentation ideal and its coordinate
algebra is bialgebra-equivalent to the algebraic closure via the counit.

## Main declarations

* `TauCeti.geometricNormalSubgroupFreeCommHopfAlgProperty`: the generic normal-subgroup-freeness
  property.
* `TauCeti.geometricNormalSubgroupFreeCommHopfAlgProperty_of_geometricFiber_iso`: establish the
  property using an isomorphic coordinate model of the geometric fibre.
* `TauCeti.geometricNormalSubgroupFreeCommHopfAlgProperty.of_algEquiv_base`: the trivial group has
  the property.
* `TauCeti.geometricNormalSubgroupFreeCommHopfAlgProperty.eq_augmentation`: candidate normal
  subgroups are trivial.
* `TauCeti.geometricNormalSubgroupFreeCommHopfAlgProperty.geometricFiberCounitBialgEquiv`: a
  geometric fibre satisfying the candidate property is trivial.

This is shared infrastructure for the definitions of reductive and semisimple groups.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

/-- The object property selecting smooth geometrically connected finite-type affine groups whose
connected normal geometric subgroups satisfying `P` are all trivial.

The candidate property `P` is imposed on the coordinate Hopf algebra of the subgroup, represented
contravariantly as a quotient by a normal Hopf ideal. -/
def geometricNormalSubgroupFreeCommHopfAlgProperty (k : Type u) [Field k]
    (P : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))) :
    ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k) :=
  fun H ↦
    Algebra.Smooth k H ∧
      geometricallyConnectedCommHopfAlgProperty k H.obj ∧
        ∀ I : HopfIdeal (AlgebraicClosure k)
            (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H),
          I.IsNormal →
            geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)
              (FiniteTypeCommHopfAlgCat.quotient
                (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) I).obj →
            P (FiniteTypeCommHopfAlgCat.quotient
              (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) I) →
            I = HopfIdeal.augmentation (AlgebraicClosure k)
              (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)

/-- Membership in the generic geometric normal-subgroup-freeness property. -/
@[simp]
theorem geometricNormalSubgroupFreeCommHopfAlgProperty_iff (k : Type u) [Field k]
    (P : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k)))
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    geometricNormalSubgroupFreeCommHopfAlgProperty k P H ↔
      Algebra.Smooth k H ∧
        geometricallyConnectedCommHopfAlgProperty k H.obj ∧
          ∀ I : HopfIdeal (AlgebraicClosure k)
              (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H),
            I.IsNormal →
              geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)
                (FiniteTypeCommHopfAlgCat.quotient
                  (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) I).obj →
              P (FiniteTypeCommHopfAlgCat.quotient
                (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) I) →
              I = HopfIdeal.augmentation (AlgebraicClosure k)
                (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) :=
  Iff.rfl

/-- Geometric normal-subgroup-freeness is invariant under isomorphism when the candidate subgroup
property is invariant under isomorphism. -/
instance (k : Type u) [Field k]
    (P : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k)))
    [P.IsClosedUnderIsomorphisms] :
    (geometricNormalSubgroupFreeCommHopfAlgProperty k P).IsClosedUnderIsomorphisms where
  of_iso {H K} e hH := by
    let e₀ := (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} k)
      (CommHopfAlgCat.{u} k)).mapIso e
    let Hbar := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
    let Kbar := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) K
    let ebar := (FiniteTypeCommHopfAlgCat.baseChangeFunctor
      (K := AlgebraicClosure k)).mapIso e
    let ebar₀ := (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))
      (CommHopfAlgCat.{u} (AlgebraicClosure k))).mapIso ebar
    let f : Hbar →ₐc[AlgebraicClosure k] Kbar := ebar₀.hom.hom
    have hfinjective : Function.Injective f :=
      (ConcreteCategory.bijective_of_isIso ebar₀.hom).1
    have hfsurjective : Function.Surjective f :=
      (ConcreteCategory.bijective_of_isIso ebar₀.hom).2
    refine ⟨(smoothCommHopfAlgProperty_iff K.obj).mp <|
        (smoothCommHopfAlgProperty k).prop_of_iso e₀
          ((smoothCommHopfAlgProperty_iff H.obj).mpr hH.1),
      (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e₀ hH.2.1, ?_⟩
    intro I hnormal hconnected hP
    let J := I.comapOfSurjective f hfsurjective
    have hnormalJ : J.IsNormal :=
      hnormal.comapOfSurjective_of_bijective f hfinjective hfsurjective
    let qIso : FiniteTypeCommHopfAlgCat.quotient Hbar J ≅
        FiniteTypeCommHopfAlgCat.quotient Kbar I :=
      FiniteTypeCommHopfAlgCat.quotientIsoOfIso ebar I
    let qIso₀ := (forget₂
      (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))
      (CommHopfAlgCat.{u} (AlgebraicClosure k))).mapIso qIso
    have hconnectedJ : geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.quotient Hbar J).obj :=
      (geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso
        qIso₀.symm hconnected
    have hPJ : P (FiniteTypeCommHopfAlgCat.quotient Hbar J) :=
      P.prop_of_iso qIso.symm hP
    have hJ := hH.2.2 J hnormalJ hconnectedJ hPJ
    rw [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff f hfsurjective,
      HopfIdeal.comapOfSurjective_augmentation]
    exact hJ

/-- Establish geometric normal-subgroup-freeness using an isomorphic coordinate model of the
geometric fibre and an isomorphism-invariant candidate property on commutative Hopf algebras. -/
theorem geometricNormalSubgroupFreeCommHopfAlgProperty_of_geometricFiber_iso
    (k : Type u) [Field k]
    (P : ObjectProperty (CommHopfAlgCat.{u} (AlgebraicClosure k)))
    [P.IsClosedUnderIsomorphisms]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (G : CommHopfAlgCat.{u} (AlgebraicClosure k))
    (hsmooth : Algebra.Smooth k H)
    (hconnected : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (e : (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj ≅ G)
    (htrivial : ∀ (I : HopfIdeal (AlgebraicClosure k) G), I.IsNormal →
      geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)
        (CommHopfAlgCat.quotient G I) →
      P (CommHopfAlgCat.quotient G I) →
      I = HopfIdeal.augmentation (AlgebraicClosure k) G) :
    geometricNormalSubgroupFreeCommHopfAlgProperty k
      (P.inverseImage (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))
        (CommHopfAlgCat.{u} (AlgebraicClosure k)))) H := by
  refine ⟨hsmooth, hconnected, ?_⟩
  intro I hI hconn hP
  let f : G →ₐc[AlgebraicClosure k]
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H :=
    (CommHopfAlgCat.ofIso e.symm).toBialgHom
  have hf : Function.Bijective f := ConcreteCategory.bijective_of_isIso e.inv
  let J := I.comapOfSurjective f hf.2
  let qIso := CommHopfAlgCat.quotientIsoOfIso e.symm I
  have hJ : J = HopfIdeal.augmentation (AlgebraicClosure k) G :=
    htrivial J (hI.comapOfSurjective_of_bijective f hf.1 hf.2)
      ((geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso
        qIso.symm hconn)
      (P.prop_of_iso qIso.symm hP)
  rw [← HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff f hf.2,
    HopfIdeal.comapOfSurjective_augmentation]
  exact hJ

namespace geometricNormalSubgroupFreeCommHopfAlgProperty

variable {k : Type u} [Field k]
  {P : ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))}
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- A group satisfying a geometric normal-subgroup-freeness property is smooth. -/
theorem smooth (hH : geometricNormalSubgroupFreeCommHopfAlgProperty k P H) :
    Algebra.Smooth k H :=
  hH.1

/-- A group satisfying a geometric normal-subgroup-freeness property is geometrically connected. -/
theorem geometricallyConnected (hH : geometricNormalSubgroupFreeCommHopfAlgProperty k P H) :
    geometricallyConnectedCommHopfAlgProperty k H.obj :=
  hH.2.1

/-- The trivial group has every geometric normal-subgroup-freeness property. -/
theorem of_algEquiv_base (e : H ≃ₐ[k] k) :
    geometricNormalSubgroupFreeCommHopfAlgProperty k P H := by
  rw [geometricNormalSubgroupFreeCommHopfAlgProperty_iff]
  refine ⟨?_, (geometricallyConnectedCommHopfAlgProperty_iff k H.obj).2 fun K _ _ ↦ ?_,
    fun I _ _ _ ↦ HopfIdeal.ext fun x ↦ ?_⟩
  · let _ : Algebra.Smooth k k := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv e.symm
  · let eK := (Algebra.TensorProduct.congr e AlgEquiv.refl).trans (Algebra.TensorProduct.lid k K)
    exact (PrimeSpectrum.homeomorphOfRingEquiv eK.toRingEquiv).connectedSpace_iff.mpr inferInstance
  · rw [HopfIdeal.mem_augmentation]
    refine ⟨fun hx ↦ I.counit_eq_zero hx, fun hx ↦ ?_⟩
    let eK := (Algebra.TensorProduct.congr (AlgEquiv.refl (R := AlgebraicClosure k)
      (A₁ := AlgebraicClosure k)) e).trans
      (Algebra.TensorProduct.rid k (AlgebraicClosure k) (AlgebraicClosure k))
    obtain ⟨c, rfl⟩ : ∃ c, algebraMap (AlgebraicClosure k) _ c = x :=
      ⟨eK x, eK.injective (eK.commutes _)⟩
    rw [Bialgebra.counit_algebraMap] at hx
    rw [hx, map_zero]
    exact zero_mem I

/-- Every connected normal closed subgroup of the geometric fibre satisfying `P` is trivial. -/
theorem eq_augmentation (hH : geometricNormalSubgroupFreeCommHopfAlgProperty k P H)
    (I : HopfIdeal (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H))
    (hI : I.IsNormal)
    (hconnected : geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) I).obj)
    (hP : P (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) I)) :
    I = HopfIdeal.augmentation (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) :=
  hH.2.2 I hI hconnected hP

/-- If the whole geometric fibre satisfies `P`, its zero Hopf ideal is the augmentation ideal. -/
theorem bot_eq_augmentation [P.IsClosedUnderIsomorphisms]
    (hH : geometricNormalSubgroupFreeCommHopfAlgProperty k P H)
    (hP : P (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)) :
    (⊥ : HopfIdeal (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)) =
        HopfIdeal.augmentation (AlgebraicClosure k)
          (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) := by
  let Hbar := FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
  let qIso := FiniteTypeCommHopfAlgCat.quotientBotIso Hbar
  let qIso₀ := (forget₂
    (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))
    (CommHopfAlgCat.{u} (AlgebraicClosure k))).mapIso qIso
  apply hH.eq_augmentation (I := (⊥ : HopfIdeal (AlgebraicClosure k) Hbar))
  · exact HopfIdeal.isNormal_bot
  · exact (geometricallyConnectedCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso
      qIso₀.symm
      (geometricallyConnectedCommHopfAlgProperty.baseChange k (AlgebraicClosure k) H.obj
        hH.geometricallyConnected)
  · exact P.prop_of_iso qIso.symm hP

/-- If the whole geometric fibre satisfies `P`, its coordinate algebra is bialgebra-equivalent
to the algebraic closure via the counit. -/
noncomputable def geometricFiberCounitBialgEquiv [P.IsClosedUnderIsomorphisms]
    (hH : geometricNormalSubgroupFreeCommHopfAlgProperty k P H)
    (hP : P (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)) :
    FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H
        ≃ₐc[AlgebraicClosure k] AlgebraicClosure k :=
  HopfIdeal.counitBialgEquivOfAugmentationEqBot
    (hH.bot_eq_augmentation hP).symm

/-- The generic trivial-geometric-fibre equivalence is the counit. -/
@[simp]
theorem geometricFiberCounitBialgEquiv_apply [P.IsClosedUnderIsomorphisms]
    (hH : geometricNormalSubgroupFreeCommHopfAlgProperty k P H)
    (hP : P (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H))
    (x : FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) :
    hH.geometricFiberCounitBialgEquiv hP x =
      Bialgebra.counitBialgHom (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) x := by
  rw [geometricFiberCounitBialgEquiv]
  exact HopfIdeal.counitBialgEquivOfAugmentationEqBot_apply _ _

/-- The inverse of the generic trivial-geometric-fibre equivalence is the structure map. -/
@[simp]
theorem geometricFiberCounitBialgEquiv_symm_apply [P.IsClosedUnderIsomorphisms]
    (hH : geometricNormalSubgroupFreeCommHopfAlgProperty k P H)
    (hP : P (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H))
    (r : AlgebraicClosure k) :
    (hH.geometricFiberCounitBialgEquiv hP).symm r =
      algebraMap (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) r := by
  rw [geometricFiberCounitBialgEquiv]
  exact HopfIdeal.counitBialgEquivOfAugmentationEqBot_symm_apply _ _

end geometricNormalSubgroupFreeCommHopfAlgProperty

end

end TauCeti
