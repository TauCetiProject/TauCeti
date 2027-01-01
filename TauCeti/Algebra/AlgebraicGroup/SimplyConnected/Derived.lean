/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.Derived.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Basic
import TauCeti.Algebra.AlgebraicGroup.Derived.Functoriality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Augmentation
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Affine groups with simply connected derived subgroup

Let `G` be an affine group of finite type over a field `k`, with derived subgroup `G_der`. This file
defines the property that `G_der` is semisimple and simply connected, meaning that every central
isogeny `H → G_der` with `H` semisimple is an isomorphism. For `G` reductive the derived subgroup is
always semisimple, so only the second half is a condition. It is the condition on the source of a
z-extension.

Two extreme cases are computed. In characteristic zero a semisimple group is its own derived
subgroup, so it has the property exactly when it is simply connected. The derived subgroup of a
commutative group, for example of a torus, is trivial, and the trivial group is simply connected:
the source of a central isogeny onto it is semisimple and commutative, hence trivial.

## Main definitions

* `TauCeti.derivedSimplyConnectedCommHopfAlgProperty`: the derived subgroup is semisimple and simply
  connected.

## Main results

* `TauCeti.derivedSimplyConnectedCommHopfAlgProperty_iff_of_reductive`: for a reductive group,
  semisimplicity of the derived subgroup is automatic.
* `TauCeti.derivedSimplyConnectedCommHopfAlgProperty_iff_of_derivedDefiningIdeal_eq_bot`: a
  semisimple group that is its own derived subgroup has the property exactly when it is simply
  connected.
* `TauCeti.derivedSimplyConnectedCommHopfAlgProperty_iff_of_semisimple`: in characteristic zero a
  semisimple group has the property exactly when it is simply connected.
* `TauCeti.derivedSimplyConnectedCommHopfAlgProperty_of_isCocomm`: commutative groups have the
  property.

## References

* R. E. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982),
  785–806, §1.
* J. S. Milne, *Algebraic Groups* (2017), §§6.d and 21.4.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- The property of an affine group of finite type over a field that its derived subgroup is
semisimple and simply connected. -/
def derivedSimplyConnectedCommHopfAlgProperty (k : Type u) [Field k] :
    ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k) := fun H ↦
  ∃ h : semisimpleCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.derivedDefiningIdeal H.obj)),
    simplyConnectedSemisimpleCommHopfAlgProperty k ⟨_, h⟩

/-- Unfolding lemma for `TauCeti.derivedSimplyConnectedCommHopfAlgProperty`. -/
theorem derivedSimplyConnectedCommHopfAlgProperty_iff {H : FiniteTypeCommHopfAlgCat.{u, u} k} :
    derivedSimplyConnectedCommHopfAlgProperty k H ↔
      ∃ h : semisimpleCommHopfAlgProperty k
          (FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.derivedDefiningIdeal H.obj)),
        simplyConnectedSemisimpleCommHopfAlgProperty k ⟨_, h⟩ :=
  .rfl

/-- For a reductive group the derived subgroup is semisimple, so the condition is that it is simply
connected. -/
theorem derivedSimplyConnectedCommHopfAlgProperty_iff_of_reductive
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : reductiveCommHopfAlgProperty k H) :
    derivedSimplyConnectedCommHopfAlgProperty k H ↔
      simplyConnectedSemisimpleCommHopfAlgProperty k ⟨_, hH.semisimple_derived⟩ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨_, h⟩⟩

/-- Having a simply connected derived subgroup is invariant under isomorphism. -/
instance (k : Type u) [Field k] :
    (derivedSimplyConnectedCommHopfAlgProperty k).IsClosedUnderIsomorphisms where
  of_iso {H K} e := fun ⟨h, hsc⟩ ↦ by
    let e' : FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.derivedDefiningIdeal H.obj) ≅
        FiniteTypeCommHopfAlgCat.quotient K (CommHopfAlgCat.derivedDefiningIdeal K.obj) :=
      ObjectProperty.isoMk _ (eqToIso (CommHopfAlgCat.derivedFunctor_obj H.obj).symm ≪≫
        CommHopfAlgCat.derivedFunctor.mapIso ((finiteTypeCommHopfAlgProperty k).ι.mapIso e) ≪≫
          eqToIso (CommHopfAlgCat.derivedFunctor_obj K.obj))
    have hK := (semisimpleCommHopfAlgProperty k).prop_of_iso e' h
    exact ⟨hK, (simplyConnectedSemisimpleCommHopfAlgProperty_iff_of_iso e' h hK).1 hsc⟩

/-- A semisimple group that is its own derived subgroup has simply connected derived subgroup
exactly when it is simply connected. -/
theorem derivedSimplyConnectedCommHopfAlgProperty_iff_of_derivedDefiningIdeal_eq_bot
    (H : SemisimpleCommHopfAlgCat.{u} k)
    (h : CommHopfAlgCat.derivedDefiningIdeal (R := k) H.obj.obj = ⊥) :
    derivedSimplyConnectedCommHopfAlgProperty k H.obj ↔
      simplyConnectedSemisimpleCommHopfAlgProperty k H := by
  rw [derivedSimplyConnectedCommHopfAlgProperty_iff_of_reductive H.property.reductive]
  refine simplyConnectedSemisimpleCommHopfAlgProperty_iff_of_iso
    (eqToIso ?_ ≪≫ FiniteTypeCommHopfAlgCat.quotientBotIso H.obj) _ _
  rw [h]

/-- **A semisimple group has simply connected derived subgroup exactly when it is simply
connected**, over a field of characteristic zero, because it is its own derived subgroup. -/
theorem derivedSimplyConnectedCommHopfAlgProperty_iff_of_semisimple [CharZero k]
    (H : SemisimpleCommHopfAlgCat.{u} k) :
    derivedSimplyConnectedCommHopfAlgProperty k H.obj ↔
      simplyConnectedSemisimpleCommHopfAlgProperty k H :=
  derivedSimplyConnectedCommHopfAlgProperty_iff_of_derivedDefiningIdeal_eq_bot H
    H.property.derivedDefiningIdeal_eq_bot

/-- A commutative group, for example a torus, has simply connected derived subgroup, because its
derived subgroup is trivial. -/
theorem derivedSimplyConnectedCommHopfAlgProperty_of_isCocomm
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) [Coalgebra.IsCocomm k H] :
    derivedSimplyConnectedCommHopfAlgProperty k H := by
  have hss : semisimpleCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.derivedDefiningIdeal H.obj)) := by
    rw [(CommHopfAlgCat.derivedDefiningIdeal_eq_augmentation_iff_isCocomm H).2 inferInstance]
    exact (semisimpleCommHopfAlgProperty k).prop_of_iso (HopfIdeal.quotientAugmentationIso H).symm
      (semisimpleCommHopfAlgProperty_trivial k)
  have : Coalgebra.IsCocomm k
      (FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.derivedDefiningIdeal H.obj)) :=
    Coalgebra.IsCocomm.of_surjective _ (CommHopfAlgCat.mkQuotient_surjective H.obj _)
  exact ⟨hss, simplyConnectedSemisimpleCommHopfAlgProperty_of_isCocomm ⟨_, hss⟩⟩

end TauCeti
