/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Approximation
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.Opposite

/-!
# Approximations in positive Ext orthogonals

If a self-orthogonal property resolves a coseparator in finitely many steps, left
approximations of objects in its positive left orthogonal are monic and have cokernel
in the same orthogonal. The dual construction gives epimorphisms in the right orthogonal
when the property coresolves a separator.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, §5.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Limits Opposite TauCeti

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {Q : ObjectProperty C}

/-- A left approximation of an object in the positive left orthogonal is monic if
a coseparator has a finite resolution by the approximating property. -/
theorem IsLeftApproximation.mono_of_positiveExtLeftOrthogonal {Y B : C} {i : Y ⟶ B}
    (hi : Q.IsLeftApproximation i) {G : C} (hG : IsCoseparator G) (hg : Q.hasFiniteResolution G)
    (hY : Q.positiveExtLeftOrthogonal.{w} Y) : Mono i := by
  have fac : ∀ g : Y ⟶ G, ∃ b : B ⟶ G, i ≫ b = g := by
    obtain ⟨_, h⟩ := hasFiniteResolution_iff.1 hg
    cases h with
    | zero _ h => exact hi.factors h
    | succ S _ hS h₂ h₁ =>
      intro g
      rw [← Q.positiveExtLeftOrthogonal_hasFiniteResolution] at hY
      have hK := hasFiniteResolutionOfLength.le_hasFiniteResolution _ h₁
      obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ Y hS (Ext.mk₀ g) rfl
        (extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 hY 0) hK _)
      obtain ⟨a, ha⟩ := hi.factors h₂ (Ext.addEquiv₀ x)
      refine ⟨a ≫ S.g, ?_⟩
      simpa [ext_addEquiv₀_comp_mk₀, ← ha] using congrArg Ext.addEquiv₀ hx
  refine ⟨fun a b hab ↦ hG.def a b fun g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := fac g
  rw [← Category.assoc, hab, Category.assoc]

/-- A covariantly finite self-orthogonal property resolving a coseparator gives
monomorphisms from its positive left orthogonal with cokernel in that orthogonal. -/
theorem IsCovariantlyFinite.exists_mono_of_positiveExtLeftOrthogonal
    (hfin : Q.IsCovariantlyFinite) (hQ : Q ≤ Q.positiveExtLeftOrthogonal.{w})
    {G : C} (hG : IsCoseparator G) (hg : Q.hasFiniteResolution G)
    {Y : C} (hY : Q.positiveExtLeftOrthogonal.{w} Y) :
    ∃ (B : C) (i : Y ⟶ B), Q B ∧ Mono i ∧ Q.positiveExtLeftOrthogonal.{w} (cokernel i) := by
  obtain ⟨B, i, hi⟩ := isCovariantlyFinite_iff.1 hfin Y
  have := hi.mono_of_positiveExtLeftOrthogonal hG hg hY
  refine ⟨B, i, hi.prop, this, positiveExtLeftOrthogonal_iff.2 fun n ↦
    extLeftOrthogonal_iff.2 fun Z hZ x ↦ ?_⟩
  have hS := cokernelSequence_shortExact i
  have hB := extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 (hQ B hi.prop) n) hZ
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Z x (hB _) (Nat.one_add n)
  cases n with
  | zero =>
    -- The first map is definitionally `i`. Factor through it with the sequence's
    -- own source and target so that `ha` matches the Ext composition below.
    have hi' : Q.IsLeftApproximation (ShortComplex.cokernelSequence i).f := hi
    obtain ⟨a, ha⟩ := hi'.factors hZ (Ext.addEquiv₀ y)
    have hcomp := hS.extClass_comp_assoc (Ext.mk₀ a) (h := Nat.one_add 0)
    rw [Ext.mk₀_comp_mk₀, ha, Ext.mk₀_addEquiv₀_apply] at hcomp
    exact hcomp
  | succ n =>
    rw [extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 hY n) hZ y]
    exact Ext.comp_zero _ _ _ _ _

/-- A contravariantly finite self-orthogonal property coresolving a separator gives
epimorphisms onto its positive right orthogonal with kernel in that orthogonal. -/
theorem IsContravariantlyFinite.exists_epi_of_positiveExtRightOrthogonal
    (hfin : Q.IsContravariantlyFinite) (hQ : Q ≤ Q.positiveExtRightOrthogonal.{w})
    {G : C} (hG : IsSeparator G) (hg : Q.op.hasFiniteResolution (op G))
    {Y : C} (hY : Q.positiveExtRightOrthogonal.{w} Y) :
    ∃ (B : C) (p : B ⟶ Y), Q B ∧ Epi p ∧ Q.positiveExtRightOrthogonal.{w} (kernel p) := by
  let := HasExt.standard Cᵒᵖ
  have hfin' : Q.op.IsCovariantlyFinite := by
    rw [isCovariantlyFinite_iff]
    intro M
    obtain ⟨B, p, hp⟩ := isContravariantlyFinite_iff.1 hfin M.unop
    refine ⟨op B, p.op, IsLeftApproximation.mk hp.prop fun X hX g ↦ ?_⟩
    obtain ⟨a, ha⟩ := hp.factors hX g.unop
    exact ⟨a.op, by simp [← op_comp, ha]⟩
  have hQ' : Q.op ≤ Q.op.positiveExtLeftOrthogonal.{max u v} :=
    fun X hX ↦ positiveExtLeftOrthogonal_op_iff.2 (hQ X.unop hX)
  obtain ⟨B, i, hB, hi, hK⟩ := hfin'.exists_mono_of_positiveExtLeftOrthogonal hQ'
    ((isCoseparator_op_iff G).2 hG) hg (positiveExtLeftOrthogonal_op_iff.2 hY)
  have hS := (cokernelSequence_shortExact i).unop
  refine ⟨B.unop, i.unop, hB, inferInstance, Q.positiveExtRightOrthogonal.prop_of_iso
    (hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)) ?_⟩
  exact positiveExtLeftOrthogonal_op_iff.1 hK

end CategoryTheory.ObjectProperty
