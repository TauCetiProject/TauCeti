/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Module.Quotient
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Kernels and images of weak-module morphisms

The range-stability proof adapts ZhuVermaAnArchHoleG.rangeSub in Popov and
Rastelli's Lean_VOA at faedf8eb9e3fe275d3ac09e645aac694e496e965. The kernel
argument is the mode-stable kernel construction used in AdmissibleGradedComplement.
Canonical submodules, native weak actions and existing restriction/quotient APIs
are retained. No ordinary, admissible or conformal structure is assumed here.
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms.WeakModule.Hom

variable {R V M N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {A : FormalVertexAxioms R V} {B : A.WeakModule M} {C : A.WeakModule N}

open scoped VertexOperator

/-- The kernel of a weak-module morphism is stable under every state mode. -/
theorem isStable_ker (f : Hom B C) : B.IsStable (LinearMap.ker f.toLinearMap) := by
  rw [B.isStable_iff]
  intro a n x hx
  rw [LinearMap.mem_ker] at hx ⊢
  change f (((B.field a)[[n]]) x) = 0
  rw [f.map_ncoeff_field_apply, show f x = 0 from hx, map_zero]

/-- The range of a weak-module morphism is stable under every state mode. -/
theorem isStable_range (f : Hom B C) : C.IsStable (LinearMap.range f.toLinearMap) := by
  rw [C.isStable_iff]
  intro a n x hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨((B.field a)[[n]]) y, f.map_ncoeff_field_apply a n y⟩

/-- A weak-module morphism factors through its actual image with restricted fields. -/
def rangeRestrict (f : Hom B C) :
    Hom B (C.restrict (LinearMap.range f.toLinearMap) f.isStable_range) where
  toLinearMap := f.toLinearMap.rangeRestrict
  map_ncoeff_field_apply' a n x := by
    apply Subtype.ext
    rw [coe_ncoeff_restrict_apply]
    exact f.map_ncoeff_field_apply a n x

/-- Image factorization uses the canonical linear range restriction. -/
@[simp]
theorem toLinearMap_rangeRestrict (f : Hom B C) :
    f.rangeRestrict.toLinearMap = f.toLinearMap.rangeRestrict := (rfl)

/-- The canonical first-isomorphism linear map is a weak-module morphism. -/
def quotientKerToRange (f : Hom B C) :
    Hom (B.quotient (LinearMap.ker f.toLinearMap) f.isStable_ker)
      (C.restrict (LinearMap.range f.toLinearMap) f.isStable_range) where
  toLinearMap := f.toLinearMap.quotKerEquivRange.toLinearMap
  map_ncoeff_field_apply' a n q := by
    obtain ⟨x, rfl⟩ := (LinearMap.ker f.toLinearMap).mkQ_surjective q
    apply Subtype.ext
    simp only [Submodule.mkQ_apply, quotient_field_apply,
      VertexOperator.ncoeff_quotient_mk_apply, coe_ncoeff_restrict_apply]
    exact f.map_ncoeff_field_apply a n x

/-- Kernel descent uses Mathlib's canonical quotient-kernel/range linear equivalence. -/
@[simp]
theorem toLinearMap_quotientKerToRange (f : Hom B C) :
    f.quotientKerToRange.toLinearMap = f.toLinearMap.quotKerEquivRange.toLinearMap := (rfl)

/-- The inverse canonical first-isomorphism linear map preserves every state mode. -/
def rangeToQuotientKer (f : Hom B C) :
    Hom (C.restrict (LinearMap.range f.toLinearMap) f.isStable_range)
      (B.quotient (LinearMap.ker f.toLinearMap) f.isStable_ker) where
  toLinearMap := f.toLinearMap.quotKerEquivRange.symm.toLinearMap
  map_ncoeff_field_apply' a n y := by
    let e := f.toLinearMap.quotKerEquivRange
    change e.symm
        ((((C.restrict (LinearMap.range f.toLinearMap) f.isStable_range).field a)[[n]]) y) =
      (((B.quotient (LinearMap.ker f.toLinearMap) f.isStable_ker).field a)[[n]]) (e.symm y)
    apply e.injective
    rw [e.apply_symm_apply]
    have h := (f.quotientKerToRange.map_ncoeff_field_apply a n (e.symm y)).symm
    simp only [← Hom.coe_toLinearMap, toLinearMap_quotientKerToRange] at h
    change (((C.restrict (LinearMap.range f.toLinearMap) f.isStable_range).field a)[[n]])
        (e (e.symm y)) =
      e ((((B.quotient (LinearMap.ker f.toLinearMap) f.isStable_ker).field a)[[n]])
        (e.symm y)) at h
    simpa only [LinearEquiv.apply_symm_apply] using h

/-- Image-to-kernel-quotient transport uses the inverse canonical linear equivalence. -/
@[simp]
theorem toLinearMap_rangeToQuotientKer (f : Hom B C) :
    f.rangeToQuotientKer.toLinearMap = f.toLinearMap.quotKerEquivRange.symm.toLinearMap := (rfl)

/-- The first-isomorphism morphisms compose to the identity on the kernel quotient. -/
@[simp]
theorem rangeToQuotientKer_comp_quotientKerToRange (f : Hom B C) :
    f.rangeToQuotientKer.comp f.quotientKerToRange =
      Hom.id (B.quotient (LinearMap.ker f.toLinearMap) f.isStable_ker) := by
  apply Hom.ext
  intro x
  simp only [Hom.comp_apply, Hom.id_apply, ← Hom.coe_toLinearMap,
    toLinearMap_rangeToQuotientKer, toLinearMap_quotientKerToRange]
  change f.toLinearMap.quotKerEquivRange.symm (f.toLinearMap.quotKerEquivRange x) = x
  exact f.toLinearMap.quotKerEquivRange.symm_apply_apply x

/-- The first-isomorphism morphisms compose to the identity on the image restriction. -/
@[simp]
theorem quotientKerToRange_comp_rangeToQuotientKer (f : Hom B C) :
    f.quotientKerToRange.comp f.rangeToQuotientKer =
      Hom.id (C.restrict (LinearMap.range f.toLinearMap) f.isStable_range) := by
  apply Hom.ext
  intro y
  simp only [Hom.comp_apply, Hom.id_apply, ← Hom.coe_toLinearMap,
    toLinearMap_quotientKerToRange, toLinearMap_rangeToQuotientKer]
  change f.toLinearMap.quotKerEquivRange (f.toLinearMap.quotKerEquivRange.symm y) = y
  exact f.toLinearMap.quotKerEquivRange.apply_symm_apply y

/-- Composing kernel descent with the quotient projection recovers image factorization. -/
theorem quotientKerToRange_comp_quotientProjection (f : Hom B C) :
    f.quotientKerToRange.comp (B.quotientProjection (LinearMap.ker f.toLinearMap)
      f.isStable_ker) = f.rangeRestrict := by
  apply Hom.ext
  intro x
  simp only [Hom.comp_apply, quotientProjection_apply]
  apply Subtype.ext
  simp only [← Hom.coe_toLinearMap, toLinearMap_quotientKerToRange, toLinearMap_rangeRestrict]
  change (f.toLinearMap.quotKerEquivRange ((LinearMap.ker f.toLinearMap).mkQ x) : N) =
    f.toLinearMap x
  simpa only [Submodule.mkQ_apply] using
    f.toLinearMap.quotKerEquivRange_apply_mk x

end TauCeti.FormalVertexAxioms.WeakModule.Hom
