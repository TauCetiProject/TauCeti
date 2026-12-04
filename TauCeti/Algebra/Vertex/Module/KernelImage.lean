/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Quotient
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Kernels and images of weak-module morphisms

The range-stability proof adapts ZhuVermaAnArchHoleG.rangeSub in Popov and
Rastelli's Lean_VOA at faedf8eb9e3fe275d3ac09e645aac694e496e965. The kernel
argument is the mode-stable kernel construction used in AdmissibleGradedComplement.
The kernel and image carry the induced weak actions. A morphism factors through its
image, and the kernel quotient is isomorphic to that image by mutually inverse
weak-module morphisms. Composing this isomorphism with the quotient projection
recovers image factorization.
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
  rw [LinearMap.mem_ker, Hom.coe_toLinearMap] at hx ⊢
  rw [f.map_ncoeff_field_apply, hx, map_zero]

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

/-- Image factorization acts by the canonical linear range restriction. -/
@[simp]
theorem coe_rangeRestrict (f : Hom B C) :
    ⇑f.rangeRestrict = f.toLinearMap.rangeRestrict := (rfl)

/-- Image factorization evaluates as the canonical linear range restriction. -/
theorem rangeRestrict_apply (f : Hom B C) (x : M) :
    f.rangeRestrict x = f.toLinearMap.rangeRestrict x := (rfl)

/-- The image-factorization morphism has the same ambient values as the original. -/
@[simp]
theorem coe_rangeRestrict_apply (f : Hom B C) (x : M) :
    (f.rangeRestrict x : N) = f x := (rfl)

/-- The canonical map from the kernel quotient to the image, with their induced weak actions. -/
def quotientKerToRange (f : Hom B C) :
    Hom (B.quotient (LinearMap.ker f.toLinearMap) f.isStable_ker)
      (C.restrict (LinearMap.range f.toLinearMap) f.isStable_range) :=
  f.rangeRestrict.quotientLift (LinearMap.ker f.toLinearMap) f.isStable_ker (by
    simpa only [toLinearMap_rangeRestrict, LinearMap.ker_rangeRestrict] using
      le_refl (LinearMap.ker f.toLinearMap))

/-- Kernel descent uses Mathlib's canonical quotient-kernel/range linear equivalence. -/
@[simp]
theorem toLinearMap_quotientKerToRange (f : Hom B C) :
    f.quotientKerToRange.toLinearMap = f.toLinearMap.quotKerEquivRange.toLinearMap := by
  apply (LinearMap.ker f.toLinearMap).linearMap_qext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, Hom.coe_toLinearMap]
  rw [quotientKerToRange, quotientLift_mkQ]
  simp only [coe_rangeRestrict_apply, LinearEquiv.coe_toLinearMap,
    Submodule.mkQ_apply, LinearMap.quotKerEquivRange_apply_mk, Hom.coe_toLinearMap]

/-- Kernel descent acts by the canonical quotient-kernel/range linear equivalence. -/
@[simp]
theorem coe_quotientKerToRange (f : Hom B C) :
    ⇑f.quotientKerToRange = f.toLinearMap.quotKerEquivRange := by
  rw [← Hom.coe_toLinearMap, toLinearMap_quotientKerToRange]
  rfl

/-- Evaluating kernel descent evaluates the canonical first-isomorphism equivalence. -/
theorem quotientKerToRange_apply (f : Hom B C) (x : M ⧸ LinearMap.ker f.toLinearMap) :
    f.quotientKerToRange x = f.toLinearMap.quotKerEquivRange x := by
  rw [coe_quotientKerToRange]

/-- Kernel descent sends each projected vector to its original ambient image. -/
@[simp]
theorem quotientKerToRange_mkQ (f : Hom B C) (x : M) :
    (f.quotientKerToRange ((LinearMap.ker f.toLinearMap).mkQ x) : N) = f x := by
  simp only [quotientKerToRange_apply, Submodule.mkQ_apply,
    LinearMap.quotKerEquivRange_apply_mk, Hom.coe_toLinearMap]

/-- The map from the image to the kernel quotient given by the inverse first-isomorphism
linear equivalence. -/
def rangeToQuotientKer (f : Hom B C) :
    Hom (C.restrict (LinearMap.range f.toLinearMap) f.isStable_range)
      (B.quotient (LinearMap.ker f.toLinearMap) f.isStable_ker) :=
  f.quotientKerToRange.symmOfLinearEquiv f.toLinearMap.quotKerEquivRange
    f.toLinearMap_quotientKerToRange.symm

/-- Image-to-kernel-quotient transport uses the inverse canonical linear equivalence. -/
@[simp]
theorem toLinearMap_rangeToQuotientKer (f : Hom B C) :
    f.rangeToQuotientKer.toLinearMap = f.toLinearMap.quotKerEquivRange.symm.toLinearMap := by
  simp only [rangeToQuotientKer, toLinearMap_symmOfLinearEquiv]

/-- Image-to-kernel-quotient transport acts by the inverse canonical linear equivalence. -/
@[simp]
theorem coe_rangeToQuotientKer (f : Hom B C) :
    ⇑f.rangeToQuotientKer = f.toLinearMap.quotKerEquivRange.symm := by
  rw [← Hom.coe_toLinearMap, toLinearMap_rangeToQuotientKer]
  rfl

/-- Evaluating image transport evaluates the inverse first-isomorphism equivalence. -/
theorem rangeToQuotientKer_apply (f : Hom B C) (y : LinearMap.range f.toLinearMap) :
    f.rangeToQuotientKer y = f.toLinearMap.quotKerEquivRange.symm y := by
  rw [coe_rangeToQuotientKer]

/-- Image transport sends an original image vector to its kernel-quotient class. -/
@[simp]
theorem rangeToQuotientKer_rangeRestrict (f : Hom B C) (x : M) :
    f.rangeToQuotientKer (f.rangeRestrict x) = (LinearMap.ker f.toLinearMap).mkQ x := by
  apply f.toLinearMap.quotKerEquivRange.injective
  simp only [rangeToQuotientKer_apply, LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  simp only [Submodule.mkQ_apply, LinearMap.quotKerEquivRange_apply_mk,
    coe_rangeRestrict_apply, Hom.coe_toLinearMap]

/-- The first-isomorphism morphisms compose to the identity on the kernel quotient. -/
@[simp]
theorem rangeToQuotientKer_comp_quotientKerToRange (f : Hom B C) :
    f.rangeToQuotientKer.comp f.quotientKerToRange =
      Hom.id (B.quotient (LinearMap.ker f.toLinearMap) f.isStable_ker) :=
  f.quotientKerToRange.symmOfLinearEquiv_comp f.toLinearMap.quotKerEquivRange
    f.toLinearMap_quotientKerToRange.symm

/-- The first-isomorphism morphisms compose to the identity on the image restriction. -/
@[simp]
theorem quotientKerToRange_comp_rangeToQuotientKer (f : Hom B C) :
    f.quotientKerToRange.comp f.rangeToQuotientKer =
      Hom.id (C.restrict (LinearMap.range f.toLinearMap) f.isStable_range) :=
  f.quotientKerToRange.comp_symmOfLinearEquiv f.toLinearMap.quotKerEquivRange
    f.toLinearMap_quotientKerToRange.symm

/-- Composing kernel descent with the quotient projection recovers image factorization. -/
@[simp]
theorem quotientKerToRange_comp_quotientProjection (f : Hom B C) :
    f.quotientKerToRange.comp (B.quotientProjection (LinearMap.ker f.toLinearMap)
      f.isStable_ker) = f.rangeRestrict := by
  apply Hom.ext
  intro x
  simp only [Hom.comp_apply, quotientProjection_apply]
  apply Subtype.ext
  simp only [quotientKerToRange_mkQ, coe_rangeRestrict_apply]

end TauCeti.FormalVertexAxioms.WeakModule.Hom
