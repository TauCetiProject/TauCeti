/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Concentrated

/-!
# Endomorphisms of a graded module supported in one degree

The degree-zero action determines all endomorphisms of such a module. Restricting
scalars preserves composition, so this identification computes the endomorphism
ring even when the degree-zero algebra is noncommutative.

Adapted from the unpublished AugmentationEnd by The Tau Ceti contributors.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.GradedModuleCat

universe v

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (M : GradedModuleCat.{v} 𝒜) {p : ℤ} (hc : ∀ q, q ≠ p → M.grading.piece q = ⊥)

/-- Endomorphisms of a module concentrated in a single degree are exactly its endomorphisms
over the degree-zero ring, with their usual composition product. -/
def endEquivGradeZero :
    End M ≃+* Module.End (SetLike.GradeZero.subalgebra 𝒜) M where
  toFun f := f.asHom.hom.restrictScalars _
  invFun f := End.of (ofGradeZeroLinearMapOfConcentrated hc hc f)
  left_inv f := End.ext (hom_ext (LinearMap.ext fun x =>
    ofGradeZeroLinearMapOfConcentrated_apply hc hc (f.asHom.hom.restrictScalars _) x))
  right_inv f := LinearMap.ext fun x => ofGradeZeroLinearMapOfConcentrated_apply hc hc f x
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Restricting the scalar action leaves the underlying function unchanged. -/
@[simp] theorem endEquivGradeZero_apply (f : End M) (x : M) :
    endEquivGradeZero M hc f x = f.asHom.hom x := (rfl)

/-- Every degree-zero-linear endomorphism lifts with its original action on elements. -/
@[simp] theorem endEquivGradeZero_symm_apply
    (f : Module.End (SetLike.GradeZero.subalgebra 𝒜) M) (x : M) :
    ((endEquivGradeZero M hc).symm f).asHom.hom x = f x :=
  ofGradeZeroLinearMapOfConcentrated_apply hc hc f x

end TauCeti.GradedModuleCat
