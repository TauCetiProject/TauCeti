/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.DirectSum.Internal

/-!
# Scalar action on the bottom component of a graded module

For a module supported in degrees at least `d` over a nonnegatively graded algebra,
only the degree-zero part of a scalar contributes to the degree-`d` component of a product.
This allows a map on the bottom piece to extend by zero to higher degrees when its target
is concentrated in degree `d`.
-/

public section

namespace TauCeti.InternalGrading

open _root_.DirectSum

variable {ι : Type*} [AddGroup ι] [LinearOrder ι] [AddRightStrictMono ι]
  {k A M : Type*} [Semiring k] [Semiring A] [Module k A]
  [AddCommMonoid M] [Module k M] [Module A M]
  (𝒜 : ι → Submodule k A) [DirectSum.Decomposition 𝒜]
  (H : InternalGrading k M ι) [SetLike.GradedSMul 𝒜 H.piece]

/-- Projection to the lowest possible homogeneous degree intertwines the scalar action
with the degree-zero component of the scalar. -/
theorem homogeneousComponent_smul_of_bottom {d : ι}
    (hn : ∀ p < 0, 𝒜 p = ⊥) (hH : ∀ p < d, H.piece p = ⊥) (a : A) (x : M) :
    homogeneousComponent H.piece d (a • x) =
      (decompose 𝒜 a 0 : A) • homogeneousComponent H.piece d x := by
  induction x using Decomposition.inductionOn H.piece with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | @homogeneous p x =>
    have h := _root_.DirectSum.coe_decompose_smul_add_of_right_mem 𝒜 H.piece
      (a := a) (i := d - p) x.prop
    rw [sub_add_cancel] at h
    rw [homogeneousComponent_apply, h]
    rcases lt_trichotomy p d with hp | rfl | hp
    · have hx := (Submodule.eq_bot_iff _).1 (hH p hp) _ x.prop
      rw [hx, map_zero, smul_zero, smul_zero]
    · rw [sub_self, homogeneousComponent_apply_of_mem _ x.prop]
    · have ha := (Submodule.eq_bot_iff _).1 (hn (d - p) (sub_neg.mpr hp)) _
        (decompose 𝒜 a (d - p)).prop
      rw [ha, zero_smul, homogeneousComponent_apply_of_mem_ne _ x.prop hp.ne', smul_zero]

end TauCeti.InternalGrading
