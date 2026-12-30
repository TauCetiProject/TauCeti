/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Glue
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum

/-!
# Orientation of a disjoint union

Let `M` and `N` be manifolds modelled on the same space, with orientations `o` and `o'`. The
disjoint union `M ⊕ N` has a unique orientation for which the two inclusions preserve orientation
(`TauCeti.Manifold.Orientation.sum`). Read in the common model space, its tangent orientations are
those of `o` and `o'`, and a map out of `M ⊕ N` preserves (reverses) orientation exactly when its
restrictions to `M` and to `N` do. The opposite of the orientation of `M ⊕ N` is the disjoint union
of the opposites.

## Main definitions

* `TauCeti.Manifold.Orientation.sum`: the orientation of `M ⊕ N` given by orientations of `M` and
  of `N`.

## Main results

* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_inl`,
  `TauCeti.Manifold.Orientation.isOrientationPreservingAt_inr`: the inclusions preserve
  orientation.
* `TauCeti.Manifold.Orientation.eq_sum_iff`: this property characterizes the orientation.
* `TauCeti.Manifold.Orientation.forall_isOrientationPreservingAt_sum_iff`,
  `TauCeti.Manifold.Orientation.forall_isOrientationReversingAt_sum_iff`: maps out of a disjoint
  union.
* `TauCeti.Manifold.Orientation.neg_sum_neg`: the disjoint union of opposite orientations.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in Mathematics
  218, Springer (2013), Chapter 15 (orientations).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' 1 X]
  {ι : Type*} [Fintype ι]

/-- The orientation of the disjoint union `M ⊕ N` given by orientations of `M` and of `N`. -/
def sum (o : Orientation I M ι) (o' : Orientation I N ι) : Orientation I (M ⊕ N) ι :=
  glue (n := 1) (o₁ := o) (o₂ := o') isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr
    Sum.inl_injective Sum.inr_injective Set.range_inl_union_range_inr
    fun _ _ h ↦ (Sum.inl_ne_inr h).elim

variable (o : Orientation I M ι) (o' : Orientation I N ι)

/-- The inclusion of the first summand into a disjoint union preserves orientation. -/
@[simp]
theorem isOrientationPreservingAt_inl (x : M) :
    IsOrientationPreservingAt o (o.sum o') Sum.inl x :=
  isOrientationPreservingAt_glue_left ..

/-- The inclusion of the second summand into a disjoint union preserves orientation. -/
@[simp]
theorem isOrientationPreservingAt_inr (y : N) :
    IsOrientationPreservingAt o' (o.sum o') Sum.inr y :=
  isOrientationPreservingAt_glue_right ..

variable {o o'} in
/-- The orientation of a disjoint union is the only one for which the two inclusions preserve
orientation at every point. -/
theorem eq_sum_iff {q : Orientation I (M ⊕ N) ι} :
    q = o.sum o' ↔ (∀ x, IsOrientationPreservingAt o q Sum.inl x) ∧
      ∀ y, IsOrientationPreservingAt o' q Sum.inr y :=
  eq_glue_iff ..

/-- The disjoint union of the opposite orientations is the opposite of the disjoint union. -/
@[simp]
theorem neg_sum_neg : (-o).sum (-o') = -o.sum o' :=
  (eq_sum_iff.2 ⟨fun x ↦ by simp, fun y ↦ by simp⟩).symm

/-- The tangent orientation of a disjoint union at a point of the first summand is that of the
first summand, both tangent spaces being read as `E`. -/
@[simp]
theorem orientationAt_sum_inl (x : M) : (o.sum o').orientationAt (.inl x) = o.orientationAt x := by
  have h := (isOrientationPreservingAt_iff_of_coe_eq _ _ _ x (ContinuousLinearEquiv.refl ℝ E)
    mfderiv_sumInl.symm).1 (isOrientationPreservingAt_inl o o' x)
  -- The derivative of the inclusion is the identity of `E`.
  exact h.symm.trans (Equiv.ext_iff.mp (_root_.Orientation.map_refl (R := ℝ) (M := E) ι) _)

/-- The tangent orientation of a disjoint union at a point of the second summand is that of the
second summand, both tangent spaces being read as `E`. -/
@[simp]
theorem orientationAt_sum_inr (y : N) :
    (o.sum o').orientationAt (.inr y) = o'.orientationAt y := by
  have h := (isOrientationPreservingAt_iff_of_coe_eq _ _ _ y (ContinuousLinearEquiv.refl ℝ E)
    mfderiv_sumInr.symm).1 (isOrientationPreservingAt_inr o o' y)
  -- The derivative of the inclusion is the identity of `E`.
  exact h.symm.trans (Equiv.ext_iff.mp (_root_.Orientation.map_refl (R := ℝ) (M := E) ι) _)

/-! ### Maps out of a disjoint union -/

variable {o o'} {p : Orientation I' X ι} {f : M ⊕ N → X}

/-- A map out of a disjoint union preserves orientation at a point of the first summand exactly
when its restriction to that summand does. -/
@[simp]
theorem isOrientationPreservingAt_sum_inl_iff {x : M} :
    IsOrientationPreservingAt (o.sum o') p f (.inl x) ↔
      IsOrientationPreservingAt o p (f ∘ Sum.inl) x :=
  ⟨fun h ↦ h.comp (isOrientationPreservingAt_inl o o' x),
    fun h ↦ h.of_comp_right (isOrientationPreservingAt_inl o o' x) <|
      ((isLocalDiffeomorph_sumInl (n := 1) x).mdifferentiableAt_comp_iff one_ne_zero).1
        (mdifferentiableAt_of_isInvertible_mfderiv h.isInvertible_mfderiv)⟩

/-- A map out of a disjoint union preserves orientation at a point of the second summand exactly
when its restriction to that summand does. -/
@[simp]
theorem isOrientationPreservingAt_sum_inr_iff {y : N} :
    IsOrientationPreservingAt (o.sum o') p f (.inr y) ↔
      IsOrientationPreservingAt o' p (f ∘ Sum.inr) y :=
  ⟨fun h ↦ h.comp (isOrientationPreservingAt_inr o o' y),
    fun h ↦ h.of_comp_right (isOrientationPreservingAt_inr o o' y) <|
      ((isLocalDiffeomorph_sumInr (n := 1) y).mdifferentiableAt_comp_iff one_ne_zero).1
        (mdifferentiableAt_of_isInvertible_mfderiv h.isInvertible_mfderiv)⟩

/-- A map out of a disjoint union reverses orientation at a point of the first summand exactly
when its restriction to that summand does. -/
@[simp]
theorem isOrientationReversingAt_sum_inl_iff {x : M} :
    IsOrientationReversingAt (o.sum o') p f (.inl x) ↔
      IsOrientationReversingAt o p (f ∘ Sum.inl) x := by
  simp_rw [← isOrientationPreservingAt_neg_right, isOrientationPreservingAt_sum_inl_iff]

/-- A map out of a disjoint union reverses orientation at a point of the second summand exactly
when its restriction to that summand does. -/
@[simp]
theorem isOrientationReversingAt_sum_inr_iff {y : N} :
    IsOrientationReversingAt (o.sum o') p f (.inr y) ↔
      IsOrientationReversingAt o' p (f ∘ Sum.inr) y := by
  simp_rw [← isOrientationPreservingAt_neg_right, isOrientationPreservingAt_sum_inr_iff]

/-- A map out of a disjoint union preserves orientation exactly when its restrictions to the two
summands do. -/
theorem forall_isOrientationPreservingAt_sum_iff :
    (∀ z, IsOrientationPreservingAt (o.sum o') p f z) ↔
      (∀ x, IsOrientationPreservingAt o p (f ∘ Sum.inl) x) ∧
        ∀ y, IsOrientationPreservingAt o' p (f ∘ Sum.inr) y := by
  simp_rw [Sum.forall, isOrientationPreservingAt_sum_inl_iff, isOrientationPreservingAt_sum_inr_iff]

/-- A map out of a disjoint union reverses orientation exactly when its restrictions to the two
summands do. -/
theorem forall_isOrientationReversingAt_sum_iff :
    (∀ z, IsOrientationReversingAt (o.sum o') p f z) ↔
      (∀ x, IsOrientationReversingAt o p (f ∘ Sum.inl) x) ∧
        ∀ y, IsOrientationReversingAt o' p (f ∘ Sum.inr) y := by
  simp_rw [Sum.forall, isOrientationReversingAt_sum_inl_iff, isOrientationReversingAt_sum_inr_iff]

end TauCeti.Manifold.Orientation
