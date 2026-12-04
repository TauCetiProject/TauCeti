/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Leaf

/-!
# Leafwise paths of a foliation

A leafwise path of a foliation `F` (`TauCeti.Foliation.IsLeafwisePath`, defined with the leaves) is
a single curve `γ : ℝ → M`, `C¹` on `[0, 1]`, whose velocity within `[0, 1]` lies in the tangent
space of `F` at every parameter of `[0, 1]`. Two points are joined by a tangent curve
(`TauCeti.Foliation.JoinedByTangentCurve`) when some leafwise path runs between them. Holonomy is
a property of the path itself, not of its ends: the holonomy germ of a leafwise path is read off
from the family of leafwise paths that slide it along the leaves from one transversal to another,
so leafwise paths are named as a predicate on curves.

This file collects the basic properties of leafwise paths. A leafwise path stays in one leaf,
leafwise paths depend only on their values on `[0, 1]`, constant paths are leafwise, and the
reverse `t ↦ γ (1 - t)` of a leafwise path is leafwise.

## Main results

* `TauCeti.Foliation.IsLeafwisePath.joinedByTangentCurve`: a leafwise path joins its ends by a
  tangent curve.
* `TauCeti.Foliation.IsLeafwisePath.sameLeaf`: the points of a leafwise path on `[0, 1]` lie on one
  leaf.
* `TauCeti.Foliation.isLeafwisePath_const` and `TauCeti.Foliation.IsLeafwisePath.reverse`: constant
  paths and reversed leafwise paths are leafwise.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2;
  arXiv:math/0504095v2, p. 8.
-/

public section

noncomputable section

open Set
open TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k} {γ : ℝ → M}

/-- A leafwise path is `C¹` on `[0, 1]`. -/
theorem IsLeafwisePath.contMDiffOn (hγ : F.IsLeafwisePath γ) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
  (isLeafwisePath_iff.1 hγ).1

/-- A leafwise path is continuous on `[0, 1]`. -/
theorem IsLeafwisePath.continuousOn (hγ : F.IsLeafwisePath γ) : ContinuousOn γ (Icc 0 1) :=
  hγ.contMDiffOn.continuousOn

/-- The velocity of a leafwise path within `[0, 1]` is tangent to `F`. -/
theorem IsLeafwisePath.curveVelocityWithin_mem (hγ : F.IsLeafwisePath γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : curveVelocityWithin I γ (Icc 0 1) t ∈ F.distribution (γ t) :=
  (isLeafwisePath_iff.1 hγ).2 t ht

/-- A leafwise path joins its ends by a curve tangent to `F`. -/
theorem IsLeafwisePath.joinedByTangentCurve (hγ : F.IsLeafwisePath γ) :
    F.JoinedByTangentCurve (γ 0) (γ 1) :=
  joinedByTangentCurve_iff.2 ⟨γ, hγ, rfl, rfl⟩

/-- Any two points of a leafwise path on `[0, 1]` lie on the same leaf. -/
theorem IsLeafwisePath.sameLeaf (hγ : F.IsLeafwisePath γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : F.SameLeaf (γ s) (γ t) :=
  sameLeaf_of_contMDiffOn_of_tangent hγ.contMDiffOn (fun _ ↦ hγ.curveVelocityWithin_mem) hs ht

/-- A leafwise path on `[0, 1]` lies in the leaf through its starting point. -/
theorem IsLeafwisePath.mapsTo_leaf (hγ : F.IsLeafwisePath γ) :
    MapsTo γ (Icc 0 1) (F.leaf (γ 0)) :=
  fun _ ht ↦ mem_leaf.2 (hγ.sameLeaf (left_mem_Icc.2 zero_le_one) ht)

/-- Leafwise paths depend only on their values on `[0, 1]`. -/
theorem IsLeafwisePath.congr (hγ : F.IsLeafwisePath γ) {γ' : ℝ → M}
    (hγγ' : EqOn γ' γ (Icc 0 1)) : F.IsLeafwisePath γ' := by
  refine .of_contMDiffOn (hγ.contMDiffOn.congr hγγ') fun t ht ↦ ?_
  have hv : curveVelocityWithin I γ' (Icc 0 1) t = curveVelocityWithin I γ (Icc 0 1) t := by
    rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
      mfderivWithin_congr hγγ' (hγγ' ht)]
    -- Both velocities live in the tangent space at `γ' t = γ t`.
    rfl
  rw [hv, hγγ' ht]
  exact hγ.curveVelocityWithin_mem ht

variable (F) in
/-- A constant path is leafwise. -/
@[simp]
theorem isLeafwisePath_const (x : M) : F.IsLeafwisePath fun _ : ℝ ↦ x := by
  refine .of_contMDiffOn contMDiffOn_const fun t _ ↦ ?_
  rw [curveVelocityWithin_const]
  exact zero_mem _

/-- The reverse `t ↦ γ (1 - t)` of a leafwise path is leafwise. -/
theorem IsLeafwisePath.reverse (hγ : F.IsLeafwisePath γ) :
    F.IsLeafwisePath fun t ↦ γ (1 - t) := by
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine .of_contMDiffOn
    (hγ.contMDiffOn.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps)
    fun t ht ↦ ?_
  have hderiv : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Icc 0 1) t :=
    ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
  have hv := curveVelocityWithin_comp (γ := γ) hderiv hmaps
    (hγ.contMDiffOn.mdifferentiableOn one_ne_zero _ (hmaps ht))
    (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [Function.comp_def] at hv
  rw [hv]
  exact Submodule.smul_mem _ _ (hγ.curveVelocityWithin_mem (hmaps ht))

/-- The reverse `t ↦ γ (1 - t)` of a curve is a leafwise path exactly when the curve is. -/
@[simp]
theorem isLeafwisePath_reverse_iff : F.IsLeafwisePath (fun t ↦ γ (1 - t)) ↔ F.IsLeafwisePath γ :=
  ⟨fun h ↦ by simpa using h.reverse, IsLeafwisePath.reverse⟩

end Foliation

end TauCeti
