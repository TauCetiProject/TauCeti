/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.RealProjectiveSpace
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere.Stereographic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Stereographic ball coordinates on real projective space

The inverse stereographic projection maps the open ball of radius two onto the
hemisphere opposite the pole. Composing with the antipodal quotient gives a smooth
open embedding of Euclidean space after reparametrizing the ball.
-/

public section

open Function Manifold Metric Topology
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.RealProjectiveSpace

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable (n : ℕ)

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin (n + 1))
local notation "S" => sphere (0 : F) 1

/-- Full Euclidean coordinates about the projective point `[v]`. In stereographic
coordinates the factor two scales the unit ball to the ball of radius two, and the
minus sign acts antipodally on directions. Thus the representative `(-x, -a)` of
the cylinder orbit of `(x, a)` has ball direction `x` for `a > 0`. -/
def stereographicBallMap (v : S) (y : E) : RealProjectiveSpace n :=
  mk n (-sphereBall v (-((unitBallDiffeomorph E).symm y : E)))

theorem stereographicBallMap_apply (v : S) (y : E) :
    stereographicBallMap n v y =
      mk n ((stereographic' n v).symm ((-2 : ℝ) • ((unitBallDiffeomorph E).symm y : E))) := by
  rw [stereographicBallMap, mk_neg, sphereBall_apply, smul_neg, neg_smul]

@[simp]
theorem stereographicBallMap_zero (v : S) : stereographicBallMap n v 0 = mk n v := by
  rw [stereographicBallMap, coe_unitBallDiffeomorph_symm_apply,
    OpenPartialHomeomorph.univUnitBall_apply_zero, neg_zero, sphereBall_zero, neg_neg]

/-- The ball parametrization is a local diffeomorphism everywhere. -/
theorem isLocalDiffeomorph_stereographicBallMap (v : S) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (stereographicBallMap n v) := by
  have hball : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (Subtype.val ∘ (unitBallDiffeomorph E).symm) := fun y ↦
    ((unitBallDiffeomorph E).symm.isLocalDiffeomorph y).comp
      (hg := isLocalDiffeomorph_subtype_val _)
  unfold stereographicBallMap
  intro y
  exact (hball y).comp (hg := (isLocalDiffeomorph_neg_sphereBall_neg v ∞ _).comp
    (hg := isLocalDiffeomorph_mk n ∞ _))

private theorem inner_lift_pos (v : S) (y : E) :
    0 < ⟪(-sphereBall v (-((unitBallDiffeomorph E).symm y : E)) : S).val, (v : F)⟫_ℝ := by
  rw [coe_neg_sphere, inner_neg_left, neg_pos, sphereBall_apply,
    inner_coe_stereographic'_symm_apply_neg_iff, norm_smul, Real.norm_ofNat, norm_neg]
  exact mul_lt_of_lt_one_right (by norm_num)
    (mem_unitBallOpens.mp ((unitBallDiffeomorph E).symm y).property)

/-- The full coordinate map is an open embedding into projective space. -/
theorem isOpenEmbedding_stereographicBallMap (v : S) :
    IsOpenEmbedding (stereographicBallMap n v) := by
  apply (isLocalDiffeomorph_stereographicBallMap n v).isLocalHomeomorph.isOpenEmbedding_of_injective
  intro y z h
  rw [stereographicBallMap, stereographicBallMap, mk_eq_mk_iff] at h
  rcases h with he | he
  · exact (unitBallDiffeomorph E).symm.injective
      (Subtype.ext ((isOpenEmbedding_neg_sphereBall_neg v).injective he))
  · have hy := inner_lift_pos n v y
    rw [he, coe_neg_sphere, inner_neg_left] at hy
    exact False.elim ((neg_neg_of_pos (inner_lift_pos n v z)).not_ge hy.le)

-- `Set.mem_range` already simplifies the left side to an existential.
/-- The chart covers exactly the lines not orthogonal to the pole. -/
theorem mk_mem_range_stereographicBallMap_iff (v x : S) :
    mk n x ∈ Set.range (stereographicBallMap n v) ↔ ⟪(x : F), (v : F)⟫_ℝ ≠ 0 := by
  constructor
  · rintro ⟨y, hy⟩
    rw [stereographicBallMap, mk_eq_mk_iff] at hy
    have h := inner_lift_pos n v y
    rcases hy with hy | hy
    · rw [hy] at h
      exact h.ne'
    · rw [hy, coe_neg_sphere, inner_neg_left, neg_pos] at h
      exact h.ne
  · have hneg (z : S) (hz : ⟪(z : F), (v : F)⟫_ℝ < 0) :
        mk n z ∈ Set.range (stereographicBallMap n v) := by
      have hne : z ≠ v := by
        rintro rfl
        exact (real_inner_self_nonneg).not_gt hz
      obtain ⟨w, rfl⟩ : z ∈ Set.range (sphereBall (n := n) v) := by
        rw [range_sphereBall]
        exact hne
      rw [sphereBall_apply, inner_coe_stereographic'_symm_apply_neg_iff, norm_smul,
        Real.norm_ofNat] at hz
      have hw : -w ∈ unitBallOpens E := by
        rw [mem_unitBallOpens, norm_neg]
        linarith
      refine ⟨unitBallDiffeomorph E ⟨-w, hw⟩, ?_⟩
      rw [stereographicBallMap, Diffeomorph.symm_apply_apply, mk_neg, neg_neg]
    intro hx
    rcases hx.lt_or_gt with h | h
    · exact hneg x h
    · rw [← mk_neg n x]
      exact hneg (-x) (by rw [coe_neg_sphere, inner_neg_left, neg_lt_zero]; exact h)

end TauCeti.RealProjectiveSpace
