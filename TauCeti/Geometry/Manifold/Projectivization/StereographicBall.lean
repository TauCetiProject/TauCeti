/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.RealProjectiveSpace
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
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

/-- Full Euclidean coordinates about the projective point `[v]`, using the hemisphere
opposite `v`. The factor `-2` reverses the radial direction and scales the unit ball
to the stereographic radius of the hemisphere. -/
def stereographicBallMap (v : S) (y : E) : RealProjectiveSpace n :=
  mk n ((stereographic' n v).symm ((-2 : ℝ) • ((unitBallDiffeomorph E).symm y : E)))

theorem stereographicBallMap_apply (v : S) (y : E) :
    stereographicBallMap n v y =
      mk n ((stereographic' n v).symm ((-2 : ℝ) • ((unitBallDiffeomorph E).symm y : E))) :=
  (rfl)

@[simp]
theorem stereographicBallMap_zero (v : S) : stereographicBallMap n v 0 = mk n v := by
  have hv : -v ∈ (stereographic' n v).source := by
    simpa using (ne_neg_of_mem_unit_sphere ℝ v).symm
  rw [stereographicBallMap_apply, coe_unitBallDiffeomorph_symm_apply,
    OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero, ← stereographic'_apply_neg (n := n) v,
    (stereographic' n v).left_inv hv, mk_neg]

/-- The ball parametrization is a local diffeomorphism everywhere. -/
theorem isLocalDiffeomorph_stereographicBallMap (v : S) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (stereographicBallMap n v) := by
  let d := Diffeomorph.smulAdd ∞ (-2 : ℝ) (0 : E) (by norm_num)
  have he : stereographicBallMap n v =
      mk n ∘ Subtype.val ∘ (stereographicDiffeomorph v).symm ∘ d ∘
        Subtype.val ∘ (unitBallDiffeomorph E).symm := by
    funext y
    simp only [comp_apply, coe_stereographicDiffeomorph_symm_apply, d,
      Diffeomorph.smulAdd_apply, add_zero, stereographicBallMap_apply]
  have hball : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (Subtype.val ∘ (unitBallDiffeomorph E).symm) := fun y ↦
    ((unitBallDiffeomorph E).symm.isLocalDiffeomorph y).comp
      (hg := isLocalDiffeomorph_subtype_val _)
  have hstereo : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
      (Subtype.val ∘ (stereographicDiffeomorph v).symm) := fun y ↦
    ((stereographicDiffeomorph v).symm.isLocalDiffeomorph y).comp
      (hg := isLocalDiffeomorph_subtype_val _)
  rw [he]
  intro y
  exact (hball y).comp (hg := (d.isLocalDiffeomorph _).comp
    (hg := (hstereo _).comp (hg := isLocalDiffeomorph_mk n ∞ _)))

/-- The chosen lift of `stereographicBallMap` lies in the open hemisphere opposite `v`. -/
theorem inner_stereographicBallMap_lift_neg (v : S) (y : E) :
    ⟪((stereographic' n v).symm ((-2 : ℝ) • ((unitBallDiffeomorph E).symm y : E)) : F),
      (v : F)⟫_ℝ < 0 := by
  have hy : ‖((unitBallDiffeomorph E).symm y : E)‖ < 1 :=
    mem_unitBallOpens.mp ((unitBallDiffeomorph E).symm y).property
  rw [inner_coe_stereographic'_symm_apply]
  apply div_neg_of_neg_of_pos _ (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [norm_nonneg ((unitBallDiffeomorph E).symm y : E)]

/-- The full coordinate map is an open embedding into projective space. -/
theorem isOpenEmbedding_stereographicBallMap (v : S) :
    IsOpenEmbedding (stereographicBallMap n v) := by
  apply (isLocalDiffeomorph_stereographicBallMap n v).isLocalHomeomorph.isOpenEmbedding_of_injective
  intro y z h
  rw [stereographicBallMap_apply, stereographicBallMap_apply, mk_eq_mk_iff] at h
  rcases h with he | he
  · have hcoord := (stereographic' n v).symm.injOn (by simp) (by simp) he
    exact (unitBallDiffeomorph E).symm.injective
      (Subtype.ext (smul_right_injective E (by norm_num : (-2 : ℝ) ≠ 0) hcoord))
  · have hy := inner_stereographicBallMap_lift_neg n v y
    rw [he, coe_neg_sphere, inner_neg_left] at hy
    exact False.elim ((neg_pos.mpr (inner_stereographicBallMap_lift_neg n v z)).not_ge hy.le)

end TauCeti.RealProjectiveSpace
