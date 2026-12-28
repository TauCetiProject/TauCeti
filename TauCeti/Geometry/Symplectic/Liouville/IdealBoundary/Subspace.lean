/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Cylindrical
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Dilation
import TauCeti.Geometry.Manifold.Flow.NormedSpace

/-!
# Ends of linear subspaces under positive dilation

Under the sphere identification, a real line has two antipodal ends. In the plane stopped
at the two real directions, the imaginary axis therefore avoids the stops and the real axis
meets both. This computes the end condition for the stopped-plane example of Ganatra,
Pardon and Shende's brane definition (Definition 2.25 of *Sectorial descent for wrapped
Fukaya categories*).
-/

public section

open Filter Set
open scoped Manifold

namespace TauCeti.IdealContactBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}

/-- Under the sphere identification the ends of a real subspace are its unit vectors. -/
theorem sphereHomeomorph_mem_liouvilleBoundaryAtInfinity_submodule (hc : 0 < c)
    (V : Submodule ℝ E) (u : Metric.sphere (0 : E) 1) :
    sphereHomeomorph hc u ∈ liouvilleBoundaryAtInfinity
      (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) V ↔ (u : E) ∈ V := by
  constructor
  · intro hu
    obtain ⟨x, hx, he⟩ := mem_liouvilleBoundaryAtInfinity_iff.mp hu
    obtain ⟨t, ht⟩ := hx.exists
    rw [flowOf_dilation, SetLike.mem_coe, V.smul_mem_iff (Real.exp_ne_zero _)] at ht
    rw [← (sphereHomeomorph hc).symm_apply_apply u, ← he, coe_sphereHomeomorph_symm_mk]
    exact V.smul_mem _ ht
  · intro hu
    rw [sphereHomeomorph_apply]
    refine mem_liouvilleBoundaryAtInfinity_iff.mpr ⟨_, Eventually.of_forall fun t ↦ ?_, rfl⟩
    rw [flowOf_dilation]
    exact V.smul_mem _ hu

/-- A line through a unit vector has exactly two ends, represented by that vector
and its antipode. -/
theorem liouvilleBoundaryAtInfinity_span_singleton (hc : 0 < c)
    (u : Metric.sphere (0 : E) 1) :
    liouvilleBoundaryAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) (ℝ ∙ (u : E)) =
      {sphereHomeomorph hc u, sphereHomeomorph hc (-u)} := by
  ext q
  obtain ⟨v, rfl⟩ := (sphereHomeomorph hc).surjective q
  rw [sphereHomeomorph_mem_liouvilleBoundaryAtInfinity_submodule, mem_insert_iff,
    mem_singleton_iff, (sphereHomeomorph hc).injective.eq_iff,
    (sphereHomeomorph hc).injective.eq_iff]
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
    have hn := mem_sphere_zero_iff_norm.mp v.property
    rw [← ha, norm_smul, mem_sphere_zero_iff_norm.mp u.property,
      mul_one, Real.norm_eq_abs] at hn
    rcases (abs_eq zero_le_one).mp hn with rfl | rfl
    · exact Or.inl (Subtype.ext (ha.symm.trans (one_smul ℝ _)))
    · exact Or.inr (Subtype.ext (ha.symm.trans (neg_one_smul ℝ _)))
  · rintro (rfl | rfl)
    · exact Submodule.mem_span_singleton_self _
    · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

/-- A subspace avoids the two stops at opposite unit directions exactly when it misses
the chosen unit vector. In the complex plane with stops at ±1, this tests whether a
real subspace contains 1. -/
theorem disjoint_liouvilleBoundaryAtInfinity_pair_iff (hc : 0 < c)
    (V : Submodule ℝ E) (u : Metric.sphere (0 : E) 1) :
    Disjoint (liouvilleBoundaryAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) V)
      {sphereHomeomorph hc u, sphereHomeomorph hc (-u)} ↔ (u : E) ∉ V := by
  rw [disjoint_insert_right, disjoint_singleton_right,
    sphereHomeomorph_mem_liouvilleBoundaryAtInfinity_submodule,
    sphereHomeomorph_mem_liouvilleBoundaryAtInfinity_submodule]
  change (u : E) ∉ V ∧ -(u : E) ∉ V ↔ _
  simp

end TauCeti.IdealContactBoundary
