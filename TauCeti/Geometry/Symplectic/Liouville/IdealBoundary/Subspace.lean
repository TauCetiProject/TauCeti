/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Conic
public import TauCeti.Analysis.Normed.Module.Ball
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Cylindrical
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Dilation

/-!
# Ends of linear subspaces under positive dilation

For a set closed under positive scaling, boundary membership can be tested on
any escaping representative. A real line has two antipodal ends. The disjointness
criterion below reduces the stopped-plane example with stops at ±1 to testing
whether a real subspace contains 1. See Ganatra, Pardon and Shende's brane
definition (Definition 2.25 of *Sectorial descent for wrapped Fukaya categories*).
-/

public section

open Set TauCeti TauCeti.IdealContactBoundary
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}

/-- For a set closed under positive scaling, any escaping point tests membership
of its orbit in the boundary at infinity, independently of the dilation rate. -/
theorem Set.mk_mem_liouvilleBoundaryAtInfinity_iff_of_isConic (s : Set E)
    (hs : IsConic ℝ s)
    (x : ↥(liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y))ᶜ) :
    IdealContactBoundary.mk x ∈ liouvilleBoundaryAtInfinity (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y) s ↔
      (x : E) ∈ s := by
  apply mk_mem_liouvilleBoundaryAtInfinity_iff_of_invariant (contMDiff_dilation c 1)
    (isCompleteVectorField_dilation c)
  intro t _
  rw [flowOf_dilation]
  exact hs.smul_mem_iff (Real.exp_pos _)

/-- The ends of a subspace are precisely the orbits of its escaping vectors. -/
@[simp] theorem Submodule.mk_mem_liouvilleBoundaryAtInfinity_iff (V : Submodule ℝ E)
    (x : ↥(liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y))ᶜ) :
    IdealContactBoundary.mk x ∈ liouvilleBoundaryAtInfinity (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y) V ↔
      (x : E) ∈ V :=
  Set.mk_mem_liouvilleBoundaryAtInfinity_iff_of_isConic V (isConic_coe V) x

namespace TauCeti.IdealContactBoundary

/-- On the unit sphere the ends of a positively scale-invariant set are its unit vectors. -/
theorem sphereHomeomorph_mem_liouvilleBoundaryAtInfinity_iff (hc : 0 < c) (s : Set E)
    (hs : IsConic ℝ s) (u : Metric.sphere (0 : E) 1) :
    sphereHomeomorph hc u ∈ liouvilleBoundaryAtInfinity
      (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) s ↔ (u : E) ∈ s := by
  rw [sphereHomeomorph_apply, Set.mk_mem_liouvilleBoundaryAtInfinity_iff_of_isConic s hs]

/-- A line through a unit vector has exactly two ends, represented by that vector
and its antipode. -/
theorem liouvilleBoundaryAtInfinity_span_singleton (hc : 0 < c)
    (u : Metric.sphere (0 : E) 1) :
    liouvilleBoundaryAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) (ℝ ∙ (u : E)) =
      {sphereHomeomorph hc u, sphereHomeomorph hc (-u)} := by
  ext q
  obtain ⟨v, rfl⟩ := (sphereHomeomorph hc).surjective q
  rw [sphereHomeomorph_mem_liouvilleBoundaryAtInfinity_iff hc _
      (isConic_coe (ℝ ∙ (u : E))), mem_insert_iff,
    mem_singleton_iff, (sphereHomeomorph hc).injective.eq_iff,
    (sphereHomeomorph hc).injective.eq_iff]
  exact coe_mem_span_singleton_iff one_ne_zero

/-- A subspace avoids the two stops at opposite unit directions exactly when it misses
the chosen unit vector. In the complex plane with stops at ±1, this tests whether a
real subspace contains 1. -/
theorem disjoint_liouvilleBoundaryAtInfinity_pair_iff (hc : 0 < c)
    (V : Submodule ℝ E) (u : Metric.sphere (0 : E) 1) :
    Disjoint (liouvilleBoundaryAtInfinity (I := 𝓘(ℝ, E)) (fun x : E ↦ c • x) V)
      {sphereHomeomorph hc u, sphereHomeomorph hc (-u)} ↔ (u : E) ∉ V := by
  simp [disjoint_insert_right, disjoint_singleton_right, coe_neg_sphere]

end TauCeti.IdealContactBoundary
