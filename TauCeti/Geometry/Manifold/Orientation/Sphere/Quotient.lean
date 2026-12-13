/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Degree.Quotient
public import TauCeti.Geometry.Manifold.Orientation.Sphere.FixedPointFree
import TauCeti.Geometry.Sphere.Connected

/-!
# Orientations of free sphere quotients

Every element of a free `C¹` action on an odd-dimensional sphere preserves
each orientation. For a properly discontinuous action the orientation descends via
`Orientation.quotient`. For a smooth action the generic result `Orientation.degree_quotientMk`
computes the projection degree for that descended orientation. In positive even dimension,
a nontrivial free, properly discontinuous action gives a nonorientable quotient by the criterion
`Orientation.orientable_quotient_iff`, which pulls an orientation back by the orbit projection.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 1.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Metric Module
open scoped ContDiff Manifold

namespace TauCeti.Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {G : Type*} [Group G]
  [MulAction G (sphere (0 : E) 1)] [IsCancelSMul G (sphere (0 : E) 1)]
  [ContMDiffConstSMul (𝓡 n) 1 G (sphere (0 : E) 1)]
  [ProperlyDiscontinuousSMul G (sphere (0 : E) 1)]
  [ContinuousConstSMul G (sphere (0 : E) 1)]

local notation "S" => sphere (0 : E) 1
local notation "Q" => MulAction.orbitRel.Quotient G S

/-- Every free, properly discontinuous `C¹` quotient of an odd-dimensional sphere is
orientable. -/
theorem orientable_orbitRelQuotient_sphere_of_odd (hn : Odd n) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    Orientable (𝓡 n) Q := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  apply orientable_quotient_iff.mpr
  rw [finrank_euclideanSpace_fin]
  have h := (orientable_sphere (E := E) (n := n)).nonempty_orientation
  rw [finrank_euclideanSpace_fin] at h
  obtain ⟨o⟩ := h
  exact ⟨o, isOrientationPreservingAt_smul_sphere hn o⟩

/-- A nontrivial free, properly discontinuous `C¹` quotient of a positive even-dimensional
sphere is nonorientable. -/
theorem not_orientable_orbitRelQuotient_sphere_of_even [NeZero n] [Nontrivial G] (hn : Even n) :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    ¬ Orientable (𝓡 n) Q := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  rw [orientable_quotient_iff, finrank_euclideanSpace_fin]
  rintro ⟨o, ho⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have := connectedSpace_sphere (E := E) n
  obtain ⟨x⟩ : Nonempty S := inferInstance
  have hs := orientationSign_smul_sphere_of_ne_one o hg x
  rw [hn.add_one.neg_one_pow, orientationSign_of_isOrientationPreservingAt (ho g x)] at hs
  norm_num at hs

end TauCeti.Manifold.Orientation
