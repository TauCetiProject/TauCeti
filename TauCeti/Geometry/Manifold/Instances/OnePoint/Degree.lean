/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Analysis.Complex.Euclidean.Finrank
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.AlgebraicTopology.Sphere.DegreeZero
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# Self-maps of the Riemann sphere of degree zero

A `C¹` self-map of the Riemann sphere `OnePoint ℂ` has mapping degree zero, for the orientation of
the complex structure, exactly when it is null-homotopic
(`TauCeti.degree_onePoint_eq_zero_iff_nullhomotopic`). This is Hopf's theorem in degree zero
(`TauCeti.HomologicalOrientation.degree_eq_zero_iff_nullhomotopic_of_homeomorph`), read on the
mapping degree of differentiable maps.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §7 (Hopf's theorem).
-/

public section

open Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-- The orientation of the Riemann sphere as a complex manifold. -/
local notation "oS" => (Manifold.Orientation.reindex
  (finCongr (Eq.trans (Eq.symm (finrank_real_of_complex ℂ)) Complex.finrank_real_complex))
  (complexManifoldOrientation ℂ (OnePoint ℂ)))

/-- **Hopf's theorem in degree zero on the Riemann sphere.** A `C¹` self-map of the Riemann sphere
has mapping degree zero exactly when it is null-homotopic. -/
theorem degree_onePoint_eq_zero_iff_nullhomotopic {u : C(OnePoint ℂ, OnePoint ℂ)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u) : degree oS oS u = 0 ↔ u.Nullhomotopic := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 (OnePoint ℂ) := .of_le (n := ∞) (by simp)
  let e := onePointEquivSphereOfFinrankEq (ι := Fin (0 + 2 + 1)) (V := ℂ) (by simp)
  rw [← Manifold.Orientation.degree_toHomologicalOrientation_eq_degree (n := 1)
    Complex.finrank_real_complex _ _ hu u.continuous.isProperMap]
  exact HomologicalOrientation.degree_eq_zero_iff_nullhomotopic_of_homeomorph (n := 0) _ _
    Complex.finrank_real_complex Complex.finrank_real_complex e e u

end TauCeti
