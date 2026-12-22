/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.LineQuotient
public import TauCeti.Geometry.Manifold.Orientation.Quotient
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic

/-!
# Orientation of the antipodal sphere-line quotient

When the sphere has even dimension, both the antipodal map and the line reflection reverse
orientation. Their product preserves orientation and the quotient inherits it.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 9.42.
* [LeanEval Poincaré formalization](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Manifold Metric Module
open TauCeti.Manifold.Orientation
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SphereLineQuotient

variable (n : ℕ)

local notation "Ambient" => EuclideanSpace ℝ (Fin (n + 1))
local notation "S" => sphere (0 : Ambient) 1
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The simultaneous antipodal and reflection quotient of `Sⁿ × ℝ` is orientable for even `n`.
In particular, the twisted round cylinder in dimension three is orientable. -/
theorem orientable (hn : Even n) : Orientable P (SphereLineQuotient n) := by
  let oAmbient := (finBasisOfFinrankEq ℝ Ambient finrank_euclideanSpace_fin).orientation
  let oSphere := oAmbient.sphereOrientation
  let oLine : Manifold.Orientation 𝓘(ℝ) ℝ (Fin 1) :=
    Manifold.Orientation.model ((finBasisOfFinrankEq ℝ ℝ (by simp)).orientation) (by simp)
  let o := oSphere.prod oLine
  have ho (a : ℤˣ) (x : S × ℝ) : IsOrientationPreservingAt o o (a • ·) x := by
    rcases smul_eq_id_or_neg n a with h | h
    · rw [h]
      exact isOrientationPreservingAt_id o x
    · rw [h]
      exact (oAmbient.isOrientationReversingAt_neg_sphere hn x.1).prodMap
        (isOrientationReversingAt_real_neg oLine x.2)
  let o' : Manifold.Orientation P (SphereLineQuotient n) (Fin (n + 1)) := o.quotient ho
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) = n + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_self]
  exact ⟨⟨o'.reindex (finCongr hdim.symm)⟩⟩

end TauCeti.SphereLineQuotient

end
