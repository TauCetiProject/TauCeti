/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction

/-!
# Smoothness of the antipodal action on the unit sphere

The two integer units act by the identity and negation, which are smooth at every order.
-/

public section

open Manifold Metric Module
open scoped ContDiff Manifold

namespace TauCeti.Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {m : ℕ∞ω}

/-- The antipodal action on the unit sphere is smooth at every order. -/
instance instContMDiffConstSMulIntUnitsSphere :
    ContMDiffConstSMul (𝓡 n) m ℤˣ (sphere (0 : E) 1) where
  contMDiff_const_smul u := by
    obtain rfl | rfl := Int.units_eq_one_or u
    · exact contMDiff_id.congr fun x ↦ one_smul ℤˣ x
    · exact contMDiff_neg_sphere.congr fun x ↦ Sphere.neg_one_smul x

end TauCeti.Sphere
