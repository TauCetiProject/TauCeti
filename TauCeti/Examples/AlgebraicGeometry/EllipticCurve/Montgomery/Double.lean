/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Double
import Mathlib.Algebra.Field.ZMod

/-!
# Examples of Montgomery doubling

These computations distinguish the `(A + 2)/4` convention from `(A - 2)/4`, exhibit
factor-detecting arithmetic over a composite residue ring, and show why correctness is stated
on nonsingular native points rather than arbitrary pairs. The final examples use the
correctness theorem on singular models and in characteristics three and two. In characteristic
two, the scaled relation with nonzero `D` forces `A = 0`, so only that degenerate model is covered.
They also show that the hypothesis `D ≠ 0` is needed: with `D = 0` every pair doubles to `(0, 0)`.
-/

namespace TauCeti.Montgomery

-- For A = 0, the scaled constants are N = 2 and D = 4.
example : double (2 : ℚ) 4 ⟨2, 1⟩ = ⟨36, 160⟩ := by
  ext <;> norm_num [double_x, double_z]

-- The output (36, 160) represents 9/40, the value of (x² - 1)² / (4 x (x² + 1)) at x = 2.
example : (double (2 : ℚ) 4 ⟨2, 1⟩).cross ⟨9, 40⟩ = 0 ∧
    (9 : ℚ) / 40 = (2 ^ 2 - 1) ^ 2 / (4 * 2 * (2 ^ 2 + 1)) := by
  norm_num [Pair.cross_def, double_x, double_z]

-- The wrong convention N = -2, from (A - 2)/4, gives (36, -96) instead.
example : double (-2 : ℚ) 4 ⟨2, 1⟩ = ⟨36, -96⟩ := by
  ext <;> norm_num [double_x, double_z]

-- The opposite convention changes the represented coordinate, not just the scaling.
example : (double (2 : ℚ) 4 ⟨2, 1⟩).cross (double (-2) 4 ⟨2, 1⟩) = -9216 := by
  norm_num [Pair.cross_def, double_x, double_z]

-- Over ZMod 35, the second field detects 5 but not 7.
example : double (2 : ZMod 35) 4 ⟨22, 1⟩ = ⟨21, 25⟩ := by
  ext <;> norm_num [double_x, double_z] <;> decide

-- The two reductions of the same computation have different geometric meanings:
-- infinity modulo 5, but the distinguished point of order two modulo 7.
example : double (2 : ZMod 5) 4 ⟨2, 1⟩ = ⟨1, 0⟩ := by
  ext <;> norm_num [double_x, double_z] <;> decide

example : double (2 : ZMod 7) 4 ⟨1, 1⟩ = ⟨0, 4⟩ := by
  ext <;> norm_num [double_x, double_z]
  decide

-- With the same constants over ZMod 7, infinity doubles to (4, 0).
example : double (2 : ZMod 7) 4 ⟨1, 0⟩ = ⟨4, 0⟩ :=
  double_one_zero 2 4

-- At the singular point of y² = x(x + 1)², the formula does output (0, 0).
example : double (1 : ℚ) 1 ⟨-1, 1⟩ = 0 := by
  ext <;> norm_num [double_x, double_z]

-- Nevertheless every native point of that singular model has nonzero double output.
example {K : Type*} [Field K] [DecidableEq K]
    (P : (model (2 : K) 1).toAffine.Point) :
    double 1 1 (coordinates 2 1 P) ≠ 0 :=
  (double_coordinates (by simp) (by norm_num) P).1

-- The hypothesis D ≠ 0 is needed: with D = 0 the scaled relation forces N = 0 over ℚ,
-- and then every pair doubles to (0, 0).
example (P : Pair ℚ) : double 0 0 P = 0 :=
  double_eq_zero_of_four_mul_eq_zero (mul_zero 4) P

example {A N : ℚ} (h : 4 * N = (A + 2) * 0) (P : Pair ℚ) : double N 0 P = 0 :=
  double_eq_zero_of_four_mul_eq_zero (by simpa using h) P

-- On native points this is the only failure: the output is nonzero exactly when D ≠ 0,
-- here on the singular model of y² = x(x + 1)².
example {K : Type*} [Field K] {N D : K} (h : 4 * N = (2 + 2) * D)
    (P : (model (2 : K) 1).toAffine.Point) :
    double N D (coordinates 2 1 P) ≠ 0 ↔ D ≠ 0 :=
  double_coordinates_ne_zero_iff h P

-- Characteristic three requires no modification of the formula or its correctness theorem.
example (P : (model (0 : ZMod 3) 1).toAffine.Point) :
    double 2 4 (coordinates 0 1 P) ≠ 0 ∧
      (double 2 4 (coordinates 0 1 P)).cross (coordinates 0 1 (P + P)) = 0 :=
  double_coordinates (by decide) (by decide) P

-- In characteristic two, the scaled relation with nonzero D forces A = 0;
-- correctness therefore covers only that degenerate model.
example (P : (model (0 : ZMod 2) 1).toAffine.Point) :
    double 1 1 (coordinates 0 1 P) ≠ 0 ∧
      (double 1 1 (coordinates 0 1 P)).cross (coordinates 0 1 (P + P)) = 0 :=
  double_coordinates (by decide) (by decide) P

end TauCeti.Montgomery
