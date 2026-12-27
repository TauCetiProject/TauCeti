/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Einstein

/-!
# The vacuum Einstein equations in dimensions three and four

The equations `G + Λ g = 0` are `Ric = 3 g` for `Λ = 3` in dimension four, and `Ric = 2 g` for
`Λ = 1` in dimension three, at every signature. These are the Ricci tensors of constant curvature
`1`, which fixes the constant `2 / (d - 2)` in front of `Λ`.
-/

open Module TauCeti.Manifold
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

example (hd : finrank ℝ E = 4) :
    g.IsVacuumEinstein cov 3 ↔ ∀ x, cov.ricciTensor x = (3 : ℝ) • (g x).toBilinForm := by
  rw [g.isVacuumEinstein_iff_ricciTensor_eq_smul cov (by lia), hd]
  norm_num

example (hd : finrank ℝ E = 3) :
    g.IsVacuumEinstein cov 1 ↔ ∀ x, cov.ricciTensor x = (2 : ℝ) • (g x).toBilinForm := by
  rw [g.isVacuumEinstein_iff_ricciTensor_eq_smul cov (by lia), hd]
  norm_num

/-- A metric of constant curvature `1` in dimension four solves the equations with `Λ = 3`. -/
example (hd : finrank ℝ E = 4)
    (h : ∀ x (u v w : TangentSpace I x),
      cov.curvatureTensor x u v w = (1 : ℝ) • (g x v w • u - g x u w • v)) :
    g.IsVacuumEinstein cov 3 := by
  rw [g.isVacuumEinstein_iff_ricciTensor_eq_smul cov (by lia)]
  intro x
  rw [g.ricciTensor_eq_of_curvatureTensor_eq_smul_apply_sub (h x), hd]
  norm_num
