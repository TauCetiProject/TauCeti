/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.OrthogonalPolynomials.Gaussian
import TauCeti.Analysis.OrthogonalPolynomials.Hankel
import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
import TauCeti.Probability.Distributions.LogNormal.MomentIndeterminacy

/-!
# Examples for the Hamburger moment problem

The moments of two distinct atoms determine the measure uniquely. Gaussian and log-normal
moments both have positive definite Hankel sections, yet the log-normal family gives
infinitely many solutions of one moment problem.
-/

open MeasureTheory ProbabilityTheory

namespace TauCeti

/-- The moments of `δ₀ + δ₁` have a singular section of size three and a unique solution. -/
example :
    let m := (fun k : ℕ => (0 : ℝ) ^ k) + fun k => (1 : ℝ) ^ k
    (hankelMatrix m 3).det = 0 ∧ ∃! μ : Measure ℝ, Represents μ m := by
  intro m
  have hd : (hankelMatrix m 3).det = 0 := by
    apply Matrix.det_zero_of_row_eq (by decide : (1 : Fin 3) ≠ 2)
    ext j
    simp [m, hankelMatrix_apply, pow_add]
  have h := (represents_dirac 0).add (represents_dirac 1)
  refine ⟨hd, _, h, fun ν hν => ?_⟩
  exact eq_of_representsUpTo_of_not_posDef (k := 2) (fun hp => hp.det_pos.ne' hd)
    (hν.representsUpTo _) (h.representsUpTo _)

open OrthogonalPolynomials in
/-- Every Hankel section of the standard Gaussian moments is positive definite. -/
example (n : ℕ) : (hankelMatrix (moment id · (gaussianReal 0 1)) n).PosDef := by
  exact posDef_hankelMatrix_iff_forall_hankelDet_pos.mpr fun k _ =>
    hankelDet_pos (isOrthogonalityMeasure_gaussianReal 0 one_ne_zero) k

open Probability in
/-- The log-normal moments have positive definite sections of every size and infinitely
many representing measures. -/
example :
    let m := fun k : ℕ => Real.exp ((k : ℝ) ^ 2 / 2)
    (∀ n, (hankelMatrix m n).PosDef) ∧ {μ : Measure ℝ | Represents μ m}.Infinite := by
  intro m
  have hinf : {μ : Measure ℝ | Represents μ m}.Infinite := by
    refine Set.infinite_of_injOn_mapsTo injOn_logNormalMomentPerturbation ?_
      (Set.Icc_infinite (by norm_num))
    intro ε hε
    exact represents_iff.mpr fun k =>
      ⟨integrable_pow_logNormalMomentPerturbation (abs_le.mpr hε) k,
        integral_pow_logNormalMomentPerturbation (abs_le.mpr hε) k⟩
  refine ⟨fun n => ?_, hinf⟩
  obtain ⟨μ, hμ, ν, hν, hne⟩ := hinf.nontrivial
  cases n with
  | zero => simp [posDef_hankelMatrix_iff_forall_hankelDet_pos]
  | succ k =>
    by_contra h
    exact hne (eq_of_representsUpTo_of_not_posDef h
      (Represents.representsUpTo hμ _) (Represents.representsUpTo hν _))

end TauCeti
