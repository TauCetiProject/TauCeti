/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Calculus.FDeriv.Cofactor
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic

/-!
# The cofactor rows of a Jacobian matrix as solenoidal fields

By Laplace expansion (`TauCeti.det_fderiv_eq_inner_fderivCofactorRow_gradient`) the Jacobian
determinant of `u : ℝⁿ → ℝⁿ` is the inner product of the `i`-th cofactor row
`TauCeti.fderivCofactorRow u i` with the gradient of the `i`-th component of `u`. The div–curl lemma
of Coifman, Lions, Meyer and Semmes applies to such a product when the first factor is solenoidal.
This file proves that for `C²` maps, from the pointwise Piola identity
`TauCeti.sum_fderiv_fderivCofactorRow_eq_zero`.

## Main results

* `ContDiffOn.isSolenoidalOn_fderivCofactorRow`: if `u` is `C²` on an open set `Ω`, its cofactor
  rows are solenoidal on `Ω`, for every additive Haar measure.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) 72 (1993), 247–286.
-/

public section

open MeasureTheory TopologicalSpace TauCeti

variable {n : ℕ}

/-- **The Piola identity in the sense of distributions.** If `u : ℝⁿ → ℝⁿ` is `C²` on an open set
`Ω`, then each of its cofactor rows is a solenoidal field on `Ω`, for every additive Haar
measure. -/
theorem ContDiffOn.isSolenoidalOn_fderivCofactorRow {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 2 u Ω)
    (i : Fin n) : IsSolenoidalOn μ Ω (fderivCofactorRow u i) := by
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have hσ : ContDiffOn ℝ 1 (fderivCofactorRow u i) Ω :=
    hu.fderivCofactorRow_of_isOpen Ω.isOpen (by norm_num) i
  refine hσ.isSolenoidalOn_iff.2 fun x hx ↦ ?_
  have hx' := Ω.isOpen.mem_nhds hx
  rw [trace_fderiv_eq_sum_fderiv_apply_single ((hσ.contDiffAt hx').differentiableAt one_ne_zero)]
  exact sum_fderiv_fderivCofactorRow_eq_zero
    ((Ω.isOpen.eventually_mem hx).mono fun y hy ↦
      (hu.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt two_ne_zero)
    ((hdu.contDiffAt hx').differentiableAt one_ne_zero) i
