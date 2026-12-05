/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Laplace.Kernel

/-!
# Mixtures of positive definite functions

An integral `z ↦ ∫ F x z dμ(x)` of positive definite functions `F x` on an additive group is
positive definite as soon as it exists at every point: its quadratic forms are integrals of
nonnegative quadratic forms. As an application, a continuous completely monotone function of the
squared norm, a mixture of Gaussians by Bernstein's theorem, is positive definite on any real
inner product space.

## Main results

* `TauCeti.isPositiveDefiniteSub_integral`: mixtures of positive definite functions.
* `TauCeti.isPositiveDefiniteSub_completelyMonotone_sq_norm`: `x ↦ f(‖x‖²)` is positive definite
  for a continuous completely monotone `f`.

Both results and their proofs follow `MSSS/RandomFields/SpaceTime.lean` and
`MSSS/RandomFields/Isotropic.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>).

## References

* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Proposition 1.1(5b).
* E. Spodarev (ed.), *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in
  Mathematics 2068, Springer, 2013, Theorem 9.14.
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate ComplexOrder NNReal

namespace TauCeti

/-- **Mixtures** of positive definite functions: if every `F x` is positive definite and
`x ↦ F x z` is `μ`-integrable for every `z`, then `z ↦ ∫ F x z dμ(x)` is positive definite. -/
theorem isPositiveDefiniteSub_integral {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} {F : X → G → ℂ} (hp : ∀ x, IsPositiveDefiniteSub (F x))
    (hi : ∀ z, Integrable (fun x ↦ F x z) μ) :
    IsPositiveDefiniteSub fun z ↦ ∫ x, F x z ∂μ := by
  refine isPositiveDefiniteSub_iff_forall_sum_nonneg.mpr fun n c v ↦ ?_
  let f (i j : Fin n) (x : X) := c i * conj (c j) * F x (v i - v j)
  have hf (i j : Fin n) : Integrable (f i j) μ := (hi _).const_mul _
  have hsum : Integrable (fun x ↦ ∑ i, ∑ j, f i j x) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j
  -- the quadratic form of the integral is the integral of the quadratic forms
  have heq : ∑ i, ∑ j, c i * conj (c j) * ∫ x, F x (v i - v j) ∂μ =
      ∫ x, ∑ i, ∑ j, f i j x ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hf i j]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  have hval (x : X) : 0 ≤ ∑ i, ∑ j, f i j x := (hp x).sum_nonneg c v
  have hre : ∫ x, (∑ i, ∑ j, f i j x).re ∂μ = (∫ x, ∑ i, ∑ j, f i j x ∂μ).re := integral_re hsum
  have him : ∫ x, (∑ i, ∑ j, f i j x).im ∂μ = (∫ x, ∑ i, ∑ j, f i j x ∂μ).im := integral_im hsum
  rw [heq, Complex.nonneg_iff, ← hre, ← him]
  refine ⟨integral_nonneg fun x ↦ (Complex.nonneg_iff.mp (hval x)).1, ?_⟩
  simp only [fun x ↦ (Complex.nonneg_iff.mp (hval x)).2.symm, integral_zero]

/-- A continuous completely monotone function of the squared norm is positive definite on a real
inner product space: by Bernstein's theorem it is a mixture of the Gaussians `e^{−r‖x‖²}`. -/
theorem isPositiveDefiniteSub_completelyMonotone_sq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → ℝ} (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    IsPositiveDefiniteSub fun x : E ↦ (f (‖x‖ ^ 2) : ℂ) := by
  obtain ⟨μ, hμ⟩ := exists_representsLaplace_of_isContinuousCompletelyMonotoneOnIoi hf
  have := hμ.isFiniteMeasure
  have hpd (r : ℝ≥0) : IsPositiveDefiniteSub fun x : E ↦
      ((Real.exp (-(‖x‖ ^ 2 * (r : ℝ))) : ℝ) : ℂ) := by
    apply isPositiveDefiniteSub_iff_posSemidef.mpr
    simpa only [← Complex.ofReal_neg, ← Complex.ofReal_exp, mul_comm] using
      (posSemidef_cexp_neg_mul_sq_norm (V := E) r.coe_nonneg)
  convert isPositiveDefiniteSub_integral (μ := μ) hpd
    (fun x ↦ (integrable_exp_neg_mul μ (sq_nonneg ‖x‖)).ofReal) using 2 with x
  rw [hμ.eq_laplaceTransform (sq_nonneg _), laplaceTransform_apply, integral_complex_ofReal]

end TauCeti
