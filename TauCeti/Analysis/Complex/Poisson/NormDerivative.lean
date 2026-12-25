/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
public import TauCeti.MeasureTheory.Integral.Entropy.LpNorm
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Entropy dissipation along Poisson polynomials

For strictly positive real trigonometric polynomials, the logarithm of the norm of
`P_exp(-t) f` with a varying exponent is differentiable at every nonnegative time,
with a right derivative at zero. Its derivative is the entropy term minus the
pairing with the positive Fourier generator, whose symbol is `|n|`.

This identifies the two terms needed to combine logarithmic Sobolev and Markov
form inequalities along the exponent path `q(t) = 1 + (p - 1) exp(2t)`.
The exponent may be any differentiable positive function. Positivity is required
only at the evaluation time; positive initial data satisfy this condition because
the Poisson operator preserves strict positivity.

The proof uses the entropy differentiation formula
`MeasureTheory.hasDerivAt_log_lpNorm_of_continuousOn` and the finite Fourier
multiplier formula `TauCeti.poissonDilation_sum_fourier`.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on
  the circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Finset

open TauCeti

/-- The entropy derivative of a Poisson polynomial with a varying exponent. The
positive generator is applied to the initial polynomial before Poisson dilation.
Positivity is needed only at the evaluation time. The derivative within nonnegative
times includes the right derivative at zero. -/
theorem hasDerivWithinAt_log_lpNorm_poissonDilation_sum_fourier
    (s : Finset ℤ) (a : ℤ → ℂ)
    {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t) (hqt : 0 < q t) (ht : 0 ≤ t)
    (hpos : ∀ x : UnitAddCircle, 0 < poissonDilation (Real.exp (-t))
      (fun y : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n y).re) x) :
    let f := fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re
    let Lf := fun x : UnitAddCircle ↦
      (∑ n ∈ s, (n.natAbs : ℂ) * a n * AddCircle.fourier n x).re
    let u := fun r : ℝ ↦ poissonDilation (Real.exp (-r)) f
    HasDerivWithinAt
      (fun r ↦ Real.log (lpNorm (u r) (.ofReal (q r)) AddCircle.haarAddCircle))
      ((q' / q t ^ 2 * AddCircle.haarAddCircle.entropy (fun x ↦ u t x ^ q t) -
        ∫ x, u t x ^ (q t - 1) * poissonDilation (Real.exp (-t)) Lf x
          ∂AddCircle.haarAddCircle) /
        (∫ x, u t x ^ q t ∂AddCircle.haarAddCircle)) (Set.Ici 0) t := by
  let g : ℝ × UnitAddCircle → ℝ := fun z ↦
    ∑ n ∈ s, Real.exp (-(n.natAbs : ℝ) * z.1) * (a n * AddCircle.fourier n z.2).re
  let g' : ℝ × UnitAddCircle → ℝ := fun z ↦
    -∑ n ∈ s, (n.natAbs : ℝ) * Real.exp (-(n.natAbs : ℝ) * z.1) *
      (a n * AddCircle.fourier n z.2).re
  have heq (b : ℤ → ℂ) (r : ℝ) (hr : 0 ≤ r) (x : UnitAddCircle) :
      poissonDilation (Real.exp (-r))
        (fun y : UnitAddCircle ↦ (∑ n ∈ s, b n * AddCircle.fourier n y).re) x =
      ∑ n ∈ s, Real.exp (-(n.natAbs : ℝ) * r) * (b n * AddCircle.fourier n x).re := by
    have hi : Integrable (fun y : UnitAddCircle ↦ ∑ n ∈ s, b n * AddCircle.fourier n y)
        AddCircle.haarAddCircle := (by fun_prop : Continuous _).integrable_of_compactSpace
    have hc := Complex.reCLM.poissonDilation_comp (Real.exp_pos (-r)).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) hi
    simp only [Function.comp_def, Complex.reCLM_apply] at hc
    rw [congrFun hc x,
      poissonDilation_sum_fourier (Real.exp_pos (-r)).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)), ← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply]
    apply Finset.sum_congr rfl
    intro n _
    rw [neg_mul, ← mul_neg, Real.exp_natCast_mul, ← Complex.ofReal_pow]
    rw [mul_comm (b n), mul_assoc, Complex.re_ofReal_mul]
  have hdg (r : ℝ) (x : UnitAddCircle) :
      HasDerivAt (fun v ↦ g (v, x)) (g' (r, x)) r := by
    convert HasDerivAt.fun_sum (u := s) (fun n _ ↦
      (Real.hasDerivAt_exp_mul (-(n.natAbs : ℝ)) r).mul_const
        (a n * AddCircle.fourier n x).re) using 1
    simp only [g', ← Finset.sum_neg_distrib, neg_mul, mul_assoc]
  have hgp (x : UnitAddCircle) : 0 < g (t, x) := by
    simpa only [g, ← heq a t ht x] using hpos x
  have hd := hasDerivAt_log_lpNorm_of_continuousOn (μ := AddCircle.haarAddCircle)
    (U := Set.univ) (g := g) (g' := g') (by simp)
    (by fun_prop) (by fun_prop) (fun r _ x ↦ hdg r x) hq hgp hqt
  have hgen (x : UnitAddCircle) : g' (t, x) =
      -poissonDilation (Real.exp (-t))
        (fun y : UnitAddCircle ↦
          (∑ n ∈ s, (n.natAbs : ℂ) * a n * AddCircle.fourier n y).re) x := by
    rw [heq _ t ht x]
    simp only [g', Complex.natCast_re, Complex.natCast_im, Complex.mul_re,
      zero_mul, sub_zero, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hval (x : UnitAddCircle) : g (t, x) = poissonDilation (Real.exp (-t))
      (fun y : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n y).re) x :=
    (heq a t ht x).symm
  simp only [hval, hgen, mul_neg, integral_neg, ← sub_eq_add_neg] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (fun r hr ↦ congrArg
    (fun f ↦ Real.log (lpNorm f (.ofReal (q r)) AddCircle.haarAddCircle))
      (funext (heq a r hr))) ht

end Finset
