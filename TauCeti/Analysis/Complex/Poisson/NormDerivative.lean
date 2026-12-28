/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
public import TauCeti.MeasureTheory.Integral.Entropy.LpNorm
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Entropy dissipation along Poisson polynomials

For strictly positive real trigonometric polynomials `f`, the function
`t ↦ log ‖u_t‖_{q(t)}` with `u_t = P_exp(-t) f` is differentiable within nonnegative
times, with a right derivative at zero. Writing `L` for the positive Fourier generator,
whose symbol is `|n|`, its derivative at `t` is
`((q'/q²) Ent(u_t^q) - ∫ u_t^(q-1) P_exp(-t)(L f)) / ∫ u_t^q`, with `q = q(t)`.

This identifies the two terms needed to combine logarithmic Sobolev and Markov
form inequalities along the exponent path `q(t) = 1 + (p - 1) exp(2t)`.
The exponent only has to be positive at the evaluation time and differentiable there within
nonnegative times. Positivity of the polynomial is likewise required only at the evaluation
time; positive initial data satisfy this condition because the Poisson operator preserves
strict positivity.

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

/-- The derivative within `[0, ∞)` of `r ↦ log ‖P_exp(-r) f‖_{q(r)}` for the real
trigonometric polynomial `f`, expressed through the entropy of `u_t^q(t)`, where
`u_t = P_exp(-t) f`, and the pairing of `u_t^(q(t)-1)` with the positive generator,
normalized by `∫ u_t^q(t)`. The positive generator, with symbol `|n|`, is applied to the
initial polynomial before Poisson dilation. Positivity is needed only at the evaluation
time. At time zero, both the assumption on `q` and the conclusion are right derivatives. -/
theorem hasDerivWithinAt_log_lpNorm_poissonDilation_re_sum_fourier
    (s : Finset ℤ) (a : ℤ → ℂ)
    {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivWithinAt q q' (Set.Ici 0) t) (hqt : 0 < q t)
    (ht : 0 ≤ t)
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
    rw [poissonDilation_re_sum_fourier (Real.exp_pos (-r)).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))]
    simp only [neg_mul, ← mul_neg, Real.exp_natCast_mul]
  have hdg (r : ℝ) (x : UnitAddCircle) :
      HasDerivAt (fun v ↦ g (v, x)) (g' (r, x)) r := by
    convert HasDerivAt.fun_sum (u := s) (fun n _ ↦
      (Real.hasDerivAt_exp_mul (-(n.natAbs : ℝ)) r).mul_const
        (a n * AddCircle.fourier n x).re) using 1
    simp only [g', ← Finset.sum_neg_distrib, neg_mul, mul_assoc]
  have hgp (x : UnitAddCircle) : 0 < g (t, x) := by
    simpa only [g, ← heq a t ht x] using hpos x
  -- The entropy formula needs a two-sided derivative, so extend `q` affinely to negative times.
  let Q : ℝ → ℝ := (Set.Ici 0).piecewise q fun r ↦ q t + q' * (r - t)
  have hQt : Q t = q t := Set.piecewise_eq_of_mem _ _ _ ht
  have hQ : HasDerivAt Q q' t := by
    rw [← hasDerivWithinAt_univ, ← Set.union_compl_self (Set.Ici 0)]
    refine (hq.congr (Set.piecewise_eqOn _ _ _) hQt).union
      (HasDerivWithinAt.congr ?_ (Set.piecewise_eqOn_compl _ _ _) (hQt.trans (by simp)))
    simpa using ((((hasDerivAt_id t).sub_const t).const_mul q').const_add (q t)).hasDerivWithinAt
  have hd := hasDerivAt_log_lpNorm_of_continuousOn (μ := AddCircle.haarAddCircle)
    (U := Set.univ) (g := g) (g' := g') (by simp)
    (by fun_prop) (by fun_prop) (fun r _ x ↦ hdg r x) hQ hgp (hQt.symm ▸ hqt)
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
  simp only [hQt, hval, hgen, mul_neg, integral_neg, ← sub_eq_add_neg] at hd
  refine hd.hasDerivWithinAt.congr_of_mem (fun r hr ↦ ?_) ht
  simp only [Q, Set.piecewise_eq_of_mem _ _ _ hr, g, funext (heq a r hr)]

end Finset
