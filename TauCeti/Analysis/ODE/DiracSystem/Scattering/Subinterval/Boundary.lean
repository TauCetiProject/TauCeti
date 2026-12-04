/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.NonlinearFourier
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Subinterval.Limit

/-!
# The boundary function of the non-linear Fourier transform of a cut-off potential

For `0 ≤ s ≤ t`, the non-linear Fourier transform of the cut-off potential `q 1_{(s, t)}` is
`e^{2isz} b_{s→t}(z) / a_{s→t}(z)` on the closed upper half-plane
(`TauCeti.diracScatteringRhoLimit_indicator_Ioo`), where `a_{s→t}`, `b_{s→t}` are the scattering
functions of `q(s + ·)` at time `t - s`. Since the cut-off potential is integrable, its boundary
function `q^*` is the restriction of the transform to `ℝ`, so for every real `x`

* `(q 1_{(s, t)})^*(x) = e^{2isx} b_{s→t}(x) / a_{s→t}(x)`
  (`TauCeti.diracNonlinearFourierBoundary_indicator_Ioo`);
* in terms of the scattering functions of `q` at the endpoints,
  `(q 1_{(s, t)})^*(x) = (b(t, x) a(s, x) - a(t, x) b(s, x)) /
  (a(t, x) conj a(s, x) - b(t, x) conj b(s, x))`
  (`TauCeti.diracNonlinearFourierBoundary_indicator_Ioo_eq_div`).

Checks: equal endpoints give `0`, and `s = 0` gives the truncation `b(t, x) / a(t, x)`
(`TauCeti.diracNonlinearFourierBoundary_indicator_Ioo_self`,
`TauCeti.diracNonlinearFourierBoundary_indicator_Ioo_zero`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*,
  Ann. of Math. 199 (2024), 741–793, Section 9.
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {s t : ℝ}

/-- The cut-off potential `q 1_{(s, t)}` is integrable on `[0, ∞)`. -/
private theorem integrableOn_Ici_indicator_Ioo (hq : IntegrableOn q (Icc s t)) :
    IntegrableOn ((Ioo s t).indicator q) (Ici 0) :=
  ((hq.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo).integrableOn

/-- **The boundary function of a cut-off potential.** For `0 ≤ s ≤ t` and real `x`,
`(q 1_{(s, t)})^*(x) = e^{2isx} b_{s→t}(x) / a_{s→t}(x)`, where `a_{s→t}`, `b_{s→t}` are the
scattering functions of `q(s + ·)` at time `t - s`. -/
theorem diracNonlinearFourierBoundary_indicator_Ioo (hq : IntegrableOn q (Icc s t)) (hs : 0 ≤ s)
    (hst : s ≤ t) (x : ℝ) :
    diracNonlinearFourierBoundary ((Ioo s t).indicator q) x =
      exp (2 * I * (s * x)) *
        (diracScatteringB (fun u ↦ q (s + u)) (t - s) x /
          diracScatteringA (fun u ↦ q (s + u)) (t - s) x) := by
  rw [diracNonlinearFourierBoundary_eq_of_integrable (integrableOn_Ici_indicator_Ioo hq) x,
    diracScatteringRhoLimit_indicator_Ioo hq hs hst (by simp)]

/-- **The boundary function of a cut-off potential, from the endpoints.** If `q` is integrable
on `[0, t]` and `0 ≤ s ≤ t`, then for real `x`
`(q 1_{(s, t)})^*(x) = (b(t, x) a(s, x) - a(t, x) b(s, x)) /
(a(t, x) conj a(s, x) - b(t, x) conj b(s, x))`. -/
theorem diracNonlinearFourierBoundary_indicator_Ioo_eq_div (hq : IntegrableOn q (Icc 0 t))
    (hs : s ∈ Icc 0 t) (x : ℝ) :
    diracNonlinearFourierBoundary ((Ioo s t).indicator q) x =
      (diracScatteringB q t x * diracScatteringA q s x -
          diracScatteringA q t x * diracScatteringB q s x) /
        (diracScatteringA q t x * conj (diracScatteringA q s x) -
          diracScatteringB q t x * conj (diracScatteringB q s x)) := by
  have hB := mul_diracScatteringB_comp_add_eq_sub hq hs x
  have hA := diracScatteringA_comp_add_eq_sub hq hs x
  rw [conj_ofReal] at hA
  rw [diracNonlinearFourierBoundary_indicator_Ioo (hq.mono_set (Icc_subset_Icc_left hs.1)) hs.1
    hs.2 x, ← mul_div_assoc, hB, hA]

/-- Check: equal endpoints give the zero potential, whose boundary function vanishes. -/
theorem diracNonlinearFourierBoundary_indicator_Ioo_self (x : ℝ) :
    diracNonlinearFourierBoundary ((Ioo t t).indicator q) x = 0 := by
  rw [Ioo_self, indicator_empty]
  exact diracNonlinearFourierBoundary_zero_potential x

/-- Check: for `s = 0` the cut-off potential `q 1_{(0, t)}` has boundary function the
truncation `b(t, x) / a(t, x)`. -/
theorem diracNonlinearFourierBoundary_indicator_Ioo_zero (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (x : ℝ) :
    diracNonlinearFourierBoundary ((Ioo 0 t).indicator q) x =
      diracScatteringB q t x / diracScatteringA q t x := by
  rw [diracNonlinearFourierBoundary_indicator_Ioo hq le_rfl ht x]
  simp

end TauCeti
