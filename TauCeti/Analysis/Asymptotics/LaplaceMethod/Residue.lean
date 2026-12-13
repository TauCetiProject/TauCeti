/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.ComplexPower
public import TauCeti.Analysis.Asymptotics.LaplaceMethod.Coefficients
public import TauCeti.Analysis.Contour.Residue.Basic

import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# The residue formula for the coefficients of Laplace's method

At an endpoint `a`, write the phase increment as `(z - a) ^ μ * P z` and the amplitude as
`(z - a) ^ (lam - 1) * Q z`. For analytic `P` and `Q` with `P a ≠ 0`, the coefficient `bₛ`
of Laplace's method can be read from a meromorphic germ. The powers of `z - a` combine to
give an integer exponent `-s - 1`, so only the power of `P` needs a branch choice.

* `Asymptotics.laplaceCoeff_eq_residue` gives the formula for any analytic logarithm of `P`.
* `Asymptotics.exists_laplaceCoeff_eq_residue` realizes any prescribed logarithm of `P a`
  by a single local branch valid for every coefficient.

## References

* F. W. J. Olver and R. Wong, NIST Digital Library of Mathematical Functions,
  [§2.3(iii), equation 2.3.18](https://dlmf.nist.gov/2.3.E18).
-/

public section

open Complex Filter Metric TauCeti TauCeti.Contour Topology

namespace Asymptotics

variable {P Q L : ℂ → ℂ} {a : ℂ}

/-- **Residue formula for Laplace's method** (DLMF 2.3.18). For an analytic amplitude factor
`Q` and a local analytic logarithm `L` of the phase factor `P`, the coefficient on the branch
`L a` is `1 / μ` times the residue at `a` of `Q(z) exp(-(lam + s) L(z) / μ) / (z - a)^(s+1)`. -/
theorem laplaceCoeff_eq_residue (hQ : AnalyticAt ℂ Q a) (hL : AnalyticAt ℂ L a)
    (hP : exp ∘ L =ᶠ[𝓝 a] P) (μ : ℝ) (lam : ℂ) (s : ℕ) :
    laplaceCoeff μ lam (L a) (taylorSeries P a) (taylorSeries Q a) s =
      (μ : ℂ)⁻¹ * residue
        (fun z ↦ Q z * exp (-(lam + s) / μ * L z) / (z - a) ^ (s + 1)) a := by
  let r := -(lam + s) / (μ : ℂ)
  have hr : AnalyticAt ℂ (fun z ↦ exp (r * L z)) a := (analyticAt_const.mul hL).cexp'
  have hseries : taylorSeries (Q * fun z ↦ exp (r * L z)) a =
      taylorSeries Q a * (taylorSeries P a).formalCpow (L a) r := by
    rw [taylorSeries_mul hQ hr, taylorSeries_cexp_const_mul hL, taylorSeries_congr hP]
  rw [laplaceCoeff_def, ← hseries, (hQ.mul hr).coeff_taylorSeries_eq_iteratedDeriv_div]
  congr 1
  simpa only [Pi.mul_apply, r] using (residue_div_sub_pow_of_analyticAt (hQ.mul hr) s).symm

/-- Every choice `ℓ` of logarithm of `P a` gives an analytic branch on a disc about `a`
that realizes the residue formula simultaneously for all exponents and indices. -/
theorem exists_laplaceCoeff_eq_residue (hP : AnalyticAt ℂ P a) (hQ : AnalyticAt ℂ Q a)
    {ℓ : ℂ} (hℓ : exp ℓ = P a) :
    ∃ R > 0, ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball a R) ∧ L a = ℓ ∧
      Set.EqOn (exp ∘ L) P (ball a R) ∧ ∀ (μ : ℝ) (lam : ℂ) (s : ℕ),
        laplaceCoeff μ lam ℓ (taylorSeries P a) (taylorSeries Q a) s =
          (μ : ℂ)⁻¹ * residue
            (fun z ↦ Q z * exp (-(lam + s) / μ * L z) / (z - a) ^ (s + 1)) a := by
  have hne : P a ≠ 0 := hℓ ▸ exp_ne_zero ℓ
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp
    (hP.eventually_analyticAt.and (hP.continuousAt.eventually_ne hne))
  have ha : AnalyticOnNhd ℂ P (ball a R) := fun _ hz ↦ (hb hz).1
  obtain ⟨L, hL, hLa, heq⟩ := ha.exists_eqOn_exp_comp_ball (fun _ hz ↦ (hb hz).2) hℓ
  refine ⟨R, hR, L, hL, hLa, heq, ?_⟩
  rw [← hLa]
  exact laplaceCoeff_eq_residue hQ (hL a (mem_ball_self hR))
    (heq.eventuallyEq_of_mem (ball_mem_nhds a hR))

end Asymptotics
