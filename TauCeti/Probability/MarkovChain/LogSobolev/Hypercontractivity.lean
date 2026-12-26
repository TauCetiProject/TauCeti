/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Finite.LpNorm
public import TauCeti.Probability.MarkovChain.LogSobolev.Basic

/-!
# The derivative of `‖g‖_q` along the generator of a reversible chain

This file contains the differential inequality at the heart of Gross's theorem: a logarithmic
Sobolev inequality makes the derivative of the `L^{q(t)}` norms of a solution of the backward
equation nonpositive at each time when `q (t) = 1 + e ^ (4 c t)`. Integrating this pointwise sign
is what makes those norms nonincreasing; that step is carried out in
`TauCeti.Probability.MarkovChain.LogSobolev.Gross`.

For a kernel `κ` on a finite state space, a probability measure `π`, a constant
`c ≤ α = Kernel.logSobolevConstant κ π`, a nonnegative function `g` and `q ≥ 1`, the logarithmic
Sobolev inequality applied to `g ^ (q / 2)` and the Stroock–Varopoulos inequality give
`4 c (q - 1) / q² · Ent_π(g ^ q) ≤ E(g, g ^ (q - 1))`
(`ProbabilityTheory.Kernel.mul_entropy_rpow_le_dirichletBilinForm`).

If `κ` is a Markov kernel reversible for `π`, and `g s` is a positive path whose derivative at
`t` is the generator applied to it, `(P - 1) g t`, then the derivative of `N(s) = ‖g s‖_{q s}` at
`t` is `N ^ (1 - q) (q′ / q² · Ent_π(g ^ q) - E(g, g ^ (q - 1)))`
(`ProbabilityTheory.Kernel.IsReversible.hasDerivAt_lpNorm_ofReal`). At `q = 2` this is
`N⁻¹ (q′ / 4 · Ent_π(g²) - E(g))`
(`ProbabilityTheory.Kernel.IsReversible.hasDerivAt_lpNorm_ofReal_of_eq_two`), which for `q′ = 4 c`
and `‖g‖₂ = 1` is `c Ent_π(g²) - E(g)`. When `q′ = 4 c (q - 1)`, as for `q (s) = 1 + e ^ (4 c s)`,
and `c ≤ α`, the derivative is nonpositive
(`ProbabilityTheory.Kernel.IsReversible.exists_hasDerivAt_lpNorm_ofReal_nonpos`).

## References

* L. Gross, *Logarithmic Sobolev inequalities*, American Journal of Mathematics 97 (1975),
  1061–1083.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4, Theorem 24 and its proof.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Annals of Applied Probability 6 (1996), 695–750.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} {π : Measure S}

/-- **A logarithmic Sobolev inequality for powers.** For a probability measure `π`, a constant
`c` at most the logarithmic Sobolev constant, a nonnegative function `g` and `q ≥ 1`,
`4 c (q - 1) / q² · Ent_π(g ^ q) ≤ E(g, g ^ (q - 1))`. This combines the logarithmic Sobolev
inequality for `g ^ (q / 2)` with the Stroock–Varopoulos inequality. -/
theorem mul_entropy_rpow_le_dirichletBilinForm [IsProbabilityMeasure π] {c q : ℝ}
    (hc : c ≤ κ.logSobolevConstant π) {g : S → ℝ} (hg : 0 ≤ g) (hq : 1 ≤ q) :
    4 * c * (q - 1) / q ^ 2 * π.entropy (fun x => g x ^ q) ≤
      κ.dirichletBilinForm π g (fun x => g x ^ (q - 1)) := by
  have hsq : (fun x => (g x ^ (q / 2)) ^ 2) = fun x => g x ^ q := by
    funext x
    rw [← Real.rpow_mul_natCast (hg x)]
    norm_num
  have hent := π.entropy_sq_nonneg_finite fun x => g x ^ (q / 2)
  have hlsi := κ.logSobolevConstant_mul_entropy_sq_le_dirichletForm π fun x => g x ^ (q / 2)
  rw [hsq] at hent hlsi
  have hk : 0 ≤ 4 * (q - 1) / q ^ 2 := div_nonneg (by linarith) (sq_nonneg q)
  calc 4 * c * (q - 1) / q ^ 2 * π.entropy (fun x => g x ^ q)
      = 4 * (q - 1) / q ^ 2 * (c * π.entropy (fun x => g x ^ q)) := by ring
    _ ≤ 4 * (q - 1) / q ^ 2 * κ.dirichletForm π (fun x => g x ^ (q / 2)) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc hent).trans hlsi) hk
    _ ≤ κ.dirichletBilinForm π g (fun x => g x ^ (q - 1)) :=
        mul_dirichletForm_rpow_div_two_le_dirichletBilinForm κ π hg hq

variable [IsMarkovKernel κ]

/-- **The derivative of `‖g‖_q` along the generator.** Let `κ` be a Markov kernel reversible for
a finite measure `π`, and `g s` a path of functions whose derivative at `t` is
`(P - 1) g t`, with `P` the transition matrix, and `q s` a path of exponents with derivative `q′`
at `t`. If `g t` is positive and `q t > 0`, then `N(s) = ‖g s‖_{q s}` has derivative
`N(t) ^ (1 - q) (q′ / q² · Ent_π(g ^ q) - E(g, g ^ (q - 1)))` at `t`, where `g = g t` and
`q = q t`. -/
theorem IsReversible.hasDerivAt_lpNorm_ofReal [IsFiniteMeasure π] (hrev : κ.IsReversible π)
    {g : ℝ → S → ℝ} {q : ℝ → ℝ} {q' t : ℝ}
    (hg : ∀ x, HasDerivAt (fun s => g s x) ((κ.transitionMatrix *ᵥ g t) x - g t x) t)
    (hq : HasDerivAt q q' t) (hgpos : ∀ x, 0 < g t x) (hqpos : 0 < q t) :
    HasDerivAt (fun s => lpNorm (g s) (ENNReal.ofReal (q s)) π)
      (lpNorm (g t) (ENNReal.ofReal (q t)) π ^ (1 - q t) *
        (q' / q t ^ 2 * π.entropy (fun x => g t x ^ q t) -
          κ.dirichletBilinForm π (g t) (fun x => g t x ^ (q t - 1)))) t := by
  refine (MeasureTheory.hasDerivAt_lpNorm_ofReal hg hq hgpos hqpos).congr_deriv ?_
  have hsum : ∑ x, π.real {x} * g t x ^ (q t - 1) * ((κ.transitionMatrix *ᵥ g t) x - g t x) =
      ∑ x, g t x ^ (q t - 1) * (κ.transitionMatrix *ᵥ g t) x * π.real {x} -
        ∑ x, g t x ^ (q t - 1) * g t x * π.real {x} := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [dirichletBilinForm_comm, hrev.dirichletBilinForm_eq_sum_sub_sum_mulVec, hsum]
  ring

/-- **The derivative of `‖g‖_q` along the generator at `q = 2`.** Under the hypotheses of
`ProbabilityTheory.Kernel.IsReversible.hasDerivAt_lpNorm_ofReal`, if `q t = 2` then
`N(s) = ‖g s‖_{q s}` has derivative `N(t)⁻¹ (q′ / 4 · Ent_π(g²) - E(g))` at `t`, where
`g = g t`. -/
theorem IsReversible.hasDerivAt_lpNorm_ofReal_of_eq_two [IsFiniteMeasure π]
    (hrev : κ.IsReversible π) {g : ℝ → S → ℝ} {q : ℝ → ℝ} {q' t : ℝ}
    (hg : ∀ x, HasDerivAt (fun s => g s x) ((κ.transitionMatrix *ᵥ g t) x - g t x) t)
    (hq : HasDerivAt q q' t) (hgpos : ∀ x, 0 < g t x) (hq2 : q t = 2) :
    HasDerivAt (fun s => lpNorm (g s) (ENNReal.ofReal (q s)) π)
      ((lpNorm (g t) 2 π)⁻¹ *
        (q' / 4 * π.entropy (fun x => g t x ^ 2) - κ.dirichletForm π (g t))) t := by
  convert hrev.hasDerivAt_lpNorm_ofReal hg hq hgpos (by rw [hq2]; norm_num) using 1
  simp only [hq2, ENNReal.ofReal_ofNat, Real.rpow_two]
  norm_num [Real.rpow_neg_one, dirichletBilinForm_self]

/-- **Nonpositive derivative of `‖g‖_q` along the generator.** Let `κ` be a Markov kernel
reversible for a probability measure `π`, `c` at most its logarithmic Sobolev constant, and `g s`,
`q s` paths as in `ProbabilityTheory.Kernel.IsReversible.hasDerivAt_lpNorm_ofReal`, with
`q t ≥ 1` and `q′ = 4 c (q t - 1)`, as for `q (s) = 1 + e ^ (4 c s)`. Then `s ↦ ‖g s‖_{q s}` has a
nonpositive derivative at `t`. -/
theorem IsReversible.exists_hasDerivAt_lpNorm_ofReal_nonpos [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) {c : ℝ} (hc : c ≤ κ.logSobolevConstant π) {g : ℝ → S → ℝ}
    {q : ℝ → ℝ} {q' t : ℝ}
    (hg : ∀ x, HasDerivAt (fun s => g s x) ((κ.transitionMatrix *ᵥ g t) x - g t x) t)
    (hq : HasDerivAt q q' t) (hq' : q' = 4 * c * (q t - 1)) (hgpos : ∀ x, 0 < g t x)
    (hq1 : 1 ≤ q t) :
    ∃ d ≤ 0, HasDerivAt (fun s => lpNorm (g s) (ENNReal.ofReal (q s)) π) d t := by
  refine ⟨_, ?_, hrev.hasDerivAt_lpNorm_ofReal hg hq hgpos (by linarith)⟩
  refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg lpNorm_nonneg _) (sub_nonpos.2 ?_)
  have key := mul_entropy_rpow_le_dirichletBilinForm (κ := κ) hc (fun x => (hgpos x).le) hq1
  calc q' / q t ^ 2 * π.entropy (fun x => g t x ^ q t)
      = 4 * c * (q t - 1) / q t ^ 2 * π.entropy (fun x => g t x ^ q t) := by rw [hq']
    _ ≤ _ := key

end ProbabilityTheory.Kernel
