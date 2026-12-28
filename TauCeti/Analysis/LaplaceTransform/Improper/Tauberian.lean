/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.Asymptotics.BoundedOscillation
import TauCeti.Analysis.LaplaceTransform.Tauberian
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Tauberian theorems for the improper Laplace transform at the origin

Let `f : ℝ → E` take values in a complex Banach space and be locally integrable on `[0, ∞)`, and
let `F = TauCeti.improperLaplace f` be its improper Laplace transform. This file states two
Tauberian theorems of `TauCeti.Analysis.LaplaceTransform.Tauberian` for `F`:

* if `t ‖f(u) - f(t)‖ ≤ M` whenever `τ ≤ t ≤ u ≤ t + δ`, for some `δ > 0`, and `x F(x) → A` as
  real `x → 0+`, then `f(t) → A`;
* if `∫_t^{t+δ} r ‖f(r)‖ dr ≤ M` for all `t ≥ τ`, for some `δ > 0`, and `F(x) → A` as real
  `x → 0+`, then the improper integral `∫₀^∞ f` converges to `A`.

Neither theorem assumes that the improper transform converges. Under either bound the Laplace
integral of `f` converges absolutely at every real `x > 0`, so `F(x)` is the Lebesgue integral
`∫₀^∞ e^{-xt} f(t) dt` there (`TauCeti.improperLaplace_ofReal_eq_integral`), and the theorems
follow from their versions for that integral.

## Main results

* `TauCeti.tendsto_of_tendsto_smul_improperLaplace`: the Tauberian theorem for the function itself.
* `TauCeti.hasImproperLaplace_zero_of_tendsto_improperLaplace_of_forall_integral_mul_norm_le`: the
  Tauberian theorem for the primitive.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser, 2011, Theorem 4.2.14 (p. 255) and Theorem 4.2.15 (p. 256).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {τ M : ℝ} {A : E}

/-- **A Tauberian theorem for the function itself**, for the improper Laplace transform. Let `f`
be locally integrable on `[0, ∞)`, with values in a complex Banach space, and let
`t ‖f(u) - f(t)‖ ≤ M` whenever `τ ≤ t ≤ u ≤ t + δ`, for some `δ > 0`. If `x F(x) → A` as real
`x → 0+`, where `F` is the improper Laplace transform of `f`, then `f(t) → A` as `t → ∞`. -/
theorem tendsto_of_tendsto_smul_improperLaplace (hf : LocallyIntegrableOn f (Ici 0)) {δ : ℝ}
    (hδ : 0 < δ) (hM : ∀ t ≥ τ, ∀ u ∈ Icc t (t + δ), t * ‖f u - f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ x • improperLaplace f x) (𝓝[>] 0) (𝓝 A)) :
    Tendsto f atTop (𝓝 A) :=
  tendsto_of_tendsto_smul_integral_exp_neg_mul_smul hf hδ hM
    (hA.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ by
      rw [improperLaplace_ofReal_eq_integral (integrableOn_exp_neg_mul_smul_of_isBigO_id hf
        (isBigO_id_of_forall_mul_norm_sub_le hδ hM) hx)]))

/-- **The Tauberian theorem for the primitive.** Let `f` be locally integrable on `[0, ∞)`, with
values in a complex Banach space, and let `∫_t^{t+δ} r ‖f(r)‖ dr ≤ M` for all `t ≥ τ`, for some
`δ > 0`. If `F(x) → A` as real `x → 0+`, where `F` is the improper Laplace transform of `f`, then
the improper integral `∫₀^∞ f` converges to `A`. -/
theorem hasImproperLaplace_zero_of_tendsto_improperLaplace_of_forall_integral_mul_norm_le
    (hf : LocallyIntegrableOn f (Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (hM : ∀ t ≥ τ, ∫ r in t..t + δ, r * ‖f r‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ improperLaplace f x) (𝓝[>] 0) (𝓝 A)) :
    HasImproperLaplace f 0 A := by
  have h :=
    tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul_of_forall_integral_mul_norm_le
      hf hδ hM (hA.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦
        improperLaplace_ofReal_eq_integral
          (integrableOn_exp_neg_mul_smul_of_forall_integral_mul_norm_le hf hδ hM hx)))
  exact ⟨hf, by simpa using h⟩

end TauCeti
