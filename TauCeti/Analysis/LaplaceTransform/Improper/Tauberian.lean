/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.Asymptotics.BoundedOscillation
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.Analysis.LaplaceTransform.Tauberian
import TauCeti.Analysis.SpecificLimits.Cesaro.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Tauberian theorems for the improper Laplace transform at the origin

Let `f : ℝ → E` take values in a complex Banach space and be locally integrable on `[0, ∞)`, and
let `F = TauCeti.improperLaplace f` be its improper Laplace transform. This file states three
Tauberian theorems of `TauCeti.Analysis.LaplaceTransform.Tauberian` for `F`:

* if `t ‖f(u) - f(t)‖ ≤ M` whenever `τ ≤ t ≤ u ≤ t + δ`, for some `δ > 0`, and `x F(x) → A` as
  real `x → 0+`, then `f(t) → A`;
* if `∫_t^{t+δ} r ‖f(r)‖ dr ≤ M` for all `t ≥ τ`, for some `δ > 0`, and `F(x) → A` as real
  `x → 0+`, then the improper integral `∫₀^∞ f` converges to `A`;
* (Tauber) if `F(x) → A` as real `x → 0+`, then the improper integral `∫₀^∞ f` converges to `A` if
  and only if `∫₀^t u f(u) du = o(t)` as `t → ∞`. The condition holds if `f(t) = o(1/t)`, which is
  Tauber's original hypothesis.

No theorem assumes that the improper transform converges. Under either of the bounds the Laplace
integral of `f` converges absolutely at every real `x > 0`, so `F(x)` is the Lebesgue integral
`∫₀^∞ e^{-xt} f(t) dt` there (`TauCeti.improperLaplace_ofReal_eq_integral`), and the first two
theorems follow from their versions for that integral. Tauber's theorem is the one for the Abel
means of the primitive `Φ(t) = ∫₀^t f`, since integration by parts gives
`t⁻¹ ∫₀^t u f(u) du = Φ(t) - t⁻¹ ∫₀^t Φ` and `F(x) = x ∫₀^∞ e^{-xt} Φ(t) dt`.

Neither condition in Tauber's theorem can be dropped. For `f = cos`, `F(x) = x / (x² + 1) → 0` while
`∫₀^T f = sin T` diverges. For `f(t) = 1 / ((1 + t) log (2 + t))`, `∫₀^t u f(u) du` is asymptotic to
`t / log t`, so it is `o(t)`, while `∫₀^T f` and `F(x)` tend to `∞`.

## Main results

* `TauCeti.tendsto_of_tendsto_smul_improperLaplace`: the Tauberian theorem for the function itself.
* `TauCeti.hasImproperLaplace_zero_of_tendsto_improperLaplace_of_forall_integral_mul_norm_le`: the
  Tauberian theorem for the primitive.
* `TauCeti.hasImproperLaplace_zero_iff_isLittleO`: Tauber's theorem as an equivalence.
* `TauCeti.hasImproperLaplace_zero_of_isLittleO_inv`: Tauber's theorem for `f(t) = o(1/t)`.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser, 2011, Theorem 4.2.14 (p. 255) and Theorem 4.2.15 (p. 256).
* D. V. Widder, *The Laplace Transform*, Princeton University Press (1941), Chapter V, Theorems 3a
  and 3b, pp. 186–187, for Laplace–Stieltjes integrals.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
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
      hδ hM (hA.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦
        improperLaplace_ofReal_eq_integral
          (integrableOn_exp_neg_mul_smul_of_forall_integral_mul_norm_le hf hδ hM hx)))
  exact ⟨hf, by simpa using h⟩

/-! ### Tauber's theorem -/

/-- **Tauber's theorem as an equivalence** (Widder, Chapter V, Theorem 3b, for `E`-valued `f`).
Let `f` be locally integrable on `[0, ∞)`, and let its improper Laplace transform `F(x)` tend to `A`
as `x → 0+`. Then the improper integral `∫₀^∞ f` converges to `A` if and only if
`∫₀^t u f(u) du = o(t)` as `t → ∞`. Each side implies that the integrals `F(x)`, `x > 0`, converge,
so their convergence is not a hypothesis. -/
theorem hasImproperLaplace_zero_iff_isLittleO (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun x : ℝ ↦ improperLaplace f x) (𝓝[>] 0) (𝓝 A)) :
    HasImproperLaplace f 0 A ↔
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (u : ℂ) • f u) =o[atTop] fun t : ℝ ↦ t := by
  have hΦ : LocallyIntegrableOn (fun t ↦ ∫ u in (0 : ℝ)..t, f u) (Ici 0) :=
    (hf.continuousOn_primitive_of_ordConnected ordConnected_Ici 0).locallyIntegrableOn
      measurableSet_Ici
  -- Both sides are statements about the primitive `Φ(t) = ∫₀^t f`.
  have hlhs : HasImproperLaplace f 0 A ↔
      Tendsto (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) atTop (𝓝 A) := by
    simp [hasImproperLaplace_zero_iff, hf]
  have hrhs : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (u : ℂ) • f u) =o[atTop] (fun t : ℝ ↦ t) ↔
      Tendsto (fun t : ℝ ↦ (∫ u in (0 : ℝ)..t, f u) -
        t⁻¹ • ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, f u) atTop (𝓝 0) := by
    rw [← isLittleO_norm_left, isLittleO_iff_tendsto' ((eventually_ne_atTop 0).mono
      fun t ht h ↦ absurd h ht)]
    refine Iff.trans ?_ tendsto_zero_iff_norm_tendsto_zero.symm
    refine tendsto_congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
    have hft : IntervalIntegrable f volume 0 t :=
      hf.intervalIntegrable (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)
    simp only [← inv_smul_integral_smul_eq_integral_sub_average hft ht.le, coe_smul, norm_smul,
      norm_inv, Real.norm_of_nonneg ht.le, div_eq_inv_mul]
  rw [hlhs, hrhs]
  refine ⟨fun h ↦ by simpa using h.sub (tendsto_average_of_tendsto hΦ h), fun h ↦ ?_⟩
  refine (tendsto_iff_tendsto_sub_average_of_tendsto_smul_integral_exp_neg_mul_smul hΦ ?_).2 h
  -- The Abel means of `Φ` are the values `F(x)`.
  refine hA.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  have hexp : (fun t ↦ ∫ u in (0 : ℝ)..t, f u) =O[atTop] fun t ↦ Real.exp (x / 2 * t) :=
    ((isLittleO_log_of_tendsto_sub_average hΦ h).trans (Real.isLittleO_log_id_atTop.trans (by
      simpa [Function.id_def] using isLittleO_pow_exp_pos_mul_atTop 1 (half_pos hx)))).isBigO
  obtain ⟨G, hG, hF⟩ := hf.exists_hasLaplace_primitive_of_isBigO (s₀ := 0) (s := (x : ℂ))
    (σ := x / 2) (by simpa using hexp) (by simpa using hx)
  rw [hF.improperLaplace_eq, sub_zero, coe_smul, ← hG.integral_eq]
  congr 2 with t
  simp [← coe_smul]

/-- **Tauber's theorem** (Widder, Chapter V, Theorem 3a, for `E`-valued `f`). If `f` is locally
integrable on `[0, ∞)`, `f(t) = o(1/t)` as `t → ∞`, and the improper Laplace transform of `f` tends
to `A` as `x → 0+`, then the improper integral `∫₀^∞ f` converges to `A`. -/
theorem hasImproperLaplace_zero_of_isLittleO_inv (hf : LocallyIntegrableOn f (Ici 0))
    (hfo : f =o[atTop] fun t : ℝ ↦ t⁻¹)
    (hA : Tendsto (fun x : ℝ ↦ improperLaplace f x) (𝓝[>] 0) (𝓝 A)) :
    HasImproperLaplace f 0 A := by
  refine (hasImproperLaplace_zero_iff_isLittleO hf hA).2 ?_
  have h : (fun t : ℝ ↦ (t : ℂ) • f t) =o[atTop] fun _ ↦ (1 : ℝ) := by
    refine ((isBigO_refl (fun t : ℝ ↦ t) atTop).smul_isLittleO hfo).congr' (.of_forall fun t ↦ ?_)
      ((eventually_ne_atTop 0).mono fun t ht ↦ ?_)
    · simp
    · simp [ht]
  simpa using h.intervalIntegral_of_tendsto_atTop (a := 0) (by simp)
    (by simpa [Function.id_def] using tendsto_id (x := atTop (α := ℝ)))

end TauCeti
