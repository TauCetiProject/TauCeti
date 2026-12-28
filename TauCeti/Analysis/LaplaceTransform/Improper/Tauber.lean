/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Improper.Basic
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.Analysis.LaplaceTransform.Real
import TauCeti.Analysis.LaplaceTransform.Tauberian
import TauCeti.Analysis.SpecificLimits.Cesaro.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Tauber's theorem for improper Laplace integrals

Let `f : ℝ → E` be locally integrable on `[0, ∞)`, with values in a complex Banach space, and let
`F(x) = ∫₀^∞ e^{-xt} f(t) dt` be its improper Laplace transform. If the improper integral `∫₀^∞ f`
converges to `A`, then `F(x) → A` as `x → 0+`. Tauber's theorem says exactly when the converse
holds: if `F(x) → A`, then `∫₀^∞ f` converges to `A` if and only if `∫₀^t u f(u) du = o(t)` as
`t → ∞`. The condition holds if `f(t) = o(1/t)`, which is Tauber's original hypothesis.

For the primitive `Φ(t) = ∫₀^t f`, integration by parts gives
`t⁻¹ ∫₀^t u f(u) du = Φ(t) - t⁻¹ ∫₀^t Φ`, and `F(x) = x ∫₀^∞ e^{-xt} Φ(t) dt`. So Tauber's theorem
is a statement about a function `φ` whose Abel means `x ∫₀^∞ e^{-xt} φ(t) dt` tend to `A`: it
converges to `A` if and only if `φ(t) - a(t) → 0`, where `a(t) = t⁻¹ ∫₀^t φ` are its Cesàro means.
For the converse direction, `a` is a primitive of `h(t) = t⁻¹ (φ(t) - a(t))`, which is `o(1/t)`, and
the Laplace integrals of `h` over `(1, ∞)` tend to `A - a(1)`; the Hardy–Littlewood theorem
then gives `a(t) → A`.

Neither condition can be dropped. For `f = cos`, `F(x) = x / (x² + 1) → 0` while `∫₀^T f = sin T`
diverges. For `f(t) = 1 / ((1 + t) log (2 + t))`, `∫₀^t u f(u) du` is asymptotic to `t / log t`, so
it is `o(t)`, while `∫₀^T f` and `F(x)` tend to `∞`.

## Main results

* `TauCeti.tendsto_iff_tendsto_sub_average_of_tendsto_smul_integral_exp_neg_mul_smul`: a function
  whose Abel means tend to `A` converges to `A` exactly when its difference from its Cesàro means
  tends to `0`.
* `TauCeti.hasImproperLaplace_zero_iff_isLittleO`: Tauber's theorem as an equivalence.
* `TauCeti.hasImproperLaplace_zero_of_isLittleO_inv`: Tauber's theorem for `f(t) = o(1/t)`.

## References

* D. V. Widder, *The Laplace Transform*, Princeton University Press (1941), Chapter V, Theorems 3a
  and 3b, pp. 186–187, for Laplace–Stieltjes integrals.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-! ### Abel means and Cesàro means -/

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} {A : E}

/-- A function whose difference from its Cesàro means tends to `0` is `O(e^{σt})` for every
`σ > 0`. -/
private theorem isBigO_exp_of_tendsto_sub_average (hφ : LocallyIntegrableOn φ (Ici 0))
    (h : Tendsto (fun t : ℝ ↦ φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u) atTop (𝓝 0)) {σ : ℝ}
    (hσ : 0 < σ) : φ =O[atTop] fun t ↦ Real.exp (σ * t) :=
  ((isLittleO_log_of_tendsto_sub_average hφ h).trans (Real.isLittleO_log_id_atTop.trans
    (by simpa [Function.id_def] using isLittleO_pow_exp_pos_mul_atTop 1 hσ))).isBigO

/-- If the difference of `φ` from its Cesàro means tends to `0`, then `e^{-xt} φ(t)` is integrable
on `(0, ∞)` for every `x > 0`. -/
private theorem integrableOn_exp_neg_mul_smul_of_tendsto_sub_average
    (hφ : LocallyIntegrableOn φ (Ici 0))
    (h : Tendsto (fun t : ℝ ↦ φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u) atTop (𝓝 0)) {x : ℝ}
    (hx : 0 < x) : IntegrableOn (fun t ↦ Real.exp (-(x * t)) • φ t) (Ioi 0) := by
  -- `e^{-xt/2} φ(t)` is bounded near infinity.
  obtain ⟨C, hC⟩ := (isBigO_exp_of_tendsto_sub_average hφ h (half_pos hx)).bound
  obtain ⟨τ, hτ⟩ := eventually_atTop.1 hC
  have hbdd : ∀ t ∈ Ici τ, ‖Real.exp (-(x / 2 * t)) • φ t‖ ≤ C := fun t ht ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    simpa using hτ t ht
  refine (integrableOn_exp_neg_mul_smul_of_ae_norm_le (hφ.continuousOn_smul
    isClosed_Ici.isLocallyClosed (by fun_prop : ContinuousOn (fun t ↦ Real.exp (-(x / 2 * t))) _))
    (ae_restrict_of_forall_mem measurableSet_Ici hbdd) (half_pos hx)).congr
    (.of_forall fun t ↦ ?_)
  simp only [smul_smul, ← Real.exp_add]
  ring_nf

/-- Let `h(t) = t⁻¹ (φ(t) - a(t))` for `t > 1` and `h(t) = 0` for `t ≤ 1`, where `a` are the Cesàro
means of `φ`. Then `h` is locally integrable on `[0, ∞)`, and `∫₀^t h = a(t) - a(1)` for
`t ≥ 1`. -/
private theorem locallyIntegrableOn_and_integral_indicator_inv_smul_sub_average
    (hφ : LocallyIntegrableOn φ (Ici 0)) :
    LocallyIntegrableOn
        ((Ioi 1).indicator fun t ↦ t⁻¹ • (φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u)) (Ici 0) ∧
      ∀ t : ℝ, 1 ≤ t →
        ∫ s in (0 : ℝ)..t,
            (Ioi 1).indicator (fun t ↦ t⁻¹ • (φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u)) s =
          t⁻¹ • (∫ u in (0 : ℝ)..t, φ u) - ∫ u in (0 : ℝ)..1, φ u := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hsub : Ici (1 : ℝ) ⊆ Ici 0 := Ici_subset_Ici.2 zero_le_one
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ici 1) :=
      continuousOn_inv₀.mono fun t ht ↦ (one_pos.trans_le ht).ne'
    refine LocallyIntegrableOn.indicator_of_closure ?_ measurableSet_Ioi.nullMeasurableSet
    rw [closure_Ioi, inter_eq_right.2 hsub]
    exact ((hφ.mono_set hsub).sub ((hinv.smul ((hφ.continuousOn_primitive_of_ordConnected
      ordConnected_Ici 0).mono hsub)).locallyIntegrableOn measurableSet_Ici)).continuousOn_smul
      isClosed_Ici.isLocallyClosed hinv
  · rw [intervalIntegral.integral_of_le (zero_le_one.trans ht),
      setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right zero_le_one,
      ← intervalIntegral.integral_of_le ht, integral_inv_smul_sub_average hφ one_pos ht, inv_one,
      one_smul]

/-- Let the Abel means of `φ` tend to `A`, and let `φ(t) - ∫₀^t g → c` as `t → ∞`. Then the Laplace
integrals `∫₀^∞ e^{-xt} g(t) dt` tend to `A - c` as `x → 0+`. -/
private theorem tendsto_integral_exp_neg_mul_smul_of_tendsto_sub_integral [CompleteSpace E]
    {g : ℝ → E} {c : E} (hφ : LocallyIntegrableOn φ (Ici 0))
    (hφi : ∀ {x : ℝ}, 0 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) • φ t) (Ioi 0))
    (hg : LocallyIntegrableOn g (Ici 0))
    (hgi : ∀ {x : ℝ}, 0 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) • g t) (Ioi 0))
    (hc : Tendsto (fun t : ℝ ↦ φ t - ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 c))
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • φ t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi 0, Real.exp (-(x * t)) • g t) (𝓝[>] 0) (𝓝 (A - c)) := by
  -- The remainder `r = φ - ∫₀ g` tends to `c`, so its Abel means do as well.
  set r : ℝ → E := fun t ↦ φ t - ∫ s in (0 : ℝ)..t, g s
  have hr : LocallyIntegrableOn r (Ici 0) := hφ.sub ((hg.continuousOn_primitive_of_ordConnected
    ordConnected_Ici 0).locallyIntegrableOn measurableSet_Ici)
  obtain ⟨τ, hτ⟩ := eventually_atTop.1 (hc.norm.eventually (ge_mem_nhds (lt_add_one ‖c‖)))
  have hrA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • r t) (𝓝[>] 0)
      (𝓝 c) := by
    simpa using tendsto_pow_succ_smul_integral_exp_neg_mul_mul_pow_smul_nhdsGT_zero hr hc 0
  refine (hA.sub hrA).congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  refine Eq.trans ?_ (integral_exp_neg_mul_smul_eq_smul_integral_primitive hx (hgi hx)).symm
  rw [← smul_sub, ← integral_sub (hφi hx) (integrableOn_exp_neg_mul_smul_of_ae_norm_le hr
    (ae_restrict_of_forall_mem measurableSet_Ici hτ) hx)]
  simp only [r, ← smul_sub, sub_sub_cancel]

/-- **Tauber's theorem for Abel means.** Let `φ` be locally integrable on `[0, ∞)`, and let its
Abel means `x ∫₀^∞ e^{-xt} φ(t) dt` tend to `A` as `x → 0+`. Then `φ(t) → A` as `t → ∞` if and only
if the difference `φ(t) - t⁻¹ ∫₀^t φ` of `φ` and its Cesàro means tends to `0`. -/
theorem tendsto_iff_tendsto_sub_average_of_tendsto_smul_integral_exp_neg_mul_smul
    [CompleteSpace E] (hφ : LocallyIntegrableOn φ (Ici 0))
    (hA : Tendsto (fun x : ℝ ↦ x • ∫ t in Ioi 0, Real.exp (-(x * t)) • φ t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto φ atTop (𝓝 A) ↔
      Tendsto (fun t : ℝ ↦ φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u) atTop (𝓝 0) := by
  refine ⟨fun h ↦ by simpa using h.sub (tendsto_average_of_tendsto hφ h), fun h ↦ ?_⟩
  obtain ⟨hh, hP⟩ := locallyIntegrableOn_and_integral_indicator_inv_smul_sub_average hφ
  set g : ℝ → E := (Ioi 1).indicator fun t ↦ t⁻¹ • (φ t - t⁻¹ • ∫ u in (0 : ℝ)..t, φ u)
  set a₁ : E := ∫ u in (0 : ℝ)..1, φ u
  -- `t ‖g(t)‖ = ‖φ(t) - a(t)‖` is at most `1` near infinity.
  obtain ⟨τ, hτ⟩ := eventually_atTop.1
    (h.norm.eventually (ge_mem_nhds (norm_zero.trans_lt one_pos)))
  have hg : ∀ t ∈ Ici (max τ 1), t * ‖g t‖ ≤ 1 := fun t ht ↦ by
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 < t := one_pos.trans_le ht1
    refine (mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) ht0.le).trans ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, mul_inv_cancel_left₀ ht0.ne']
    exact hτ t ((le_max_left _ _).trans ht)
  have hgi {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t ↦ Real.exp (-(x * t)) • g t) (Ioi 0) :=
    integrableOn_exp_neg_mul_smul_of_ae_norm_le hh
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ (le_mul_of_one_le_left
        (norm_nonneg _) ((le_max_right τ 1).trans ht)).trans (hg t ht)) hx
  have hr : Tendsto (fun t ↦ φ t - ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 a₁) := by
    have h' := h.add_const a₁
    rw [zero_add] at h'
    refine h'.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
    simp only [hP t ht]
    abel
  -- The Hardy–Littlewood theorem gives `∫₀^t g → A - a(1)`.
  have hlim := (tendsto_intervalIntegral_of_tendsto_integral_exp_neg_mul_smul hh
    (ae_restrict_of_forall_mem measurableSet_Ici hg)
    (tendsto_integral_exp_neg_mul_smul_of_tendsto_sub_integral hφ
      (integrableOn_exp_neg_mul_smul_of_tendsto_sub_average hφ h) hh hgi hr hA)).add hr
  simpa using hlim

end Average

/-! ### Tauber's theorem -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E}
  {A : E}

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
    simp [hasImproperLaplace_iff, hf]
  have hrhs : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (u : ℂ) • f u) =o[atTop] (fun t : ℝ ↦ t) ↔
      Tendsto (fun t : ℝ ↦ (∫ u in (0 : ℝ)..t, f u) -
        t⁻¹ • ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, f u) atTop (𝓝 0) := by
    rw [← isLittleO_norm_left, isLittleO_iff_tendsto' ((eventually_ne_atTop 0).mono
      fun t ht h ↦ absurd h ht)]
    refine Iff.trans ?_ tendsto_zero_iff_norm_tendsto_zero.symm
    refine tendsto_congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
    simp only [← inv_smul_integral_smul_eq_integral_sub_average hf ht, coe_smul, norm_smul,
      norm_inv, Real.norm_of_nonneg ht.le, div_eq_inv_mul]
  rw [hlhs, hrhs]
  refine ⟨fun h ↦ by simpa using h.sub (tendsto_average_of_tendsto hΦ h), fun h ↦ ?_⟩
  refine (tendsto_iff_tendsto_sub_average_of_tendsto_smul_integral_exp_neg_mul_smul hΦ ?_).2 h
  -- The Abel means of `Φ` are the values `F(x)`.
  refine hA.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  obtain ⟨G, hG, hF⟩ := hf.exists_hasLaplace_primitive_of_isBigO (s₀ := 0) (s := (x : ℂ))
    (σ := x / 2) (by simpa using isBigO_exp_of_tendsto_sub_average hΦ h (half_pos hx))
    (by simpa using hx)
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
