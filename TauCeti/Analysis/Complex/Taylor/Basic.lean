/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.Analytic.TaylorSeries
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Formal power series on open extended discs for holomorphic functions

Mathlib's `Complex.hasSum_taylorSeries_on_eball` shows that the Taylor series around `z₀` of a
Banach-space-valued holomorphic function on `Metric.eball z₀ r` (`r ≤ ∞`) sums pointwise to `f`
throughout that open extended disc. Packaging this with term decay on every smaller radius yields
`HasFPowerSeriesOnBall` on the entire open extended disc `Metric.eball z₀ r` for `0 < r`
(`DifferentiableOn.hasFPowerSeriesOnBall_eball` and the scalar specialization
`DifferentiableOn.hasFPowerSeriesOnBall_ofScalars_eball`), without requiring continuity on the
boundary or a finite radius. The coefficients `TauCeti.Complex.taylorCoeff` have this expansion
via `TauCeti.Complex.hasFPowerSeriesOnBall_taylorCoeff`. Any local expansion at the centre extends
to this disc (`HasFPowerSeriesAt.hasFPowerSeriesOnBall_of_differentiableOn`). Hence a scalar power
series that sums to `f` near `0` sums to `f` on every disc about `0` on which `f` is holomorphic
(`DifferentiableOn.hasSum_mul_pow_add_of_hasSum`). The termwise `j`-th derivative of the Taylor
series on an open disc sums to the `j`-th derivative of the function
(`Complex.hasSum_iteratedDeriv_taylorSeries_on_ball`).
If `(F n)′ = F (n + 1)` on an open disc about `c`, then `Complex.hasSum_of_derivative_tower`
gives `F 0 z = ∑ₙ ((z − c)ⁿ / n!) • F n c` throughout the disc, without assuming completeness
of the target space.
We also record
uniqueness of entire functions from their formal Taylor series at a point
(`Differentiable.eq_of_taylorSeries_eq`, adapted from
`grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean` of `lsernau/grh-lean`,
https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC).

Weierstrass's theorem makes Taylor coefficients continuous under locally uniform convergence of
holomorphic functions (`TendstoLocallyUniformlyOn.tendsto_coeff_taylorSeries`). Hence a formal
power series whose coefficients are eventually those of the approximants is the Taylor series of
the limit (`TendstoLocallyUniformlyOn.taylorSeries_eq_of_eventually_coeff_eq`): this transfers
formal identities, such as coefficientwise limits of finite products and sums, to holomorphic
functions.
-/

public section

open Filter Metric Topology
open scoped ENNReal NNReal Nat

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Taylor expansion of a tower of derivatives.** If `F (n + 1)` is the derivative of `F n` on
the open disc `ball c r` for every `n`, then `F 0 z = ∑ₙ (z − c)ⁿ / n! • F n c` on that disc. -/
theorem hasSum_of_derivative_tower {F : ℕ → ℂ → E} {c z : ℂ} {r : ℝ}
    (hF : ∀ n, ∀ w ∈ ball c r, HasDerivAt (F n) (F (n + 1) w) w) (hz : z ∈ ball c r) :
    HasSum (fun n : ℕ => (n ! : ℂ)⁻¹ • (z - c) ^ n • F n c) (F 0 z) := by
  -- pass to the completion of `E`, where Mathlib's Taylor theorem applies
  let ι : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hι : Topology.IsInducing ι := (UniformSpace.Completion.isUniformInducing_coe E).isInducing
  have hG (n : ℕ) (w : ℂ) (hw : w ∈ ball c r) : HasDerivAt (ι ∘ F n) (ι (F (n + 1) w)) w :=
    ι.hasFDerivAt.comp_hasDerivAt w (hF n w hw)
  have hd : DifferentiableOn ℂ (ι ∘ F 0) (ball c r) := fun w hw =>
    (hG 0 w hw).differentiableAt.differentiableWithinAt
  have hc : c ∈ ball c r := mem_ball_self (pos_of_mem_ball hz)
  rw [← hι.hasSum_iff]
  refine (hasSum_taylorSeries_on_ball hd hz).congr_fun fun n => ?_
  rw [TauCeti.iteratedDeriv_eqOn_of_derivative_tower (F := fun n => ι ∘ F n) isOpen_ball
    (fun k _ => hG k) hc]
  simp only [Function.comp_apply, map_smul]

end Complex

/-- A Banach-space-valued function that is complex differentiable on an open extended disc
`Metric.eball z₀ r` (`0 < r ≤ ∞`) admits its iterated-derivative Taylor series as a
`HasFPowerSeriesOnBall` on the full disc `Metric.eball z₀ r`. -/
theorem DifferentiableOn.hasFPowerSeriesOnBall_eball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {z₀ : ℂ} {r : ℝ≥0∞}
    (hf : DifferentiableOn ℂ f (Metric.eball z₀ r)) (hr : 0 < r) :
    HasFPowerSeriesOnBall f
      (TauCeti.mkPiRingSeries ℂ fun n ↦ (n ! : ℂ)⁻¹ • iteratedDeriv n f z₀) z₀ r := by
  refine TauCeti.hasFPowerSeriesOnBall_mkPiRingSeries_of_hasSum hr fun y hy ↦ ?_
  have hzy : z₀ + y ∈ Metric.eball z₀ r := by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, add_sub_cancel_left]
    exact mem_eball_zero_iff.mp hy
  convert Complex.hasSum_taylorSeries_on_eball hf hzy using 1
  ext n
  simp [smul_comm ((n ! : ℂ)⁻¹) (y ^ n)]

namespace TauCeti.Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The coefficient of degree `n` of the Taylor series centered at `x`. -/
noncomputable def taylorCoeff (H : ℂ → V) (x : ℂ) (n : ℕ) : V :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n H x

/-- Taylor coefficients are factorial-normalized iterated derivatives. -/
theorem taylorCoeff_def (H : ℂ → V) (x : ℂ) (n : ℕ) :
    taylorCoeff H x n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n H x := (rfl)

/-- The constant coefficient of the Taylor series is the value at its center. -/
@[simp]
theorem taylorCoeff_zero (H : ℂ → V) (x : ℂ) : taylorCoeff H x 0 = H x := by
  simp [taylorCoeff_def]

/-- Taylor coefficients depend only on the germ at their center. -/
theorem taylorCoeff_congr {H G : ℂ → V} {x : ℂ} (h : H =ᶠ[𝓝 x] G) :
    taylorCoeff H x = taylorCoeff G x := by
  funext n
  rw [taylorCoeff_def, taylorCoeff_def, h.iteratedDeriv_eq n]

/-- The Taylor coefficients give a formal power series expansion on the entire open disc. -/
theorem hasFPowerSeriesOnBall_taylorCoeff [CompleteSpace V] {H : ℂ → V} {x : ℂ} {r : ℝ≥0∞}
    (hH : DifferentiableOn ℂ H (Metric.eball x r)) (hr : 0 < r) :
    HasFPowerSeriesOnBall H (mkPiRingSeries ℂ (taylorCoeff H x)) x r := by
  simpa only [funext (taylorCoeff_def H x)] using hH.hasFPowerSeriesOnBall_eball hr

/-- The coefficients in a power series expansion agree with the Taylor coefficients. -/
theorem taylorCoeff_eq_of_hasFPowerSeriesAt [CompleteSpace V] {H : ℂ → V} {x : ℂ} {v : ℕ → V}
    (h : HasFPowerSeriesAt H (mkPiRingSeries ℂ v) x) :
    taylorCoeff H x = v := by
  obtain ⟨r, hr⟩ := h
  have hTaylor := hasFPowerSeriesOnBall_taylorCoeff hr.differentiableOn hr.r_pos
  exact (mkPiRingSeries_injective ℂ) (hTaylor.hasFPowerSeriesAt.eq_formalMultilinearSeries
    hr.hasFPowerSeriesAt)

end TauCeti.Complex

/-- A scalar function `f : ℂ → ℂ` that is complex differentiable on an open extended disc
`Metric.eball z₀ r` (`0 < r ≤ ∞`) admits its scalar iterated-derivative Taylor series
`FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n f z₀)` on the full disc
`Metric.eball z₀ r`. -/
theorem DifferentiableOn.hasFPowerSeriesOnBall_ofScalars_eball
    {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ≥0∞}
    (hf : DifferentiableOn ℂ f (Metric.eball z₀ r)) (hr : 0 < r) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n f z₀) z₀ r := by
  simpa only [smul_eq_mul, TauCeti.mkPiRingSeries_eq_ofScalars] using
    hf.hasFPowerSeriesOnBall_eball hr

/-- A local power series of a Banach-space-valued function extends to every open extended
disc about the same centre on which the function is holomorphic. -/
theorem HasFPowerSeriesAt.hasFPowerSeriesOnBall_of_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {p : FormalMultilinearSeries ℂ ℂ E} {z₀ : ℂ} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesAt f p z₀) (hf : DifferentiableOn ℂ f (eball z₀ r)) (hr : 0 < r) :
    HasFPowerSeriesOnBall f p z₀ r := by
  obtain ⟨_, h⟩ := hp
  exact h.exchange_radius (hf.hasFPowerSeriesOnBall_eball hr)

/-- A power series that sums to a holomorphic function on a small disc about `0` does so on every
larger disc on which the function is holomorphic: if `f` is complex differentiable on `ball 0 r`
and `f z = ∑ₙ cₙ z^{n+m}` for `‖z‖ < ρ`, where `0 < ρ`, then the same holds for `‖z‖ < r`. -/
theorem DifferentiableOn.hasSum_mul_pow_add_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ} {m : ℕ} {r ρ : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hρ : 0 < ρ)
    (h : ∀ z ∈ ball (0 : ℂ) ρ, HasSum (fun n ↦ c n * z ^ (n + m)) (f z)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) : HasSum (fun n ↦ c n * z ^ (n + m)) (f z) := by
  -- pad the coefficients with `m` zeros
  have hpad (w : ℂ) : HasSum (fun n ↦ Function.extend (· + m) c 0 n * w ^ n) (f w) ↔
      HasSum (fun n ↦ c n * w ^ (n + m)) (f w) := by
    refine ((add_left_injective m).hasSum_iff fun n hn ↦ ?_).symm.trans
      (iff_of_eq (congrArg (HasSum · (f w)) (funext fun n ↦ ?_)))
    · rw [Function.extend_apply' _ _ _ hn, Pi.zero_apply, zero_mul]
    · rw [Function.comp_apply, (add_left_injective m).extend_apply]
  have hr : 0 < r := pos_of_mem_ball hz
  rw [← eball_ofReal] at hf
  have hlocal := TauCeti.hasFPowerSeriesOnBall_of_hasSum_mul_pow (ENNReal.ofReal_pos.2 hρ)
    fun w hw ↦ (hpad w).2 (h w (by rwa [eball_ofReal] at hw))
  have hfull := hlocal.hasFPowerSeriesAt.hasFPowerSeriesOnBall_of_differentiableOn hf
    (ENNReal.ofReal_pos.2 hr)
  have h₃ := hfull.hasSum (by rwa [eball_ofReal])
  rw [← hpad]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using h₃

/-- The termwise `j`-th derivative of a holomorphic function's Taylor series sums to
`iteratedDeriv j f z` throughout the same open disc. -/
theorem Complex.hasSum_iteratedDeriv_taylorSeries_on_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c z : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball c r)) (hz : z ∈ ball c r)
    (j : ℕ) :
    HasSum
      (fun n : ℕ ↦ (n ! : ℂ)⁻¹ • ((n.descFactorial j : ℂ) * (z - c) ^ (n - j)) •
        iteratedDeriv n f c)
      (iteratedDeriv j f z) := by
  rw [← (add_left_injective j).hasSum_iff (fun n hn ↦ by
    have hnj : n < j := lt_of_not_ge fun h ↦ hn ⟨n - j, Nat.sub_add_cancel h⟩
    simp [Nat.descFactorial_of_lt hnj])]
  have hd := (hf.contDiffOn (n := ⊤) isOpen_ball).differentiableOn_iteratedDeriv
    (m := j) (by simp) isOpen_ball
  convert Complex.hasSum_taylorSeries_on_ball hd hz using 1
  funext n
  simp only [Function.comp_apply, TauCeti.iteratedDeriv_iteratedDeriv, Nat.add_sub_cancel,
    smul_smul]
  congr 1
  have hfac : (n + j).factorial = n.factorial * (n + j).descFactorial j := by
    simpa only [Nat.add_sub_cancel] using
      (Nat.factorial_mul_descFactorial (Nat.le_add_left j n)).symm
  rw [hfac]
  push_cast
  field_simp

/-- The termwise first derivative of the Taylor series of a function holomorphic on an open disc
sums to its derivative throughout that disc. -/
theorem Complex.hasSum_deriv_taylorSeries_on_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c z : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball c r)) (hz : z ∈ ball c r) :
    HasSum (fun n : ℕ ↦ (n ! : ℂ)⁻¹ • ((n : ℂ) * (z - c) ^ (n - 1)) • iteratedDeriv n f c)
      (deriv f z) := by
  simpa only [Nat.descFactorial_one, iteratedDeriv_one] using
    Complex.hasSum_iteratedDeriv_taylorSeries_on_ball hf hz 1

/-- **Uniqueness of entire functions from their Taylor series.** Two entire functions `f, g : ℂ → A`
with the same formal Taylor series at a point `a : ℂ` are equal everywhere. -/
theorem Differentiable.eq_of_taylorSeries_eq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {f g : ℂ → A} {a : ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : TauCeti.taylorSeries f a = TauCeti.taylorSeries g a) : f = g :=
  AnalyticOnNhd.eq_of_taylorSeries_eq (fun z _ ↦ hf.analyticAt z) (fun z _ ↦ hg.analyticAt z) h

/-- An entire function `f : ℂ → ℂ` is even if and only if `PowerSeries.rescale (-1)` fixes its
Taylor series at `0`. -/
theorem Differentiable.even_iff_rescale_taylorSeries_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    f.Even ↔
      PowerSeries.rescale (-1 : ℂ) (TauCeti.taylorSeries f 0) = TauCeti.taylorSeries f 0 := by
  have hneg : TauCeti.taylorSeries (fun x ↦ f (-x)) 0 =
      PowerSeries.rescale (-1 : ℂ) (TauCeti.taylorSeries f 0) := by
    rw [show (fun x ↦ f (-x)) = fun x ↦ f ((-1 : ℂ) * x) from funext fun x ↦ by simp]
    exact TauCeti.taylorSeries_comp_mul_left_zero (hf.analyticAt 0)
  rw [← hneg]
  exact ⟨fun h ↦ congrArg (TauCeti.taylorSeries · 0) (funext h),
    fun h ↦ congrFun <| (hf.comp differentiable_neg).eq_of_taylorSeries_eq hf h⟩

/-- **Taylor coefficients of a locally uniform limit.** If holomorphic maps `F n` converge to `f`
locally uniformly on an open set `U ⊆ ℂ`, then at every `a ∈ U` each Taylor coefficient of `F n`
converges to the corresponding Taylor coefficient of `f`. -/
theorem TendstoLocallyUniformlyOn.tendsto_coeff_taylorSeries {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → A}
    {f : ℂ → A} {U : Set ℂ} {a : ℂ} (hf : TendstoLocallyUniformlyOn F f l U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U) (hU : IsOpen U) (ha : a ∈ U) (k : ℕ) :
    Tendsto (fun n ↦ PowerSeries.coeff k (TauCeti.taylorSeries (F n) a)) l
      (𝓝 (PowerSeries.coeff k (TauCeti.taylorSeries f a))) := by
  have hfa : AnalyticAt ℂ f a := (hf.differentiableOn hF hU).analyticAt (hU.mem_nhds ha)
  rw [hfa.coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv]
  refine (((hf.iteratedDeriv hF hU k).tendsto_at ha).const_smul _).congr' ?_
  filter_upwards [hF] with n hn
  rw [(hn.analyticAt (hU.mem_nhds ha)).coeff_taylorSeries_eq_inv_factorial_smul_iteratedDeriv]

/-- **Formal identities pass to locally uniform limits.** If holomorphic maps `F n` converge to `f`
locally uniformly on an open set `U ⊆ ℂ` containing `a`, and every coefficient of the formal power
series `P` is eventually the corresponding Taylor coefficient of `F n` at `a`, then `P` is the
Taylor series of `f` at `a`. -/
theorem TendstoLocallyUniformlyOn.taylorSeries_eq_of_eventually_coeff_eq {A : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → A} {f : ℂ → A} {U : Set ℂ} {a : ℂ} {P : PowerSeries A}
    (hf : TendstoLocallyUniformlyOn F f l U) (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) U)
    (hU : IsOpen U) (ha : a ∈ U)
    (hP : ∀ k, ∀ᶠ n in l, PowerSeries.coeff k (TauCeti.taylorSeries (F n) a) =
      PowerSeries.coeff k P) :
    TauCeti.taylorSeries f a = P :=
  PowerSeries.ext fun k ↦ tendsto_nhds_unique (hf.tendsto_coeff_taylorSeries hF hU ha k)
    (tendsto_const_nhds.congr' ((hP k).mono fun _ h ↦ h.symm))

end
