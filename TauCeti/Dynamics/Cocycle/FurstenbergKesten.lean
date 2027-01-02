/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Dynamics.Cocycle.LyapunovExponent
public import TauCeti.Dynamics.Cocycle.VolumeGrowth
import Mathlib.Dynamics.Ergodic.Function
import TauCeti.Dynamics.BirkhoffSum.Basic
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.Probability.Ergodic.InfiniteMeasure
import TauCeti.Probability.Ergodic.Kingman

/-!
# The Furstenberg–Kesten theorem

Let `T` preserve a finite measure `μ` and let `A : Ω → E →L[ℝ] E` be a linear generator over `T`
on a finite-dimensional real inner product space. Assume `A` is almost everywhere strongly
measurable and almost everywhere invertible, with `log⁺ ‖A‖`
and `log⁺ ‖A⁻¹‖` integrable. For every `k`, the normalised logarithmic `k`-volume growth
`(1 / n) log ‖⋀ᵏ A_n‖` of the cocycle `A_n(x) = A(T^{n-1} x) ∘ ⋯ ∘ A(x)` converges almost
everywhere and in `L¹` to the sum `lyapunovSum A T k` of the first `k` Lyapunov exponents, which
is integrable and almost everywhere `T`-invariant. In particular the operator norm `‖A_n‖` grows
at the rate of the exponent of index `0`, and the conorm `‖A_n⁻¹‖⁻¹` at the rate of the exponent
of index `dim E - 1`.

The process `n ↦ log ‖⋀ᵏ A_n‖` is subadditive, and it is bounded in absolute value by the Birkhoff
sums of `k (log⁺ ‖A‖ + log⁺ ‖A⁻¹‖)`, so its terms are integrable (both are proved in
`TauCeti.Dynamics.Cocycle.VolumeGrowth`). Then its rate is finite, and Kingman's theorem applies.
For `k > dim E` the exterior power vanishes, and all the statements hold with the value `0` by the
convention `Real.log 0 = 0`.

The almost everywhere convergence and the integrability of the limits hold for every invariant
measure, finite or not. By
`MeasureTheory.MeasurePreserving.exists_monotone_invariant_tendsto_birkhoffAverage_norm` they
reduce to the finite case: outside countably many invariant sets of finite measure the Birkhoff
averages of `k (log⁺ ‖A‖ + log⁺ ‖A⁻¹‖)`, and hence the growth rates, tend to `0`.

Once the limits exist, the log-concavity of `k ↦ log ‖⋀ᵏ A_n‖` passes to them, so the exponents
are almost everywhere in decreasing order. The rates and the exponents are almost everywhere
invariant under `T` as soon as the generator is almost everywhere invertible. Under the
Furstenberg–Kesten hypotheses, which make them almost everywhere measurable, they are therefore
almost everywhere constant for ergodic `T`.

## Main results

* `MeasureTheory.MeasurePreserving.tendsto_lyapunovSum`: **the Furstenberg–Kesten theorem** for
  every exterior power.
* `MeasureTheory.MeasurePreserving.ae_tendsto_lyapunovSum`,
  `MeasureTheory.MeasurePreserving.integrable_lyapunovSum`: the almost everywhere convergence and
  the integrability of the limits, for an arbitrary invariant measure.
* `MeasureTheory.MeasurePreserving.tendsto_log_norm_cocycle`: the two extremal exponents.
* `MeasureTheory.MeasurePreserving.tendsto_integral_log_norm_cocycle`: `(1 / n) log ‖A_n‖`
  converges in `L¹` to the top exponent, and its integral to the integral of the top exponent.
* `TauCeti.lyapunovSum_comp_ae_eq`, `TauCeti.lyapunovExponent_comp_ae_eq`: almost everywhere
  invariance of the rates and of the exponents.
* `MeasureTheory.MeasurePreserving.ae_antitoneOn_lyapunovExponent`: the exponents are almost
  everywhere in decreasing order.
* `Ergodic.exists_ae_lyapunovSum_eq`, `Ergodic.exists_ae_lyapunovExponent_eq`: for ergodic `T`
  the rates and the exponents are almost everywhere constant.
* `Ergodic.ae_lyapunovExponent_eq_integral`: on a probability space, the constant value of each
  exponent is its integral.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 10.1.8 and (10.6)–(10.9),
  pp. 207–208.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 3.12, p. 28, and Theorem 4.1(a), p. 39.
-/

public section

open Filter MeasureTheory Module Topology ContinuousLinearMap
open scoped Ring

open TauCeti

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

namespace TauCeti

/-! ### Invariance -/

/-- For an almost everywhere invertible generator, the growth rate of `k`-volumes is almost
everywhere invariant under `T`. No integrability or measure preservation is needed: at each `x`
where `A x` is invertible the rates at `T x` and at `x` agree, whether or not the limits exist. -/
theorem lyapunovSum_comp_ae_eq (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (k : ℕ) :
    lyapunovSum A T k ∘ T =ᵐ[μ] lyapunovSum A T k :=
  hinv.mono fun _ hx ↦ lyapunovSum_apply hx

/-- For an almost everywhere invertible generator, each Lyapunov exponent is almost everywhere
invariant under `T`. -/
theorem lyapunovExponent_comp_ae_eq (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (i : ℕ) :
    lyapunovExponent A T i ∘ T =ᵐ[μ] lyapunovExponent A T i :=
  hinv.mono fun _ hx ↦ lyapunovExponent_apply hx

end TauCeti

namespace MeasureTheory

namespace MeasurePreserving

/-! ### The Furstenberg–Kesten theorem -/

/-- **The Furstenberg–Kesten theorem**, for every exterior power. Let `T` preserve a finite
measure and let the generator `A` be almost everywhere invertible with `log⁺ ‖A‖` and
`log⁺ ‖A⁻¹‖` integrable. Then `(1 / n) log ‖⋀ᵏ A_n‖` converges to `lyapunovSum A T k` almost
everywhere and in `L¹`, the limit is integrable and almost everywhere `T`-invariant, and its
integral is the limit of `(1 / n) ∫ log ‖⋀ᵏ A_n‖`. -/
theorem tendsto_lyapunovSum [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) (k : ℕ) :
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (wedgeNorm k (cocycle A T n x))) atTop
      (𝓝 (lyapunovSum A T k x))) ∧
    Integrable (lyapunovSum A T k) μ ∧ lyapunovSum A T k ∘ T =ᵐ[μ] lyapunovSum A T k ∧
    Tendsto (fun n : ℕ ↦ ∫ x, |(n : ℝ)⁻¹ * Real.log (wedgeNorm k (cocycle A T n x)) -
      lyapunovSum A T k x| ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ x, Real.log (wedgeNorm k (cocycle A T n x)) ∂μ) atTop
      (𝓝 (∫ x, lyapunovSum A T k x ∂μ)) := by
  have hf := hT.quasiMeasurePreserving.isSubadditiveProcess_log_wedgeNorm hA hinv k
  have hint := hT.integrable_log_wedgeNorm_cocycle hA hinv hA₁ hA₂ k
  set u : Ω → ℝ := fun y ↦ k * (Real.posLog ‖A y‖ + Real.posLog ‖(A y)⁻¹ʳ‖)
  have hu : Integrable u μ := (hA₁.add hA₂).const_mul (k : ℝ)
  -- The process is at least minus the Birkhoff sums of `u`, so its rate is finite.
  have hrate : ⊥ < subadditiveRate μ fun n x ↦ Real.log (wedgeNorm k (cocycle A T n x)) := by
    refine bot_lt_subadditiveRate_of_eventually_mul_le_integral (c := -∫ x, u x ∂μ)
      (.of_forall fun n ↦ ?_)
    calc (-∫ x, u x ∂μ) * n = ∫ x, -birkhoffSum T u n x ∂μ := by
          rw [integral_neg, hT.integral_birkhoffSum hu, nsmul_eq_mul]
          ring
      _ ≤ _ := integral_mono_ae (integrable_birkhoffSum hT hu).neg (hint n)
        ((hT.quasiMeasurePreserving.ae_abs_log_wedgeNorm_cocycle_le hinv k n).mono fun x hx ↦
          (abs_le.1 hx).1)
  obtain ⟨g, hg, -, hlim, hL1, hgrate⟩ :=
    hf.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate hT (fun n _ ↦ hint n) hrate
  have hmean := hf.tendsto_integral_div_of_coe_eq_subadditiveRate hT (fun n _ ↦ hint n) hgrate
  simp only [div_eq_inv_mul] at hlim hL1 hmean
  have hg_eq : lyapunovSum A T k =ᵐ[μ] g := hlim.mono fun x hx ↦ lyapunovSum_eq_of_tendsto hx
  refine ⟨?_, hg.congr hg_eq.symm, ?_, ?_, ?_⟩
  · filter_upwards [hlim, hg_eq] with x hx hgx
    rwa [hgx]
  · exact lyapunovSum_comp_ae_eq hinv k
  · refine hL1.congr fun n ↦ integral_congr_ae ?_
    filter_upwards [hg_eq] with x hgx
    rw [hgx]
  · rwa [integral_congr_ae hg_eq]

/-- **Almost everywhere convergence in the Furstenberg–Kesten theorem**, for an arbitrary invariant
measure: under the generator hypotheses of
`MeasureTheory.MeasurePreserving.tendsto_lyapunovSum`, `(1 / n) log ‖⋀ᵏ A_n‖` converges almost
everywhere to `lyapunovSum A T k`. -/
theorem ae_tendsto_lyapunovSum (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) (k : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (wedgeNorm k (cocycle A T n x))) atTop
      (𝓝 (lyapunovSum A T k x)) := by
  set u : Ω → ℝ := fun y ↦ k * (Real.posLog ‖A y‖ + Real.posLog ‖(A y)⁻¹ʳ‖)
  have hu : Integrable u μ := (hA₁.add hA₂).const_mul (k : ℝ)
  obtain ⟨S, -, hS, h₀⟩ := hT.exists_monotone_invariant_tendsto_birkhoffAverage_norm hu.norm
  -- On the invariant sets `S j` of finite measure the theorem applies.
  have hmem : ∀ᵐ x ∂μ.restrict (⋃ j, S j), Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log (wedgeNorm k (cocycle A T n x))) atTop (𝓝 (lyapunovSum A T k x)) := by
    refine (ae_restrict_iUnion_iff _ _).2 fun j ↦ ?_
    obtain ⟨hSm, hfin, hpre⟩ := hS j
    have : IsFiniteMeasure (μ.restrict (S j)) := isFiniteMeasure_restrict.2 hfin.ne
    have hTj : MeasurePreserving T (μ.restrict (S j)) (μ.restrict (S j)) := by
      simpa only [hpre] using hT.restrict_preimage₀ hSm
    exact (hTj.tendsto_lyapunovSum hA.restrict (ae_restrict_of_ae hinv) hA₁.integrableOn
      hA₂.integrableOn k).1
  filter_upwards [(ae_restrict_iff'₀ (.iUnion fun j ↦ (hS j).1)).1 hmem,
    ae_all_iff.2 (hT.quasiMeasurePreserving.ae_abs_log_wedgeNorm_cocycle_le hinv k)] with x hx hle
  by_cases hxS : x ∈ ⋃ j, S j
  · exact hx hxS
  -- Off these sets the averages of `u` tend to `0`, and the growth rate vanishes.
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (wedgeNorm k (cocycle A T n x))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (h₀ x hxS)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), birkhoffAverage,
      smul_eq_mul]
    gcongr
    rw [Real.norm_eq_abs]
    exact (hle n).trans (TauCeti.birkhoffSum_mono (fun _ ↦ Real.le_norm_self _) n x)
  rwa [lyapunovSum_eq_of_tendsto hlim]

/-- Under the Furstenberg–Kesten hypotheses on the generator, each sum of the first
Lyapunov exponents is integrable, for an arbitrary invariant measure. -/
theorem integrable_lyapunovSum (hT : MeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) (k : ℕ) :
    Integrable (lyapunovSum A T k) μ := by
  set u : Ω → ℝ := fun y ↦ k * (Real.posLog ‖A y‖ + Real.posLog ‖(A y)⁻¹ʳ‖)
  have hu : Integrable u μ := (hA₁.add hA₂).const_mul (k : ℝ)
  have hu₀ : 0 ≤ u := fun y ↦
    mul_nonneg k.cast_nonneg (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)
  have hlim := hT.ae_tendsto_lyapunovSum hA hinv hA₁ hA₂ k
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
    (hA.log_wedgeNorm_cocycle hT.quasiMeasurePreserving k n).const_mul _) hlim, ?_⟩
  refine ((lintegral_mono_ae ?_).trans
    (hT.lintegral_toENNReal_limsup_birkhoffAverage_le hu (ae_of_all _ hu₀))).trans_lt
      ENNReal.ofReal_lt_top
  filter_upwards [hlim,
    ae_all_iff.2 (hT.quasiMeasurePreserving.ae_abs_log_wedgeNorm_cocycle_le hinv k)] with x hx hle
  rw [Real.eNorm_eq_ofReal_abs, ← EReal.real_coe_toENNReal]
  refine EReal.toENNReal_le_toENNReal ?_
  rw [← (EReal.tendsto_coe.2 hx.abs).limsup_eq]
  refine limsup_le_limsup (.of_forall fun n ↦ EReal.coe_le_coe_iff.2 ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), birkhoffAverage, smul_eq_mul]
  gcongr
  exact hle n

/-- Under the Furstenberg–Kesten hypotheses on the generator, each Lyapunov exponent is
integrable, in particular almost everywhere measurable, for an arbitrary invariant measure. -/
theorem integrable_lyapunovExponent (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) (i : ℕ) :
    Integrable (lyapunovExponent A T i) μ := by
  have h := hT.integrable_lyapunovSum hA hinv hA₁ hA₂
  rw [funext (lyapunovExponent_def A T i)]
  exact (h (i + 1)).sub (h i)

/-- **The extremal Lyapunov exponents.** Under the Furstenberg–Kesten hypotheses
on the generator, for any invariant measure, almost everywhere
the operator norm `‖A_n‖` grows at the exponential
rate of the exponent of index `0`, and the conorm `‖A_n⁻¹‖⁻¹` at that of the exponent of
index `dim E - 1`. For `E = 0` both rates are `0`. -/
theorem tendsto_log_norm_cocycle (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖) atTop
        (𝓝 (lyapunovExponent A T 0 x)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖(cocycle A T n x)⁻¹ʳ‖⁻¹) atTop
        (𝓝 (lyapunovExponent A T (finrank ℝ E - 1) x)) := by
  have h := hT.ae_tendsto_lyapunovSum hA hinv hA₁ hA₂
  filter_upwards [h 1, h (finrank ℝ E), h (finrank ℝ E - 1),
    ae_all_iff.2 (hT.quasiMeasurePreserving.ae_isUnit_cocycle hinv)] with x h₁ hd hd' hx
  refine ⟨by simpa using h₁, ?_⟩
  have hexp : lyapunovExponent A T (finrank ℝ E - 1) x =
      lyapunovSum A T (finrank ℝ E) x - lyapunovSum A T (finrank ℝ E - 1) x := by
    rcases (finrank ℝ E).eq_zero_or_pos with h0 | h0
    · simp [h0, lyapunovSum_eq_zero_of_finrank_lt A T x (h0.trans_lt one_pos)]
    · rw [lyapunovExponent_def, Nat.sub_add_cancel h0]
  rw [hexp]
  simpa only [log_inv_norm_inverse_eq_sub (hx _), mul_sub] using hd.sub hd'

/-- **Mean growth of the norm.** Under the hypotheses of the Furstenberg–Kesten theorem,
`(1 / n) log ‖A_n‖` converges in `L¹` to the top exponent `λ_0 = lyapunovExponent A T 0`, and
`(1 / n) ∫ log ‖A_n‖` converges to `∫ λ_0`. -/
theorem tendsto_integral_log_norm_cocycle [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, |(n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖ -
      lyapunovExponent A T 0 x| ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ x, Real.log ‖cocycle A T n x‖ ∂μ) atTop
      (𝓝 (∫ x, lyapunovExponent A T 0 x ∂μ)) := by
  obtain ⟨-, -, -, h₁, h₂⟩ := hT.tendsto_lyapunovSum hA hinv hA₁ hA₂ 1
  simpa only [wedgeNorm_one, lyapunovExponent_zero] using And.intro h₁ h₂

/-! ### Order of the exponents -/

/-- **The Lyapunov exponents are in decreasing order.** Under the Furstenberg–Kesten hypotheses
on the generator, for any invariant measure, almost everywhere
`λ_j ≤ λ_i` for `i ≤ j < dim E`, where
`λ_i = lyapunovExponent A T i`. -/
theorem ae_antitoneOn_lyapunovExponent (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∀ᵐ x ∂μ, AntitoneOn (fun i ↦ lyapunovExponent A T i x) (Set.Iio (finrank ℝ E)) := by
  have h := hT.ae_tendsto_lyapunovSum hA hinv hA₁ hA₂
  filter_upwards [ae_all_iff.2 h,
    ae_all_iff.2 (hT.quasiMeasurePreserving.ae_isUnit_cocycle hinv)] with x hx hunit
  exact antitoneOn_lyapunovExponent_of_tendsto hunit fun k _ ↦ ⟨_, hx k⟩

end MeasurePreserving

end MeasureTheory

namespace Ergodic

/-! ### Ergodic constancy -/

/-- **Ergodic constancy of the volume growth rates.** For an ergodic `T` on a finite measure space
and a generator satisfying the hypotheses of the Furstenberg–Kesten theorem, each growth rate
`lyapunovSum A T k` is almost everywhere equal to a constant `c k`. -/
theorem exists_ae_lyapunovSum_eq [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∃ c : ℕ → ℝ, ∀ᵐ x ∂μ, ∀ k, lyapunovSum A T k x = c k := by
  have h k := hT.ae_eq_const_of_ae_eq_comp_ae
    (hT.toMeasurePreserving.tendsto_lyapunovSum hA hinv hA₁ hA₂ k).2.1.aestronglyMeasurable
    (lyapunovSum_comp_ae_eq hinv k)
  choose c hc using h
  exact ⟨c, ae_all_iff.2 hc⟩

/-- **Ergodic constancy of the Lyapunov exponents.** For an ergodic `T` on a finite measure space
and a generator satisfying the hypotheses of the Furstenberg–Kesten theorem, each Lyapunov
exponent `lyapunovExponent A T i` is almost everywhere equal to a constant `c i`. -/
theorem exists_ae_lyapunovExponent_eq [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∃ c : ℕ → ℝ, ∀ᵐ x ∂μ, ∀ i, lyapunovExponent A T i x = c i := by
  obtain ⟨c, hc⟩ := hT.exists_ae_lyapunovSum_eq hA hinv hA₁ hA₂
  refine ⟨fun i ↦ c (i + 1) - c i, hc.mono fun x hx i ↦ ?_⟩
  rw [lyapunovExponent_def, hx, hx]

/-- **The constant values of the exponents.** For an ergodic `T` on a probability space and a
generator satisfying the hypotheses of the Furstenberg–Kesten theorem, each Lyapunov exponent
`lyapunovExponent A T i` is almost everywhere equal to its integral. -/
theorem ae_lyapunovExponent_eq_integral [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∀ᵐ x ∂μ, ∀ i, lyapunovExponent A T i x = ∫ y, lyapunovExponent A T i y ∂μ := by
  obtain ⟨c, hc⟩ := hT.exists_ae_lyapunovExponent_eq hA hinv hA₁ hA₂
  have hint (i : ℕ) : ∫ y, lyapunovExponent A T i y ∂μ = c i := by
    rw [integral_congr_ae (hc.mono fun x hx ↦ hx i), integral_const, probReal_univ, one_smul]
  filter_upwards [hc] with x hx i
  rw [hx, hint]

end Ergodic
