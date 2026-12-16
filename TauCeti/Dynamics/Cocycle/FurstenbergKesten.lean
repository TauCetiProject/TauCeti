/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Cocycle.LyapunovExponent
public import TauCeti.Dynamics.Cocycle.VolumeGrowth
public import TauCeti.Probability.Ergodic.SubadditiveProcess
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Probability.Ergodic.Kingman

/-!
# The Furstenberg–Kesten theorem

Let `T` preserve a finite measure `μ` and let `A : Ω → E →L[ℝ] E` be a linear generator over `T`
on a finite-dimensional real inner product space, almost everywhere invertible, with `log⁺ ‖A‖`
and `log⁺ ‖A⁻¹‖` integrable. For every `k`, the normalised logarithmic `k`-volume growth
`(1 / n) log ‖⋀ᵏ A_n‖` of the cocycle `A_n(x) = A(T^{n-1} x) ∘ ⋯ ∘ A(x)` converges almost
everywhere and in `L¹` to the sum `lyapunovSum A T k` of the first `k` Lyapunov exponents, which
is integrable and almost everywhere `T`-invariant. In particular the operator norm `‖A_n‖` grows
at the rate of the exponent of index `0`, and the conorm `‖A_n⁻¹‖⁻¹` at the rate of the exponent
of index `dim E - 1`.

The process `n ↦ log ‖⋀ᵏ A_n‖` is subadditive, and it is bounded in absolute value by the Birkhoff
sums of `k (log⁺ ‖A‖ + log⁺ ‖A⁻¹‖)`. So its terms are integrable and its rate is finite, and
Kingman's theorem applies. For `k > dim E` the exterior power vanishes, and all the statements
hold with the value `0` by the convention `Real.log 0 = 0`.

## Main results

* `TauCeti.posLog_norm_cocycle_le_birkhoffSum`,
  `TauCeti.posLog_norm_inverse_cocycle_le_birkhoffSum`: `log⁺ ‖A_n‖` and `log⁺ ‖A_n⁻¹‖` are at
  most the Birkhoff sums of `log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖`, for cocycles in a normed ring.
* `TauCeti.abs_log_wedgeNorm_cocycle_le_birkhoffSum`: the bound for `|log ‖⋀ᵏ A_n‖|`.
* `MeasureTheory.QuasiMeasurePreserving.isSubadditiveProcess_log_wedgeNorm`: `log ‖⋀ᵏ A_n‖` is a
  subadditive process.
* `MeasureTheory.MeasurePreserving.integrable_log_wedgeNorm_cocycle`: its terms are integrable.
* `MeasureTheory.MeasurePreserving.tendsto_lyapunovSum`: **the Furstenberg–Kesten theorem** for
  every exterior power.
* `MeasureTheory.MeasurePreserving.tendsto_log_norm_cocycle`: the two extremal exponents.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Theorem 10.1.8 and (10.6)–(10.9),
  pp. 207–208.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Theorem 3.12, p. 28.
-/

public section

open Filter MeasureTheory Module Topology ContinuousLinearMap
open scoped Ring

namespace TauCeti

variable {Ω : Type*} {T : Ω → Ω}

/-! ### Pointwise bounds by Birkhoff sums -/

section NormedRing

variable {R : Type*} [SeminormedRing R] {A : Ω → R}

/-- For a cocycle in a seminormed ring, `log⁺ ‖A_n(x)‖` is at most the `n`-th Birkhoff sum of
`log⁺ ‖A‖`, for `n > 0`. -/
theorem posLog_norm_cocycle_le_birkhoffSum (A : Ω → R) (T : Ω → Ω) {n : ℕ} (hn : 0 < n) (x : Ω) :
    Real.posLog ‖cocycle A T n x‖ ≤ birkhoffSum T (fun y ↦ Real.posLog ‖A y‖) n x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [cocycle_succ, birkhoffSum_succ, add_comm]
    calc Real.posLog ‖A (T^[n] x) * cocycle A T n x‖
        ≤ Real.posLog (‖A (T^[n] x)‖ * ‖cocycle A T n x‖) :=
          Real.posLog_le_posLog (by linarith [norm_nonneg (A (T^[n] x) * cocycle A T n x)])
            (norm_mul_le _ _)
      _ ≤ _ := Real.posLog_mul.trans (add_le_add_right ih _)

/-- For a cocycle in a seminormed ring with invertible factors along the orbit of `x`,
`log⁺ ‖A_n(x)⁻¹‖` is at most the `n`-th Birkhoff sum of `log⁺ ‖A⁻¹‖`, for `n > 0`. -/
theorem posLog_norm_inverse_cocycle_le_birkhoffSum {n : ℕ} (hn : 0 < n) {x : Ω}
    (hx : ∀ j < n, IsUnit (A (T^[j] x))) :
    Real.posLog ‖(cocycle A T n x)⁻¹ʳ‖ ≤ birkhoffSum T (fun y ↦ Real.posLog ‖(A y)⁻¹ʳ‖) n x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [cocycle_succ, birkhoffSum_succ, Ring.inverse_mul (.inl (hx n n.lt_succ_self))]
    calc Real.posLog ‖(cocycle A T n x)⁻¹ʳ * (A (T^[n] x))⁻¹ʳ‖
        ≤ Real.posLog (‖(cocycle A T n x)⁻¹ʳ‖ * ‖(A (T^[n] x))⁻¹ʳ‖) :=
          Real.posLog_le_posLog
            (by linarith [norm_nonneg ((cocycle A T n x)⁻¹ʳ * (A (T^[n] x))⁻¹ʳ)])
            (norm_mul_le _ _)
      _ ≤ _ := Real.posLog_mul.trans
        (add_le_add_left (ih fun j hj ↦ hx j (hj.trans n.lt_succ_self)) _)

end NormedRing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Ω → E →L[ℝ] E}

/-- If the factors along the orbit of `x` are invertible, then `|log ‖⋀ᵏ A_n(x)‖|` is at most the
`n`-th Birkhoff sum of `k (log⁺ ‖A‖ + log⁺ ‖A⁻¹‖)`. -/
theorem abs_log_wedgeNorm_cocycle_le_birkhoffSum (k : ℕ) {n : ℕ} {x : Ω}
    (hx : ∀ j < n, IsUnit (A (T^[j] x))) :
    |Real.log (wedgeNorm k (cocycle A T n x))| ≤
      birkhoffSum T (fun y ↦ k * (Real.posLog ‖A y‖ + Real.posLog ‖(A y)⁻¹ʳ‖)) n x := by
  refine (abs_log_wedgeNorm_le k (Ring.inverse_mul_cancel _ (isUnit_cocycle hx))).trans ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · have h1 : Real.posLog ‖(1 : E →L[ℝ] E)‖ = 0 :=
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_norm, one_def]; exact norm_id_le)
    simp [h1]
  · simp only [birkhoffSum, ← Finset.mul_sum, Finset.sum_add_distrib]
    gcongr
    · exact posLog_norm_cocycle_le_birkhoffSum A T hn x
    · exact posLog_norm_inverse_cocycle_le_birkhoffSum hn hx

end TauCeti

open TauCeti

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Ω → E →L[ℝ] E}

/-! ### The subadditive process of volume growths -/

/-- The logarithmic `k`-volume growths `log ‖⋀ᵏ A_n‖` of an almost everywhere invertible cocycle
form a subadditive process. -/
theorem QuasiMeasurePreserving.isSubadditiveProcess_log_wedgeNorm
    (hT : QuasiMeasurePreserving T μ μ) (hA : AEStronglyMeasurable A μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (k : ℕ) :
    IsSubadditiveProcess μ T fun n x ↦ Real.log (wedgeNorm k (cocycle A T n x)) where
  aestronglyMeasurable n _ := hA.log_wedgeNorm_cocycle hT k n
  ae_le m n _ _ := hT.ae_log_wedgeNorm_cocycle_add_le hinv k m n

namespace MeasurePreserving

/-- For an almost everywhere invertible generator, almost every `x` satisfies
`|log ‖⋀ᵏ A_n(x)‖| ≤ ∑_{j < n} k (log⁺ ‖A(T^j x)‖ + log⁺ ‖A(T^j x)⁻¹‖)`. -/
private theorem ae_abs_log_wedgeNorm_cocycle_le (hT : MeasurePreserving T μ μ)
    (hinv : ∀ᵐ x ∂μ, IsUnit (A x)) (k n : ℕ) :
    ∀ᵐ x ∂μ, |Real.log (wedgeNorm k (cocycle A T n x))| ≤
      birkhoffSum T (fun y ↦ k * (Real.posLog ‖A y‖ + Real.posLog ‖(A y)⁻¹ʳ‖)) n x := by
  filter_upwards [ae_all_iff.2 fun j ↦ (hT.iterate j).quasiMeasurePreserving.ae hinv] with x hx
  exact abs_log_wedgeNorm_cocycle_le_birkhoffSum k fun j _ ↦ hx j

/-- If `log⁺ ‖A‖` and `log⁺ ‖A⁻¹‖` are integrable, so is `log ‖⋀ᵏ A_n‖` for all `k` and `n`. -/
theorem integrable_log_wedgeNorm_cocycle (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) (k n : ℕ) :
    Integrable (fun x ↦ Real.log (wedgeNorm k (cocycle A T n x))) μ :=
  (integrable_birkhoffSum hT ((hA₁.add hA₂).const_mul (k : ℝ))).mono'
    (hA.log_wedgeNorm_cocycle hT.quasiMeasurePreserving k n)
    (hT.ae_abs_log_wedgeNorm_cocycle_le hinv k n)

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
        ((hT.ae_abs_log_wedgeNorm_cocycle_le hinv k n).mono fun x hx ↦ (abs_le.1 hx).1)
  obtain ⟨g, hg, -, hlim, hL1, hgrate⟩ :=
    hf.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate hT (fun n _ ↦ hint n) hrate
  have hmean := hf.tendsto_integral_div_of_coe_eq_subadditiveRate hT (fun n _ ↦ hint n) hgrate
  simp only [div_eq_inv_mul] at hlim hL1 hmean
  have hg_eq : lyapunovSum A T k =ᵐ[μ] g := hlim.mono fun x hx ↦ lyapunovSum_eq_of_tendsto hx
  refine ⟨?_, hg.congr hg_eq.symm, ?_, ?_, ?_⟩
  · filter_upwards [hlim, hg_eq] with x hx hgx
    rwa [hgx]
  · filter_upwards [hinv] with x hx
    exact lyapunovSum_apply hx
  · refine hL1.congr fun n ↦ integral_congr_ae ?_
    filter_upwards [hg_eq] with x hgx
    rw [hgx]
  · rwa [integral_congr_ae hg_eq]

/-- **The extremal Lyapunov exponents.** Under the hypotheses of the Furstenberg–Kesten theorem,
almost everywhere the operator norm `‖A_n‖` grows at the exponential rate of the exponent of index
`0`, and the conorm `‖A_n⁻¹‖⁻¹` at that of the exponent of index `dim E - 1`. For `E = 0` both
rates are `0`. -/
theorem tendsto_log_norm_cocycle [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : AEStronglyMeasurable A μ) (hinv : ∀ᵐ x ∂μ, IsUnit (A x))
    (hA₁ : Integrable (fun x ↦ Real.posLog ‖A x‖) μ)
    (hA₂ : Integrable (fun x ↦ Real.posLog ‖(A x)⁻¹ʳ‖) μ) :
    ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖cocycle A T n x‖) atTop
        (𝓝 (lyapunovExponent A T 0 x)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ‖(cocycle A T n x)⁻¹ʳ‖⁻¹) atTop
        (𝓝 (lyapunovExponent A T (finrank ℝ E - 1) x)) := by
  have h k := (hT.tendsto_lyapunovSum hA hinv hA₁ hA₂ k).1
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

end MeasurePreserving

end MeasureTheory
