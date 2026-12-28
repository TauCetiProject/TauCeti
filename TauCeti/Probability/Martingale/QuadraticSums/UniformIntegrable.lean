/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.Hilbert
import TauCeti.Probability.Martingale.QuadraticSums

/-!
# Uniform integrability of the quadratic sums of a martingale

Let `M` be a martingale with values in a Hilbert space whose increment `M t - M r` is square
integrable. Then the sums `∑ i < n, ‖M (τ (i + 1)) - M (τ i)‖²` over all the finite grids
`r ≤ τ 0 ≤ ⋯ ≤ τ n ≤ t` form a uniformly integrable family
(`MeasureTheory.Martingale.uniformIntegrable_sum_norm_sub_sq`). Hence the sums
`∑ i < n, B (X (τ (i + 1)) - X (τ i)) (Y (τ (i + 1)) - Y (τ i))` for two such martingales and a
continuous bilinear map `B` are uniformly integrable too
(`MeasureTheory.Martingale.uniformIntegrable_sum_bilin_sub_sub`). If these sums converge almost
everywhere or in measure along a sequence of grids, they therefore converge in `L¹`.

## Proof

If `M t - M r` is bounded by `C`, the second moments of the quadratic sums are at most a constant
times `C⁴` (`MeasureTheory.Martingale.integral_sq_sum_norm_sub_sq_le_of_isFiniteMeasure`), so that
the family is bounded in `L²`. In general, let `g` be a bounded approximation of `M t - M r` in
`L²`. On `[r, t]` the increments of `M` are those of the sum of the martingales `E[g | ℱ s]` and
`E[M t - M r - g | ℱ s]`. The quadratic sums of the first are bounded in `L²`, and the expectations
of those of the second are at most `4 E‖M t - M r - g‖²`, which is small.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982,
  Chapter VII.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Chapter IV, §1.
-/

public section

open Finset
open scoped ENNReal

namespace MeasureTheory.Martingale

variable {ι κ Ω H : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {ℱ : Filtration ι mΩ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {τ : κ → ℕ → ι} {n : κ → ℕ} {r t : ι}

/-- Every `ε ≠ 0` in `[0, ∞]` is at least `2 * (4 * δ ^ 2)` for some `δ ≠ 0`. -/
private theorem exists_two_mul_four_mul_sq_le {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ 2 * (4 * δ ^ 2) ≤ ε := by
  refine ⟨min ε 1 / 8, by simp [hε], ?_⟩
  have h1 : min ε 1 / 8 ≤ 1 := (ENNReal.div_le_of_le_mul' (by
    rw [mul_one]; exact (min_le_right _ _).trans (by norm_num)))
  calc 2 * (4 * (min ε 1 / 8) ^ 2) ≤ 2 * (4 * (min ε 1 / 8)) := by
        gcongr; exact pow_le_of_le_one zero_le h1 two_ne_zero
    _ = 8 * (min ε 1 / 8) := by rw [← mul_assoc]; norm_num
    _ ≤ ε := ENNReal.mul_div_le.trans (min_le_left _ _)

omit [IsFiniteMeasure P] in
/-- If `0 ≤ D` and `S ≤ A + D`, then `S` is at distance at most `∫ D` in `L¹` from `min S A`. -/
private theorem eLpNorm_one_sub_inf_le {S A D : Ω → ℝ} (hS : AEStronglyMeasurable S P)
    (hA : AEStronglyMeasurable A P) (hD : 0 ≤ D) (hle : ∀ᵐ ω ∂P, S ω ≤ A ω + D ω) :
    eLpNorm (S - S ⊓ A) 1 P ≤ ∫⁻ ω, ENNReal.ofReal (D ω) ∂P := by
  rw [eLpNorm_one_eq_lintegral_eNorm (hS.sub (hS.inf hA))]
  refine lintegral_mono_ae ?_
  filter_upwards [hle] with ω hω
  rw [Pi.sub_apply, Pi.inf_apply, Real.eNorm_of_nonneg (sub_nonneg.2 inf_le_left)]
  refine ENNReal.ofReal_le_ofReal (sub_le_comm.1 (le_inf ?_ (sub_le_iff_le_add.2 hω)))
  exact sub_le_self _ (hD ω)

/-- The quadratic sums of the martingale `E[g | ℱ s]`, for a bounded `g`, are bounded in `L²`, hence
uniformly integrable. -/
private theorem uniformIntegrable_sum_norm_condExp_sub_sq {g : Ω → H} {C : ℝ}
    (hg : ∀ ω, ‖g ω‖ ≤ C) (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k))) :
    UniformIntegrable (fun k ω ↦ ∑ i ∈ range (n k),
      ‖P[g | ℱ (τ k (i + 1))] ω - P[g | ℱ (τ k i)] ω‖ ^ 2) 1 P := by
  have hN := martingale_condExp g ℱ P
  have hb (k : κ) : ∀ᵐ ω ∂P, ‖P[g | ℱ (τ k (n k))] ω - P[g | ℱ (τ k 0)] ω‖ ≤ 2 * C := by
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ (τ k (n k))) (.of_forall hg),
      ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ (τ k 0)) (.of_forall hg)] with ω h₁ h₂
    exact (norm_sub_le _ _).trans (by linarith)
  refine uniformIntegrable_of_eLpNorm_le (q := 2)
    (C := .ofReal √(10 * (2 * C) ^ 4 * P.real Set.univ)) (by norm_num) (by finiteness) fun k ↦ ?_
  have hL : MemLp (P[g | ℱ (τ k (n k))] - P[g | ℱ (τ k 0)]) ∞ P :=
    memLp_top_of_bound (integrable_condExp.sub integrable_condExp).aestronglyMeasurable _ (hb k)
  have hS : MemLp (fun ω ↦ ∑ i ∈ range (n k),
      ‖P[g | ℱ (τ k (i + 1))] ω - P[g | ℱ (τ k i)] ω‖ ^ 2) 2 P :=
    (hN.memLp_sum_norm_sub_sq (p := ∞) (hτ k) le_top hL).mono_exponent le_top
  rw [hS.eLpNorm_two_eq_ofReal_sqrt_integral]
  gcongr
  simp only [Real.norm_eq_abs, sq_abs]
  exact hN.integral_sq_sum_norm_sub_sq_le_of_isFiniteMeasure (hτ k) (hb k)

/-- The expected quadratic sums of the martingale `E[h | ℱ s]` are at most `4 E‖h‖²`. -/
private theorem lintegral_sum_eNorm_condExp_sub_sq_le (h : Ω → H) {σ : ℕ → ι} {m : ℕ}
    (hσ : MonotoneOn σ (Set.Iic m)) :
    ∫⁻ ω, ∑ i ∈ range m, ‖P[h | ℱ (σ (i + 1))] ω - P[h | ℱ (σ i)] ω‖ₑ ^ 2 ∂P ≤
      4 * eLpNorm h 2 P ^ 2 := by
  rw [(martingale_condExp h ℱ P).lintegral_sum_eNorm_sub_sq ℝ hσ]
  have hm := ((integrable_condExp (m := ℱ (σ m)) (μ := P) (f := h)).sub
    (integrable_condExp (m := ℱ (σ 0)) (μ := P) (f := h))).aestronglyMeasurable
  have h₂ : eLpNorm (P[h | ℱ (σ m)] - P[h | ℱ (σ 0)]) 2 P ≤ 2 * eLpNorm h 2 P := by
    rw [two_mul]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add
      (eLpNorm_condExp_le_eLpNorm h one_le_two) (eLpNorm_condExp_le_eLpNorm h one_le_two))
  calc _ = eLpNorm (P[h | ℱ (σ m)] - P[h | ℱ (σ 0)]) 2 P ^ 2 :=
        (TauCeti.eLpNorm_two_sq_eq_lintegral hm).symm
    _ ≤ (2 * eLpNorm h 2 P) ^ 2 := by gcongr
    _ = 4 * eLpNorm h 2 P ^ 2 := by rw [mul_pow]; norm_num

omit [IsFiniteMeasure P] in
/-- If the increment `M t - M r` is `g + h`, then the quadratic sums of `M` along a grid in `[r, t]`
are at most twice those of `E[g | ℱ s]` plus twice those of `E[h | ℱ s]`. -/
private theorem ae_sum_norm_sub_sq_le {M : ι → Ω → H} (hM : Martingale M ℱ P) {g h : Ω → H}
    (hg : Integrable g P) (hh : Integrable h P) (hgh : g + h = M t - M r) {σ : ℕ → ι} {m : ℕ}
    (hσ : MonotoneOn σ (Set.Iic m)) (hr : r ≤ σ 0) (ht : σ m ≤ t) :
    ∀ᵐ ω ∂P, ∑ i ∈ range m, ‖M (σ (i + 1)) ω - M (σ i) ω‖ ^ 2 ≤
      2 * ∑ i ∈ range m, ‖P[g | ℱ (σ (i + 1))] ω - P[g | ℱ (σ i)] ω‖ ^ 2 +
        2 * ∑ i ∈ range m, ‖P[h | ℱ (σ (i + 1))] ω - P[h | ℱ (σ i)] ω‖ ^ 2 := by
  have hsum (i : ℕ) (hi : i ≤ m) : ∀ᵐ ω ∂P, M (σ i) ω - M r ω =
      P[g | ℱ (σ i)] ω + P[h | ℱ (σ i)] ω := by
    have h₁ := hM.condExp_sub_ae_eq (hr.trans (hσ (Set.mem_Iic.2 m.zero_le) hi i.zero_le))
      ((hσ hi Set.self_mem_Iic hi).trans ht)
    have h₂ := condExp_add hg hh (ℱ (σ i))
    rw [hgh] at h₂
    filter_upwards [h₁, h₂] with ω h₁ h₂
    rw [← Pi.sub_apply, ← h₁, h₂, Pi.add_apply]
  filter_upwards [(Set.finite_Iic m).eventually_all.2 hsum] with ω hω
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hi := mem_range.1 hi
  set a := P[g | ℱ (σ (i + 1))] ω - P[g | ℱ (σ i)] ω
  set b := P[h | ℱ (σ (i + 1))] ω - P[h | ℱ (σ i)] ω
  have hΔ : M (σ (i + 1)) ω - M (σ i) ω = a + b := by
    rw [← sub_sub_sub_cancel_right _ _ (M r ω), hω (i + 1) hi, hω i hi.le]
    exact add_sub_add_comm _ _ _ _
  rw [hΔ]
  nlinarith [norm_add_le a b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

/-- **The quadratic sums of a martingale are uniformly integrable.** Let `M` be a martingale with
values in a Hilbert space whose increment `M t - M r` is square integrable. Then the sums of the
squared norms of its increments along any family of finite grids in `[r, t]` are uniformly
integrable. -/
theorem uniformIntegrable_sum_norm_sub_sq {M : ι → Ω → H} (hM : Martingale M ℱ P)
    (h₂ : MemLp (M t - M r) 2 P) (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (hr : ∀ k, r ≤ τ k 0) (ht : ∀ k, τ k (n k) ≤ t) :
    UniformIntegrable (fun k ω ↦ ∑ i ∈ range (n k), ‖M (τ k (i + 1)) ω - M (τ k i) ω‖ ^ 2)
      1 P := by
  refine uniformIntegrable_of_forall_exists_eLpNorm_sub_le le_rfl fun ε hε ↦ ?_
  -- A bounded approximation `g` of the increment, with an error small in `L²`.
  obtain ⟨δ, hδ, hδε⟩ := exists_two_mul_four_mul_sq_le hε.ne'
  obtain ⟨g, hg, hg₂⟩ := h₂.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) hδ
  obtain ⟨C, hC⟩ := g.exists_forall_norm_le
  let S (k : κ) (ω : Ω) : ℝ := ∑ i ∈ range (n k), ‖M (τ k (i + 1)) ω - M (τ k i) ω‖ ^ 2
  let A (k : κ) (ω : Ω) : ℝ :=
    ∑ i ∈ range (n k), ‖P[g | ℱ (τ k (i + 1))] ω - P[g | ℱ (τ k i)] ω‖ ^ 2
  have hSm (k : κ) : AEStronglyMeasurable (S k) P := aestronglyMeasurable_fun_sum _ fun i _ ↦
    ((hM.integrable _).sub (hM.integrable _)).aestronglyMeasurable.norm.pow 2
  have hA : UniformIntegrable (A + A) 1 P :=
    (uniformIntegrable_sum_norm_condExp_sub_sq hC hτ).add
      (uniformIntegrable_sum_norm_condExp_sub_sq hC hτ)
  -- `S` is close in `L¹` to the family `min S (2 A)`, which is uniformly integrable.
  refine ⟨fun k ↦ S k ⊓ (A + A) k, hA.ae_mono (fun k ↦ (hSm k).inf (hA.aestronglyMeasurable k))
    fun k ↦ .of_forall fun ω ↦ ?_, fun k ↦ ?_⟩
  · have hS0 : 0 ≤ S k ω := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA0 : 0 ≤ A k ω := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hAA : 0 ≤ (A + A) k ω := add_nonneg hA0 hA0
    rw [Pi.inf_apply, Real.eNorm_of_nonneg (le_inf hS0 hAA), Real.eNorm_of_nonneg hAA]
    exact ENNReal.ofReal_le_ofReal inf_le_right
  · set h : Ω → H := M t - M r - g
    let D (ω : Ω) : ℝ := ∑ i ∈ range (n k), ‖P[h | ℱ (τ k (i + 1))] ω - P[h | ℱ (τ k i)] ω‖ ^ 2
    have hD (ω : Ω) : 0 ≤ D ω := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle := hM.ae_sum_norm_sub_sq_le (hg₂.integrable one_le_two)
      ((h₂.sub hg₂).integrable one_le_two) (add_sub_cancel _ _) (hτ k) (hr k) (ht k)
    calc eLpNorm (S k - S k ⊓ (A + A) k) 1 P ≤ ∫⁻ ω, ENNReal.ofReal (2 * D ω) ∂P :=
          eLpNorm_one_sub_inf_le (hSm k) (hA.aestronglyMeasurable k)
            (fun ω ↦ mul_nonneg zero_le_two (hD ω)) (hle.mono fun ω hω ↦ by
              simpa only [Pi.add_apply, ← two_mul] using hω)
      _ = 2 * ∫⁻ ω, ∑ i ∈ range (n k),
            ‖P[h | ℱ (τ k (i + 1))] ω - P[h | ℱ (τ k i)] ω‖ₑ ^ 2 ∂P := by
          rw [← lintegral_const_mul' _ _ (by norm_num)]
          refine lintegral_congr fun ω ↦ ?_
          simp only [D, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ 2 * (4 * δ ^ 2) := by
          gcongr
          exact (lintegral_sum_eNorm_condExp_sub_sq_le h (hτ k)).trans (by gcongr)
      _ ≤ ε := hδε

/-- **Uniform integrability of the sums of the pairings of increments.** Let `X` and `Y` be
martingales with values in Hilbert spaces, whose increments over `(r, t]` are square integrable, and
let `B` be a continuous bilinear map. Then the sums of the pairings of the increments of `X` and `Y`
along any family of finite grids in `[r, t]` are uniformly integrable. -/
theorem uniformIntegrable_sum_bilin_sub_sub {K G : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X : ι → Ω → H} {Y : ι → Ω → K} (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (B : H →L[ℝ] K →L[ℝ] G) (hX₂ : MemLp (X t - X r) 2 P) (hY₂ : MemLp (Y t - Y r) 2 P)
    (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k))) (hr : ∀ k, r ≤ τ k 0)
    (ht : ∀ k, τ k (n k) ≤ t) :
    UniformIntegrable (fun k ω ↦ ∑ i ∈ range (n k),
      B (X (τ k (i + 1)) ω - X (τ k i) ω) (Y (τ k (i + 1)) ω - Y (τ k i) ω)) 1 P := by
  refine (((hX.uniformIntegrable_sum_norm_sub_sq hX₂ hτ hr ht).add
    (hY.uniformIntegrable_sum_norm_sub_sq hY₂ hτ hr ht)).const_smul ‖B‖).ae_mono
    (fun k ↦ aestronglyMeasurable_fun_sum _ fun i _ ↦ B.continuous₂.comp_aestronglyMeasurable₂
      ((hX.integrable _).sub (hX.integrable _)).aestronglyMeasurable
      ((hY.integrable _).sub (hY.integrable _)).aestronglyMeasurable)
    fun k ↦ .of_forall fun ω ↦ eNorm_le_iff_norm_le.2 ?_
  refine le_trans ?_ (le_abs_self _)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← sum_add_distrib, mul_sum]
  refine norm_sum_le_of_le _ fun i _ ↦ (B.le_opNorm₂ _ _).trans ?_
  set x := ‖X (τ k (i + 1)) ω - X (τ k i) ω‖
  set y := ‖Y (τ k (i + 1)) ω - Y (τ k i) ω‖
  rw [mul_assoc]
  gcongr
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

end MeasureTheory.Martingale
