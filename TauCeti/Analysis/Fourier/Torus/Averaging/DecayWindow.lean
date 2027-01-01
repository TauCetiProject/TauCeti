/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Averaging.UniformBound
public import TauCeti.Analysis.SpecialFunctions.Pow.CompactSupport
import TauCeti.MeasureTheory.Integral.Lebesgue.ShellSum
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# Periodic averaging with decaying windows

Polynomial decay `(1 + ‖x‖)^(-s)`, with `s` larger than the dimension, gives a uniform
integral estimate for every integrable periodic input. For Bochner `Lᵖ` averaging the decay
condition is imposed on the `p`-th power of the window norm. The resulting limit applies to
arbitrary `Lᵖ` torus functions and measurable windows, including Schwartz windows. Neither
boundedness nor continuity of the periodic input is needed.

Continuous compactly supported windows satisfy the decay hypothesis for every decay exponent
and every positive norm power, by
`HasCompactSupport.exists_norm_rpow_le_mul_one_add_norm_rpow`.

The uniform bound comes from dyadic shells: their volume grows with the dimension, while
the window decays at the strictly larger exponent. Approximation of the periodic input in
integral norm then extends continuous periodic averaging.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2 and 5.7.
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

private def decayShell (n : ℕ) : Set (EuclideanSpace ℝ d) :=
  {x | (2 : ℝ) ^ n ≤ 1 + ‖x‖ ∧ 1 + ‖x‖ < (2 : ℝ) ^ (n + 1)}

private theorem decay_shell_constant (C : ℝ≥0) (s : ℝ) (n D : ℕ) (M : ℝ≥0)
    (hM : 2 * ((M : ℝ) + 2) ≤ 8 * (2 : ℝ) ^ n) :
    (NNReal.mk (C * ((2 : ℝ) ^ n) ^ (-s)) (by positivity) : ℝ≥0∞) *
        ENNReal.ofReal (2 * ((M : ℝ) + 2)) ^ D ≤
      (ENNReal.ofReal (2 ^ ((D : ℝ) - s))) ^ n * (C * 8 ^ D : ℝ≥0) := by
  have heq : (C : ℝ) * ((2 : ℝ) ^ n) ^ (-s) * (8 * (2 : ℝ) ^ n) ^ D =
      (2 ^ ((D : ℝ) - s)) ^ n * ((C : ℝ) * 8 ^ D) := by
    rw [mul_pow, mul_assoc, mul_left_comm (((2 : ℝ) ^ n) ^ (-s))]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ n), ← Real.rpow_add (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
    have hexp : (n : ℝ) * (-s + D) = (D - s) * n := by ring
    rw [hexp]
    ring
  have hc : (C : ℝ) * ((2 : ℝ) ^ n) ^ (-s) * (2 * ((M : ℝ) + 2)) ^ D ≤
      (2 ^ ((D : ℝ) - s)) ^ n * ((C : ℝ) * 8 ^ D) := by
    rw [← heq]
    gcongr
  convert ENNReal.ofReal_le_ofReal hc using 1 <;> push_cast
  · conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    congr 1
    exact ENNReal.ofReal_coe_nnreal.symm
  · conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp

private theorem lintegral_decay_shell_le
    {E : Type*} [NormedAddCommGroup E] {k : EuclideanSpace ℝ d → E}
    {s : ℝ} (hs : 0 ≤ s) (C : ℝ≥0)
    (hk : ∀ x, ‖k x‖ ≤ C * (1 + ‖x‖) ^ (-s))
    (H : UnitAddTorus d → ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    (∫⁻ x in decayShell n,
      ‖k x‖ₑ * H (proj (R • x))) ≤
        (ENNReal.ofReal (2 ^ ((Fintype.card d : ℝ) - s))) ^ n *
          ((C * 8 ^ Fintype.card d : ℝ≥0) * ∫⁻ t, H t) := by
  let B : ℝ≥0 := NNReal.mk (C * ((2 : ℝ) ^ n) ^ (-s)) (by positivity)
  let M : ℝ≥0 := 2 ^ (n + 1)
  have hb (x : EuclideanSpace ℝ d) : ‖(decayShell n).indicator k x‖ ≤ B := by
    by_cases hx : x ∈ decayShell n
    · rw [indicator_of_mem hx]
      exact (hk x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)) C.val_nonneg)
    · simp [indicator_of_notMem hx]
  have hMval : (M : ℝ) = (2 : ℝ) ^ (n + 1) := NNReal.coe_pow (2 : ℝ≥0) (n + 1)
  have hm (x : EuclideanSpace ℝ d) (hx : ∃ i, (M : ℝ) < |x i|) :
      (decayShell n).indicator k x = 0 := by
    apply indicator_of_notMem
    intro hn
    obtain ⟨i, hi⟩ := hx
    have := PiLp.norm_apply_le x i
    simp only [Real.norm_eq_abs] at this
    have hn' := hn.2
    rw [hMval] at hi
    linarith
  have hbnd := lintegral_window_mul_comp_proj_smul_le B M hb hm H hR
  have hS : MeasurableSet (decayShell (d := d) n) := by
    dsimp only [decayShell]
    measurability
  have heq : (fun x ↦ ‖(decayShell n).indicator k x‖ₑ * H (proj (R • x))) =
      (decayShell n).indicator (fun x ↦ ‖k x‖ₑ * H (proj (R • x))) := by
    ext x
    by_cases hx : x ∈ decayShell n <;> simp [hx]
  rw [heq, lintegral_indicator hS] at hbnd
  refine hbnd.trans ?_
  have hM : 2 * ((M : ℝ) + 2) ≤ 8 * (2 : ℝ) ^ n := by
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [hMval, pow_succ]
    nlinarith
  simpa only [mul_assoc] using
    mul_le_mul_left (decay_shell_constant C s n (Fintype.card d) M hM) (∫⁻ t, H t)

/-- Polynomial decay faster than dimension gives a uniform integral bound against every
nonnegative periodic input. The constant is independent of the dilation and the input;
no measurability assumptions are needed for this lower-integral bound. -/
theorem exists_lintegral_window_mul_comp_proj_smul_le_of_decay
    {E : Type*} [NormedAddCommGroup E] {k : EuclideanSpace ℝ d → E}
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hk : ∀ x, ‖k x‖ ≤ C * (1 + ‖x‖) ^ (-s)) :
    ∃ K : ℝ≥0, ∀ (H : UnitAddTorus d → ℝ≥0∞) (R : ℝ), 1 ≤ R →
      (∫⁻ x, ‖k x‖ₑ * H (proj (R • x))) ≤ K * ∫⁻ t, H t := by
  let q : ℝ := 2 ^ ((Fintype.card d : ℝ) - s)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let A : ℝ≥0 := C * 8 ^ Fintype.card d
  let K : ℝ≥0 := Real.toNNReal ((1 - q)⁻¹) * A
  refine ⟨K, fun H R hR ↦ ?_⟩
  have hcover : Function.support (fun x ↦ ‖k x‖ₑ * H (proj (R • x))) ⊆ ⋃ n, decayShell n := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_pow_near (le_add_of_nonneg_right (norm_nonneg x) : 1 ≤ 1 + ‖x‖)
      (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hbound (n : ℕ) : (∫⁻ x in decayShell n, ‖k x‖ₑ * H (proj (R • x))) ≤
      (ENNReal.ofReal q) ^ n * ((A : ℝ≥0∞) * ∫⁻ t, H t) :=
    lintegral_decay_shell_le ((Nat.cast_nonneg (Fintype.card d)).trans hs.le) C hk H hR n
  have hsum := lintegral_le_of_shells hcover hbound
  have hq : (1 - ENNReal.ofReal q)⁻¹ = ENNReal.ofReal ((1 - q)⁻¹) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0,
      ENNReal.ofReal_inv_of_pos (by linarith)]
  simpa only [hq, K, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, mul_assoc] using hsum

/-- A measurable decaying real window times any integrable periodic function is integrable
at every dilation at least one, with a bound uniform in both the input and the dilation. -/
theorem exists_integral_norm_window_mul_comp_proj_smul_le_of_decay
    {k : EuclideanSpace ℝ d → ℝ} (hk : AEStronglyMeasurable k volume)
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hdecay : ∀ x, ‖k x‖ ≤ C * (1 + ‖x‖) ^ (-s)) :
    ∃ K : ℝ≥0, ∀ {g : UnitAddTorus d → ℝ}, Integrable g →
      ∀ {R : ℝ}, 1 ≤ R → Integrable (fun x ↦ k x * g (proj (R • x))) ∧
        (∫ x, ‖k x * g (proj (R • x))‖) ≤ K * ∫ z, ‖g z‖ := by
  obtain ⟨K, hK⟩ := exists_lintegral_window_mul_comp_proj_smul_le_of_decay hs C hdecay
  exact ⟨K, fun {g} hg {R} hR ↦
    integrable_window_mul_and_integral_norm_le_of_lintegral_bound hk hK hg hR⟩

/-- A measurable real window with polynomial decay faster than dimension averages every
integrable periodic function to its Haar mean times the window integral. -/
theorem tendsto_integral_window_mul_comp_proj_smul_of_decay
    {k : EuclideanSpace ℝ d → ℝ} (hk : AEStronglyMeasurable k volume)
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hdecay : ∀ x, ‖k x‖ ≤ C * (1 + ‖x‖) ^ (-s))
    {g : UnitAddTorus d → ℝ} (hg : Integrable g) :
    Tendsto (fun R : ℝ ↦ ∫ x, k x * g (proj (R • x))) atTop
      (𝓝 ((∫ z, g z) * ∫ x, k x)) := by
  obtain ⟨K, hK⟩ := exists_integral_norm_window_mul_comp_proj_smul_le_of_decay hk hs C hdecay
  exact tendsto_integral_window_mul_comp_proj_smul_of_bound hK hg

private theorem exists_integral_norm_window_pow_mul_le_of_decay
    {𝕜 : Type*} [NormedField 𝕜] {p : ℝ≥0∞}
    {w : EuclideanSpace ℝ d → 𝕜} (hw : AEStronglyMeasurable w volume)
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hdecay : ∀ x, ‖w x‖ ^ p.toReal ≤ C * (1 + ‖x‖) ^ (-s)) :
    ∃ K : ℝ≥0, ∀ {g : UnitAddTorus d → ℝ}, Integrable g →
      ∀ {R : ℝ}, 1 ≤ R → Integrable (fun x ↦ ‖w x‖ ^ p.toReal * g (proj (R • x))) ∧
        (∫ x, ‖‖w x‖ ^ p.toReal * g (proj (R • x))‖) ≤ K * ∫ z, ‖g z‖ := by
  exact exists_integral_norm_window_mul_comp_proj_smul_le_of_decay
    (hw.norm.aemeasurable.pow_const _).aestronglyMeasurable hs C (fun x ↦ by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hdecay x)

/-- A measurable window whose `p`-th power decays faster than dimension makes every
Bochner `Lᵖ` torus input integrable to the `p`-th power after any nonzero real dilation. -/
theorem memLp_window_smul_comp_proj_of_decay
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : AEStronglyMeasurable w volume)
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hdecay : ∀ x, ‖w x‖ ^ p.toReal ≤ C * (1 + ‖x‖) ^ (-s))
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) {R : ℝ} (hR : R ≠ 0) :
    MemLp (fun x ↦ w x • f (proj (R • x))) p volume := by
  let a : ℝ := min 1 |R⁻¹|
  have ha : 0 < a := lt_min (by norm_num) (abs_pos.mpr (inv_ne_zero hR))
  let D : ℝ≥0 := NNReal.mk (C * a ^ (-s)) (by positivity)
  have hdecay' (x : EuclideanSpace ℝ d) :
      ‖w (R⁻¹ • x)‖ ^ p.toReal ≤ D * (1 + ‖x‖) ^ (-s) := by
    have hx : a * (1 + ‖x‖) ≤ 1 + ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [min_le_left (1 : ℝ) |R⁻¹|, min_le_right (1 : ℝ) |R⁻¹|, norm_nonneg x]
    calc
      _ ≤ C * (1 + ‖R⁻¹ • x‖) ^ (-s) := hdecay _
      _ ≤ C * (a * (1 + ‖x‖)) ^ (-s) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx
          (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card d)])) C.val_nonneg
      _ = D * (1 + ‖x‖) ^ (-s) := by
        rw [Real.mul_rpow ha.le (by positivity)]
        simp only [D, NNReal.coe_mk, mul_assoc]
  have hw' := hw.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hR))
  obtain ⟨K, hK⟩ := exists_integral_norm_window_pow_mul_le_of_decay hw' hs D hdecay'
  have hi := (hK (hf.integrable_norm_rpow hp0 hp) (R := 1) le_rfl).1.comp_smul hR
  have hq := (quasiMeasurePreserving_proj (d := d)).comp
    (Measure.quasiMeasurePreserving_smul volume hR)
  have hm : AEStronglyMeasurable (fun x ↦ w x • f (proj (R • x))) volume :=
    hw.smul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq)
  apply (integrable_norm_rpow_iff hm hp0 hp).mp
  exact hi.congr (.of_forall fun x ↦ by
    simp only [Function.comp_apply, one_smul, inv_smul_smul₀ hR, norm_smul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])

/-- Periodic averaging for arbitrary Bochner `Lᵖ` inputs and measurable windows with
polynomially decaying `p`-th power. Every finite positive exponent is allowed. -/
theorem tendsto_lpNorm_window_smul_comp_proj_of_decay
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : AEStronglyMeasurable w volume)
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hdecay : ∀ x, ‖w x‖ ^ p.toReal ≤ C * (1 + ‖x‖) ^ (-s))
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ ↦ lpNorm (fun x ↦ w x • f (proj (R • x))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  obtain ⟨K, hK⟩ := exists_integral_norm_window_pow_mul_le_of_decay hw hs C hdecay
  have hlim := tendsto_integral_window_mul_comp_proj_smul_of_bound hK
    (hf.integrable_norm_rpow hp0 hp)
  apply tendsto_lpNorm_smul_comp_of_tendsto_integral hp0 hp hw
    hf.aestronglyMeasurable _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact (memLp_window_smul_comp_proj_of_decay hp0 hp hw hs C hdecay hf
    (zero_lt_one.trans_le hR).ne').aestronglyMeasurable

/-- The normalized expanding-window averaging limit for arbitrary Bochner `Lᵖ` torus
inputs. The decay hypothesis is on the `p`-th power of the measurable window, and its exponent
is strictly larger than dimension. -/
theorem tendsto_rpow_mul_lpNorm_window_smul_of_decay
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : AEStronglyMeasurable w volume)
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hdecay : ∀ x, ‖w x‖ ^ p.toReal ≤ C * (1 + ‖x‖) ^ (-s))
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((Fintype.card d : ℝ) / p.toReal) * lpNorm
      (fun x ↦ w (ε • x) • f (proj x)) p volume) (𝓝[>] 0)
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  have hav := tendsto_lpNorm_window_smul_comp_proj_of_decay hp0 hp hw hs C hdecay hf
  simp only [proj_eq_coe] at hav ⊢
  exact tendsto_rpow_mul_lpNorm_window_smul_of_tendsto hav

end TauCeti.UnitAddTorus
