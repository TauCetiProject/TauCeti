/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Averaging.CompactWindow
import TauCeti.MeasureTheory.Integral.Lebesgue.ShellSum
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Periodic averaging with decaying windows

Polynomial decay `(1 + ‖x‖)^(-s)`, with `s` larger than the dimension, gives a uniform
integral estimate for every integrable periodic input. For Bochner `Lᵖ` averaging the decay
condition is imposed on the `p`-th power of the window norm. The resulting limit applies to
arbitrary `Lᵖ` torus functions and measurable windows, including Schwartz windows. Neither
boundedness nor continuity of the periodic input is needed.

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

private theorem decay_shell_constant (C s : ℝ) (n D : ℕ) :
    C * ((2 : ℝ) ^ n) ^ (-s) * (8 * (2 : ℝ) ^ n) ^ D =
      (2 ^ ((D : ℝ) - s)) ^ n * (C * 8 ^ D) := by
  rw [mul_pow, mul_assoc, mul_left_comm (((2 : ℝ) ^ n) ^ (-s))]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ n), ← Real.rpow_add (by positivity),
    ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
  have hexp : (n : ℝ) * (-s + D) = (D - s) * n := by ring
  rw [hexp]
  ring

private theorem lintegral_decay_shell_le
    {E : Type*} [NormedAddCommGroup E] {k : EuclideanSpace ℝ d → E}
    {s : ℝ} (hs : 0 ≤ s) (C : ℝ≥0)
    (hk : ∀ x, ‖k x‖ ≤ C * (1 + ‖x‖) ^ (-s))
    (H : UnitAddTorus d → ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    (∫⁻ x in {x | (2 : ℝ) ^ n ≤ 1 + ‖x‖ ∧ 1 + ‖x‖ < (2 : ℝ) ^ (n + 1)},
      ‖k x‖ₑ * H (proj (R • x))) ≤
        (ENNReal.ofReal (2 ^ ((Fintype.card d : ℝ) - s))) ^ n *
          ((C * 8 ^ Fintype.card d : ℝ≥0) * ∫⁻ t, H t) := by
  let S : ℕ → Set (EuclideanSpace ℝ d) := fun n ↦
    {x | (2 : ℝ) ^ n ≤ 1 + ‖x‖ ∧ 1 + ‖x‖ < (2 : ℝ) ^ (n + 1)}
  let q : ℝ := 2 ^ ((Fintype.card d : ℝ) - s)
  let A : ℝ≥0 := C * 8 ^ Fintype.card d
  let B : ℝ≥0 := NNReal.mk (C * ((2 : ℝ) ^ n) ^ (-s)) (by positivity)
  let M : ℝ≥0 := 2 ^ (n + 1)
  have hb (x : EuclideanSpace ℝ d) : ‖(S n).indicator k x‖ ≤ B := by
    by_cases hx : x ∈ S n
    · rw [indicator_of_mem hx]
      exact (hk x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)) C.val_nonneg)
    · simp [indicator_of_notMem hx]
  have hm (x : EuclideanSpace ℝ d) (hx : ∃ i, (M : ℝ) < |x i|) :
      (S n).indicator k x = 0 := by
    apply indicator_of_notMem
    intro hn
    obtain ⟨i, hi⟩ := hx
    have := PiLp.norm_apply_le x i
    simp only [Real.norm_eq_abs] at this
    have hn' := hn.2
    dsimp [M] at hi
    linarith
  have hbnd := lintegral_window_mul_comp_proj_smul_le B M hb hm H hR
  have hS : MeasurableSet (S n) := by
    dsimp only [S]
    measurability
  have heq : (fun x ↦ ‖(S n).indicator k x‖ₑ * H (proj (R • x))) =
      (S n).indicator (fun x ↦ ‖k x‖ₑ * H (proj (R • x))) := by
    ext x
    by_cases hx : x ∈ S n <;> simp [hx]
  rw [heq, lintegral_indicator hS] at hbnd
  refine hbnd.trans ?_
  have hM : 2 * ((M : ℝ) + 2) ≤ 8 * (2 : ℝ) ^ n := by
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hMval : (M : ℝ) = (2 : ℝ) ^ (n + 1) := NNReal.coe_pow (2 : ℝ≥0) (n + 1)
    rw [hMval, pow_succ]
    nlinarith
  have hc : (B : ℝ) * (2 * ((M : ℝ) + 2)) ^ Fintype.card d ≤
      q ^ n * (A : ℝ) := by
    calc
      _ ≤ (B : ℝ) * (8 * (2 : ℝ) ^ n) ^ Fintype.card d := by gcongr
      _ = _ := by
        simpa [B, A, q] using
          decay_shell_constant (C : ℝ) s n (Fintype.card d)
  have hc' := ENNReal.ofReal_le_ofReal hc
  simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg B),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (by positivity : 0 ≤ q),
    ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * ((M : ℝ) + 2)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ q ^ n)] at hc'
  simpa only [q, A, mul_assoc, mul_comm (∫⁻ t, H t)] using mul_le_mul_right hc' (∫⁻ t, H t)

/-- Polynomial decay faster than dimension gives a uniform integral bound against every
nonnegative periodic input. The constant is independent of the dilation and the input;
no measurability assumptions are needed for this lower-integral bound. -/
theorem exists_lintegral_window_mul_comp_proj_smul_le_of_decay
    {E : Type*} [NormedAddCommGroup E] {k : EuclideanSpace ℝ d → E}
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hk : ∀ x, ‖k x‖ ≤ C * (1 + ‖x‖) ^ (-s)) :
    ∃ K : ℝ≥0, ∀ (H : UnitAddTorus d → ℝ≥0∞) (R : ℝ), 1 ≤ R →
      (∫⁻ x, ‖k x‖ₑ * H (proj (R • x))) ≤ K * ∫⁻ t, H t := by
  let S : ℕ → Set (EuclideanSpace ℝ d) := fun n ↦
    {x | (2 : ℝ) ^ n ≤ 1 + ‖x‖ ∧ 1 + ‖x‖ < (2 : ℝ) ^ (n + 1)}
  let q : ℝ := 2 ^ ((Fintype.card d : ℝ) - s)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let A : ℝ≥0 := C * 8 ^ Fintype.card d
  let K : ℝ≥0 := Real.toNNReal ((1 - q)⁻¹) * A
  refine ⟨K, fun H R hR ↦ ?_⟩
  have hcover : Function.support (fun x ↦ ‖k x‖ₑ * H (proj (R • x))) ⊆ ⋃ n, S n := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_pow_near (le_add_of_nonneg_right (norm_nonneg x) : 1 ≤ 1 + ‖x‖)
      (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hbound (n : ℕ) : (∫⁻ x in S n, ‖k x‖ₑ * H (proj (R • x))) ≤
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
  refine ⟨K, fun {g} hg {R} hR ↦ ?_⟩
  have hq := (quasiMeasurePreserving_proj (d := d)).comp
    (Measure.quasiMeasurePreserving_smul volume (zero_lt_one.trans_le hR).ne')
  have hm : AEStronglyMeasurable (fun x ↦ k x * g (proj (R • x))) volume :=
    hk.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hq)
  have hb := hK (fun z ↦ ‖g z‖ₑ) R hR
  simp only [← eNorm_mul] at hb
  have hfin : (K : ℝ≥0∞) * ∫⁻ t, ‖g t‖ₑ < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hg.hasFiniteIntegral
  refine ⟨⟨hm, hb.trans_lt hfin⟩, ?_⟩
  have ht := ENNReal.toReal_mono hfin.ne hb
  rw [integral_norm_eq_lintegral_eNorm hm,
    integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using ht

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

/-- A measurable window whose `p`-th power decays faster than dimension makes every
Bochner `Lᵖ` torus input integrable to the `p`-th power after dilation at least one. -/
theorem memLp_window_smul_comp_proj_of_decay
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : AEStronglyMeasurable w volume)
    {s : ℝ} (hs : (Fintype.card d : ℝ) < s) (C : ℝ≥0)
    (hdecay : ∀ x, ‖w x‖ ^ p.toReal ≤ C * (1 + ‖x‖) ^ (-s))
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) {R : ℝ} (hR : 1 ≤ R) :
    MemLp (fun x ↦ w x • f (proj (R • x))) p volume := by
  have hk : AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ p.toReal) volume :=
    (hw.norm.aemeasurable.pow_const _).aestronglyMeasurable
  obtain ⟨K, hK⟩ := exists_integral_norm_window_mul_comp_proj_smul_le_of_decay
    hk hs C (fun x ↦ by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hdecay x)
  have hi := (hK (hf.integrable_norm_rpow hp0 hp) hR).1
  have hq := (quasiMeasurePreserving_proj (d := d)).comp
    (Measure.quasiMeasurePreserving_smul volume (zero_lt_one.trans_le hR).ne')
  have hm : AEStronglyMeasurable (fun x ↦ w x • f (proj (R • x))) volume :=
    hw.smul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq)
  apply (integrable_norm_rpow_iff hm hp0 hp).mp
  exact hi.congr (.of_forall fun x ↦ by
    simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])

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
  have hk : AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ p.toReal) volume :=
    (hw.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hlim := tendsto_integral_window_mul_comp_proj_smul_of_decay
    hk hs C (fun x ↦ by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hdecay x)
    (hf.integrable_norm_rpow hp0 hp)
  apply tendsto_lpNorm_smul_comp_of_tendsto_integral hp0 hp hw
    hf.aestronglyMeasurable _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact (memLp_window_smul_comp_proj_of_decay hp0 hp hw hs C hdecay hf hR).aestronglyMeasurable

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
