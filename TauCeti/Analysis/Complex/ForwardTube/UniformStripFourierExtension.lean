/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Joint Fourier extension from uniformly bounded periodic strips

Proves continuous four-torus functions with uniformly bounded analytic coordinate strip slices
extend.

## Implementation Notes

One-variable strip bounds do not control the full product strip, so eqOn_smallStrip_of_real
restricts to smallStrip.
-/

@[expose] public section

noncomputable section
open Complex Set MeasureTheory Topology
open scoped Interval

namespace PhysProof.UniformStripFourierExtension

/-- Defines `closedStrip`. -/
def closedStrip (σ : ℝ) : Set ℂ := {z | |z.im| ≤ σ}

/-- Defines `character`. -/
def character (k : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * k * z)

/-- Establishes `character_real`. -/
theorem character_real (k : ℤ) (t : ℝ) :
    character k t = AddCircle.fourier k (t : UnitAddCircle) := by
  rw [AddCircle.fourier_coe_apply]
  simp [character]

/-- Establishes `character_periodic`. -/
theorem character_periodic (k : ℤ) : Function.Periodic (character k) 1 := by
  intro z
  rw [character, show 2 * (Real.pi : ℂ) * I * k * (z + 1) =
    2 * (Real.pi : ℂ) * I * k * z + k * (2 * (Real.pi : ℂ) * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

/-- Establishes `differentiable_character`. -/
theorem differentiable_character (k : ℤ) : Differentiable ℂ (character k) := by
  unfold character
  fun_prop

/-- Establishes `norm_character`. -/
theorem norm_character (k : ℤ) (z : ℂ) :
    ‖character k z‖ = Real.exp (-(2 * Real.pi) * k * z.im) := by
  rw [character, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- Defines `coefficient`. -/
def coefficient (F : ℂ → ℂ) (k : ℤ) : ℂ :=
  ∫ t : ℝ in 0..1, character (-k) t * F t

/-- Establishes `horizontal_integral_eq`. -/
theorem horizontal_integral_eq (F : ℂ → ℂ) (hper : Function.Periodic F 1)
    {σ y : ℝ} (hσ : 0 ≤ σ) (hy : |y| ≤ σ)
    (hF : DifferentiableOn ℂ F (closedStrip σ)) :
    (∫ t : ℝ in 0..1, F t) = ∫ t : ℝ in 0..1, F (t + y * I) := by
  have hr : [[(0 : ℂ).re, (1 + (y : ℂ) * I).re]] ×ℂ
      [[(0 : ℂ).im, (1 + (y : ℂ) * I).im]] ⊆ closedStrip σ := by
    intro z hz
    have hz' : z.im ∈ [[0, y]] := by simpa using hz.2
    have hyy := abs_le.mp hy
    change |z.im| ≤ σ
    rcases Set.mem_uIcc.mp hz' with hz' | hz'
    · exact abs_le.mpr ⟨(neg_nonpos.mpr hσ).trans hz'.1, hz'.2.trans hyy.2⟩
    · exact abs_le.mpr ⟨hyy.1.trans hz'.1, hz'.2.trans hσ⟩
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F 0
    (1 + (y : ℂ) * I) (hF.mono hr)
  have hv : (fun t : ℝ => F (1 + (t : ℂ) * I)) =
      (fun t : ℝ => F ((t : ℂ) * I)) := by
    funext t
    simpa [add_comm] using hper ((t : ℂ) * I)
  simp only [zero_re, zero_im, add_re, one_re, mul_re, ofReal_re, I_re,
    ofReal_im, I_im, ofReal_one, ofReal_zero, mul_zero, sub_zero, add_zero, add_im, one_im,
    mul_im, mul_one, zero_add] at h
  rw [hv] at h
  simpa only [zero_mul, add_zero, add_sub_cancel_right, sub_eq_zero] using h

/-- Establishes `coefficient_eq_shift`. -/
theorem coefficient_eq_shift (F : ℂ → ℂ) (hper : Function.Periodic F 1)
    {σ y : ℝ} (hσ : 0 ≤ σ) (hy : |y| ≤ σ)
    (hF : DifferentiableOn ℂ F (closedStrip σ)) (k : ℤ) :
    coefficient F k = ∫ t : ℝ in 0..1,
      character (-k) (t + y * I) * F (t + y * I) := by
  exact horizontal_integral_eq (fun z => character (-k) z * F z)
    ((character_periodic (-k)).mul hper) hσ hy
    ((differentiable_character (-k)).differentiableOn.mul hF)

/-- Establishes `norm_coefficient_le`. -/
theorem norm_coefficient_le (F : ℂ → ℂ) (hper : Function.Periodic F 1)
    {σ C : ℝ} (hσ : 0 ≤ σ)
    (hF : DifferentiableOn ℂ F (closedStrip σ))
    (hb : ∀ z ∈ closedStrip σ, ‖F z‖ ≤ C) (k : ℤ) :
    ‖coefficient F k‖ ≤ C * Real.exp (-(2 * Real.pi) * σ * |(k : ℝ)|) := by
  have hs (y : ℝ) (hy : |y| ≤ σ) :
      ‖coefficient F k‖ ≤ C * Real.exp ((2 * Real.pi) * k * y) := by
    rw [coefficient_eq_shift F hper hσ hy hF k]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C * Real.exp ((2 * Real.pi) * k * y))
      (f := fun t : ℝ => character (-k) (t + y * I) * F (t + y * I))
      (fun t _ => by
        rw [norm_mul, norm_character]
        have hz : (t : ℂ) + y * I ∈ closedStrip σ := by
          simpa [closedStrip] using hy
        have he : -(2 * Real.pi) * ((-k : ℤ) : ℝ) *
            ((t : ℂ) + y * I).im = (2 * Real.pi) * k * y := by simp
        rw [he]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb _ hz)
          (Real.exp_nonneg ((2 * Real.pi) * k * y)))
    simpa using h
  by_cases hk : 0 ≤ (k : ℝ)
  · have h := hs (-σ) (by simp [abs_of_nonneg hσ])
    simpa [abs_of_nonneg hk, mul_comm, mul_left_comm, mul_assoc] using h
  · have h := hs σ (by simp [abs_of_nonneg hσ])
    simpa [abs_of_neg (lt_of_not_ge hk), mul_comm, mul_left_comm, mul_assoc] using h

/-- Establishes `coefficient_eq_fourierCoeff`. -/
theorem coefficient_eq_fourierCoeff (F : ℂ → ℂ) (g : UnitAddCircle → ℂ)
    (hreal : ∀ t : ℝ, F t = g t) (k : ℤ) :
    coefficient F k = AddCircle.fourierCoeff g k := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral g k 0]
  simp only [div_one, one_smul, zero_add, coefficient]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [character_real, hreal, smul_eq_mul]

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- Defines `HasStripSlices`. -/
def HasStripSlices (g : C(UnitAddTorus (Fin 4), ℂ)) (σ C : ℝ) : Prop :=
  ∀ (i : Fin 4) (θ : UnitAddTorus (Fin 3)), ∃ F : ℂ → ℂ,
    Function.Periodic F 1 ∧ AnalyticOnNhd ℂ F (closedStrip σ) ∧
    (∀ z ∈ closedStrip σ, ‖F z‖ ≤ C) ∧
    ∀ t : ℝ, F t = g (i.insertNth (t : UnitAddCircle) θ)

/-- Establishes `continuous_insertNth`. -/
theorem continuous_insertNth (i : Fin 4) :
    Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin 3) =>
      (i.insertNth p.1 p.2 : UnitAddTorus (Fin 4))) := by
  apply continuous_pi
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simpa only [Fin.insertNth_apply_same] using
      (continuous_fst : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin 3) => p.1))
  · simpa only [Fin.insertNth_apply_succAbove] using!
      (continuous_apply k).comp
        (continuous_snd : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin 3) => p.2))

/-- Establishes `mFourier_insertNth`. -/
theorem mFourier_insertNth (n : Fin 4 → ℤ) (i : Fin 4)
    (t : UnitAddCircle) (θ : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier n (i.insertNth t θ) =
      AddCircle.fourier (n i) t * UnitAddTorus.mFourier (n ∘ i.succAbove) θ := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Fin.prod_univ_succAbove _ i]
  simp

/-- Establishes `mFourierCoeff_eq_iterated`. -/
theorem mFourierCoeff_eq_iterated (g : C(UnitAddTorus (Fin 4), ℂ))
    (n : Fin 4 → ℤ) (i : Fin 4) :
    UnitAddTorus.mFourierCoeff g n = ∫ θ : UnitAddTorus (Fin 3),
      UnitAddTorus.mFourier (-(n ∘ i.succAbove)) θ *
        AddCircle.fourierCoeff (fun t : UnitAddCircle => g (i.insertNth t θ)) (n i) := by
  let H : UnitAddTorus (Fin 4) → ℂ := fun x => UnitAddTorus.mFourier (-n) x * g x
  have hc : Continuous H := by unfold H; fun_prop
  have hc' : Continuous (fun p : UnitAddCircle × UnitAddTorus (Fin 3) =>
      H (i.insertNth p.1 p.2)) := hc.comp (continuous_insertNth i)
  have hi : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin 3) =>
      H (i.insertNth p.1 p.2)) (volume.prod volume) :=
    hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => UnitAddCircle) i).symm
  change (∫ x, H x) = _
  rw [← he.integral_comp' H]
  change (∫ p : UnitAddCircle × UnitAddTorus (Fin 3),
    H (i.insertNth p.1 p.2) ∂volume.prod volume) = _
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [] with θ
  change (∫ t : UnitAddCircle, H (i.insertNth t θ)) = _
  simp only [H, mFourier_insertNth, Pi.neg_apply, AddCircle.fourierCoeff, smul_eq_mul]
  change (∫ t : UnitAddCircle, AddCircle.fourier (-(n i)) t *
      UnitAddTorus.mFourier (-(n ∘ i.succAbove)) θ * g (i.insertNth t θ)) =
    UnitAddTorus.mFourier (-(n ∘ i.succAbove)) θ *
      ∫ t : UnitAddCircle, AddCircle.fourier (-(n i)) t * g (i.insertNth t θ)
  calc
    _ = ∫ t : UnitAddCircle, UnitAddTorus.mFourier (-(n ∘ i.succAbove)) θ *
        (AddCircle.fourier (-(n i)) t * g (i.insertNth t θ)) := by
      apply integral_congr_ae
      filter_upwards [] with t
      ring
    _ = _ := integral_const_mul _ _

/-- Establishes `norm_mFourierCoeff_le_coordinate`. -/
theorem norm_mFourierCoeff_le_coordinate (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 ≤ σ) (hs : HasStripSlices g σ C)
    (n : Fin 4 → ℤ) (i : Fin 4) :
    ‖UnitAddTorus.mFourierCoeff g n‖ ≤
      C * Real.exp (-(2 * Real.pi) * σ * |(n i : ℝ)|) := by
  rw [mFourierCoeff_eq_iterated g n i]
  have hb (θ : UnitAddTorus (Fin 3)) :
      ‖AddCircle.fourierCoeff (fun t : UnitAddCircle => g (i.insertNth t θ)) (n i)‖ ≤
        C * Real.exp (-(2 * Real.pi) * σ * |(n i : ℝ)|) := by
    obtain ⟨F, hp, ha, hn, hr⟩ := hs i θ
    rw [← coefficient_eq_fourierCoeff F _ hr]
    exact norm_coefficient_le F hp hσ ha.differentiableOn hn (n i)
  have h := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (UnitAddTorus (Fin 3))))
    (f := fun θ => UnitAddTorus.mFourier (-(n ∘ i.succAbove)) θ *
      AddCircle.fourierCoeff (fun t : UnitAddCircle => g (i.insertNth t θ)) (n i))
    (Filter.Eventually.of_forall fun θ => by
      rw [norm_mul]
      have hm : ‖UnitAddTorus.mFourier (-(n ∘ i.succAbove)) θ‖ ≤ 1 := by
        simpa only [UnitAddTorus.mFourier_norm] using
          (UnitAddTorus.mFourier (-(n ∘ i.succAbove))).norm_coe_le_norm θ
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using hb θ))
  simpa using h

/-- Defines `frequencySize`. -/
def frequencySize {d : ℕ} (n : Fin d → ℤ) : ℝ := ∑ i, |(n i : ℝ)|

/-- Defines `weight` (weight) in Joint Fourier extension from uniformly bounded periodic strips. -/
def weight {d : ℕ} (a : ℝ) (n : Fin d → ℤ) : ℝ :=
  Real.exp (-a * frequencySize n)

/-- Establishes `frequencySize_nonneg`. -/
theorem frequencySize_nonneg {d : ℕ} (n : Fin d → ℤ) : 0 ≤ frequencySize n :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Establishes `weight_nonneg`. -/
theorem weight_nonneg {d : ℕ} (a : ℝ) (n : Fin d → ℤ) : 0 ≤ weight a n :=
  Real.exp_nonneg _

/-- Establishes `norm_mFourierCoeff_le_weight`. -/
theorem norm_mFourierCoeff_le_weight (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    (n : Fin 4 → ℤ) :
    ‖UnitAddTorus.mFourierCoeff g n‖ ≤ C * weight (2 * Real.pi * σ / 4) n := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin 4 => |(n i : ℝ)|) (Finset.univ_nonempty)
  have hn : frequencySize n ≤ 4 * |(n i : ℝ)| := by
    have h := Finset.sum_le_sum (fun j hj => hi j hj)
    simpa [frequencySize] using h
  apply (norm_mFourierCoeff_le_coordinate g hσ hs n i).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ 2 * Real.pi * σ := by positivity
  have h := mul_le_mul_of_nonneg_left hn hp
  nlinarith

/-- Establishes `hasSum_integer_weight`. -/
theorem hasSum_integer_weight {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ => Real.exp (-a * |(n : ℝ)|))
      ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) := by
  have hr : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hg := hasSum_geometric_of_lt_one (Real.exp_nonneg (-a)) hr
  have hn : HasSum (fun n : ℕ => Real.exp (-a * |((n : ℤ) : ℝ)|))
      (1 - Real.exp (-a))⁻¹ := by
    convert hg using 1
    ext n
    simp only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
    rw [show -a * (n : ℝ) = (n : ℝ) * (-a) by ring, Real.exp_natCast_mul]
  have hneg : HasSum (fun n : ℕ => Real.exp (-a * |((-n : ℤ) : ℝ)|))
      (1 - Real.exp (-a))⁻¹ := by
    simpa only [Int.cast_neg, abs_neg] using hn
  have h : HasSum (fun n : ℤ => Real.exp (-a * |(n : ℝ)|))
      ((1 - Real.exp (-a))⁻¹ + (1 - Real.exp (-a))⁻¹ -
        Real.exp (-a * |((0 : ℤ) : ℝ)|)) := hn.of_nat_of_neg hneg
  have he : (1 - Real.exp (-a))⁻¹ + (1 - Real.exp (-a))⁻¹ - 1 =
      (1 + Real.exp (-a)) / (1 - Real.exp (-a)) := by
    field_simp [ne_of_gt (sub_pos.mpr hr)]
    ring
  simpa only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, he] using h

/-- Establishes `weight_cons`. -/
theorem weight_cons {d : ℕ} (a : ℝ) (k : ℤ) (n : Fin d → ℤ) :
    weight a (Fin.cons k n) = Real.exp (-a * |(k : ℝ)|) * weight a n := by
  simp only [weight, frequencySize, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [mul_add, Real.exp_add]

/-- Establishes `hasSum_weight`. -/
theorem hasSum_weight {a : ℝ} (ha : 0 < a) (d : ℕ) :
    HasSum (weight (d := d) a)
      (((1 + Real.exp (-a)) / (1 - Real.exp (-a))) ^ d) := by
  induction d with
  | zero =>
      convert (hasSum_fintype (weight (d := 0) a)) using 1; simp [weight, frequencySize]
  | succ d ih =>
      have hn := hasSum_integer_weight ha
      have hp := hn.summable.mul_of_nonneg ih.summable
        (fun _ => Real.exp_nonneg _) (weight_nonneg a)
      have h := hn.mul ih hp
      apply (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).hasSum_iff.mp
      convert h using 1
      · ext p
        exact weight_cons a p.1 p.2
      · rw [pow_succ]
        ring

/-- Establishes `summable_weight`. -/
theorem summable_weight {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Summable (weight (d := d) a) := (hasSum_weight ha d).summable

/-- Establishes `tsum_weight`. -/
theorem tsum_weight {a : ℝ} (ha : 0 < a) (d : ℕ) :
    (∑' n : Fin d → ℤ, weight a n) =
      ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) ^ d := (hasSum_weight ha d).tsum_eq

/-- Establishes `summable_mFourierCoeff`. -/
theorem summable_mFourierCoeff (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C) :
    Summable (UnitAddTorus.mFourierCoeff g) := by
  have hw := (summable_weight (by positivity : 0 < 2 * Real.pi * σ / 4) 4).mul_left C
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_mFourierCoeff_le_weight g hσ.le hC hs) hw).of_norm

/-- Defines `frequencyLinear`. -/
def frequencyLinear (n : Fin 4 → ℤ) : (Fin 4 → ℂ) →L[ℂ] ℂ :=
  ∑ i, (n i : ℂ) • ContinuousLinearMap.proj i

/-- Establishes `frequencyLinear_apply`. -/
theorem frequencyLinear_apply (n : Fin 4 → ℤ) (z : Fin 4 → ℂ) :
    frequencyLinear n z = ∑ i, (n i : ℂ) * z i := by
  simp [frequencyLinear]

/-- Establishes `norm_frequencyLinear_le`. -/
theorem norm_frequencyLinear_le (n : Fin 4 → ℤ) :
    ‖frequencyLinear n‖ ≤ frequencySize n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (frequencySize_nonneg n)
  intro z
  rw [frequencyLinear_apply]
  calc
    ‖∑ i, (n i : ℂ) * z i‖ ≤ ∑ i, ‖(n i : ℂ) * z i‖ := norm_sum_le _ _
    _ = ∑ i, |(n i : ℝ)| * ‖z i‖ := by simp [Complex.norm_intCast]
    _ ≤ ∑ i, |(n i : ℝ)| * ‖z‖ := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _))
    _ = frequencySize n * ‖z‖ := by rw [← Finset.sum_mul]; rfl

/-- Defines `wave` (wave) in Joint Fourier extension from uniformly bounded periodic strips. -/
def wave (n : Fin 4 → ℤ) (z : Fin 4 → ℂ) : ℂ :=
  Complex.exp ((2 * Real.pi * I) * frequencyLinear n z)

/-- Establishes `wave_real`. -/
theorem wave_real (n : Fin 4 → ℤ) (t : Fin 4 → ℝ) :
    wave n (fun i => (t i : ℂ)) = UnitAddTorus.mFourier n (fun i => (t i : UnitAddCircle)) := by
  simp only [wave, frequencyLinear_apply, Finset.mul_sum, Complex.exp_sum,
    UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  rw [← character_real]
  congr 1
  ring

/-- Establishes `hasFDerivAt_wave`. -/
theorem hasFDerivAt_wave (n : Fin 4 → ℤ) (z : Fin 4 → ℂ) :
    HasFDerivAt (wave n) (wave n z • ((2 * Real.pi * I) • frequencyLinear n)) z := by
  exact ((frequencyLinear n).hasFDerivAt.const_smul (2 * Real.pi * I)).cexp

/-- Establishes `norm_wave`. -/
theorem norm_wave (n : Fin 4 → ℤ) (z : Fin 4 → ℂ) :
    ‖wave n z‖ = Real.exp (-(2 * Real.pi) * ∑ i, (n i : ℝ) * (z i).im) := by
  rw [wave, Complex.norm_exp, frequencyLinear_apply]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- Establishes `norm_wave_le`. -/
theorem norm_wave_le (n : Fin 4 → ℤ) (z : Fin 4 → ℂ)
    {r : ℝ} (hz : ∀ i, |(z i).im| ≤ r) :
    ‖wave n z‖ ≤ Real.exp (2 * Real.pi * r * frequencySize n) := by
  rw [norm_wave]
  apply Real.exp_le_exp.mpr
  have hi (i : Fin 4) : -((n i : ℝ) * (z i).im) ≤ |(n i : ℝ)| * r := by
    calc
      -((n i : ℝ) * (z i).im) ≤ |(n i : ℝ) * (z i).im| := neg_le_abs _
      _ = |(n i : ℝ)| * |(z i).im| := abs_mul _ _
      _ ≤ |(n i : ℝ)| * r := mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
  calc
    _ = (2 * Real.pi) * ∑ i, -((n i : ℝ) * (z i).im) := by
      rw [Finset.sum_neg_distrib]; ring
    _ ≤ (2 * Real.pi) * ∑ i, |(n i : ℝ)| * r :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hi i)) (by positivity)
    _ = _ := by rw [← Finset.sum_mul]; unfold frequencySize; ring

/-- Defines `smallStrip`. -/
def smallStrip (σ : ℝ) : Set (Fin 4 → ℂ) := {z | ∀ i, |(z i).im| < σ / 8}

/-- Defines `extension`. -/
def extension (g : C(UnitAddTorus (Fin 4), ℂ)) (z : Fin 4 → ℂ) : ℂ :=
  ∑' n, UnitAddTorus.mFourierCoeff g n * wave n z

/-- Establishes `norm_term_le`. -/
theorem norm_term_le (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    {z : Fin 4 → ℂ} (hz : z ∈ smallStrip σ) (n : Fin 4 → ℤ) :
    ‖UnitAddTorus.mFourierCoeff g n * wave n z‖ ≤
      C * weight (Real.pi * σ / 4) n := by
  rw [norm_mul]
  calc
    _ ≤ (C * weight (2 * Real.pi * σ / 4) n) *
        Real.exp (2 * Real.pi * (σ / 8) * frequencySize n) :=
      mul_le_mul (norm_mFourierCoeff_le_weight g hσ hC hs n)
        (norm_wave_le n z (fun i => (hz i).le)) (norm_nonneg _)
        (mul_nonneg hC (weight_nonneg _ _))
    _ = C * weight (Real.pi * σ / 4) n := by
      rw [weight, weight, mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Establishes `summable_terms`. -/
theorem summable_terms (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    {z : Fin 4 → ℂ} (hz : z ∈ smallStrip σ) :
    Summable (fun n => UnitAddTorus.mFourierCoeff g n * wave n z) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le g hσ.le hC hs hz)
    ((summable_weight (by positivity : 0 < Real.pi * σ / 4) 4).mul_left C)).of_norm

/-- Establishes `extension_real`. -/
theorem extension_real (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    (t : Fin 4 → ℝ) :
    extension g (fun i => (t i : ℂ)) = g (fun i => (t i : UnitAddCircle)) := by
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (summable_mFourierCoeff g hσ hC hs) (fun i => (t i : UnitAddCircle))
  simpa only [extension, wave_real, smul_eq_mul] using h.tsum_eq

/-- Establishes `norm_extension_le_geometric`. -/
theorem norm_extension_le_geometric (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    {z : Fin 4 → ℂ} (hz : z ∈ smallStrip σ) :
    ‖extension g z‖ ≤ C *
      ((1 + Real.exp (-(Real.pi * σ / 4))) / (1 - Real.exp (-(Real.pi * σ / 4)))) ^ 4 := by
  have hw := (summable_weight (by positivity : 0 < Real.pi * σ / 4) 4).mul_left C
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_term_le g hσ.le hC hs hz) hw
  calc
    ‖extension g z‖ ≤ ∑' n, ‖UnitAddTorus.mFourierCoeff g n * wave n z‖ :=
      norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, C * weight (Real.pi * σ / 4) n :=
      hn.tsum_le_tsum (norm_term_le g hσ.le hC hs hz) hw
    _ = _ := by rw [tsum_mul_left, tsum_weight (by positivity)]

/-- Establishes `frequencySize_mul_weight_le`. -/
theorem frequencySize_mul_weight_le {d : ℕ} {a : ℝ} (ha : 0 < a) (n : Fin d → ℤ) :
    frequencySize n * weight a n ≤ (2 / a) * weight (a / 2) n := by
  have h := (Real.mul_exp_neg_le_exp_neg_one (a / 2 * frequencySize n)).trans
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  have hh := mul_le_mul_of_nonneg_right h
    (Real.exp_pos (-(a / 2 * frequencySize n))).le
  rw [mul_assoc, ← Real.exp_add] at hh
  have he : -(a / 2 * frequencySize n) + -(a / 2 * frequencySize n) =
      -a * frequencySize n := by ring
  rw [he, one_mul] at hh
  unfold weight
  have ha0 : a ≠ 0 := ne_of_gt ha
  have he' : -(a / 2 * frequencySize n) = -(a / 2) * frequencySize n := by ring
  rw [he'] at hh
  calc
    _ = (2 / a) * (a / 2 * frequencySize n * Real.exp (-a * frequencySize n)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

/-- Establishes `isOpen_smallStrip`. -/
theorem isOpen_smallStrip (σ : ℝ) : IsOpen (smallStrip σ) := by
  change IsOpen {z : Fin 4 → ℂ | ∀ i, |(z i).im| < σ / 8}
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt ((Complex.continuous_im.comp (continuous_apply i)).abs) continuous_const)

/-- Establishes `convex_smallStrip`. -/
theorem convex_smallStrip (σ : ℝ) : Convex ℝ (smallStrip σ) := by
  have h : Convex ℝ {z : ℂ | |z.im| < σ / 8} := by
    simpa only [abs_lt, ofPred_and] using
      (convex_halfSpace_im_gt (-(σ / 8))).inter (convex_halfSpace_im_lt (σ / 8))
  simpa only [smallStrip, Set.pi, mem_univ, true_imp_iff] using!
    (convex_pi (s := Set.univ) (t := fun _ : Fin 4 => {z : ℂ | |z.im| < σ / 8}) (fun _ _ => h))

/-- Defines `extensionDerivative`. -/
def extensionDerivative (g : C(UnitAddTorus (Fin 4), ℂ)) (z : Fin 4 → ℂ) :
    (Fin 4 → ℂ) →L[ℂ] ℂ :=
  ∑' n, (UnitAddTorus.mFourierCoeff g n * wave n z) •
    ((2 * Real.pi * I) • frequencyLinear n)

/-- Establishes `norm_termDerivative_le`. -/
theorem norm_termDerivative_le (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    {z : Fin 4 → ℂ} (hz : z ∈ smallStrip σ) (n : Fin 4 → ℤ) :
    ‖(UnitAddTorus.mFourierCoeff g n * wave n z) •
      ((2 * Real.pi * I) • frequencyLinear n)‖ ≤
      (C * (2 * Real.pi) * (2 / (Real.pi * σ / 4))) * weight (Real.pi * σ / 8) n := by
  have hpi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp
  rw [norm_smul, norm_smul, hpi]
  calc
    _ ≤ (C * weight (Real.pi * σ / 4) n) *
        (2 * Real.pi * frequencySize n) :=
      mul_le_mul (norm_term_le g hσ.le hC hs hz n)
        (mul_le_mul_of_nonneg_left (norm_frequencyLinear_le n) (by positivity))
        (by positivity) (mul_nonneg hC (weight_nonneg _ _))
    _ = C * (2 * Real.pi) * (frequencySize n * weight (Real.pi * σ / 4) n) := by ring
    _ ≤ C * (2 * Real.pi) * ((2 / (Real.pi * σ / 4)) *
        weight ((Real.pi * σ / 4) / 2) n) :=
      mul_le_mul_of_nonneg_left (frequencySize_mul_weight_le (by positivity) n) (by positivity)
    _ = _ := by rw [show (Real.pi * σ / 4) / 2 = Real.pi * σ / 8 by ring]; ring

/-- Establishes `hasFDerivAt_extension`. -/
theorem hasFDerivAt_extension (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    {z : Fin 4 → ℂ} (hz : z ∈ smallStrip σ) :
    HasFDerivAt (extension g) (extensionDerivative g z) z := by
  have h0 : (0 : Fin 4 → ℂ) ∈ smallStrip σ := by
    intro i; simp only [Pi.zero_apply, zero_im, abs_zero]; positivity
  apply hasFDerivAt_tsum_of_isPreconnected
    ((summable_weight (by positivity : 0 < Real.pi * σ / 8) 4).mul_left
      (C * (2 * Real.pi) * (2 / (Real.pi * σ / 4))))
    (isOpen_smallStrip σ) (convex_smallStrip σ).isPreconnected
    (fun n x _ => ?_) (fun n x hx => norm_termDerivative_le g hσ hC hs hx n)
    h0 (summable_terms g hσ hC hs h0) hz
  simpa only [Pi.smul_apply, smul_smul, smul_eq_mul, mul_assoc] using!
    (hasFDerivAt_wave n x).const_smul (UnitAddTorus.mFourierCoeff g n)

/-- Establishes `differentiableOn_extension`. -/
theorem differentiableOn_extension (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C) :
    DifferentiableOn ℂ (extension g) (smallStrip σ) :=
  fun _ hz => (hasFDerivAt_extension g hσ hC hs hz).differentiableAt.differentiableWithinAt

/-- Establishes `eqOn_openStrip_of_real`. -/
theorem eqOn_openStrip_of_real {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < r})
    (hg : AnalyticOnNhd ℂ g {z | |z.im| < r})
    (he : ∀ t : ℝ, f t = g t) : EqOn f g {z | |z.im| < r} := by
  have hc : Convex ℝ {z : ℂ | |z.im| < r} := by
    simpa only [abs_lt, ofPred_and] using
      (convex_halfSpace_im_gt (-r)).inter (convex_halfSpace_im_lt r)
  apply hf.eqOn_of_preconnected_of_mem_closure hg hc.isPreconnected
    (show (0 : ℂ) ∈ {z | |z.im| < r} by simpa using hr)
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((ε / 2 : ℝ) : ℂ), ⟨he _, ?_⟩, ?_⟩
  · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
    exact ne_of_gt (half_pos hε)
  · simpa only [dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)] using (half_lt_self hε)

/-- Establishes `eqOn_smallStrip_of_real`. -/
theorem eqOn_smallStrip_of_real {σ : ℝ} (hσ : 0 < σ)
    {H K : (Fin 4 → ℂ) → ℂ}
    (hH : DifferentiableOn ℂ H (smallStrip σ))
    (hK : DifferentiableOn ℂ K (smallStrip σ))
    (he : ∀ t : Fin 4 → ℝ, H (fun i => (t i : ℂ)) = K (fun i => (t i : ℂ))) :
    EqOn H K (smallStrip σ) := by
  classical
  have hind : ∀ s : Finset (Fin 4), ∀ z ∈ smallStrip σ,
      (∀ i ∉ s, (z i).im = 0) → H z = K z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z _ hreal
      have hz' : (fun i => ((z i).re : ℂ)) = z := by
        funext i
        apply Complex.ext <;> simp [hreal i (by simp)]
      simpa only [hz'] using he (fun i => (z i).re)
    | @insert i s _ ih =>
      intro z hz hreal
      have hmem (w : ℂ) (hw : |w.im| < σ / 8) :
          Function.update z i w ∈ smallStrip σ := by
        intro j
        by_cases hj : j = i
        · subst j; simpa using hw
        · simpa [Function.update_of_ne hj] using hz j
      have hdiff : Differentiable ℂ (fun w : ℂ => Function.update z i w) := by
        apply differentiable_pi.mpr
        intro j
        by_cases hj : j = i
        · subst j; simp
        · simp [Function.update_of_ne hj]
      have ho : IsOpen {w : ℂ | |w.im| < σ / 8} :=
        isOpen_lt Complex.continuous_im.abs continuous_const
      have hH' := (hH.comp (s := {w : ℂ | |w.im| < σ / 8}) hdiff.differentiableOn
        (fun w hw => hmem w hw)).analyticOnNhd ho
      have hK' := (hK.comp (s := {w : ℂ | |w.im| < σ / 8}) hdiff.differentiableOn
        (fun w hw => hmem w hw)).analyticOnNhd ho
      have hreal' (t : ℝ) : H (Function.update z i (t : ℂ)) =
          K (Function.update z i (t : ℂ)) := by
        apply ih _ (hmem _ (by
          simpa only [ofReal_im, abs_zero] using (show 0 < σ / 8 by positivity)))
        intro j hj
        by_cases hji : j = i
        · subst j; simp
        · rw [Function.update_of_ne hji]
          exact hreal j (by simp [hj, hji])
      have hh := eqOn_openStrip_of_real (by positivity : 0 < σ / 8) hH' hK' hreal'
      simpa only [Function.comp_apply, Function.update_eq_self] using hh (hz i)
  intro z hz
  exact hind Finset.univ z hz (by simp)

/-- Establishes `HasStripSlices`. -/
theorem HasStripSlices.pow {g : C(UnitAddTorus (Fin 4), ℂ)} {σ C : ℝ}
    (hs : HasStripSlices g σ C) (N : ℕ) :
    HasStripSlices (g ^ N) σ (C ^ N) := by
  intro i θ
  obtain ⟨F, hp, ha, hb, he⟩ := hs i θ
  refine ⟨fun z => F z ^ N, ?_, ha.pow N, ?_, ?_⟩
  · intro z; exact congrArg (fun w : ℂ => w ^ N) (hp z)
  · intro z hz; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz) N
  · intro t; simpa using congrArg (fun w : ℂ => w ^ N) (he t)

/-- Establishes `extension_pow`. -/
theorem extension_pow (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    (N : ℕ) {z : Fin 4 → ℂ} (hz : z ∈ smallStrip σ) :
    extension (g ^ N) z = extension g z ^ N := by
  apply eqOn_smallStrip_of_real hσ
    (differentiableOn_extension (g ^ N) hσ (pow_nonneg hC _) (hs.pow N))
    ((differentiableOn_extension g hσ hC hs).pow N) _ hz
  intro t
  simp only [Pi.pow_apply]
  rw [extension_real (g ^ N) hσ (pow_nonneg hC _) (hs.pow N),
    extension_real g hσ hC hs]
  rfl

/-- Establishes `norm_extension_le`. -/
theorem norm_extension_le (g : C(UnitAddTorus (Fin 4), ℂ))
    {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hs : HasStripSlices g σ C)
    {z : Fin 4 → ℂ} (hz : z ∈ smallStrip σ) : ‖extension g z‖ ≤ C := by
  by_cases hC0 : C = 0
  · simpa [hC0] using norm_extension_le_geometric g hσ hC hs hz
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  by_contra! hbad
  let K : ℝ := ((1 + Real.exp (-(Real.pi * σ / 4))) /
    (1 - Real.exp (-(Real.pi * σ / 4)))) ^ 4
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K ((one_lt_div hCpos).mpr hbad)
  have hb := norm_extension_le_geometric (g ^ N) hσ (pow_nonneg hC _) (hs.pow N) hz
  rw [extension_pow g hσ hC hs N hz, norm_pow] at hb
  have hbound : (‖extension g z‖ / C) ^ N ≤ K := by
    rw [div_pow, div_le_iff₀ (pow_pos hCpos N)]
    simpa only [K, mul_comm] using hb
  exact (not_lt_of_ge hbound) hN

/-- Establishes `mFourierCoeff_monomial`. -/
theorem mFourierCoeff_monomial (n k : Fin 4 → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier n) k = if k = n then 1 else 0 := by
  classical
  rw [← UnitAddTorus.mFourierCoeff_toLp, ← UnitAddTorus.mFourierBasis_repr]
  have he : UnitAddTorus.mFourierBasis n =
      (UnitAddTorus.mFourier n).toLp 2 volume ℂ := by
    rw [UnitAddTorus.coe_mFourierBasis]
  rw [← he]
  rw [HilbertBasis.repr_self]
  simp [lp.single_apply, Pi.single_apply, eq_comm]

/-- Establishes `extension_monomial`. -/
theorem extension_monomial (n : Fin 4 → ℤ) (z : Fin 4 → ℂ) :
    extension (UnitAddTorus.mFourier n) z = wave n z := by
  classical
  simp [extension, mFourierCoeff_monomial]

/-- Establishes `norm_mFourier_apply`. -/
theorem norm_mFourier_apply {d : ℕ} (n : Fin d → ℤ) (θ : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier n θ‖ = 1 := by
  simp [UnitAddTorus.mFourier, norm_prod]

/-- Establishes `hasStripSlices_monomial`. -/
theorem hasStripSlices_monomial (n : Fin 4 → ℤ) {σ N : ℝ}
    (hN : ∀ i, |(n i : ℝ)| ≤ N) :
    HasStripSlices (UnitAddTorus.mFourier n) σ (Real.exp (2 * Real.pi * σ * N)) := by
  intro i θ
  refine ⟨fun w => character (n i) w * UnitAddTorus.mFourier (n ∘ i.succAbove) θ,
    ?_, ?_, ?_, ?_⟩
  · intro w; exact congrArg (fun v => v * UnitAddTorus.mFourier (n ∘ i.succAbove) θ)
      (character_periodic (n i) w)
  · exact (((differentiable_character (n i)).mul_const _).differentiableOn.analyticOnNhd
      isOpen_univ).mono (subset_univ _)
  · intro w hw
    rw [norm_mul, norm_mFourier_apply, mul_one, norm_character]
    apply Real.exp_le_exp.mpr
    have hprod : -((n i : ℝ) * w.im) ≤ N * σ := by
      calc
        _ ≤ |(n i : ℝ) * w.im| := neg_le_abs _
        _ = |(n i : ℝ)| * |w.im| := abs_mul _ _
        _ ≤ N * σ := mul_le_mul (hN i) hw (abs_nonneg _) (le_trans (abs_nonneg _) (hN i))
    nlinarith [Real.pi_pos]
  · intro t
    simpa only [character_real] using (mFourier_insertNth n i (t : UnitAddCircle) θ).symm

/-- Establishes `extension_constant`. -/
theorem extension_constant (c : ℂ) {σ : ℝ} (hσ : 0 < σ)
    {z : Fin 4 → ℂ} (hz : z ∈ smallStrip σ) :
    extension (ContinuousMap.const (UnitAddTorus (Fin 4)) c) z = c := by
  have hs : HasStripSlices (ContinuousMap.const (UnitAddTorus (Fin 4)) c) σ ‖c‖ := by
    intro i θ
    exact ⟨fun _ => c, fun _ => rfl, analyticOnNhd_const, fun _ _ => le_rfl, fun _ => rfl⟩
  apply eqOn_smallStrip_of_real hσ
    (differentiableOn_extension _ hσ (norm_nonneg c) hs) (differentiableOn_const c) _ hz
  intro t
  exact extension_real _ hσ (norm_nonneg c) hs t

/-- Establishes `full_product_strip_control`. -/
theorem full_product_strip_control :
    HasStripSlices (UnitAddTorus.mFourier (fun _ : Fin 4 => 1)) 1 (Real.exp (2 * Real.pi)) ∧
    (∀ i : Fin 4, |((fun _ : Fin 4 => -(3 / 4 : ℂ) * I) i).im| < 1) ∧
    Real.exp (2 * Real.pi) < ‖extension (UnitAddTorus.mFourier (fun _ : Fin 4 => 1))
      (fun _ : Fin 4 => -(3 / 4 : ℂ) * I)‖ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hasStripSlices_monomial (fun _ : Fin 4 => 1) (σ := 1)
      (N := 1) (by intro _; norm_num)
  · intro i; norm_num
  · rw [extension_monomial, norm_wave]
    norm_num [Fin.sum_univ_succ]
    linarith [Real.pi_pos]

example : character 0 0 = 1 := by simp [character]

end PhysProof.UniformStripFourierExtension

end
