/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Reversed homogeneous-kernel integral inequalities on `(0, ∞)`

For a kernel `K : ℝ → ℝ → ℝ≥0∞` homogeneous of degree `-1` on `(0, ∞)²`, the following
inequalities reverse the bounds of `TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic`
(Hardy–Littlewood–Pólya, Theorem 336, with the operator endpoint at zero added):

* `TauCeti.le_lintegral_rpow_lintegral_kernel`: for `0 ≤ p ≤ 1` and an arbitrary `f : ℝ → ℝ≥0∞`,
  `kernelConstant K p ^ p * ∫₀^∞ f ^ p ≤ ∫₀^∞ (∫₀^∞ K(x, y) f(x) dx) ^ p dy`, with no
  measurability assumption on `K` or `f` and without assuming `kernelConstant K p ≠ ⊤`;
* `TauCeti.le_lintegral_lintegral_kernel`: for `0 < p < 1`, conjugate negative exponent `q` with
  `p⁻¹ + q⁻¹ = 1`, an arbitrary `f : ℝ → ℝ≥0∞`, and an a.e. measurable `g : ℝ → ℝ≥0∞`,
  `kernelConstant K p * ‖f‖_p * (∫₀^∞ g ^ q) ^ q⁻¹ ≤ ∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dy dx`.

## Method

Passing to a measurable homogeneous minorant `K' ≤ K` with the same `kernelConstant` and a
measurable minorant `f' ≤ f` preserving `∫₀^∞ f ^ p` removes measurability hypotheses on `K` and
`f`. The finite-constant case uses the degree-`0` Schur kernel `TauCeti.schurKernel` from
`TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic` and Hölder's inequality with exponents `p`
and `1 - p`; monotone homogeneous truncation (`kernelTrunc`) and monotone convergence extend this
to arbitrary `kernelConstant K p : ℝ≥0∞`. The reversed bilinear form follows from the reversed
operator bound and reversed Hölder (`TauCeti.lintegral_rpow_mul_rpow_le_lintegral_mul`).

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 336, p. 250.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {K : ℝ → ℝ → ℝ≥0∞}

private theorem exists_measurable_homog_le
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) :
    ∃ K' : ℝ → ℝ → ℝ≥0∞, Measurable (Function.uncurry K') ∧
      (∀ c x y : ℝ, 0 < c → 0 < x → 0 < y →
        K' (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K' x y) ∧
      (∀ x y : ℝ, 0 < x → 0 < y → K' x y ≤ K x y) ∧
      kernelConstant K' p = kernelConstant K p := by
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq
    (volume.restrict (Ioi (0 : ℝ))) fun t ↦ K t 1 * ENNReal.ofReal (t ^ (-p⁻¹))
  set H : ℝ → ℝ≥0∞ := fun t ↦ u t * ENNReal.ofReal (t ^ p⁻¹)
  refine ⟨fun x y ↦ (ENNReal.ofReal y)⁻¹ * H (x / y), ?_, ?_, ?_, ?_⟩
  · exact measurable_snd.ennreal_ofReal.inv.mul
      ((hum.mul (measurable_id.pow_const _).ennreal_ofReal).comp
        (measurable_fst.div measurable_snd))
  · intro c x y hc _ _
    dsimp only
    rw [ENNReal.ofReal_mul hc.le,
      ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.2 hc).ne') (.inl ENNReal.ofReal_ne_top),
      mul_div_mul_left x y hc.ne', mul_assoc]
  · intro x y hx hy
    have hH : H (x / y) ≤ K (x / y) 1 := by
      have hxy : 0 < x / y := div_pos hx hy
      refine (mul_le_mul_left (hule (x / y)) _).trans_eq ?_
      rw [mul_assoc, ← ENNReal.ofReal_rpow_add hxy, neg_add_cancel, Real.rpow_zero,
        ENNReal.ofReal_one, mul_one]
    have hhom := hK y (x / y) 1 hy (div_pos hx hy) one_pos
    rw [mul_div_cancel₀ x hy.ne', mul_one] at hhom
    exact hhom ▸ mul_le_mul_right hH _
  · rw [kernelConstant_def, kernelConstant_def, hueq]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    simp only [H, ENNReal.ofReal_one, inv_one, one_mul, div_one]
    rw [mul_assoc, ← ENNReal.ofReal_rpow_add hx, add_neg_cancel, Real.rpow_zero,
      ENNReal.ofReal_one, mul_one]

private theorem le_lintegral_rpow_lintegral_kernel_of_ne_top
    (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hk : kernelConstant K p ≠ ⊤)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    kernelConstant K p ^ p * ∫⁻ x in Ioi 0, f x ^ p ≤
      ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p := by
  by_cases hk0 : kernelConstant K p = 0
  · simp [hk0, ENNReal.zero_rpow_of_pos hp0]
  set φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x ^ p⁻¹) * f x
  have hφ := ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul p⁻¹).1
    hf.aestronglyMeasurable).aemeasurable
  have hL : Measurable (Function.uncurry (schurKernel K p)) :=
    measurable_uncurry_schurKernel hKm p
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hrow : ∀ᵐ y ∂multHaar, ∫⁻ x, schurKernel K p y x * φ x ^ p ∂multHaar ≤
      (∫⁻ x, schurKernel K p y x * φ x ∂multHaar) ^ p * kernelConstant K p ^ (1 - p) :=
    ae_pos_multHaar.mono fun y hy ↦ by
      have hLx : Measurable fun x ↦ schurKernel K p y x := hL.of_uncurry_left
      simpa only [show ∀ x, schurKernel K p y x * φ x ^ p =
          (schurKernel K p y x * φ x) ^ p * schurKernel K p y x ^ (1 - p) from fun x ↦ by
            rw [ENNReal.mul_rpow_of_nonneg (schurKernel K p y x) (φ x) hp0.le, mul_right_comm,
              ← ENNReal.rpow_add_of_nonneg _ _ hp0.le h1p, add_sub_cancel, ENNReal.rpow_one],
          Pi.mul_apply, lintegral_schurKernel_row hK p hy] using
        ENNReal.lintegral_mul_norm_pow_le (hLx.aemeasurable.mul hφ) hLx.aemeasurable
          hp0.le h1p (add_sub_cancel p 1)
  rw [lintegral_rpow_lintegral_kernel_eq_multHaar,
    setLIntegral_Ioi_rpow_eq_lintegral_multHaar hp0]
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (pos_iff_ne_zero.2 hk0) hk).ne'
    (ENNReal.rpow_ne_top_of_nonneg h1p hk)).1 ?_
  calc kernelConstant K p ^ (1 - p) * (kernelConstant K p ^ p * ∫⁻ x, φ x ^ p ∂multHaar)
      = ∫⁻ x, (∫⁻ y, schurKernel K p y x ∂multHaar) * φ x ^ p ∂multHaar := by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h1p hp0.le, sub_add_cancel,
          ENNReal.rpow_one, ← lintegral_const_mul'' _ (hφ.pow_const p)]
        exact lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦ by
          dsimp only; rw [lintegral_schurKernel_col hK p hx])
    _ = ∫⁻ y, ∫⁻ x, schurKernel K p y x * φ x ^ p ∂multHaar ∂multHaar := by
        rw [lintegral_lintegral_swap (hL.aemeasurable.mul (hφ.pow_const p).comp_snd)]
        exact lintegral_congr fun x ↦ (lintegral_mul_const _ hL.of_uncurry_right).symm
    _ ≤ _ := (lintegral_mono_ae hrow).trans_eq <| by
        rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg h1p hk), mul_comm]

private noncomputable def kernelTrunc (K : ℝ → ℝ → ℝ≥0∞) (m : ℕ) (x y : ℝ) : ℝ≥0∞ :=
  if x ≤ ((m : ℝ) + 1) * y ∧ y ≤ ((m : ℝ) + 1) * x then
    min (K x y) (((m : ℝ≥0∞) + 1) * (ENNReal.ofReal y)⁻¹) else 0

private theorem kernelTrunc_homog
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (m : ℕ) {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    kernelTrunc K m (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * kernelTrunc K m x y := by
  have hcond : (c * x ≤ ((m : ℝ) + 1) * (c * y) ∧ c * y ≤ ((m : ℝ) + 1) * (c * x)) ↔
      (x ≤ ((m : ℝ) + 1) * y ∧ y ≤ ((m : ℝ) + 1) * x) := by
    rw [mul_left_comm ((m : ℝ) + 1), mul_left_comm ((m : ℝ) + 1),
      mul_le_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]
  simp only [kernelTrunc, hcond]; split_ifs
  · rw [hK c x y hc hx hy, ENNReal.ofReal_mul hc.le,
      ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.2 hc).ne') (.inl ENNReal.ofReal_ne_top),
      mul_left_comm ((m : ℝ≥0∞) + 1),
      (Monotone.map_min (f := ((ENNReal.ofReal c)⁻¹ * ·)) fun _ _ h ↦ mul_le_mul_right h _).symm]
  · simp

private theorem iSup_kernelTrunc (K : ℝ → ℝ → ℝ≥0∞) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ⨆ m : ℕ, kernelTrunc K m x y = K x y := by
  refine le_antisymm (iSup_le fun m ↦ by dsimp only [kernelTrunc]; split_ifs <;> simp) ?_
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max (x / y) (y / x))
  have hnat : ⨆ n : ℕ, (((n + m₀ : ℕ) : ℝ≥0∞) + 1) = ⊤ := eq_top_iff.2 <|
    ENNReal.iSup_natCast ▸ iSup_le fun k ↦ le_iSup_of_le k (by norm_cast; omega)
  have hmem (n : ℕ) : x ≤ ((n : ℝ) + (m₀ : ℝ) + 1) * y ∧ y ≤ ((n : ℝ) + (m₀ : ℝ) + 1) * x :=
    ⟨(div_le_iff₀ hy).1 ((le_max_left _ _).trans <| hm₀.le.trans (by linarith)),
      (div_le_iff₀ hx).1 ((le_max_right _ _).trans <| hm₀.le.trans (by linarith))⟩
  calc K x y = ⨆ n : ℕ, min (K x y) ((((n + m₀ : ℕ) : ℝ≥0∞) + 1) * (ENNReal.ofReal y)⁻¹) := by
        rw [← inf_iSup_eq, ← ENNReal.iSup_mul, hnat,
          ENNReal.top_mul (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top), min_top_right]
    _ ≤ ⨆ m : ℕ, kernelTrunc K m x y :=
        iSup_le fun n ↦ le_iSup_of_le (n + m₀) (by simp [kernelTrunc, hmem n])

private theorem kernelConstant_kernelTrunc_ne_top (K : ℝ → ℝ → ℝ≥0∞) (m : ℕ) (p : ℝ) :
    kernelConstant (kernelTrunc K m) p ≠ ⊤ := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Icc ((m : ℝ) + 1)⁻¹ ((m : ℝ) + 1),
      ((m : ℝ≥0∞) + 1) * ENNReal.ofReal (((m : ℝ) + 1) ^ |p⁻¹|))
    (by rw [setLIntegral_const, Real.volume_Icc]; finiteness) ?_
  have hsub : Icc ((m : ℝ) + 1)⁻¹ ((m : ℝ) + 1) ∩ Ioi 0 = Icc ((m : ℝ) + 1)⁻¹ ((m : ℝ) + 1) :=
    inter_eq_left.2 fun _ hx ↦ lt_of_lt_of_le (inv_pos.2 hm) hx.left
  rw [kernelConstant_def, ← hsub, ← setLIntegral_indicator measurableSet_Icc]
  refine setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ?_
  simp only [kernelTrunc, mul_one, ENNReal.ofReal_one, inv_one]; split_ifs with hc
  · have hIcc : x ∈ Icc ((m : ℝ) + 1)⁻¹ ((m : ℝ) + 1) :=
      ⟨(inv_le_iff_one_le_mul₀' hm).2 hc.right, hc.left⟩
    rw [indicator_of_mem hIcc]
    refine mul_le_mul' (min_le_right _ _) (ENNReal.ofReal_le_ofReal ?_)
    rcases le_total 0 p⁻¹ with h | h
    · rw [abs_of_nonneg h]
      simpa [Real.inv_rpow hm.le, Real.rpow_neg hm.le] using
        Real.rpow_le_rpow_of_nonpos (inv_pos.2 hm) hIcc.left (neg_nonpos.2 h)
    · rw [abs_of_nonpos h]
      exact Real.rpow_le_rpow ((inv_pos.2 hm).le.trans hIcc.left) hIcc.right (neg_nonneg.2 h)
  · simp

private theorem le_lintegral_rpow_lintegral_kernel_of_measurable
    (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    kernelConstant K p ^ p * ∫⁻ x in Ioi 0, f x ^ p ≤
      ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p := by
  have hTm (m : ℕ) : Measurable (Function.uncurry (kernelTrunc K m)) :=
    Measurable.ite ((measurableSet_le measurable_fst (measurable_const.mul measurable_snd)).inter
        (measurableSet_le measurable_snd (measurable_const.mul measurable_fst)))
      (hKm.min (measurable_const.mul measurable_snd.ennreal_ofReal.inv)) measurable_const
  have hk_sup : ⨆ m : ℕ, kernelConstant (kernelTrunc K m) p = kernelConstant K p := by
    simp only [kernelConstant_def]
    have hmono : ∀ᵐ x ∂volume.restrict (Ioi 0),
        Monotone (fun m ↦ kernelTrunc K m x 1 * ENNReal.ofReal (x ^ (-p⁻¹))) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) m n hmn ↦ by
        dsimp only; gcongr; dsimp only [kernelTrunc]; split_ifs with hm' hn'
        · exact min_le_min le_rfl (by gcongr)
        · have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
          exact absurd ⟨hm'.left.trans (by nlinarith), hm'.right.trans (by nlinarith)⟩ hn'
        · exact zero_le
        · exact le_rfl
    rw [← lintegral_iSup' (f := fun m x ↦ kernelTrunc K m x 1 * ENNReal.ofReal (x ^ (-p⁻¹)))
      (fun m ↦ (((hTm m).of_uncurry_right).mul
        (measurable_id.pow_const _).ennreal_ofReal).aemeasurable) hmono]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [← ENNReal.iSup_mul, iSup_kernelTrunc K hx one_pos]
  have hpow_sup : (⨆ m : ℕ, kernelConstant (kernelTrunc K m) p) ^ p =
      ⨆ m : ℕ, kernelConstant (kernelTrunc K m) p ^ p := (ENNReal.orderIsoRpow p hp0).map_iSup _
  rw [← hk_sup, hpow_sup, ENNReal.iSup_mul]
  refine iSup_le fun m ↦ (le_lintegral_rpow_lintegral_kernel_of_ne_top (hTm m)
    (fun c x y hc hx hy ↦ kernelTrunc_homog hK m hc hx hy)
    hp0 hp1 (kernelConstant_kernelTrunc_ne_top K m p) hf).trans ?_
  exact setLIntegral_mono' measurableSet_Ioi fun y _ ↦ ENNReal.rpow_le_rpow
    (setLIntegral_mono' measurableSet_Ioi fun x _ ↦ by
      gcongr; dsimp only [kernelTrunc]; split_ifs <;> simp) hp0.le

/-- **The reversed operator inequality for a degree-`-1` homogeneous kernel**
(Hardy–Littlewood–Pólya, Theorem 336 (b)): for `0 ≤ p ≤ 1` (without assuming measurability of `K`
or `f`, and without assuming `kernelConstant K p ≠ ⊤`),
`kernelConstant K p ^ p * ∫₀^∞ f ^ p ≤ ∫₀^∞ (∫₀^∞ K(x, y) f(x) dx) ^ p dy`. -/
theorem le_lintegral_rpow_lintegral_kernel
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ≥0∞) :
    kernelConstant K p ^ p * ∫⁻ x in Ioi 0, f x ^ p ≤
      ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p := by
  rcases hp0.eq_or_lt with rfl | hp0
  · simp
  obtain ⟨K', hK'm, hK', hK'le, hK'c⟩ := exists_measurable_homog_le hK p
  obtain ⟨f', hf'm, hf'le, hf'eq⟩ :=
    exists_measurable_le_lintegral_rpow_eq (μ := volume.restrict (Ioi (0 : ℝ))) f hp0.le
  rw [← hK'c, hf'eq]
  refine (le_lintegral_rpow_lintegral_kernel_of_measurable hK'm hK' hp0 hp1
    hf'm.aemeasurable).trans ?_
  exact setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ENNReal.rpow_le_rpow
    (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ mul_le_mul' (hK'le x y hx hy) (hf'le x)) hp0.le

/-- **The reversed bilinear inequality for a kernel homogeneous of degree `-1`**
(Hardy–Littlewood–Pólya, Theorem 336 (a)): for `0 < p < 1`, `p⁻¹ + q⁻¹ = 1`, an arbitrary `f`, and
an a.e. measurable `g` (without assuming measurability of `K` or `f`),
`kernelConstant K p * ‖f‖_p * (∫₀^∞ g ^ q) ^ q⁻¹ ≤ ∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dy dx`. -/
theorem le_lintegral_lintegral_kernel
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpq : p⁻¹ + q⁻¹ = 1) (f : ℝ → ℝ≥0∞)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    kernelConstant K p * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ * (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ ≤
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K x y * f x * g y := by
  obtain ⟨K', hK'm, hK', hK'le, hK'c⟩ := exists_measurable_homog_le hK p
  obtain ⟨f', hf'm, hf'le, hf'eq⟩ :=
    exists_measurable_le_lintegral_rpow_eq (μ := volume.restrict (Ioi (0 : ℝ))) f hp0.le
  rw [← hK'c, hf'eq]
  have hop := ENNReal.rpow_le_rpow
    (le_lintegral_rpow_lintegral_kernel hK' hp0.le hp1.le f') (inv_nonneg.2 hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one] at hop
  calc _ ≤ (∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K' x y * f' x) ^ p) ^ p⁻¹ *
          (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by gcongr
    _ ≤ ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K' x y * f' x) * g y :=
        lintegral_rpow_mul_rpow_le_lintegral_mul hg hp0 hp1 hpq
    _ = ∫⁻ y in Ioi 0, ∫⁻ x in Ioi 0, K' x y * f' x * g y := lintegral_congr fun y ↦
        (lintegral_mul_const'' (g y)
          ((hK'm.comp measurable_prodMk_right).aemeasurable.mul hf'm.aemeasurable)).symm
    _ = ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K' x y * f' x * g y := lintegral_lintegral_swap
        (((hK'm.comp measurable_swap).aemeasurable.mul hf'm.aemeasurable.comp_snd).mul hg.comp_fst)
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun x hx ↦
        setLIntegral_mono' measurableSet_Ioi fun y hy ↦
          mul_le_mul_left (mul_le_mul' (hK'le x y hx hy) (hf'le x)) (g y)

/-! ### Sharpness check -/

/-- Sharpness check: `le_lintegral_rpow_lintegral_kernel` fails at `p = 2 > 1` (Hardy kernel,
`f = 1_{(0, 1)}`: `k² ∫ f² = 4`, whereas `∫ ((∫₀^y f) / y)² ≤ 2 < 4`). -/
example :
    let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ if x ≤ y then (ENNReal.ofReal y)⁻¹ else 0
    let f : ℝ → ℝ≥0∞ := (Ioo 0 1).indicator (fun _ ↦ 1)
    ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ (2 : ℝ) <
      kernelConstant K 2 ^ (2 : ℝ) * ∫⁻ x in Ioi 0, f x ^ (2 : ℝ) := by
  intro K f
  have hle1 : ∫⁻ y in Ioc (0 : ℝ) 1, (∫⁻ x in Ioi 0, K x y * f x) ^ (2 : ℝ) ≤ 1 := by
    refine (setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ENNReal.rpow_le_rpow
      ((setLIntegral_mono' measurableSet_Ioi fun x hx ↦ show K x y * f x ≤
        (Ioc 0 y).indicator (fun _ ↦ (ENNReal.ofReal y)⁻¹) x by
          by_cases h2 : x ≤ y
          · by_cases h1 : x ∈ Ioo (0 : ℝ) 1 <;> simp [K, f, h1, h2, mem_Ioc.2 ⟨hx, h2⟩]
          · simp [K, h2]).trans_eq <| by
        rw [setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          setLIntegral_const, Real.volume_Ioc, sub_zero,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hy.left).ne' ENNReal.ofReal_ne_top])
      (by norm_num)).trans_eq (by simp [Real.volume_Ioc])
  have hgt1 : ∫⁻ y in Ioi (1 : ℝ), (∫⁻ x in Ioi 0, K x y * f x) ^ (2 : ℝ) ≤ 1 := by
    refine (setLIntegral_mono' measurableSet_Ioi fun y (hy : 1 < y) ↦ by
      have hy0 := zero_lt_one.trans hy
      refine (ENNReal.rpow_le_rpow ((setLIntegral_mono' measurableSet_Ioi fun x _ ↦
        show K x y * f x ≤ (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (ENNReal.ofReal y)⁻¹) x by
          by_cases h1 : x ∈ Ioo (0 : ℝ) 1
          · by_cases h2 : x ≤ y <;> simp [K, f, h1, h2]
          · simp [f, h1]).trans_eq <| by
        rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
          setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one])
        (by norm_num)).trans_eq ?_
      rw [← ENNReal.ofReal_inv_of_pos hy0, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hy0),
        Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le]).trans_eq ?_
    rw [lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) one_pos]; norm_num
  have hsplit := lintegral_union (μ := volume) (A := Ioc (0 : ℝ) 1) (B := Ioi 1)
    (f := fun y ↦ (∫⁻ x in Ioi 0, K x y * f x) ^ (2 : ℝ)) measurableSet_Ioi Ioc_disjoint_Ioi_same
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hsplit
  rw [hsplit, kernelConstant_hardy one_lt_two,
    show (fun x ↦ f x ^ (2 : ℝ)) = f by ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [f, hx],
    setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
    setLIntegral_one, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  exact lt_of_le_of_lt (add_le_add hle1 hgt1) (by norm_num)

end TauCeti
