/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multilinear homogeneous-kernel inequalities and reversed inequalities

Extensions of homogeneous-kernel integral inequalities on `(0, ∞)` (Hardy–Littlewood–Pólya,
Theorems 322 and 336):

1. **Reversed inequalities (`0 < p ≤ 1`):** reversed Hölder in `ℝ≥0∞`
   (`TauCeti.lintegral_rpow_mul_rpow_le_lintegral_mul`), the reversed operator bound without
   `kernelConstant K p ≠ ⊤` (`TauCeti.le_lintegral_rpow_lintegral_kernel`, Theorem 336 (b)), and
   the reversed bilinear form (`TauCeti.le_lintegral_lintegral_kernel`, Theorem 336 (a)).
2. **Multilinear inequalities:** coordinate invariance (`TauCeti.multilinearKernelConstant_eq`),
   two-variable reduction (`TauCeti.multilinearKernelConstant_finTwo_eq_kernelConstant`), the
   multilinear integral bound (`TauCeti.lintegral_multilinearKernel_le`, Theorem 322), and the
   multilinear and trilinear Hilbert inequalities (`TauCeti.multilinearKernelConstant_hilbert`,
   `TauCeti.multilinear_hilbert_lintegral_le`, `TauCeti.trilinear_hilbert_lintegral_le`).

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 322, pp. 231–232; Theorem 336, p. 250.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Reversed Hölder inequality in `ℝ≥0∞` -/

section ReversedHolder

private theorem rpow_eq_mul_rpow_mul_rpow_of_inv_add_inv {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p⁻¹ + q⁻¹ = 1) {a b : ℝ≥0∞} (hb0 : b ≠ 0) (hbtop : b ≠ ⊤) :
    a ^ p = (a * b) ^ p * (b ^ q) ^ (1 - p) := by
  have hq : q < 0 := inv_lt_zero.1 (by linarith [one_lt_inv_iff₀.2 ⟨hp0, hp1⟩])
  have hqp : q * (1 - p) = -p := by field_simp [hp0.ne', hq.ne] at hpq; linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hqp, mul_assoc,
    ← ENNReal.rpow_add _ _ hb0 hbtop, add_neg_cancel, ENNReal.rpow_zero, mul_one]

/-- **Reversed Hölder inequality in `ℝ≥0∞`** for `0 < p < 1` and conjugate negative exponent `q`
satisfying `p⁻¹ + q⁻¹ = 1`: `(∫⁻ f ^ p) ^ p⁻¹ * (∫⁻ g ^ q) ^ q⁻¹ ≤ ∫⁻ f * g`. -/
theorem lintegral_rpow_mul_rpow_le_lintegral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpq : p⁻¹ + q⁻¹ = 1) :
    (∫⁻ a, f a ^ p ∂μ) ^ p⁻¹ * (∫⁻ a, g a ^ q ∂μ) ^ q⁻¹ ≤ ∫⁻ a, f a * g a ∂μ := by
  have hqinv : q⁻¹ < 0 := by linarith [one_lt_inv_iff₀.2 ⟨hp0, hp1⟩]
  have hq : q < 0 := inv_lt_zero.1 hqinv
  by_cases hgtop : ∫⁻ a, g a ^ q ∂μ = ⊤
  · simp [hgtop, ENNReal.top_rpow_of_neg hqinv]
  by_cases hf0 : ∫⁻ a, f a ^ p ∂μ = 0
  · simp [hf0, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)]
  by_cases hfgtop : ∫⁻ a, f a * g a ∂μ = ⊤
  · exact hfgtop ▸ le_top
  have hfgfin : ∀ᵐ a ∂μ, f a * g a < ⊤ := ae_lt_top' (hf.mul hg) hfgtop
  have hg0 : ∫⁻ a, g a ^ q ∂μ ≠ 0 := fun h0 ↦ hf0 <| (lintegral_eq_zero_iff' (hf.pow_const p)).2 <|
    ((lintegral_eq_zero_iff' (hg.pow_const q)).1 h0 |>.and hfgfin).mono fun a ⟨hga, hfin⟩ ↦ by
      have ht : g a = ⊤ := by simpa [ENNReal.rpow_eq_zero_iff, hq.not_gt, hq] using hga
      have hfa : f a = 0 := by by_contra hne; exact hfin.ne (by rw [ht, ENNReal.mul_top hne])
      simp [hfa, ENNReal.zero_rpow_of_pos hp0]
  have hae : (fun a ↦ f a ^ p) =ᵐ[μ] fun a ↦ (f a * g a) ^ p * (g a ^ q) ^ (1 - p) := by
    filter_upwards [ae_lt_top' (hg.pow_const q) hgtop, hfgfin] with a hga hfin
    rcases eq_or_ne (f a) 0 with hfa | hfa
    · simp [hfa, ENNReal.zero_rpow_of_pos hp0]
    · exact rpow_eq_mul_rpow_mul_rpow_of_inv_add_inv hp0 hp1 hpq
        (fun h0 ↦ by simp [h0, ENNReal.zero_rpow_of_neg hq] at hga)
        (fun ht ↦ hfin.ne (by rw [ht, ENNReal.mul_top hfa]))
  have hpow := ENNReal.rpow_le_rpow ((lintegral_congr_ae hae).trans_le <| by
    simpa only [Pi.mul_apply] using ENNReal.lintegral_mul_norm_pow_le
      (hf.mul hg) (hg.pow_const q) hp0.le (sub_nonneg.2 hp1.le) (add_sub_cancel p 1))
    (inv_nonneg.2 hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one] at hpow
  refine (mul_le_mul_left hpow _).trans_eq ?_
  rw [mul_assoc, ← ENNReal.rpow_add _ _ hg0 hgtop,
    show (1 - p) * p⁻¹ + q⁻¹ = 0 by field_simp [hp0.ne'] at hpq ⊢; linarith,
    ENNReal.rpow_zero, mul_one]

end ReversedHolder

/-! ### Reversed homogeneous-kernel integral inequalities (`0 < p ≤ 1`) -/

section ReversedHomogeneousKernel

variable {K : ℝ → ℝ → ℝ≥0∞}

private noncomputable def revSchurKernel (K : ℝ → ℝ → ℝ≥0∞) (p y x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (y ^ p⁻¹) * ENNReal.ofReal (x ^ (1 - p⁻¹)) * K x y

private theorem revSchurKernel_mul_mul
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    revSchurKernel K p (c * y) (c * x) = revSchurKernel K p y x := by
  have hc' : ENNReal.ofReal (c ^ p⁻¹) * ENNReal.ofReal (c ^ (1 - p⁻¹)) * (ENNReal.ofReal c)⁻¹ =
      1 := by
    rw [← ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  rw [revSchurKernel, revSchurKernel, hK c x y hc hx hy, Real.mul_rpow hc.le hy.le,
    Real.mul_rpow hc.le hx.le, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  calc _ = ENNReal.ofReal (c ^ p⁻¹) * ENNReal.ofReal (c ^ (1 - p⁻¹)) * (ENNReal.ofReal c)⁻¹ *
        (ENNReal.ofReal (y ^ p⁻¹) * ENNReal.ofReal (x ^ (1 - p⁻¹)) * K x y) := by ring
    _ = _ := by rw [hc', one_mul]

private theorem lintegral_revSchurKernel_row
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) {y : ℝ} (hy : 0 < y) : ∫⁻ x, revSchurKernel K p y x ∂multHaar = kernelConstant K p := by
  rw [← (MeasurePreserving.lintegral_comp_emb ⟨measurable_const_mul y, map_multHaar_mul_left hy⟩
    (measurableEmbedding_mulLeft₀ hy.ne')), kernelConstant_eq_lintegral_multHaar]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun t ht ↦ ?_)
  have h := mul_one y ▸ revSchurKernel_mul_mul hK p hy ht one_pos
  dsimp only; rw [h, revSchurKernel, Real.one_rpow, ENNReal.ofReal_one, one_mul, mul_comm]

private theorem lintegral_revSchurKernel_col
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    (p : ℝ) {x : ℝ} (hx : 0 < x) : ∫⁻ y, revSchurKernel K p y x ∂multHaar = kernelConstant K p := by
  rw [← (MeasurePreserving.lintegral_comp_emb ⟨measurable_const_mul x, map_multHaar_mul_left hx⟩
    (measurableEmbedding_mulLeft₀ hx.ne')), kernelConstant_eq_lintegral_multHaar_one_left hK]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun s hs ↦ ?_)
  have h := mul_one x ▸ revSchurKernel_mul_mul hK p hx one_pos hs
  dsimp only; rw [h, revSchurKernel, Real.one_rpow, ENNReal.ofReal_one, mul_one, mul_comm]

private theorem lintegral_rpow_lintegral_kernel_eq_multHaar {p : ℝ} (hp0 : 0 < p) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p =
      ∫⁻ y, (∫⁻ x, revSchurKernel K p y x *
        (ENNReal.ofReal (x ^ p⁻¹) * f x) ∂multHaar) ^ p ∂multHaar := by
  rw [setLIntegral_Ioi_eq_lintegral_multHaar]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun y hy ↦ ?_); dsimp only
  rw [show ENNReal.ofReal y * (∫⁻ x in Ioi 0, K x y * f x) ^ p =
      (ENNReal.ofReal (y ^ p⁻¹) * ∫⁻ x in Ioi 0, K x y * f x) ^ p by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hy.le _) hp0.le,
      Real.rpow_inv_rpow hy.le hp0.ne'],
    setLIntegral_Ioi_eq_lintegral_multHaar, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; refine lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦ ?_)
  dsimp only; rw [revSchurKernel, ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow hx p⁻¹]; ring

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
  have hL : Measurable (Function.uncurry (revSchurKernel K p)) :=
    ((measurable_fst.pow_const _).ennreal_ofReal.mul
      (measurable_snd.pow_const _).ennreal_ofReal).mul (hKm.comp measurable_swap)
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hrow : ∀ᵐ y ∂multHaar, ∫⁻ x, revSchurKernel K p y x * φ x ^ p ∂multHaar ≤
      (∫⁻ x, revSchurKernel K p y x * φ x ∂multHaar) ^ p * kernelConstant K p ^ (1 - p) :=
    ae_pos_multHaar.mono fun y hy ↦ by
      have hLx : Measurable fun x ↦ revSchurKernel K p y x := hL.of_uncurry_left
      simpa only [show ∀ x, revSchurKernel K p y x * φ x ^ p =
          (revSchurKernel K p y x * φ x) ^ p * revSchurKernel K p y x ^ (1 - p) from fun x ↦ by
            rw [ENNReal.mul_rpow_of_nonneg (revSchurKernel K p y x) (φ x) hp0.le, mul_right_comm,
              ← ENNReal.rpow_add_of_nonneg _ _ hp0.le h1p, add_sub_cancel, ENNReal.rpow_one],
          Pi.mul_apply, lintegral_revSchurKernel_row hK p hy] using
        ENNReal.lintegral_mul_norm_pow_le (hLx.aemeasurable.mul hφ) hLx.aemeasurable
          hp0.le h1p (add_sub_cancel p 1)
  rw [lintegral_rpow_lintegral_kernel_eq_multHaar hp0,
    setLIntegral_Ioi_rpow_eq_lintegral_multHaar hp0]
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (pos_iff_ne_zero.2 hk0) hk).ne'
    (ENNReal.rpow_ne_top_of_nonneg h1p hk)).1 ?_
  calc kernelConstant K p ^ (1 - p) * (kernelConstant K p ^ p * ∫⁻ x, φ x ^ p ∂multHaar)
      = ∫⁻ x, (∫⁻ y, revSchurKernel K p y x ∂multHaar) * φ x ^ p ∂multHaar := by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h1p hp0.le, sub_add_cancel,
          ENNReal.rpow_one, ← lintegral_const_mul'' _ (hφ.pow_const p)]
        exact lintegral_congr_ae (ae_pos_multHaar.mono fun x hx ↦ by
          dsimp only; rw [lintegral_revSchurKernel_col hK p hx])
    _ = ∫⁻ y, ∫⁻ x, revSchurKernel K p y x * φ x ^ p ∂multHaar ∂multHaar := by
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

private theorem kernelConstant_kernelTrunc_ne_top (K : ℝ → ℝ → ℝ≥0∞) (m : ℕ) {p : ℝ} (hp0 : 0 < p) :
    kernelConstant (kernelTrunc K m) p ≠ ⊤ := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Icc ((m : ℝ) + 1)⁻¹ ((m : ℝ) + 1),
      ((m : ℝ≥0∞) + 1) * ENNReal.ofReal (((m : ℝ) + 1) ^ p⁻¹))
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
    simpa [Real.inv_rpow hm.le, Real.rpow_neg hm.le] using
      Real.rpow_le_rpow_of_nonpos (inv_pos.2 hm) hIcc.left (neg_nonpos.2 (inv_nonneg.2 hp0.le))
  · simp

/-- **The reversed operator inequality for a degree-`-1` homogeneous kernel**
(Hardy–Littlewood–Pólya, Theorem 336 (b)): for `0 < p ≤ 1` (without assuming `k ≠ ⊤`),
`kernelConstant K p ^ p * ∫₀^∞ f ^ p ≤ ∫₀^∞ (∫₀^∞ K(x, y) f(x) dx) ^ p dy`. -/
theorem le_lintegral_rpow_lintegral_kernel (hKm : Measurable (Function.uncurry K))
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
    hp0 hp1 (kernelConstant_kernelTrunc_ne_top K m hp0) hf).trans ?_
  exact setLIntegral_mono' measurableSet_Ioi fun y _ ↦ ENNReal.rpow_le_rpow
    (setLIntegral_mono' measurableSet_Ioi fun x _ ↦ by
      gcongr; dsimp only [kernelTrunc]; split_ifs <;> simp) hp0.le

/-- **The reversed bilinear inequality for a kernel homogeneous of degree `-1`**
(Hardy–Littlewood–Pólya, Theorem 336 (a)): for `0 < p < 1` and `p⁻¹ + q⁻¹ = 1`,
`kernelConstant K p * ‖f‖_p * (∫₀^∞ g ^ q) ^ q⁻¹ ≤ ∫₀^∞ ∫₀^∞ K(x, y) f(x) g(y) dy dx`. -/
theorem le_lintegral_lintegral_kernel (hKm : Measurable (Function.uncurry K))
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpq : p⁻¹ + q⁻¹ = 1) {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    kernelConstant K p * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ * (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ ≤
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, K x y * f x * g y := by
  have hop := ENNReal.rpow_le_rpow
    (le_lintegral_rpow_lintegral_kernel hKm hK hp0 hp1.le hf) (inv_nonneg.2 hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one] at hop
  calc _ ≤ (∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) ^ p) ^ p⁻¹ *
          (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by gcongr
    _ ≤ ∫⁻ y in Ioi 0, (∫⁻ x in Ioi 0, K x y * f x) * g y :=
        lintegral_rpow_mul_rpow_le_lintegral_mul
          (((hKm.comp measurable_swap).aemeasurable.mul hf.comp_snd).lintegral_prod_right')
          hg hp0 hp1 hpq
    _ = ∫⁻ y in Ioi 0, ∫⁻ x in Ioi 0, K x y * f x * g y := lintegral_congr fun y ↦
        (lintegral_mul_const'' (g y) ((hKm.comp measurable_prodMk_right).aemeasurable.mul hf)).symm
    _ = _ := lintegral_lintegral_swap
        (((hKm.comp measurable_swap).aemeasurable.mul hf.comp_snd).mul hg.comp_fst)

end ReversedHomogeneousKernel

/-! ### Multilinear homogeneous-kernel integral inequality -/

section MultilinearHomogeneousKernel

/-- The constant of a multilinear kernel `K : (ι → ℝ) → ℝ≥0∞` homogeneous of degree `-(card ι - 1)`
with coordinate `i₀` fixed at `1`: `∫_{(0, ∞)^{ι \ {i₀}}} K(1_{i₀}, u) ∏_{j ≠ i₀} u_j ^ (-(p j)⁻¹)`
(Hardy–Littlewood–Pólya, Theorem 322). -/
noncomputable def multilinearKernelConstant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (i₀ : ι) : ℝ≥0∞ :=
  ∫⁻ u in Set.univ.pi (fun _ : {j : ι // j ≠ i₀} ↦ Ioi (0 : ℝ)),
    K (fun j ↦ if hj : j = i₀ then 1 else u ⟨j, hj⟩) *
      ∏ j : {j : ι // j ≠ i₀}, ENNReal.ofReal (u j ^ (-(p j)⁻¹))

private noncomputable abbrev multHaarPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ multHaar

private noncomputable def multSchurKernel {ι : Type*} [Fintype ι]
    (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (x : ι → ℝ) : ℝ≥0∞ :=
  K x * ∏ i : ι, ENNReal.ofReal (x i ^ (1 - (p i)⁻¹))

private theorem measurable_multSchurKernel {ι : Type*} [Fintype ι]
    {K : (ι → ℝ) → ℝ≥0∞} (hKm : Measurable K) (p : ι → ℝ) : Measurable (multSchurKernel K p) :=
  hKm.mul <| Finset.measurable_prod _ fun i _ ↦ ((measurable_pi_apply i).pow_const _).ennreal_ofReal

private theorem restrict_univ_pi_Ioi {ι : Type*} [Fintype ι] :
    (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ : ι ↦ Ioi (0 : ℝ)) =
      Measure.pi fun _ : ι ↦ volume.restrict (Ioi (0 : ℝ)) :=
  Measure.restrict_pi_pi_of_measurableSet _ (fun _ ↦ measurableSet_Ioi)

private theorem setLIntegral_pi_Ioi_eq_lintegral_multHaarPi {ι : Type*} [Fintype ι]
    (g : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x in Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)), g x =
      ∫⁻ x, (∏ i : ι, ENNReal.ofReal (x i)) * g x ∂multHaarPi ι := by
  have hwd : multHaarPi ι = (volume.restrict (Set.univ.pi fun _ : ι ↦ Ioi (0 : ℝ))).withDensity
      (fun x ↦ ∏ i : ι, ENNReal.ofReal (x i)⁻¹) := by
    rw [multHaarPi, restrict_univ_pi_Ioi, ← pi_withDensity
      (fun _ : ι ↦ volume.restrict (Ioi (0 : ℝ))) (fun _ ↦ measurable_inv.ennreal_ofReal)]
    simp only [multHaar_def]
  have hm : Measurable (fun x : ι → ℝ ↦ ∏ i : ι, ENNReal.ofReal (x i)⁻¹) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_inv.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [hwd, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun (.univ_pi fun _ ↦ measurableSet_Ioi) fun x hx ↦ ?_
  simp only [Pi.mul_apply]; rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one
    fun i _ ↦ by have hi := hx i (mem_univ i); rw [← ENNReal.ofReal_mul (inv_nonneg.2 hi.le),
      inv_mul_cancel₀ hi.ne', ENNReal.ofReal_one], one_mul]

private theorem measurePreserving_smul_multHaarPi {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun x : ι → ℝ ↦ c • x) (multHaarPi ι) (multHaarPi ι) := by
  have hm : Measurable (fun x : ι → ℝ ↦ c • x) :=
    measurable_pi_iff.2 fun i ↦ (measurable_const_mul c).comp (measurable_pi_apply i)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs), show (fun x : ι → ℝ ↦ c • x) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ (c * ·) ⁻¹' s i by ext x; simp, multHaarPi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Measure.map_apply (measurable_const_mul c) (hs i), map_multHaar_mul_left hc]

private theorem quasiMeasurePreserving_eval_multHaarPi {ι : Type*} [Fintype ι] (i : ι) :
    QuasiMeasurePreserving (Function.eval i) (multHaarPi ι) multHaar := by
  classical
  refine ⟨(measurable_pi_apply i).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_pi_apply i) hs, show Function.eval i ⁻¹' s =
      Set.univ.pi (Function.update (fun _ : ι ↦ (Set.univ : Set ℝ)) i s) by
    ext x; simp only [mem_preimage, Function.eval, mem_univ_pi]
    exact ⟨fun hx j ↦ if hj : j = i then by subst hj; simpa using hx else by simp [hj],
      fun hx ↦ by simpa using hx i⟩, multHaarPi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])

private theorem multSchurKernel_smul {ι : Type*} [Fintype ι] [Nonempty ι] {K : (ι → ℝ) → ℝ≥0∞}
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp : ∑ i : ι, (p i)⁻¹ = 1) {c : ℝ} (hc : 0 < c) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) : multSchurKernel K p (c • x) = multSchurKernel K p x := by
  have hcprod : ∏ i : ι, ENNReal.ofReal (c ^ (1 - (p i)⁻¹)) =
      ENNReal.ofReal c ^ (Fintype.card ι - 1) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg hc.le _,
      ← Real.rpow_sum_of_pos hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hp, ← Nat.cast_one, ← Nat.cast_sub Fintype.card_pos,
      Real.rpow_natCast, ENNReal.ofReal_pow hc.le]
  have hprod : ∏ i : ι, ENNReal.ofReal ((c * x i) ^ (1 - (p i)⁻¹)) =
      ENNReal.ofReal c ^ (Fintype.card ι - 1) * ∏ i : ι, ENNReal.ofReal (x i ^ (1 - (p i)⁻¹)) := by
    rw [← hcprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Real.mul_rpow hc.le (hx i).le, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  rw [multSchurKernel, multSchurKernel, hK c hc x hx]; simp only [Pi.smul_apply, smul_eq_mul, hprod]
  rw [mul_mul_mul_comm, ← mul_pow,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_pow, one_mul]

private theorem multilinearKernelConstant_eq_lintegral_multHaarPi {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (i₀ : ι) :
    multilinearKernelConstant K p i₀ =
      ∫⁻ u, multSchurKernel K p ((MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (1, u))
        ∂multHaarPi {j : ι // j ≠ i₀} := by
  rw [multilinearKernelConstant, setLIntegral_pi_Ioi_eq_lintegral_multHaarPi]
  refine lintegral_congr_ae ((Measure.ae_pi_of_ae fun _ ↦ ae_pos_multHaar).mono fun u hu ↦ ?_)
  dsimp only
  rw [show (MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (1, u) =
      fun j ↦ if hj : j = i₀ then 1 else u ⟨j, hj⟩ by ext j; by_cases hj : j = i₀ <;> simp [hj],
    multSchurKernel, mul_left_comm]
  congr 1
  rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceDIte, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  refine Finset.prod_bij (fun j _ ↦ j.val)
    (fun j _ ↦ Finset.mem_erase.2 ⟨j.property, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.1 hj).left⟩, Finset.mem_univ _, rfl⟩) (fun j _ ↦ ?_)
  simp only [j.property, ↓reduceDIte]
  rw [ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow (hu j) (p j)⁻¹,
    mul_comm (ENNReal.ofReal (u j ^ (p j)⁻¹)), mul_assoc, ← ENNReal.ofReal_rpow_add (hu j),
    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, mul_one]

private theorem lintegral_multSchurKernel_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞}
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp : ∑ i : ι, (p i)⁻¹ = 1) (i₀ : ι) {t : ℝ} (ht : 0 < t) :
    ∫⁻ u, multSchurKernel K p ((MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (t, u))
        ∂multHaarPi {j : ι // j ≠ i₀} = multilinearKernelConstant K p i₀ := by
  have : Nonempty ι := ⟨i₀⟩
  rw [multilinearKernelConstant_eq_lintegral_multHaarPi,
    ← (measurePreserving_smul_multHaarPi ht).lintegral_comp_emb
      (MeasurableEquiv.piCongrRight fun _ ↦
        (Homeomorph.mulLeft₀ t ht.ne').toMeasurableEquiv).measurableEmbedding]
  refine lintegral_congr_ae ((Measure.ae_pi_of_ae fun _ ↦ ae_pos_multHaar).mono fun u hu ↦ ?_)
  dsimp only
  rw [show (MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (t, t • u) =
      t • (MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm (1, u) by
        ext j; by_cases hj : j = i₀ <;> simp [hj]]
  exact multSchurKernel_smul hK hp ht fun j ↦
    if hj : j = i₀ then by subst hj; simp else by simpa [hj] using hu ⟨j, hj⟩

private def piSwapRestEquiv {ι : Type*} {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    {k : {j : ι // j ≠ i₀} // k ≠ ⟨i₁, hne.symm⟩} ≃
      {k : {j : ι // j ≠ i₁} // k ≠ ⟨i₀, hne⟩} :=
  ⟨fun k ↦ ⟨⟨k.val.val, fun h ↦ k.property (Subtype.ext h)⟩,
      fun h ↦ k.val.property (congrArg Subtype.val h)⟩,
    fun k ↦ ⟨⟨k.val.val, fun h ↦ k.property (Subtype.ext h)⟩,
      fun h ↦ k.val.property (congrArg Subtype.val h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem multilinearKernelConstant_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞} (hKm : Measurable K) (p : ι → ℝ) (a : ι) (s : {j : ι // j ≠ a}) :
    multilinearKernelConstant K p a =
      ∫⁻ t, ∫⁻ w, multSchurKernel K p ((MeasurableEquiv.piSplitAt a fun _ ↦ ℝ).symm
          (1, (MeasurableEquiv.piSplitAt s fun _ ↦ ℝ).symm (t, w)))
        ∂multHaarPi {k : {j : ι // j ≠ a} // k ≠ s} ∂multHaar := by
  let e := MeasurableEquiv.piSplitAt s fun _ ↦ ℝ
  rw [multilinearKernelConstant_eq_lintegral_multHaarPi,
    ← (measurePreserving_piSplitAt (fun _ : {j : ι // j ≠ a} ↦ multHaar) s).symm.lintegral_comp_emb
      e.symm.measurableEmbedding]
  exact lintegral_prod _ ((measurable_multSchurKernel hKm p).comp
    ((MeasurableEquiv.piSplitAt a fun _ ↦ ℝ).symm.measurable.comp
      (measurable_const.prodMk e.symm.measurable)) |>.aemeasurable)

private theorem piSplitAt_swap_smul {ι : Type*} [DecidableEq ι] {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    {t : ℝ} (ht : 0 < t)
    (w : {k : {j : ι // j ≠ i₁} // k ≠ ⟨i₀, hne⟩} → ℝ) (hw : ∀ k, 0 < w k) :
    let e₀ := MeasurableEquiv.piSplitAt (⟨i₁, hne.symm⟩ : {j : ι // j ≠ i₀}) fun _ ↦ ℝ
    let e₁ := MeasurableEquiv.piSplitAt (⟨i₀, hne⟩ : {j : ι // j ≠ i₁}) fun _ ↦ ℝ
    (MeasurableEquiv.piSplitAt i₀ fun _ ↦ ℝ).symm
        (1, e₀.symm (t, t • fun k ↦ w (piSwapRestEquiv hne k))) =
      t • (MeasurableEquiv.piSplitAt i₁ fun _ ↦ ℝ).symm (1, e₁.symm (t⁻¹, w)) ∧
    ∀ j, 0 < (MeasurableEquiv.piSplitAt i₁ fun _ ↦ ℝ).symm (1, e₁.symm (t⁻¹, w)) j := by
  refine ⟨?_, fun j ↦ ?_⟩
  · ext j; by_cases h0 : j = i₀
    · subst h0; simp [hne, mul_inv_cancel₀ ht.ne']
    · by_cases h1 : j = i₁
      · subst h1; simp [h0]
      · have hs0 : (⟨j, h0⟩ : {k // k ≠ i₀}) ≠ ⟨i₁, hne.symm⟩ := fun h ↦ h1 (congrArg Subtype.val h)
        have hs1 : (⟨j, h1⟩ : {k // k ≠ i₁}) ≠ ⟨i₀, hne⟩ := fun h ↦ h0 (congrArg Subtype.val h)
        simp [h0, h1, hs0, hs1, piSwapRestEquiv]
  · exact if h1 : j = i₁ then by subst h1; simp else if h0 : j = i₀ then
      by subst h0; simpa [hne] using inv_pos.2 ht else
      have hs1 : (⟨j, h1⟩ : {k // k ≠ i₁}) ≠ ⟨i₀, hne⟩ := fun h ↦ h0 (congrArg Subtype.val h)
      by simpa [h1, hs1] using hw ⟨⟨j, h1⟩, hs1⟩

/-- **Coordinate invariance of the multilinear kernel constant**: fixing `i₀` or `i₁` to `1`
gives the same constant when `K` is homogeneous of degree `-(card ι - 1)` and `∑ (p i)⁻¹ = 1`. -/
theorem multilinearKernelConstant_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞} (hKm : Measurable K)
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp : ∑ i : ι, (p i)⁻¹ = 1) (i₀ i₁ : ι) :
    multilinearKernelConstant K p i₀ = multilinearKernelConstant K p i₁ := by
  have : Nonempty ι := ⟨i₀⟩
  rcases eq_or_ne i₀ i₁ with rfl | hne
  · rfl
  rw [multilinearKernelConstant_split hKm p i₀ ⟨i₁, hne.symm⟩,
    multilinearKernelConstant_split hKm p i₁ ⟨i₀, hne⟩]
  conv_rhs => rw [← MeasurePreserving.lintegral_comp_emb ⟨measurable_inv, map_multHaar_inv⟩
    measurableEmbedding_inv]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun t ht ↦ ?_)
  dsimp only
  rw [← (measurePreserving_smul_multHaarPi ht).lintegral_comp_emb
      (MeasurableEquiv.piCongrRight fun _ ↦
        (Homeomorph.mulLeft₀ t ht.ne').toMeasurableEquiv).measurableEmbedding,
    ← (measurePreserving_pi_comp_equiv (fun _ ↦ multHaar) (piSwapRestEquiv hne)).lintegral_comp_emb
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (piSwapRestEquiv hne).symm).measurableEmbedding]
  refine lintegral_congr_ae ((Measure.ae_pi_of_ae fun _ ↦ ae_pos_multHaar).mono fun w hw ↦ ?_)
  obtain ⟨hpt, hpos⟩ := piSplitAt_swap_smul hne ht w hw
  dsimp only; rw [hpt, multSchurKernel_smul hK hp ht hpos]

private theorem lintegral_multSchurKernel_mul_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞} (hKm : Measurable K)
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp : ∑ i : ι, (p i)⁻¹ = 1) (i₀ i : ι)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x, multSchurKernel K p x * (ENNReal.ofReal (x i ^ (p i)⁻¹) * f (x i)) ^ p i
        ∂multHaarPi ι =
      multilinearKernelConstant K p i₀ * ∫⁻ t in Ioi (0 : ℝ), f t ^ p i := by
  set φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p i)⁻¹) * f t
  have hφ : AEMeasurable φ multHaar :=
    ((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul (p i)⁻¹).1
      hf.aestronglyMeasurable).aemeasurable
  have hL : Measurable (multSchurKernel K p) := measurable_multSchurKernel hKm p
  have hprod : AEMeasurable (fun z : ℝ × ({j : ι // j ≠ i} → ℝ) ↦
      multSchurKernel K p ((MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm z) * φ z.fst ^ p i)
      (multHaar.prod (multHaarPi {j : ι // j ≠ i})) :=
    (hL.comp (MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm.measurable).aemeasurable.mul
      (hφ.pow_const (p i)).comp_fst
  rw [← (measurePreserving_piSplitAt (fun _ : ι ↦ multHaar) i).symm.lintegral_comp_emb
      (MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm.measurableEmbedding]
  simp_rw [MeasurableEquiv.piSplitAt_symm_apply_self]
  rw [lintegral_prod _ hprod, setLIntegral_Ioi_rpow_eq_lintegral_multHaar (hp0 i),
    multilinearKernelConstant_eq hKm hK hp i₀ i, ← lintegral_const_mul'' _ (hφ.pow_const (p i))]
  refine lintegral_congr_ae (ae_pos_multHaar.mono fun t ht ↦ ?_)
  have hLy : Measurable (fun y : {j : ι // j ≠ i} → ℝ ↦
      multSchurKernel K p ((MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm (t, y))) :=
    hL.comp ((MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm.measurable.comp measurable_prodMk_left)
  dsimp only; rw [lintegral_mul_const _ hLy, lintegral_multSchurKernel_fiber hK hp i ht]

private theorem finset_prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) (a : ℝ≥0∞)
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) : ∏ i ∈ s, a ^ w i = a ^ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj),
      ENNReal.rpow_add_of_nonneg _ _ (hw i (Finset.mem_insert_self i s))
        (Finset.sum_nonneg fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))]

private theorem setLIntegral_pi_kernel_mul_prod_eq_multHaarPi {ι : Type*} [Fintype ι]
    (K : (ι → ℝ) → ℝ≥0∞) (p : ι → ℝ) (f : ι → ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)), K x * ∏ i : ι, f i (x i) =
      ∫⁻ x, multSchurKernel K p x *
        ∏ i : ι, (ENNReal.ofReal (x i ^ (p i)⁻¹) * f i (x i)) ∂multHaarPi ι := by
  rw [setLIntegral_pi_Ioi_eq_lintegral_multHaarPi]
  refine lintegral_congr_ae ((Measure.ae_pi_of_ae fun _ ↦ ae_pos_multHaar).mono fun x hx ↦ ?_)
  have hsplit : ∏ i : ι, ENNReal.ofReal (x i) = (∏ i : ι, ENNReal.ofReal (x i ^ (1 - (p i)⁻¹))) *
      ∏ i : ι, ENNReal.ofReal (x i ^ (p i)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [mul_comm, ← ENNReal.ofReal_eq_ofReal_rpow_mul_ofReal_rpow (hx i) (p i)⁻¹]
  dsimp only; rw [multSchurKernel, Finset.prod_mul_distrib, hsplit]; ring

/-- **The multilinear homogeneous-kernel integral inequality** (Hardy–Littlewood–Pólya,
Theorem 322): for `K` homogeneous of degree `-(card ι - 1)` and `p i > 0` with `∑ (p i)⁻¹ = 1`,
`∫_{(0, ∞)^ι} K(x) ∏ i, f i (x i) ≤ multilinearKernelConstant K p i₀ * ∏ i, ‖f i‖_{p i}`. -/
theorem lintegral_multilinearKernel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : (ι → ℝ) → ℝ≥0∞} (hKm : Measurable K)
    (hK : ∀ c : ℝ, 0 < c → ∀ x : ι → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card ι - 1) * K x)
    {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp : ∑ i : ι, (p i)⁻¹ = 1) (i₀ : ι)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) (volume.restrict (Ioi 0))) :
    ∫⁻ x in Set.univ.pi (fun _ : ι ↦ Ioi (0 : ℝ)), K x * ∏ i : ι, f i (x i) ≤
      multilinearKernelConstant K p i₀ *
        ∏ i : ι, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ := by
  set φ : ι → ℝ → ℝ≥0∞ := fun i t ↦ ENNReal.ofReal (t ^ (p i)⁻¹) * f i t
  have hφ (i : ι) : AEMeasurable (fun x : ι → ℝ ↦ φ i (x i)) (multHaarPi ι) :=
    (((aestronglyMeasurable_volume_Ioi_iff_multHaar_rpow_mul (p i)⁻¹).1
      (hf i).aestronglyMeasurable).aemeasurable).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_eval_multHaarPi i)
  have hpt (x : ι → ℝ) : multSchurKernel K p x * ∏ i : ι, φ i (x i) =
      ∏ i : ι, (multSchurKernel K p x * φ i (x i) ^ p i) ^ (p i)⁻¹ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 (hp0 _).le),
      ENNReal.rpow_rpow_inv (hp0 _).ne', Finset.prod_mul_distrib,
      finset_prod_rpow_eq_rpow_sum Finset.univ _ (fun i _ ↦ inv_nonneg.2 (hp0 i).le), hp,
      ENNReal.rpow_one]
  calc _ = ∫⁻ x, ∏ i : ι, (multSchurKernel K p x * φ i (x i) ^ p i) ^ (p i)⁻¹ ∂multHaarPi ι :=
        (setLIntegral_pi_kernel_mul_prod_eq_multHaarPi K p f).trans (lintegral_congr hpt)
    _ ≤ ∏ i : ι, (∫⁻ x, multSchurKernel K p x * φ i (x i) ^ p i ∂multHaarPi ι) ^ (p i)⁻¹ :=
        ENNReal.lintegral_prod_norm_pow_le Finset.univ
          (fun i _ ↦ (measurable_multSchurKernel hKm p).aemeasurable.mul ((hφ i).pow_const (p i)))
          hp (fun i _ ↦ inv_nonneg.2 (hp0 i).le)
    _ = ∏ i : ι, (multilinearKernelConstant K p i₀ * ∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [lintegral_multSchurKernel_mul_rpow hKm hK hp0 hp i₀ i (hf i)]
    _ = _ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 (hp0 _).le), Finset.prod_mul_distrib,
          finset_prod_rpow_eq_rpow_sum Finset.univ _ (fun i _ ↦ inv_nonneg.2 (hp0 i).le), hp,
          ENNReal.rpow_one]

end MultilinearHomogeneousKernel

/-! ### `Fin (n + 1)` form, two-variable reduction, and multilinear Hilbert kernels -/

section MultilinearApplications

/-- On `Fin (n + 1)`, fixing coordinate `0` to `1` expresses `multilinearKernelConstant K p 0`
as the `n`-dimensional integral over `(0, ∞)^n` with `Fin.cons 1 u`. -/
theorem multilinearKernelConstant_fin_zero {n : ℕ} (K : (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (p : Fin (n + 1) → ℝ) :
    multilinearKernelConstant K p 0 =
      ∫⁻ u in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        K (Fin.cons 1 u) * ∏ j : Fin n, ENNReal.ofReal (u j ^ (-(p j.succ)⁻¹)) := by
  let e : Fin n ≃ {j : Fin (n + 1) // j ≠ 0} :=
    ⟨fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩, fun j ↦ j.val.pred j.property,
      fun j ↦ Fin.pred_succ j, fun j ↦ Subtype.ext (Fin.succ_pred j.val j.property)⟩
  rw [multilinearKernelConstant, restrict_univ_pi_Ioi, restrict_univ_pi_Ioi,
    ← (measurePreserving_pi_comp_equiv (fun _ ↦ volume.restrict (Ioi (0 : ℝ))) e).lintegral_comp_emb
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm).measurableEmbedding]
  refine lintegral_congr fun u ↦ ?_; dsimp only
  rw [show (Fin.cons 1 fun j : Fin n ↦ u (e j)) =
      fun j : Fin (n + 1) ↦ if hj : j = 0 then 1 else u ⟨j, hj⟩ by
        ext j; cases j using Fin.cases with | zero => simp | succ j => simp [e]]
  exact congrArg _ (Fintype.prod_equiv e
    (fun j : Fin n ↦ ENNReal.ofReal (u (e j) ^ (-(p j.succ)⁻¹)))
    (fun j : {j : Fin (n + 1) // j ≠ 0} ↦ ENNReal.ofReal (u j ^ (-(p j)⁻¹))) (fun _ ↦ rfl)).symm

private theorem setLIntegral_pi_finOne_Ioi (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.univ.pi (fun _ : Fin 1 ↦ Ioi (0 : ℝ)), g (u 0) = ∫⁻ t in Ioi (0 : ℝ), g t := by
  rw [restrict_univ_pi_Ioi]
  exact (measurePreserving_piUnique
    (fun _ : Fin 1 ↦ volume.restrict (Ioi (0 : ℝ)))).lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g

/-- **Two-variable reduction**: the `Fin 2` multilinear kernel constant equals
`TauCeti.kernelConstant K p` for conjugate exponents `p` and `q`. -/
theorem multilinearKernelConstant_finTwo_eq_kernelConstant {K : ℝ → ℝ → ℝ≥0∞}
    (hK : ∀ c x y : ℝ, 0 < c → 0 < x → 0 < y → K (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * K x y)
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    multilinearKernelConstant (fun x : Fin 2 → ℝ ↦ K (x 0) (x 1)) ![p, q] 0 =
      kernelConstant K p := by
  rw [multilinearKernelConstant_fin_zero, kernelConstant_eq_lintegral_one_left hK hpq,
    ← setLIntegral_pi_finOne_Ioi fun y ↦ K 1 y * ENNReal.ofReal (y ^ (-q⁻¹))]
  exact lintegral_congr fun u ↦ by simp

private theorem lintegral_Ioi_add_rpow_mul_rpow {A a s : ℝ} (hA : 0 < A) (ha : 0 < a)
    (has : a < s) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((A + t) ^ (-s)) * ENNReal.ofReal (t ^ (a - 1)) =
      ENNReal.ofReal (A ^ (-(s - a))) * ENNReal.ofReal (ProbabilityTheory.beta a (s - a)) := by
  have hsub := setLIntegral_comp_mul_left_mul_rpow (fun t ↦ ENNReal.ofReal ((A + t) ^ (-s))) hA
    (S := Ioi (0 : ℝ)) (T := Ioi (0 : ℝ)) (fun v ↦ by simp [mul_pos_iff_of_pos_left hA]) (a - 1)
  have h1 := integral_rpow_mul_one_add_rpow ha (sub_pos.2 has)
  have hint := integrableOn_rpow_mul_one_add_rpow ha (sub_pos.2 has)
  rw [sub_add_cancel] at hsub; rw [add_sub_cancel] at h1 hint
  have hfac : ∫⁻ v in Ioi (0 : ℝ),
      ENNReal.ofReal ((A + A * v) ^ (-s)) * ENNReal.ofReal (v ^ (a - 1)) =
      ENNReal.ofReal (A ^ (-s)) * ENNReal.ofReal (ProbabilityTheory.beta a (s - a)) := by
    rw [← h1, ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ by
      rw [show A + A * v = A * (1 + v) by ring, Real.mul_rpow hA.le (by linarith),
        ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _), mul_assoc, mul_comm (ENNReal.ofReal (v ^ _))]
  calc _ = ENNReal.ofReal (A ^ a) * (ENNReal.ofReal (A ^ (-a)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((A + t) ^ (-s)) * ENNReal.ofReal (t ^ (a - 1))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_rpow_add hA, add_neg_cancel, Real.rpow_zero,
          ENNReal.ofReal_one, one_mul]
    _ = _ := by
        rw [← hsub, hfac, ← mul_assoc, ← ENNReal.ofReal_rpow_add hA, show a + -s = -(s - a) by ring]

private theorem setLIntegral_pi_finSucc_Ioi {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ u in Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)), g u =
      ∫⁻ u in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        ∫⁻ t in Ioi (0 : ℝ), g (Fin.cons t u) := by
  have hemb := TauCeti.MeasureTheory.measurableEmbedding_finCons (α := fun _ : Fin (n + 1) ↦ ℝ)
  rw [restrict_univ_pi_Ioi, restrict_univ_pi_Ioi,
    ← (Measure.measurePreserving_finCons_succ
      fun _ : Fin (n + 1) ↦ volume.restrict (Ioi (0 : ℝ))).lintegral_comp_emb hemb]
  exact lintegral_prod_symm (fun z : ℝ × (Fin n → ℝ) ↦ g (Fin.cons z.fst z.snd))
    (hg.comp hemb.measurable).aemeasurable

private theorem lintegral_pi_one_add_sum_rpow : ∀ {n : ℕ} {α : Fin n → ℝ} {s : ℝ},
    (∀ i, 0 < α i) → ∑ i, α i < s →
    ∫⁻ u in Set.univ.pi (fun _ : Fin n ↦ Ioi (0 : ℝ)),
        ENNReal.ofReal ((1 + ∑ i, u i) ^ (-s)) * ∏ i : Fin n, ENNReal.ofReal (u i ^ (α i - 1)) =
      ENNReal.ofReal ((∏ i, Real.Gamma (α i)) * Real.Gamma (s - ∑ i, α i) / Real.Gamma s)
  | 0, _, s, _, hs => by
    simp [div_self (Real.Gamma_pos_of_pos (by simpa using hs)).ne', restrict_univ_pi_Ioi]
  | n + 1, α, s, hα, hs => by
    have hfin : Measurable (fun u : Fin (n + 1) → ℝ ↦ ENNReal.ofReal ((1 + ∑ i, u i) ^ (-s)) *
        ∏ i : Fin (n + 1), ENNReal.ofReal (u i ^ (α i - 1))) :=
      (((measurable_const.add (Finset.measurable_sum _ fun i _ ↦
        measurable_pi_apply i)).pow_const _).ennreal_ofReal).mul
          (Finset.measurable_prod _ fun i _ ↦ ((measurable_pi_apply i).pow_const _).ennreal_ofReal)
    have hsum' : ∑ j : Fin n, α j.succ < s - α 0 := by rw [Fin.sum_univ_succ] at hs; linarith
    have has : α 0 < s := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin n) _ ↦ (hα j.succ).le]
    rw [setLIntegral_pi_finSucc_Ioi hfin,
      setLIntegral_congr_fun (.univ_pi fun _ ↦ measurableSet_Ioi)
        (g := fun u ↦ ENNReal.ofReal (ProbabilityTheory.beta (α 0) (s - α 0)) *
          (ENNReal.ofReal ((1 + ∑ j, u j) ^ (-(s - α 0))) *
            ∏ j : Fin n, ENNReal.ofReal (u j ^ (α j.succ - 1)))) fun u hu ↦ by
          have hA : 0 < 1 + ∑ j : Fin n, u j := by
            linarith [Finset.sum_nonneg (s := Finset.univ)
              fun (j : Fin n) _ ↦ (hu j (mem_univ j)).le]
          simp_rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
            show ∀ t : ℝ, 1 + (t + ∑ j : Fin n, u j) = (1 + ∑ j : Fin n, u j) + t by intro; ring,
            ← mul_assoc]
          rw [lintegral_mul_const' _ _ (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top),
            lintegral_Ioi_add_rpow_mul_rpow hA (hα 0) has]; ring,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_pi_one_add_sum_rpow (fun j ↦ hα j.succ) hsum',
      ← ENNReal.ofReal_mul (ProbabilityTheory.beta_pos (hα 0) (sub_pos.2 has)).le]
    congr 1; rw [ProbabilityTheory.beta, add_sub_cancel, Fin.prod_univ_succ, Fin.sum_univ_succ,
      sub_sub]; have hG := (Real.Gamma_pos_of_pos (sub_pos.2 has)).ne'; field_simp

/-- **Constant of the `(n + 1)`-variable multilinear Hilbert kernel** `(∑ x_i)⁻ⁿ`: for `1 ≤ n`
and `p i > 0` with `∑ i, (p i)⁻¹ = 1`, the constant is `(∏ i, Γ(1 - (p i)⁻¹)) / Γ(n)`. -/
theorem multilinearKernelConstant_hilbert {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp : ∑ i, (p i)⁻¹ = 1) :
    multilinearKernelConstant
        (fun x : Fin (n + 1) → ℝ ↦ (ENNReal.ofReal (∑ i, x i))⁻¹ ^ n) p 0 =
      ENNReal.ofReal ((∏ i, Real.Gamma (1 - (p i)⁻¹)) / Real.Gamma n) := by
  have hα (j : Fin n) : 0 < 1 - (p j.succ)⁻¹ := by
    rw [Fin.sum_univ_succ] at hp
    linarith [inv_pos.2 (hp0 0), Finset.single_le_sum (f := fun k : Fin n ↦ (p k.succ)⁻¹)
      (fun k _ ↦ inv_nonneg.2 (hp0 k.succ).le) (Finset.mem_univ j)]
  have hsum : ∑ j : Fin n, (1 - (p j.succ)⁻¹) = (n : ℝ) - (1 - (p 0)⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]; rw [Fin.sum_univ_succ] at hp; linarith
  have hlt : ∑ j : Fin n, (1 - (p j.succ)⁻¹) < (n : ℝ) := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    linarith [Finset.sum_pos (fun (j : Fin n) _ ↦ inv_pos.2 (hp0 j.succ)) Finset.univ_nonempty,
      Fin.sum_univ_succ (f := fun i ↦ (p i)⁻¹)]
  rw [multilinearKernelConstant_fin_zero,
    setLIntegral_congr_fun (.univ_pi fun _ ↦ measurableSet_Ioi)
      (g := fun u ↦ ENNReal.ofReal ((1 + ∑ j, u j) ^ (-(n : ℝ))) *
        ∏ j : Fin n, ENNReal.ofReal (u j ^ ((1 - (p j.succ)⁻¹) - 1))) fun u hu ↦ by
        have hpos : 0 < 1 + ∑ j : Fin n, u j := by
          linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin n) _ ↦ (hu j (mem_univ j)).le]
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
        rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hpos n),
          ENNReal.ofReal_pow hpos.le, ENNReal.inv_pow]
        exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
          rw [show -(p j.succ)⁻¹ = (1 - (p j.succ)⁻¹) - 1 by ring]),
    lintegral_pi_one_add_sum_rpow hα hlt, hsum, sub_sub_cancel, Fin.prod_univ_succ]
  congr 1; ring

/-- **The `(n + 1)`-variable multilinear Hilbert inequality** (`1 ≤ n`, `∑ (p i)⁻¹ = 1`):
`∫_{(0, ∞)^{n+1}} (∏ i, f i (x i)) / (∑ i, x i)^n ≤ ((∏ i, Γ(1 - (p i)⁻¹)) / Γ(n)) ∏ ‖f i‖_{p i}`. -/
theorem multilinear_hilbert_lintegral_le {n : ℕ} (hn : 1 ≤ n) {p : Fin (n + 1) → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp : ∑ i, (p i)⁻¹ = 1) {f : Fin (n + 1) → ℝ → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (volume.restrict (Ioi 0))) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioi (0 : ℝ)),
        (∏ i, f i (x i)) / ENNReal.ofReal (∑ i, x i) ^ n ≤
      ENNReal.ofReal ((∏ i, Real.Gamma (1 - (p i)⁻¹)) / Real.Gamma n) *
        ∏ i, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ := by
  set K : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (∑ i, x i))⁻¹ ^ n
  have hK : ∀ c : ℝ, 0 < c → ∀ x : Fin (n + 1) → ℝ, (∀ i, 0 < x i) →
      K (c • x) = (ENNReal.ofReal c)⁻¹ ^ (Fintype.card (Fin (n + 1)) - 1) * K x := fun c hc x _ ↦ by
    simp only [K, Fintype.card_fin, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, ENNReal.ofReal_mul hc.le,
      ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.2 hc).ne') (.inl ENNReal.ofReal_ne_top), mul_pow]
  rw [← multilinearKernelConstant_hilbert hn hp0 hp]
  refine le_of_eq_of_le (setLIntegral_congr_fun (.univ_pi fun _ ↦ measurableSet_Ioi) fun x _ ↦ by
      rw [div_eq_mul_inv, ENNReal.inv_pow, mul_comm])
    (lintegral_multilinearKernel_le (K := K) (((Finset.measurable_sum _ fun i _ ↦
      measurable_pi_apply i).ennreal_ofReal.inv).pow_const n) hK hp0 hp 0 hf)

/-- **The trilinear Hilbert integral inequality** (`n = 2`): for `p i > 0` with `∑ i, (p i)⁻¹ = 1`,
`∫_{(0, ∞)³} f₀(x) f₁(y) f₂(z) / (x + y + z)² ≤ (∏ i, Γ(1 - (p i)⁻¹)) ∏ ‖fᵢ‖_{pᵢ}`. -/
theorem trilinear_hilbert_lintegral_le {p : Fin 3 → ℝ} (hp0 : ∀ i, 0 < p i)
    (hp : ∑ i, (p i)⁻¹ = 1) {f : Fin 3 → ℝ → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (volume.restrict (Ioi 0))) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin 3 ↦ Ioi (0 : ℝ)),
        (∏ i, f i (x i)) / ENNReal.ofReal (∑ i, x i) ^ 2 ≤
      ENNReal.ofReal (∏ i, Real.Gamma (1 - (p i)⁻¹)) *
        ∏ i, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ := by
  simpa only [Nat.cast_ofNat, Real.Gamma_two, div_one] using
    multilinear_hilbert_lintegral_le (n := 2) (by decide) hp0 hp hf

end MultilinearApplications

/-! ### Sharpness checks -/

section SharpnessChecks

private theorem setLIntegral_Ioi_indicator_Ioo_one {a b : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0 : ℝ), (Ioo a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) t = ENNReal.ofReal (b - a) := by
  rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2
    (fun _ (hx : _ ∈ Ioo a b) ↦ lt_of_le_of_lt ha hx.left), setLIntegral_one, Real.volume_Ioo]

private theorem multilinearKernelConstant_finOne (K : (Fin 1 → ℝ) → ℝ≥0∞) (p : Fin 1 → ℝ) :
    multilinearKernelConstant K p 0 = K (fun _ ↦ 1) := by
  rw [multilinearKernelConstant_fin_zero, restrict_univ_pi_Ioi]
  simp [show ∀ u : Fin 0 → ℝ, (Fin.cons 1 u : Fin 1 → ℝ) = fun _ ↦ 1 from
    fun _ ↦ funext fun i ↦ by rw [Fin.eq_zero i]; rfl]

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
    setLIntegral_Ioi_indicator_Ioo_one le_rfl, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  exact lt_of_le_of_lt (add_le_add hle1 hgt1) (by norm_num)

/-- Sharpness check: `∑ i, (p i)⁻¹ = 1` in `lintegral_multilinearKernel_le` cannot be dropped
(`ι = Fin 1`, `K = 1`, `p = 2`, `f = 1_{(0, 4)}`: `k ‖f‖₂ = 2 < 4 = ∫ f`). -/
example :
    let K : (Fin 1 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
    let p : Fin 1 → ℝ := fun _ ↦ 2
    let f : Fin 1 → ℝ → ℝ≥0∞ := fun _ ↦ (Ioo 0 4).indicator (fun _ ↦ 1)
    multilinearKernelConstant K p 0 * ∏ i : Fin 1, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ <
      ∫⁻ x in Set.univ.pi (fun _ : Fin 1 ↦ Ioi (0 : ℝ)), K x * ∏ i : Fin 1, f i (x i) := by
  intro K p f
  have hf4 : ∫⁻ t in Ioi (0 : ℝ), f 0 t = 4 := by
    rw [show f 0 = (Ioo (0 : ℝ) 4).indicator (fun _ ↦ 1) from rfl,
      setLIntegral_Ioi_indicator_Ioo_one le_rfl]; norm_num
  rw [multilinearKernelConstant_finOne, one_mul, Fin.prod_univ_one,
    show ∫⁻ x in Set.univ.pi (fun _ : Fin 1 ↦ Ioi (0 : ℝ)), K x * ∏ i : Fin 1, f i (x i) = 4 by
      simpa [K, hf4] using setLIntegral_pi_finOne_Ioi (f 0)]
  rw [show (fun t ↦ f 0 t ^ p 0) = f 0 by
      ext t; by_cases ht : t ∈ Ioo (0 : ℝ) 4 <;> simp [f, p, ht],
    hf4, show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ (2 : ℝ)) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← Real.rpow_mul (by norm_num)]
  norm_num [p]

/-- Sharpness check: the homogeneity degree `-(card ι - 1)` in `lintegral_multilinearKernel_le`
cannot be altered (`ι = Fin 1`, `p = 1`, `K x = x 0`, `f = 1_{(2, 3)}`: `1 < 2 ≤ ∫ x f`). -/
example :
    let K : (Fin 1 → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x 0)
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let f : Fin 1 → ℝ → ℝ≥0∞ := fun _ ↦ (Ioo 2 3).indicator (fun _ ↦ 1)
    multilinearKernelConstant K p 0 * ∏ i : Fin 1, (∫⁻ t in Ioi (0 : ℝ), f i t ^ p i) ^ (p i)⁻¹ <
      ∫⁻ x in Set.univ.pi (fun _ : Fin 1 ↦ Ioi (0 : ℝ)), K x * ∏ i : Fin 1, f i (x i) := by
  intro K p f
  rw [multilinearKernelConstant_finOne, Fin.prod_univ_one]
  simp only [K, p, f, ENNReal.rpow_one, inv_one, ENNReal.ofReal_one, one_mul, Fin.prod_univ_one]
  rw [setLIntegral_Ioi_indicator_Ioo_one (by norm_num), setLIntegral_pi_finOne_Ioi
    (fun t ↦ ENNReal.ofReal t * (Ioo (2 : ℝ) 3).indicator (fun _ ↦ 1) t)]
  refine lt_of_lt_of_le (by norm_num : ENNReal.ofReal (3 - 2) < 2) ?_
  refine le_trans (by rw [← mul_one (2 : ℝ≥0∞), ← ENNReal.ofReal_one, show (1 : ℝ) = 3 - 2 by
      norm_num, ← setLIntegral_Ioi_indicator_Ioo_one (a := 2) (b := 3) (by norm_num),
      ← lintegral_const_mul' _ _ (by finiteness)])
    (setLIntegral_mono' measurableSet_Ioi fun t _ ↦ by
      by_cases ht : t ∈ Ioo (2 : ℝ) 3
      · simp only [indicator_of_mem ht, mul_one]
        exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ ENNReal.ofReal_le_ofReal ht.left.le
      · simp [ht])

end SharpnessChecks

end TauCeti
