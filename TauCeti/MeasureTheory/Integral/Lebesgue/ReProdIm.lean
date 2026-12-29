/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Analysis.Complex.RealChart
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.Analysis.Complex.ReProdIm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Lebesgue integrals over horizontal bands in `ℂ`

On a punctured Riemann surface with cylindrical ends, a map on an end is read in the coordinate
`z = s + i t` with `s` along the end and `t` the circle coordinate, so it is a function on `ℂ`
that is periodic in the direction `I`. This file collects the facts about Lebesgue
integrals over the sets `s ×ℂ t = {z | z.re ∈ s ∧ z.im ∈ t}` that are needed to work with such
periodic functions on half-strips.

* For a function periodic under `z ↦ z + I`, translating the band `t` vertically by an integer
  does not change the integral (`Function.Periodic.setLIntegral_reProdIm_preimage_add_intCast`),
  so its integral over a band of `k` periods is `k` times its integral over one period
  (`Function.Periodic.setLIntegral_reProdIm_Ico_intCast_add_natCast`). The same holds on
  `ℝ × ℝ` for a function periodic under `z ↦ z + (0, 1)`
  (`Function.Periodic.setLIntegral_prod_Ico_intCast_add_natCast`), so its integral over `s × t`
  for `t` inside `k` periods is at most `k` times its integral over `s × [0, 1]`
  (`Function.Periodic.setLIntegral_prod_le_natCast_mul_of_subset_Ico`). A disc of radius at most
  `1/2` lies in two periods, so the integral over it is at most twice the integral over one period
  of the vertical strip of the same width
  (`Function.Periodic.setLIntegral_ball_le_two_mul_setLIntegral_reProdIm_Ioo`). The Bochner
  integral of a real function over it is at most twice any bound for the integral of its positive
  part over one period (`Function.Periodic.setIntegral_ball_le_two_mul`).
* If the integral over the half-strip `(a, ∞) ×ℂ t` is finite, then the integrals over the
  half-strips `(R, ∞) ×ℂ t` tend to zero as `R → ∞`
  (`TauCeti.tendsto_setLIntegral_reProdIm_Ioi_atTop`). This is the strip lemma
  `TauCeti.tendsto_setLIntegral_of_eventually_subset` transported along `ℂ ≃ ℝ × ℝ`. For the
  energy density of a map on a cylindrical end, it says that a finite-energy end carries less and
  less energy far out.
* Reading `w ∈ ℂ` as `(w.re + c, w.im) ∈ ℝ × ℝ` (`TauCeti.translateChart`) preserves Lebesgue
  measure (`TauCeti.measurePreserving_translateChart`), so the integral over
  `((· + c) ⁻¹' s) ×ℂ t` of `g (w.re + c, w.im)` is the integral of `g` over `s ×ˢ t`
  (`TauCeti.setLIntegral_reProdIm_comp_add`). For the windows of the cylinder used by interior
  estimates, the rectangle `[-1, 1] × [0, 1]` reads the window `[c - 1, c + 1] × [0, 1]`
  (`TauCeti.setLIntegral_reProdIm_Icc_comp_add`), and for `g` of period one in `t` the integral
  over the rectangle `(-2, 2) × (-1, 2)` is at most three times that over the window
  `(c - 2, c + 2) × [0, 1]` (`TauCeti.setLIntegral_reProdIm_Ioo_comp_add_le`).
* The integral over `s ×ℂ t` is the integral over `s ×ˢ t` in `ℝ × ℝ`, read through
  `Complex.measurableEquivRealProd` (`TauCeti.setLIntegral_reProdIm_eq_setLIntegral_prod`).
* **Tonelli on a band.** The integral of `f` over `s ×ℂ t` is that of `(x, y) ↦ f(x + iy)`
  against the product of Lebesgue measure on `s` and on `t`
  (`TauCeti.setLIntegral_reProdIm_eq_lintegral_prod`). If `∫_s f(x + iy) dx ≤ C` for every
  `y ∈ t`, then the integral of `f` over `s ×ℂ t` is at most `volume t * C`
  (`TauCeti.setLIntegral_reProdIm_le`); no measurability is assumed. Conversely, for measurable
  `f`, a lower bound `C` for every horizontal slice integral gives the lower bound `volume t * C`
  (`TauCeti.le_setLIntegral_reProdIm_of_le_horizontal`), and a lower bound for every vertical
  slice integral gives `volume s * C` (`TauCeti.le_setLIntegral_reProdIm_of_le_vertical`). These
  lower bounds are how slice-by-slice Cauchy–Schwarz estimates, as in the computation of the
  modulus of a rectangle, add up to bounds for planar integrals.
-/

public section

open Complex Filter Function Metric MeasureTheory Set Topology
open scoped ENNReal

/-- The integral of `f` over `s ×ℂ t` is the integral over `s ×ˢ t` of `f` read through the
equivalence `ℂ ≃ ℝ × ℝ`. No measurability of `f`, `s` or `t` is assumed. -/
theorem TauCeti.setLIntegral_reProdIm_eq_setLIntegral_prod (f : ℂ → ℝ≥0∞) (s t : Set ℝ) :
    ∫⁻ z in s ×ℂ t, f z = ∫⁻ p in s ×ˢ t, f (measurableEquivRealProd.symm p) :=
  (volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding f (s ×ℂ t)).symm

namespace Function.Periodic

variable {f : ℂ → ℝ≥0∞}

/-- For a function periodic under `z ↦ z + I`, translating the band `t` by an integer does not
change its integral over `s ×ℂ t`. -/
theorem setLIntegral_reProdIm_preimage_add_intCast (hf : Periodic f I) (s t : Set ℝ) (n : ℤ) :
    ∫⁻ z in s ×ℂ ((· + (n : ℝ)) ⁻¹' t), f z = ∫⁻ z in s ×ℂ t, f z := by
  have hpre : (· + (n : ℂ) * I) ⁻¹' (s ×ℂ t) = s ×ℂ ((· + (n : ℝ)) ⁻¹' t) := by
    ext z
    simp [mem_reProdIm]
  rw [← hpre, ← (measurePreserving_add_right volume ((n : ℂ) * I)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) f (s ×ℂ t)]
  simp_rw [hf.int_mul n _]

/-- For a function periodic under `z ↦ z + I`, its integral over `k` consecutive periods
`s ×ℂ [n, n + k)` is `k` times its integral over the period `s ×ℂ [0, 1)`. -/
theorem setLIntegral_reProdIm_Ico_intCast_add_natCast (hf : Periodic f I) {s : Set ℝ}
    (hs : MeasurableSet s) (n : ℤ) (k : ℕ) :
    ∫⁻ z in s ×ℂ Ico (n : ℝ) (n + k), f z = k * ∫⁻ z in s ×ℂ Ico 0 1, f z := by
  induction k with
  | zero => simp [reProdIm]
  | succ k ih =>
    have hunion : s ×ℂ Ico (n : ℝ) (n + (k + 1 : ℕ)) =
        s ×ℂ Ico (n : ℝ) (n + k) ∪ s ×ℂ Ico ((n : ℝ) + k) (n + k + 1) := by
      rw [← reProdIm_union_right, Ico_union_Ico_eq_Ico
        (le_add_of_nonneg_right (Nat.cast_nonneg k)) (by linarith)]
      push_cast
      rw [add_assoc]
    have hdisj : Disjoint (s ×ℂ Ico (n : ℝ) (n + k)) (s ×ℂ Ico ((n : ℝ) + k) (n + k + 1)) :=
      Set.disjoint_left.2 fun z hz hz' ↦ by
        simp only [mem_reProdIm, mem_Ico] at hz hz'
        linarith [hz.2.2, hz'.2.1]
    have hshift : ∫⁻ z in s ×ℂ Ico ((n : ℝ) + k) (n + k + 1), f z =
        ∫⁻ z in s ×ℂ Ico 0 1, f z := by
      rw [← hf.setLIntegral_reProdIm_preimage_add_intCast s (Ico 0 1) (-(n + k)),
        preimage_add_const_Ico]
      push_cast
      ring_nf
    rw [hunion, lintegral_union (hs.reProdIm measurableSet_Ico) hdisj, ih, hshift]
    push_cast
    ring

/-- For a function on `ℝ × ℝ` periodic under `z ↦ z + (0, 1)`, its integral over `k` consecutive
periods `s × [n, n + k)` is `k` times its integral over the period `s × [0, 1)`. This is
`Function.Periodic.setLIntegral_reProdIm_Ico_intCast_add_natCast` read through `ℂ ≃ ℝ × ℝ`. -/
theorem setLIntegral_prod_Ico_intCast_add_natCast {g : ℝ × ℝ → ℝ≥0∞}
    (hg : Periodic g ((0 : ℝ), (1 : ℝ))) {s : Set ℝ} (hs : MeasurableSet s) (n : ℤ) (k : ℕ) :
    ∫⁻ z in s ×ˢ Ico (n : ℝ) (n + k), g z = k * ∫⁻ z in s ×ˢ Ico 0 1, g z := by
  have h (t : Set ℝ) : ∫⁻ z in s ×ˢ t, g z = ∫⁻ w in s ×ℂ t, g (measurableEquivRealProd w) := by
    simp only [TauCeti.setLIntegral_reProdIm_eq_setLIntegral_prod,
      MeasurableEquiv.apply_symm_apply]
  have hgI : Periodic (fun w ↦ g (measurableEquivRealProd w)) I := fun w ↦ by
    simpa [measurableEquivRealProd, equivRealProd_apply, Prod.ext_iff] using
      hg (measurableEquivRealProd w)
  rw [h, h, hgI.setLIntegral_reProdIm_Ico_intCast_add_natCast hs]

/-- For a function on `ℝ × ℝ` periodic under `z ↦ z + (0, 1)`, its integral over `s × t` for a
set `t` inside `k` consecutive periods `[n, n + k)` is at most `k` times its integral over the
period `s × [0, 1]`. -/
theorem setLIntegral_prod_le_natCast_mul_of_subset_Ico {g : ℝ × ℝ → ℝ≥0∞}
    (hg : Periodic g ((0 : ℝ), (1 : ℝ))) {s t : Set ℝ} (hs : MeasurableSet s) {n : ℤ} {k : ℕ}
    (ht : t ⊆ Ico (n : ℝ) (n + k)) :
    ∫⁻ z in s ×ˢ t, g z ≤ k * ∫⁻ z in s ×ˢ Icc 0 1, g z := by
  calc ∫⁻ z in s ×ˢ t, g z ≤ ∫⁻ z in s ×ˢ Ico (n : ℝ) (n + k), g z :=
        lintegral_mono_set (prod_mono le_rfl ht)
    _ = k * ∫⁻ z in s ×ˢ Ico 0 1, g z := hg.setLIntegral_prod_Ico_intCast_add_natCast hs n k
    _ ≤ k * ∫⁻ z in s ×ˢ Icc 0 1, g z := by
        gcongr
        exact Ico_subset_Icc_self

/-- For a function periodic under `z ↦ z + I`, its integral over a disc of radius `r ≤ 1/2` about
`z₀` is at most twice its integral over one period `(z₀.re - r, z₀.re + r) ×ℂ [0, 1]` of the
vertical strip of the same width as the disc. -/
theorem setLIntegral_ball_le_two_mul_setLIntegral_reProdIm_Ioo (hf : Periodic f I) (z₀ : ℂ)
    {r : ℝ} (hr : r ≤ 1 / 2) :
    ∫⁻ y in ball z₀ r, f y ≤ 2 * ∫⁻ y in Ioo (z₀.re - r) (z₀.re + r) ×ℂ Icc 0 1, f y := by
  -- The disc lies in the two periods `n ≤ im < n + 2` for `n = ⌊z₀.im - 1/2⌋`.
  set n : ℤ := ⌊z₀.im - 1 / 2⌋
  have hsub : ball z₀ r ⊆ Ioo (z₀.re - r) (z₀.re + r) ×ℂ Ico (n : ℝ) (n + (2 : ℕ)) := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hre := abs_re_le_norm (y - z₀)
    have him := abs_im_le_norm (y - z₀)
    simp only [sub_re, sub_im] at hre him
    rw [abs_le] at hre him
    have h₁ := Int.floor_le (z₀.im - 1 / 2)
    have h₂ := Int.lt_floor_add_one (z₀.im - 1 / 2)
    simp only [mem_reProdIm, mem_Ioo, mem_Ico, Nat.cast_ofNat]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  calc ∫⁻ y in ball z₀ r, f y
      ≤ ∫⁻ y in Ioo (z₀.re - r) (z₀.re + r) ×ℂ Ico (n : ℝ) (n + (2 : ℕ)), f y :=
        lintegral_mono_set hsub
    _ = 2 * ∫⁻ y in Ioo (z₀.re - r) (z₀.re + r) ×ℂ Ico 0 1, f y := by
        rw [hf.setLIntegral_reProdIm_Ico_intCast_add_natCast measurableSet_Ioo]
        norm_num
    _ ≤ 2 * ∫⁻ y in Ioo (z₀.re - r) (z₀.re + r) ×ℂ Icc 0 1, f y := by
        gcongr
        exact reProdIm_subset_iff.2 (prod_mono le_rfl Ico_subset_Icc_self)

/-- For a real function `g` periodic under `z ↦ z + I`, if the integral of its positive part over
one period `s ×ℂ [0, 1]` of a set `s` of real parts containing `(z₀.re - r, z₀.re + r)` is at most
`ε`, then the integral of `g` over the disc of radius `r ≤ 1/2` about `z₀` is at most `2 ε`. -/
theorem setIntegral_ball_le_two_mul {g : ℂ → ℝ} (hg : Periodic g I)
    {z₀ : ℂ} {r ε : ℝ} {s : Set ℝ} (hr : r ≤ 1 / 2) (hs : Ioo (z₀.re - r) (z₀.re + r) ⊆ s)
    (hε : 0 ≤ ε)
    (hle : ∫⁻ y in s ×ℂ Icc 0 1, ENNReal.ofReal (g y) ≤ ENNReal.ofReal ε) :
    ∫ y in ball z₀ r, g y ≤ 2 * ε := by
  have hlE : ∫⁻ y in ball z₀ r, ENNReal.ofReal (g y) ≤ ENNReal.ofReal (2 * ε) := by
    calc ∫⁻ y in ball z₀ r, ENNReal.ofReal (g y)
        ≤ 2 * ∫⁻ y in Ioo (z₀.re - r) (z₀.re + r) ×ℂ Icc 0 1, ENNReal.ofReal (g y) :=
          (hg.comp ENNReal.ofReal).setLIntegral_ball_le_two_mul_setLIntegral_reProdIm_Ioo z₀ hr
      _ ≤ 2 * ∫⁻ y in s ×ℂ Icc 0 1, ENNReal.ofReal (g y) := by
          gcongr
          exact reProdIm_subset_iff.2 (prod_mono hs le_rfl)
      _ ≤ 2 * ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal (2 * ε) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans hlE)

end Function.Periodic

namespace TauCeti

variable {f : ℂ → ℝ≥0∞}

/-- The translated chart `w ↦ (w.re + c, w.im)` preserves Lebesgue measure. -/
theorem measurePreserving_translateChart (c : ℝ) :
    MeasurePreserving (translateChart c) volume volume := by
  have hφ : (translateChart c : ℂ → ℝ × ℝ) = (· + ((c, 0) : ℝ × ℝ)) ∘ equivRealProdCLM :=
    funext fun w ↦ by simp
  rw [hφ]
  exact (measurePreserving_add_right volume ((c, 0) : ℝ × ℝ)).comp
    Complex.measurePreserving_equivRealProdCLM

/-- **Reading `ℂ` as `ℝ × ℝ` after a horizontal translation by `c`.** The integral over
`((· + c) ⁻¹' s) ×ℂ t` of `g (w.re + c, w.im)` is the integral of `g` over `s ×ˢ t`. -/
theorem setLIntegral_reProdIm_comp_add (g : ℝ × ℝ → ℝ≥0∞) (c : ℝ) (s t : Set ℝ) :
    ∫⁻ w in ((· + c) ⁻¹' s) ×ℂ t, g (w.re + c, w.im) = ∫⁻ z in s ×ˢ t, g z := by
  have hpre : translateChart c ⁻¹' (s ×ˢ t) = ((· + c) ⁻¹' s) ×ℂ t := by
    ext w
    simp [mem_reProdIm]
  rw [← hpre, ← (measurePreserving_translateChart c).setLIntegral_comp_preimage_emb
    (translateChart c).measurableEmbedding g (s ×ˢ t)]
  simp only [translateChart_apply]

/-- The integral over the rectangle `[-1, 1] × [0, 1]` of `ℂ` of `g (w.re + c, w.im)` is the
integral of `g` over the window `[c - 1, c + 1] × [0, 1]` of the strip. -/
theorem setLIntegral_reProdIm_Icc_comp_add (g : ℝ × ℝ → ℝ≥0∞) (c : ℝ) :
    ∫⁻ w in Icc (-1) 1 ×ℂ Icc 0 1, g (w.re + c, w.im) =
      ∫⁻ z in Icc (c - 1) (c + 1) ×ˢ Icc 0 1, g z := by
  have h := setLIntegral_reProdIm_comp_add g c (Icc (c - 1) (c + 1)) (Icc 0 1)
  rwa [preimage_add_const_Icc, sub_sub_cancel_left, add_sub_cancel_left] at h

/-- For `g` of period one in `t`, the integral over the rectangle `(-2, 2) × (-1, 2)` of `ℂ` of
`g (w.re + c, w.im)` is at most three times the integral of `g` over the window
`(c - 2, c + 2) × [0, 1]` of the strip. -/
theorem setLIntegral_reProdIm_Ioo_comp_add_le {g : ℝ × ℝ → ℝ≥0∞}
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) (c : ℝ) :
    ∫⁻ w in Ioo (-2) 2 ×ℂ Ioo (-1) 2, g (w.re + c, w.im) ≤
      3 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, g z := by
  have h := setLIntegral_reProdIm_comp_add g c (Ioo (c - 2) (c + 2)) (Ioo (-1) 2)
  rw [preimage_add_const_Ioo, sub_sub_cancel_left, add_sub_cancel_left] at h
  have hper : Periodic g ((0 : ℝ), (1 : ℝ)) := fun z ↦ by
    obtain ⟨a, b⟩ := z
    simpa using hg a b
  have hsub : Ioo (-1 : ℝ) 2 ⊆ Ico (((-1 : ℤ) : ℝ)) ((-1 : ℤ) + (3 : ℕ)) := fun t ht ↦ by
    push_cast
    exact ⟨ht.1.le, by linarith [ht.2]⟩
  refine h.trans_le ((hper.setLIntegral_prod_le_natCast_mul_of_subset_Ico measurableSet_Ioo
    hsub).trans_eq ?_)
  norm_num

/-- **Integrals over far-out half-strips tend to zero.** If the integral of `f` over the
half-strip `(a, ∞) ×ℂ t` is finite, then its integral over `(R, ∞) ×ℂ t` tends to zero as
`R → ∞`. No measurability of `f` or `t` is assumed. -/
theorem tendsto_setLIntegral_reProdIm_Ioi_atTop {t : Set ℝ} {a : ℝ}
    (hf : ∫⁻ z in Ioi a ×ℂ t, f z ≠ ∞) :
    Tendsto (fun R ↦ ∫⁻ z in Ioi R ×ℂ t, f z) atTop (𝓝 0) := by
  -- Transport to `ℝ × ℝ`, where `s ×ℂ t` becomes `s ×ˢ t`, and apply the strip lemma there.
  simp_rw [setLIntegral_reProdIm_eq_setLIntegral_prod] at hf ⊢
  refine tendsto_setLIntegral_of_eventually_subset hf fun R ↦ ?_
  filter_upwards [eventually_ge_atTop (max a R)] with R' hR' p hp
  have h₁ : max a R < p.1 := hR'.trans_lt hp.1
  exact ⟨⟨(le_max_left _ _).trans_lt h₁, hp.2⟩,
    ((le_max_right _ _).trans h₁.le).trans (le_abs_self _)⟩

/-- The integral of `f` over a band `s ×ℂ t` is the integral of `(x, y) ↦ f(x + iy)` over
`ℝ × ℝ` against the product of the restrictions of Lebesgue measure to `s` and `t`. -/
theorem setLIntegral_reProdIm_eq_lintegral_prod (s t : Set ℝ) :
    ∫⁻ z in s ×ℂ t, f z =
      ∫⁻ p, f (p.1 + p.2 * I) ∂(volume.restrict s).prod (volume.restrict t) := by
  rw [setLIntegral_reProdIm_eq_setLIntegral_prod, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simp only [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

/-- **Tonelli on a band.** If `∫_s f(x + iy) dx ≤ C` for every `y ∈ t`, then the integral of `f`
over the band `s ×ℂ t` is at most `volume t * C`. No measurability of `f`, `s` or `t` is
assumed. -/
theorem setLIntegral_reProdIm_le {s t : Set ℝ} {C : ℝ≥0∞}
    (hC : ∀ y ∈ t, ∫⁻ x in s, f (x + y * I) ≤ C) :
    ∫⁻ z in s ×ℂ t, f z ≤ volume t * C := by
  -- Transport to `ℝ × ℝ`, integrate over `y` last, and bound each horizontal slice.
  rw [setLIntegral_reProdIm_eq_lintegral_prod, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  simp only [Prod.swap_prod_mk]
  calc ∫⁻ y in t, ∫⁻ x in s, f (x + y * I) ≤ ∫⁻ _ in t, C :=
        setLIntegral_mono_ae aemeasurable_const (.of_forall hC)
    _ = volume t * C := by rw [setLIntegral_const, mul_comm]

/-- **Tonelli on a band**, lower bound by horizontal slices: if `C ≤ ∫_s f(x + iy) dx` for every
`y ∈ t`, then `volume t * C` is at most the integral of a measurable `f` over `s ×ℂ t`. -/
theorem le_setLIntegral_reProdIm_of_le_horizontal (hf : Measurable f) {s t : Set ℝ} {C : ℝ≥0∞}
    (hC : ∀ y ∈ t, C ≤ ∫⁻ x in s, f (x + y * I)) :
    volume t * C ≤ ∫⁻ z in s ×ℂ t, f z := by
  have hF : Measurable fun p : ℝ × ℝ => f (p.1 + p.2 * I) := hf.comp (by fun_prop)
  rw [setLIntegral_reProdIm_eq_lintegral_prod, lintegral_prod_symm _ hF.aemeasurable, mul_comm,
    ← setLIntegral_const]
  exact setLIntegral_mono hF.lintegral_prod_left' hC

/-- **Tonelli on a band**, lower bound by vertical slices: if `C ≤ ∫_t f(x + iy) dy` for every
`x ∈ s`, then `volume s * C` is at most the integral of a measurable `f` over `s ×ℂ t`. -/
theorem le_setLIntegral_reProdIm_of_le_vertical (hf : Measurable f) {s t : Set ℝ} {C : ℝ≥0∞}
    (hC : ∀ x ∈ s, C ≤ ∫⁻ y in t, f (x + y * I)) :
    volume s * C ≤ ∫⁻ z in s ×ℂ t, f z := by
  have hF : Measurable fun p : ℝ × ℝ => f (p.1 + p.2 * I) := hf.comp (by fun_prop)
  rw [setLIntegral_reProdIm_eq_lintegral_prod, lintegral_prod _ hF.aemeasurable, mul_comm,
    ← setLIntegral_const]
  exact setLIntegral_mono hF.lintegral_prod_right' hC

end TauCeti
