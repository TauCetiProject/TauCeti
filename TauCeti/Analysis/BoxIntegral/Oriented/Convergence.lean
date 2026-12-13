/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Lebesgue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence theorems for the Henstock–Kurzweil integral

The monotone and the dominated convergence theorems hold for the Henstock–Kurzweil integral on
a compact interval `[a, b]`, with gauge integrable functions in place of Lebesgue integrable ones
and with no absolute integrability anywhere.

* **Monotone convergence** (`TauCeti.BoxIntegral.hasHenstockIntervalIntegral_of_monotone`): if
  `fₙ` has integral `yₙ`, the sequence `fₙ x` is monotone and tends to `g x` for almost every
  `x ∈ [a, b]`, and `yₙ → L`, then `g` has integral `L`.
* **Dominated convergence** (`TauCeti.BoxIntegral.hasHenstockIntervalIntegral_of_dominated`): if
  `fₙ` has integral `yₙ`, `g ≤ fₙ ≤ h` almost everywhere on `[a, b]` for gauge integrable `g`
  and `h`, and `fₙ → φ` almost everywhere on `[a, b]`, then `φ` has an integral `L` and
  `yₙ → L`.

The proofs reduce to Lebesgue's theorems: `fₙ - f₀` (respectively `fₙ - g`) is gauge integrable
and almost everywhere nonnegative, hence Lebesgue integrable
(`TauCeti.BoxIntegral.HenstockIntervalIntegrable.integrableOn_Icc_of_ae_nonneg`), with the same
integral.

## References

* R. A. Gordon, *The Integrals of Lebesgue, Denjoy, Perron, and Henstock*, Graduate Studies in
  Mathematics 4, AMS, 1994, Theorems 9.22 and 9.24, pp. 152-153.
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti.BoxIntegral

variable {f g h φ : ℝ → ℝ} {a b y : ℝ}

/-- A function Lebesgue integrable on `[a, b]`, `a ≤ b`, has its Lebesgue integral on `[a, b]`
as Henstock–Kurzweil integral. -/
theorem _root_.MeasureTheory.IntegrableOn.hasHenstockIntervalIntegral_setIntegral_Icc
    (hab : a ≤ b) (hf : IntegrableOn f (Icc a b)) :
    HasHenstockIntervalIntegral f a b (∫ x in Icc a b, f x) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact (hf.mono_set (uIcc_of_le hab).subset).intervalIntegrable.hasHenstockIntervalIntegral

/-- For a function Lebesgue integrable on `[a, b]`, `a ≤ b`, the Henstock–Kurzweil integral is
the Lebesgue integral on `[a, b]`. -/
theorem HasHenstockIntervalIntegral.setIntegral_Icc_eq (hab : a ≤ b)
    (h : HasHenstockIntervalIntegral f a b y) (hf : IntegrableOn f (Icc a b)) :
    ∫ x in Icc a b, f x = y :=
  (h.unique (hf.hasHenstockIntervalIntegral_setIntegral_Icc hab)).symm

/-- **The monotone convergence theorem for the Henstock–Kurzweil integral** (Gordon,
Theorem 9.22, p. 152): if `fₙ` has integral `yₙ` on `[a, b]`, the sequence `fₙ x` is monotone
and tends to `g x` for almost every `x ∈ [a, b]`, and `yₙ → L`, then `g` has integral `L`. -/
theorem hasHenstockIntervalIntegral_of_monotone (hab : a ≤ b) {f : ℕ → ℝ → ℝ} {y : ℕ → ℝ}
    {L : ℝ} (hf : ∀ n, HasHenstockIntervalIntegral (f n) a b (y n))
    (hmono : ∀ᵐ x, x ∈ Icc a b → Monotone fun n ↦ f n x)
    (hlim : ∀ᵐ x, x ∈ Icc a b → Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hy : Tendsto y atTop (𝓝 L)) :
    HasHenstockIntervalIntegral g a b L := by
  rw [← ae_restrict_iff' measurableSet_Icc] at hmono hlim
  -- `dₙ = fₙ - f₀` is nonnegative, hence Lebesgue integrable with integral `yₙ - y₀`.
  have hd n : HasHenstockIntervalIntegral (fun x ↦ f n x - f 0 x) a b (y n - y 0) :=
    (hf n).sub (hf 0)
  have hd0 : ∀ n, ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ f n x - f 0 x := fun n ↦
    hmono.mono fun x hx ↦ sub_nonneg.2 (hx n.zero_le)
  have hdi n : IntegrableOn (fun x ↦ f n x - f 0 x) (Icc a b) :=
    (hd n).henstockIntervalIntegrable.integrableOn_Icc_of_ae_nonneg hab
      ((ae_restrict_iff' measurableSet_Icc).1 (hd0 n))
  have hdv n : ∫ x in Icc a b, (f n x - f 0 x) = y n - y 0 :=
    (hd n).setIntegral_Icc_eq hab (hdi n)
  have hD : ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun n ↦ f n x - f 0 x) atTop (𝓝 (g x - f 0 x)) :=
    hlim.mono fun x hx ↦ hx.sub_const _
  -- The limit `g - f₀` is Lebesgue integrable, by Fatou's lemma.
  have hlint : Tendsto (fun n ↦ ∫⁻ x in Icc a b, ‖f n x - f 0 x‖ₑ) atTop
      (𝓝 (ENNReal.ofReal (L - y 0))) := by
    have : ∀ n, ∫⁻ x in Icc a b, ‖f n x - f 0 x‖ₑ = ENNReal.ofReal (y n - y 0) := fun n ↦ by
      rw [← hdv n, ofReal_integral_eq_lintegral_ofReal (hdi n) (hd0 n)]
      exact lintegral_congr_ae ((hd0 n).mono fun x hx ↦ Real.eNorm_of_nonneg hx)
    simp only [this]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hy.sub_const _)
  have hgi : IntegrableOn (fun x ↦ g x - f 0 x) (Icc a b) :=
    integrable_of_tendsto hD (fun n ↦ (hdi n).aestronglyMeasurable)
      (by rw [hlint.liminf_eq]; exact ENNReal.ofReal_ne_top)
  have hgv : ∫ x in Icc a b, (g x - f 0 x) = L - y 0 := by
    refine tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hdi hgi ?_ hD) ?_
    · exact hmono.mono fun x hx n m hnm ↦ sub_le_sub_right (hx hnm) _
    · simpa only [hdv] using hy.sub_const (y 0)
  have := ((hgi.hasHenstockIntervalIntegral_setIntegral_Icc hab).add (hf 0))
  rw [hgv, sub_add_cancel] at this
  exact this.congr fun x _ ↦ sub_add_cancel (g x) (f 0 x)

/-- **The dominated convergence theorem for the Henstock–Kurzweil integral** (Gordon,
Theorem 9.24, p. 153): if `fₙ` has integral `yₙ` on `[a, b]`, `g ≤ fₙ ≤ h` almost everywhere on
`[a, b]` for gauge integrable `g` and `h`, and `fₙ → φ` almost everywhere on `[a, b]`, then `φ`
has an integral `L` on `[a, b]` and `yₙ → L`. -/
theorem hasHenstockIntervalIntegral_of_dominated (hab : a ≤ b) {f : ℕ → ℝ → ℝ} {y : ℕ → ℝ}
    (hf : ∀ n, HasHenstockIntervalIntegral (f n) a b (y n))
    (hg : HenstockIntervalIntegrable g a b) (hh : HenstockIntervalIntegrable h a b)
    (hbound : ∀ n, ∀ᵐ x, x ∈ Icc a b → g x ≤ f n x ∧ f n x ≤ h x)
    (hlim : ∀ᵐ x, x ∈ Icc a b → Tendsto (fun n ↦ f n x) atTop (𝓝 (φ x))) :
    ∃ L, HasHenstockIntervalIntegral φ a b L ∧ Tendsto y atTop (𝓝 L) := by
  obtain ⟨z, hz⟩ := henstockIntervalIntegrable_iff.1 hg
  obtain ⟨w, hw⟩ := henstockIntervalIntegrable_iff.1 hh
  have hbound' n := (ae_restrict_iff' measurableSet_Icc).2 (hbound n)
  rw [← ae_restrict_iff' measurableSet_Icc] at hlim
  -- `fₙ - g` lies between `0` and `h - g`, which are Lebesgue integrable.
  have hB : IntegrableOn (fun x ↦ h x - g x) (Icc a b) :=
    (hw.sub hz).henstockIntervalIntegrable.integrableOn_Icc_of_ae_nonneg hab
      ((hbound 0).mono fun x hx hxI ↦ sub_nonneg.2 ((hx hxI).1.trans (hx hxI).2))
  have hd n : HasHenstockIntervalIntegral (fun x ↦ f n x - g x) a b (y n - z) := (hf n).sub hz
  have hdi n : IntegrableOn (fun x ↦ f n x - g x) (Icc a b) :=
    (hd n).henstockIntervalIntegrable.integrableOn_Icc_of_ae_nonneg hab
      ((hbound n).mono fun x hx hxI ↦ sub_nonneg.2 (hx hxI).1)
  have hdb n : ∀ᵐ x ∂volume.restrict (Icc a b), ‖f n x - g x‖ ≤ h x - g x :=
    (hbound' n).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.2 hx.1)]
      exact sub_le_sub_right hx.2 _
  have hD : ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun n ↦ f n x - g x) atTop (𝓝 (φ x - g x)) :=
    hlim.mono fun x hx ↦ hx.sub_const _
  -- The limit `φ - g` is dominated by `h - g`, hence Lebesgue integrable.
  have hφi : IntegrableOn (fun x ↦ φ x - g x) (Icc a b) := by
    refine hB.mono' (aestronglyMeasurable_of_tendsto_ae _
      (fun n ↦ (hdi n).aestronglyMeasurable) hD) ?_
    filter_upwards [hD, ae_all_iff.2 hdb] with x hx hxb
    exact le_of_tendsto' hx.norm hxb
  have hφ := (hφi.hasHenstockIntervalIntegral_setIntegral_Icc hab).add hz
  refine ⟨_, hφ.congr fun x _ ↦ sub_add_cancel (φ x) (g x), ?_⟩
  have := ((tendsto_integral_of_dominated_convergence _ (fun n ↦ (hdi n).aestronglyMeasurable)
    hB hdb hD).add_const z)
  simpa only [(hd _).setIntegral_Icc_eq hab (hdi _), sub_add_cancel] using this

end TauCeti.BoxIntegral
