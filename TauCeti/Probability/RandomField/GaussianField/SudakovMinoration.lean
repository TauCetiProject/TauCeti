/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import TauCeti.Probability.RandomField.MetricEntropy
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.SudakovMinoration

/-!
# Sudakov's minoration for Gaussian fields

For a centred Gaussian field `f : T → Ω → ℝ` with canonical pseudometric
`d(s, t) = (E (f s − f t)²)^{1/2}`, Sudakov's minoration bounds the metric entropy of `T` from
above by the expected suprema of the field: `ε H(ε)^{1/2} / 6 ≤ sup_F E max_F f` for every
`ε`, the supremum over finite nonempty `F ⊆ T`. In particular, if `T` cannot be covered by
finitely many `d`-balls of some radius `ε > 0`, the expected maxima over finite subsets of `T`
are unbounded.

## Main results

* `ProbabilityTheory.IsGaussianProcess.sudakov_minoration`: if `n` points of `T` are pairwise at
  canonical distance at least `ε`, the expected maximum of the field over them is at least
  `ε √(log n) / 6`.
* `ProbabilityTheory.IsGaussianProcess.card_le_of_integral_sup'_le` and
  `ProbabilityTheory.IsGaussianProcess.canonicalDist_le_of_integral_max_le`: if the expected
  maximum over a finite set is at most `S`, and its points are pairwise farther apart than
  `a > 0`, it has at most `exp ((6 S / a)²)` points; if the expected maximum over `{x, y}` is
  at most `S`, that is `E max(f x, f y) ≤ S`, then `d(x, y) ≤ 6 S / √(log 2)`.
* `ProbabilityTheory.IsGaussianProcess.sudakov_minoration_coveringNumber`: the covering form
  `ε H(ε)^{1/2} / 6 ≤ sup_F E max_F f`, with values in `ℝ≥0∞`, for every real `ε`.
* `TauCeti.sudakov_minoration_coveringNumber`: the same with an unspecified absolute constant.

The results on finite sets need mean zero only at the points of the set.

The proofs combine the finite-dimensional Sudakov minoration
`Matrix.PosSemidef.sudakov_minoration` with the fact that a covering number at least `n` yields
`n` points pairwise farther apart than the radius
(`TauCeti.exists_card_eq_of_le_canonicalCoveringNumber`).

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  Theorem 7.4.1 (Sudakov's minoration inequality).
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal

namespace ProbabilityTheory.IsGaussianProcess

open TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : T → Ω → ℝ}

/-- **Sudakov's minoration** for a Gaussian field: if the field has mean zero at the points of a
finite nonempty set `F ⊆ T`, and these are pairwise at canonical distance at least `ε`, the expected
maximum of the field over `F` is at least `ε √(log |F|) / 6`. -/
theorem sudakov_minoration (hf : IsGaussianProcess f P) {F : Finset T}
    (h0 : ∀ t ∈ F, P[f t] = 0) (hF : F.Nonempty) {ε : ℝ}
    (hsep : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ε ≤ canonicalDist f P s t) :
    ε * √(Real.log F.card) / 6 ≤ ∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P := by
  classical
  have := hf.isProbabilityMeasure
  have h2 : IsSecondOrderField f P :=
    isSecondOrderField_iff.2 fun t ↦ (hf.hasGaussianLaw_eval t).memLp_two
  have : Nonempty F := hF.to_subtype
  set S : Matrix F F ℝ := Matrix.of fun i j ↦ cov[f i, f j; P] with hS_def
  have hS : S.PosSemidef := posSemidef_covariance fun i : F ↦ h2.memLp i
  -- Apply the finite-dimensional minoration with the nonnegative separation `max ε 0`.
  have key := hS.sudakov_minoration (ε := max ε 0) fun i j hij ↦ by
    have hd := h2.canonicalDist_sq_of_integral_eq (s := (i : T)) (t := j)
      (by rw [h0 i i.property, h0 j j.property])
    have hle : max ε 0 ≤ canonicalDist f P i j :=
      max_le (hsep i i.property j j.property (Subtype.coe_injective.ne hij))
        (canonicalDist_nonneg ..)
    simpa [hS_def, ← hd] using pow_le_pow_left₀ (le_max_right ε 0) hle 2
  have hmean : (WithLp.toLp 2 fun i : F ↦ P[f i]) = 0 := by
    ext i
    simp [h0]
  have hmap := hf.map_toLp_eq_multivariateGaussian (Subtype.val : F → T)
  rw [hmean, ← hS_def] at hmap
  have hV : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : F ↦ f i ω) P :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hf.aemeasurable i)
  rw [← hmap, integral_map hV (Continuous.aestronglyMeasurable (by fun_prop))] at key
  have hsup (ω : Ω) := sup'_coe_sort hF fun t ↦ f t ω
  simp only [hsup, Fintype.card_coe] at key
  calc ε * √(Real.log F.card) / 6 ≤ max ε 0 * √(Real.log F.card) / 6 := by
        gcongr
        exact le_max_left ε 0
    _ ≤ _ := key

/-- Let a Gaussian field have mean zero at the points of a finite set `C`. If these points are
pairwise at canonical distance greater than `a > 0`, and the expected maximum over `C` is at most
`S`, then `C` has at most `exp ((6 S / a)²)` points. -/
theorem card_le_of_integral_sup'_le (hf : IsGaussianProcess f P) {C : Finset T}
    (h0 : ∀ t ∈ C, P[f t] = 0) {S a : ℝ} (ha : 0 < a)
    (hS : ∀ hC : C.Nonempty, ∫ ω, C.sup' hC (fun t ↦ f t ω) ∂P ≤ S)
    (hsep : ∀ s ∈ C, ∀ u ∈ C, s ≠ u → a < canonicalDist f P s u) :
    C.card ≤ ⌊Real.exp ((6 * S / a) ^ 2)⌋₊ := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  have h := (hf.sudakov_minoration h0 hC fun s hs u hu hsu ↦ (hsep s hs u hu hsu).le).trans
    (hS hC)
  have hsq : √(Real.log C.card) ≤ 6 * S / a := by
    rw [le_div_iff₀ ha]
    linarith
  refine Nat.le_floor ?_
  calc (C.card : ℝ) = Real.exp (Real.log C.card) :=
        (Real.exp_log (by exact_mod_cast hC.card_pos)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (Real.sqrt_le_iff.mp hsq).2

/-- For a Gaussian field with mean zero at `x` and `y`, and with `E max(f x, f y) ≤ S`, the
canonical distance `d(x, y)` is at most `6 S / √(log 2)`. -/
theorem canonicalDist_le_of_integral_max_le (hf : IsGaussianProcess f P)
    {S : ℝ} {x y : T} (hx : P[f x] = 0) (hy : P[f y] = 0)
    (hS : ∫ ω, max (f x ω) (f y ω) ∂P ≤ S) :
    canonicalDist f P x y ≤ 6 * S / √(Real.log 2) := by
  classical
  rcases eq_or_ne x y with rfl | hxy
  · rw [canonicalDist_self]
    simp only [max_self, hx] at hS
    positivity
  -- Sudakov's minoration for the two points `x` and `y`.
  have hS' : ∫ ω, ({x, y} : Finset T).sup' (insert_nonempty _ _) (fun t ↦ f t ω) ∂P ≤ S := by
    simpa only [sup'_insert (H := singleton_nonempty y), sup'_singleton] using hS
  have h2 := (hf.sudakov_minoration (F := {x, y}) (by simp [hx, hy]) (insert_nonempty _ _)
    (ε := canonicalDist f P x y) fun a ha b hb hab ↦ by
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact le_rfl
      · exact (canonicalDist_comm f P _ _).le
      · exact absurd rfl hab).trans hS'
  rw [card_pair hxy, Nat.cast_ofNat] at h2
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))]
  linarith

/-- **Sudakov's minoration in covering form** for a centred Gaussian field: with `N(ε)` the
covering number of `T` for the canonical pseudometric and `H(ε)^{1/2} = (log N(ε))^{1/2}`,
`ε H(ε)^{1/2} / 6` is at most the supremum of the expected maxima of the field over the finite
nonempty subsets of `T`, as an inequality in `ℝ≥0∞`. If `N(ε) = ⊤` for some `ε > 0`, the
supremum is `⊤`; for `ε ≤ 0` the left side is `0`. -/
theorem sudakov_minoration_coveringNumber (hf : IsGaussianProcess f P) (h0 : ∀ t, P[f t] = 0)
    (ε : ℝ) :
    ENNReal.ofReal (ε / 6) * sqrtEntropy f P ε ≤
      ⨆ (F : Finset T) (hF : F.Nonempty), ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    exact zero_le
  set M := ⨆ (F : Finset T) (hF : F.Nonempty),
    ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P)
  -- A covering number at least `n` gives `n` points pairwise farther apart than `ε`.
  have key (n : ℕ) (hn : (n : ℕ∞) ≤ canonicalCoveringNumber f P ε) :
      ENNReal.ofReal (ε / 6 * √(Real.log n)) ≤ M := by
    obtain ⟨F, rfl, hsep⟩ := exists_card_eq_of_le_canonicalCoveringNumber hε.le hn
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    refine le_iSup₂_of_le F hF (ENNReal.ofReal_le_ofReal ?_)
    calc ε / 6 * √(Real.log F.card) = ε * √(Real.log F.card) / 6 := by ring
      _ ≤ _ := hf.sudakov_minoration (fun t _ ↦ h0 t) hF fun s hs t ht hst ↦ (hsep s hs t ht hst).le
  by_cases hN : canonicalCoveringNumber f P ε = ⊤
  · rw [sqrtEntropy_eq_top_iff.mpr hN, ENNReal.mul_top (by simpa using hε)]
    refine (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).ge
    have htend : Tendsto (fun n : ℕ ↦ ε / 6 * √(Real.log n)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul_atTop (by positivity)
    obtain ⟨n, hn⟩ := (htend.eventually_ge_atTop (r : ℝ)).exists
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (ε / 6 * √(Real.log n)) := ENNReal.ofReal_le_ofReal hn
      _ ≤ M := key n (hN ▸ le_top)
  · rw [sqrtEntropy_of_ne_top hN, ← ENNReal.ofReal_mul (by positivity)]
    exact key _ (ENat.natCast_toNat hN).le

end ProbabilityTheory.IsGaussianProcess

namespace TauCeti

open ProbabilityTheory

/-- **Sudakov's minoration in covering form**: there is an absolute constant `c > 0` such that
`c ε H(ε)^{1/2}` is at most the supremum over finite nonempty `F ⊆ T` of the expected maximum
of `f` over `F`, for every centred Gaussian field `f` and every real `ε`. One may take
`c = 1 / 6` (`ProbabilityTheory.IsGaussianProcess.sudakov_minoration_coveringNumber`). -/
theorem sudakov_minoration_coveringNumber :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω T : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (f : T → Ω → ℝ), IsGaussianProcess f P → (∀ t, P[f t] = 0) → ∀ ε : ℝ,
        ENNReal.ofReal (c * ε) * sqrtEntropy f P ε ≤
          ⨆ (F : Finset T) (hF : F.Nonempty),
            ENNReal.ofReal (∫ ω, F.sup' hF (fun t ↦ f t ω) ∂P) :=
  ⟨1 / 6, by norm_num, fun _ _ _ _ _ hf h0 ε ↦ by
    simpa only [one_div_mul_eq_div] using hf.sudakov_minoration_coveringNumber h0 ε⟩

end TauCeti
