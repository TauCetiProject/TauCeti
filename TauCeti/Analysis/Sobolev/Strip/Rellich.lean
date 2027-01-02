/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.Strip.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Rellich's theorem on the strip

Let `V` be a finite-dimensional real normed space, `1 ≤ p < ∞`, and `S` a space of `C¹` sections
`ξ : ℝ × ℝ → V` over the strip `ℝ × [0, 1]` with jets in `Lᵖ`. Let `W^{1,p}` be the closure
`TauCeti.StripSobolev.jetClosure p S` of these jets. This file proves that the value of an element
of `W^{1,p}` on a compact piece `[-T, T] × [0, 1]` depends compactly on it: the restriction
`TauCeti.StripSobolev.restrictValue p T`, composed with the inclusion of `W^{1,p}` into `Lᵖ` jets,
is a compact operator to `Lᵖ([-T, T] × [0, 1], V)`
(`TauCeti.StripSobolev.isCompactOperator_restrictValue_comp_subtypeL`). It applies to the sections
with boundary values in two subspaces of `V` (`TauCeti.StripSobolev.W1p`) and to the sections of
period one in `t`, which are the sections over the cylinder (`TauCeti.CylinderSobolev.W1p`). This is
the compactness behind Peetre's argument for operators `∂s + J ∂t + S` on strips with Lagrangian
boundary conditions and on cylinders: a semi-Fredholm estimate with a compact error term on
`[-T, T] × [0, 1]` gives a finite-dimensional kernel and a closed range. It also makes zeroth-order
operators whose coefficients vanish at the ends of the strip compact.

The strip has a boundary, so a section cannot be cut off near `[-T, T] × [0, 1]` inside the strip.
The proof instead cuts it off near the smaller piece
`[-T, T] × [δ, 1 - δ]`, inside the open strip, and controls the remaining layers
`[-T, T] × ([0, δ) ∪ (1 - δ, 1])` along the boundary separately.

* **Interior.** A smooth cutoff `χ` equal to `1` on `[-T, T] × [δ, 1 - δ]` and supported in a
  bounded subset of the open strip turns a section `ξ ∈ S` into a `C¹` function `χ ξ` on the
  plane, supported in a fixed bounded set, whose value and derivative are bounded in `Lᵖ(ℝ²)` by
  the `W^{1,p}` norm of `ξ` on the strip (`TauCeti.eLpNorm_fderiv_smul_le_of_tsupport_subset`).
  These form a totally bounded family by the Fréchet–Kolmogorov criterion, in the form
  `TauCeti.totallyBounded_setOf_ae_eq_smul`.
* **Boundary layers.** On every segment `{s} × [0, 1]` the norm of `ξ` is at most
  `∫₀¹ (‖ξ‖ + ‖∂t ξ‖)`, by the fundamental theorem of calculus, and Hölder's inequality bounds its
  `p`-th power by the integral of the `p`-th power of the jet. Integrating over `s` and over a set
  `L ⊆ [0, 1]` of times bounds `∫_{ℝ × L} ‖ξ‖ᵖ` by `2ᵖ |L|` times the `p`-th power of the `W^{1,p}`
  norm of `ξ`, which is small when `L` is the union of the two layers of width `δ`.

Hence the restricted values of the jets of norm less than `1` lie within any `ε > 0` of a totally
bounded set, and these jets are dense in `W^{1,p}`, so the restricted value is compact
(`isCompactOperator_of_denseRange_of_forall_exists_dist_le`). No boundary condition or periodicity
is used, which is why `S` is arbitrary.

## Main results

* `TauCeti.StripSobolev.isCompactOperator_restrictValue_comp_subtypeL`: **Rellich's theorem on the
  strip.**

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B,
  on Sobolev spaces, Rellich's theorem and the semi-Fredholm estimate.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 9.16 (Rellich–Kondrachov) and Theorem 4.26 (Fréchet–Kolmogorov).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The boundary layers -/

/-- On a segment `{s} × [0, 1]` the norm of a `C¹` map is at most twice the integral of the norm of
its jet over the segment. -/
private theorem enorm_apply_le_two_mul_lintegral {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖ξ (s, t)‖ₑ ≤ 2 * ∫⁻ u in Icc (0 : ℝ) 1, ‖jet ξ (s, u)‖ₑ := by
  set K := ∫⁻ u in Icc (0 : ℝ) 1, ‖jet ξ (s, u)‖ₑ
  have hv : ContDiff ℝ 1 fun t ↦ ξ (s, t) := hξ.comp (contDiff_const.prodMk contDiff_id)
  have hderiv (t : ℝ) : deriv (fun t ↦ ξ (s, t)) t = fderiv ℝ ξ (s, t) (0, 1) :=
    (hasDerivAt_slice_right ((hξ.differentiable one_ne_zero) (s, t))).deriv
  -- Two values on the segment differ by at most the integral of the jet.
  have hinc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
      ‖ξ (s, b) - ξ (s, a)‖ₑ ≤ K := by
    refine (eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hv.contDiffOn hab).trans
      ((lintegral_mono_set (Icc_subset_Icc ha.1 hb.2)).trans (lintegral_mono fun u ↦ ?_))
    simp only [hderiv]
    exact eNorm_le_iff_norm_le.2 (norm_fderiv_zero_one_le_norm_jet ξ (s, u))
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, ‖ξ (s, t)‖ₑ ≤ ‖jet ξ (s, u)‖ₑ + K := fun u hu ↦ by
    have h : ‖ξ (s, t) - ξ (s, u)‖ₑ ≤ K := by
      rcases le_total u t with h | h
      · exact hinc hu ht h
      · rw [← eNorm_neg, neg_sub]
        exact hinc ht hu h
    calc ‖ξ (s, t)‖ₑ = ‖ξ (s, u) + (ξ (s, t) - ξ (s, u))‖ₑ := by rw [add_sub_cancel]
      _ ≤ _ := (eNorm_add_le _ _).trans
        (add_le_add (eNorm_le_iff_norm_le.2 (norm_le_norm_jet ξ (s, u))) h)
  calc ‖ξ (s, t)‖ₑ = ∫⁻ _ in Icc (0 : ℝ) 1, ‖ξ (s, t)‖ₑ := by simp
    _ ≤ ∫⁻ u in Icc (0 : ℝ) 1, (‖jet ξ (s, u)‖ₑ + K) := setLIntegral_mono' measurableSet_Icc hle
    _ = 2 * K := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      simp [two_mul, K]

/-- **The boundary-layer estimate.** For a `C¹` map `ξ`, a measurable set `L ⊆ [0, 1]` of times and
`r ≥ 1`, `∫_{ℝ × L} ‖ξ‖^r ≤ 2^r |L| ∫_{ℝ × [0, 1]} ‖jet ξ‖^r`. -/
private theorem lintegral_enorm_rpow_le {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) {L : Set ℝ}
    (hL : MeasurableSet L) (hL₁ : L ⊆ Icc 0 1) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ z in univ ×ˢ L, ‖ξ z‖ₑ ^ r ≤
      2 ^ r * volume L * ∫⁻ z, ‖jet ξ z‖ₑ ^ r ∂stripMeasure := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hjm : Measurable fun z ↦ ‖jet ξ z‖ₑ ^ r := (continuous_jet hξ).eNorm.measurable.pow_const r
  have hm : Measurable fun z ↦ ‖ξ z‖ₑ ^ r := hξ.continuous.eNorm.measurable.pow_const r
  have hrestrict : (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ L) =
      (volume : Measure ℝ).prod (volume.restrict L) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  -- On each segment `{s} × [0, 1]`, the power of the norm is bounded by the integral of the power
  -- of the jet there, by Hölder's inequality.
  have hbound (s t : ℝ) (ht : t ∈ L) :
      ‖ξ (s, t)‖ₑ ^ r ≤ 2 ^ r * ∫⁻ u in Icc (0 : ℝ) 1, ‖jet ξ (s, u)‖ₑ ^ r :=
    calc ‖ξ (s, t)‖ₑ ^ r ≤ (2 * ∫⁻ u in Icc (0 : ℝ) 1, ‖jet ξ (s, u)‖ₑ) ^ r := by
          gcongr
          exact enorm_apply_le_two_mul_lintegral hξ s (hL₁ ht)
      _ ≤ _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀]
          gcongr
          simpa using rpow_lintegral_le_measure_univ_rpow_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
            (u := fun u ↦ ‖jet ξ (s, u)‖ₑ) hr
  calc ∫⁻ z in univ ×ˢ L, ‖ξ z‖ₑ ^ r
      = ∫⁻ s, ∫⁻ t in L, ‖ξ (s, t)‖ₑ ^ r := by
        rw [hrestrict, lintegral_prod _ hm.aemeasurable]
    _ ≤ ∫⁻ s, ∫⁻ _ in L, 2 ^ r * ∫⁻ u in Icc (0 : ℝ) 1, ‖jet ξ (s, u)‖ₑ ^ r :=
        lintegral_mono fun s ↦ setLIntegral_mono' hL (hbound s)
    _ = 2 ^ r * volume L * ∫⁻ z, ‖jet ξ z‖ₑ ^ r ∂stripMeasure := by
        simp only [setLIntegral_const]
        rw [lintegral_mul_const _ (hjm.lintegral_prod_right'.const_mul _),
          lintegral_const_mul _ hjm.lintegral_prod_right', stripMeasure_eq_prod,
          lintegral_prod _ hjm.aemeasurable]
        ring

/-! ### The interior cutoff -/

/-- A smooth cutoff on `ℝ × ℝ`, equal to `1` on `[-T, T] × [δ, 1 - δ]` and supported in a bounded
subset of the open strip, multiplies `C¹` maps into `C¹` maps whose value and derivative are
bounded in `Lᵖ(ℝ × ℝ)` by the jet on the strip. -/
private theorem exists_cutoff (p : ℝ≥0∞) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ (χ : ℝ × ℝ → ℝ) (A : ℝ),
    (∀ z ∈ Icc (-T) T ×ˢ Icc δ (1 - δ), χ z = 1) ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ Continuous χ ∧
    (∀ z, χ z ≠ 0 → z ∈ Icc (-(|T| + 1)) (|T| + 1) ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 1 ξ → ContDiff ℝ 1 (fun z ↦ χ z • ξ z) ∧
      eLpNorm (fun z ↦ χ z • ξ z) p volume ≤ eLpNorm (jet ξ) p stripMeasure ∧
      eLpNorm (fderiv ℝ (fun z ↦ χ z • ξ z)) p volume ≤
        ENNReal.ofReal A * eLpNorm (jet ξ) p stripMeasure := by
  set U : Set (ℝ × ℝ) := Ioo (-(|T| + 1)) (|T| + 1) ×ˢ Ioo 0 1
  have hKU : Icc (-T) T ×ˢ Icc δ (1 - δ) ⊆ U :=
    prod_mono (Icc_subset_Ioo (by linarith [le_abs_self T]) (by linarith [le_abs_self T]))
      (Icc_subset_Ioo (by linarith) (by linarith))
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχU⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_contDiff_cutoff_eventuallyEq_one
      (isOpen_Ioo.prod isOpen_Ioo) hKU
  have hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦ hχr (mem_range_self z)
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖fderiv ℝ χ z‖ ≤ C :=
    (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
  have hχP : tsupport χ ⊆ univ ×ˢ Icc 0 1 :=
    hχU.trans (prod_mono (subset_univ _) Ioo_subset_Icc_self)
  refine ⟨χ, C + 2, fun z hz ↦ (hχ1 z hz).self_of_nhds, hχ01, hχ.continuous,
    fun z hz ↦ prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hχU (subset_tsupport χ hz)),
    fun ξ hξ ↦ ⟨(hχ.of_le (by simp)).smul hξ, ?_,
      eLpNorm_fderiv_smul_le_of_tsupport_subset (hχ.of_le (by simp))
        (fun z ↦ abs_le.2 ⟨by linarith [(hχ01 z).1], (hχ01 z).2⟩) hC
        (MeasurableSet.univ.prod measurableSet_Icc) hχP hξ (norm_le_norm_jet ξ)
        (norm_fderiv_le_two_mul_norm_jet ξ) p⟩⟩
  have hf : Continuous fun z ↦ χ z • ξ z := hχ.continuous.smul hξ.continuous
  have hsub : Function.support (fun z ↦ χ z • ξ z) ⊆ univ ×ˢ Icc 0 1 := fun z hz ↦
    hχP (subset_tsupport χ (left_ne_zero_of_smul hz))
  rw [← eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hsub]
  refine eLpNorm_mono hf.aestronglyMeasurable fun z ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 z).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 z).2).trans (norm_le_norm_jet ξ z)

/-! ### Rellich's theorem -/

/-- **Cutting off away from the boundary.** If `χ` takes values in `[0, 1]` and equals `1` on
`[-T, T] × [δ, 1 - δ]`, then on `[-T, T] × [0, 1]` the map `ξ - χ ξ` lives on the two boundary
layers of width `δ`, so the `p`-th power of its `Lᵖ` norm is at most `2 ^ p * (2 δ)` times that of
the `W^{1,p}` norm. -/
private theorem eLpNorm_sub_smul_rpow_le {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp : p ≠ ∞) {χ : ℝ × ℝ → ℝ}
    {T δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hχ1 : ∀ z ∈ Icc (-T) T ×ˢ Icc δ (1 - δ), χ z = 1) (hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ : Continuous χ) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) :
    eLpNorm (fun z ↦ ξ z - χ z • ξ z) p (stripMeasure.restrict (Icc (-T) T ×ˢ Icc 0 1)) ^
        p.toReal ≤
      2 ^ p.toReal * ENNReal.ofReal (2 * δ) * eLpNorm (jet ξ) p stripMeasure ^ p.toReal := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp₁
  set L : Set ℝ := Ico 0 δ ∪ Ioc (1 - δ) 1
  have hL : MeasurableSet L := measurableSet_Ico.union measurableSet_Ioc
  have hL₁ : L ⊆ Icc 0 1 := union_subset (fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
  have hξp : eLpNorm ξ p (volume.restrict (univ ×ˢ L)) ^ p.toReal =
      ∫⁻ z in univ ×ˢ L, ‖ξ z‖ₑ ^ p.toReal :=
    (lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hp hξ.continuous.aestronglyMeasurable).symm
  have hjp : eLpNorm (jet ξ) p stripMeasure ^ p.toReal =
      ∫⁻ z, ‖jet ξ z‖ₑ ^ p.toReal ∂stripMeasure :=
    (lintegral_rpow_enorm_eq_eLpNorm_rpow hp₀ hp (continuous_jet hξ).aestronglyMeasurable).symm
  -- Off the boundary layers `χ = 1`, and on them `‖ξ - χ ξ‖ ≤ ‖ξ‖`.
  have hlayer : eLpNorm (fun z ↦ ξ z - χ z • ξ z) p (stripMeasure.restrict (Icc (-T) T ×ˢ Icc 0 1))
      ≤ eLpNorm ξ p (volume.restrict (univ ×ˢ L)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (MeasurableSet.univ.prod hL).nullMeasurableSet]
    refine (eLpNorm_mono_ae (hξ.continuous.sub (hχ.smul hξ.continuous)).aestronglyMeasurable
      ?_).trans (eLpNorm_mono_measure _ (Measure.restrict_le_self.trans Measure.restrict_le_self))
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    simp only [Pi.sub_apply, Pi.smul_apply']
    by_cases hzL : z.2 ∈ L
    · rw [indicator_of_mem (mk_mem_prod (mem_univ z.1) hzL : (z.1, z.2) ∈ univ ×ˢ L)]
      calc ‖ξ z - χ z • ξ z‖ = |1 - χ z| * ‖ξ z‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]
        _ ≤ 1 * ‖ξ z‖ := by
            gcongr
            rw [abs_le]
            constructor <;> linarith [hχ01 z]
        _ = _ := one_mul _
    · have hz' : z ∈ Icc (-T) T ×ˢ Icc δ (1 - δ) :=
        ⟨hz.1, not_lt.1 fun h ↦ hzL (Or.inl ⟨hz.2.1, h⟩), not_lt.1 fun h ↦ hzL (Or.inr ⟨h, hz.2.2⟩)⟩
      rw [hχ1 z hz', one_smul, sub_self, norm_zero]
      exact norm_nonneg _
  have hvol : volume L ≤ ENNReal.ofReal (2 * δ) := by
    calc volume L ≤ volume (Ico (0 : ℝ) δ) + volume (Ioc (1 - δ) 1) := measure_union_le _ _
      _ = ENNReal.ofReal (2 * δ) := by
          rw [Real.volume_Ico, Real.volume_Ioc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring
  calc _ ≤ eLpNorm ξ p (volume.restrict (univ ×ˢ L)) ^ p.toReal := by gcongr
    _ = ∫⁻ z in univ ×ˢ L, ‖ξ z‖ₑ ^ p.toReal := hξp
    _ ≤ 2 ^ p.toReal * volume L * ∫⁻ z, ‖jet ξ z‖ₑ ^ p.toReal ∂stripMeasure :=
        lintegral_enorm_rpow_le hξ hL hL₁ hr
    _ ≤ _ := by
        rw [hjp]
        gcongr

/-- On `[-T, T] × [0, 1]`, the restricted value of a section in `S` differs from the restriction of
its cut-off by `ξ - χ ξ`. -/
private theorem restrictValue_sub_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] {T : ℝ} {χ : ℝ × ℝ → ℝ} (ξ : S)
    (hmem : MemLp (fun z ↦ χ z • (ξ : ℝ × ℝ → V) z) p volume) :
    (restrictValue p T (jetLp p S ξ) -
      (LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p (Icc (-T) T ×ˢ Icc 0 1)).comp
        (LpToLpRestrictCLM (ℝ × ℝ) V ℝ volume p (univ ×ˢ Icc 0 1)) (hmem.toLp _) : Lp V p _)
      =ᵐ[stripMeasure.restrict (Icc (-T) T ×ˢ Icc 0 1)]
      fun z ↦ (ξ : ℝ × ℝ → V) z - χ z • (ξ : ℝ × ℝ → V) z := by
  set rect : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc 0 1
  have h₂ : (jetLp p S ξ : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure.restrict rect]
      jet (ξ : ℝ × ℝ → V) := ae_restrict_of_ae (coeFn_jetLp p ξ)
  have h₃ : (LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p rect).comp
      (LpToLpRestrictCLM (ℝ × ℝ) V ℝ volume p (univ ×ˢ Icc 0 1)) (hmem.toLp _)
        =ᵐ[stripMeasure.restrict rect] hmem.toLp _ :=
    (LpToLpRestrictCLM_coeFn ℝ _ _).trans (ae_restrict_of_ae (LpToLpRestrictCLM_coeFn ℝ _ _))
  have h₄ : (hmem.toLp _ : ℝ × ℝ → V) =ᵐ[stripMeasure.restrict rect]
      fun z ↦ χ z • (ξ : ℝ × ℝ → V) z :=
    ae_restrict_of_ae (ae_restrict_of_ae hmem.coeFn_toLp)
  filter_upwards [Lp.coeFn_sub (restrictValue p T (jetLp p S ξ))
      ((LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p rect).comp
        (LpToLpRestrictCLM (ℝ × ℝ) V ℝ volume p (univ ×ˢ Icc 0 1)) (hmem.toLp _)),
      coeFn_restrictValue p T (jetLp p S ξ), h₂, h₃, h₄]
    with z h₀ h₁ h₂ h₃ h₄
  rw [h₀, Pi.sub_apply, h₁, h₂, h₃, h₄, jet_apply]

/-- **Rellich's theorem on the strip.** Let `1 ≤ p < ∞` and let `S` be a space of `C¹` sections over
the strip with jets in `Lᵖ`, such as the sections with boundary values in two subspaces or the
sections of period one in `t`. The value on the compact piece `[-T, T] × [0, 1]` is a compact
operator from the closure `jetClosure p S` of the jets to `Lᵖ`. -/
theorem isCompactOperator_restrictValue_comp_subtypeL [FiniteDimensional ℝ V] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] (hS : ∀ ξ ∈ S, ContDiff ℝ 1 ξ)
    (hp : p ≠ ∞) (T : ℝ) :
    IsCompactOperator ((restrictValue p T).comp (jetClosure p S).subtypeL) := by
  have hp₁ : 1 ≤ p := Fact.out
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  refine isCompactOperator_of_denseRange_of_forall_exists_dist_le _
    (denseRange_toJetClosure p S) fun ε hε ↦ ?_
  -- Cut off with boundary layers of width `δ`, so that the layers contribute at most `ε`.
  set δ : ℝ := min (ε ^ p.toReal / (2 * 2 ^ p.toReal)) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  obtain ⟨χ, A, hχ1, hχ01, hχc, hχB, hest⟩ := exists_cutoff (V := V) p T hδ
  -- Restriction from `Lᵖ(ℝ × ℝ)` to `Lᵖ([-T, T] × [0, 1])`.
  let Res : Lp V p (volume : Measure (ℝ × ℝ)) →L[ℝ]
      Lp V p (stripMeasure.restrict (Icc (-T) T ×ˢ Icc 0 1)) :=
    (LpToLpRestrictCLM (ℝ × ℝ) V ℝ stripMeasure p (Icc (-T) T ×ˢ Icc 0 1)).comp
      (LpToLpRestrictCLM (ℝ × ℝ) V ℝ volume p (univ ×ˢ Icc 0 1))
  refine ⟨_, (totallyBounded_setOf_ae_eq_smul hp
    ((isBounded_Icc (-(|T| + 1)) (|T| + 1)).prod (isBounded_Icc (0 : ℝ) 1)) hχB
    ENNReal.ofReal_ne_top hest).image Res.uniformContinuous, fun ξ hξ ↦ ?_⟩
  have hc : ContDiff ℝ 1 (ξ : ℝ × ℝ → V) := hS ξ ξ.property
  have hξ1 : eLpNorm (jet (ξ : ℝ × ℝ → V)) p stripMeasure ≤ 1 := by
    have h : ‖toJetClosure p S ξ‖ ≤ 1 := hξ.le
    rw [norm_toJetClosure] at h
    simpa using
      (ENNReal.le_ofReal_iff_toReal_le (HasLpJets.memLp_jet _ ξ.property).eLpNorm_ne_top
        zero_le_one).2 h
  have hmem : MemLp (fun z ↦ χ z • (ξ : ℝ × ℝ → V) z) p volume :=
    (memLp_iff_eLpNorm_of_ne_zero hp₀).2 <|
      (hest _ hc).2.1.trans_lt (hξ1.trans_lt ENNReal.one_lt_top)
  refine ⟨_, ⟨hmem.toLp _, ⟨ξ, hc, hξ1, hmem.coeFn_toLp⟩, rfl⟩, ?_⟩
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, coe_toJetClosure]
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae (restrictValue_sub_ae_eq ξ hmem)]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ((ENNReal.rpow_le_rpow_iff hr).1 ?_)
  calc _ ≤ 2 ^ p.toReal * ENNReal.ofReal (2 * δ) *
        eLpNorm (jet (ξ : ℝ × ℝ → V)) p stripMeasure ^ p.toReal :=
        eLpNorm_sub_smul_rpow_le hp₁ hp hδ (min_le_right _ _) hχ1 hχ01 hχc hc
    _ ≤ 2 ^ p.toReal * ENNReal.ofReal (2 * δ) * 1 := by
        gcongr
        exact ENNReal.rpow_le_one hξ1 hr.le
    _ ≤ ENNReal.ofReal ε ^ p.toReal := by
        rw [mul_one, ENNReal.ofReal_rpow_of_pos hε, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ENNReal.ofReal_rpow_of_pos two_pos, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h : δ * (2 * 2 ^ p.toReal) ≤ ε ^ p.toReal :=
          (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
        linarith

end TauCeti.StripSobolev
