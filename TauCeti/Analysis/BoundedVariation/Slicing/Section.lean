/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Slicing.ReducedBoundary
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.BoundedVariation.GaussGreen
import TauCeti.Analysis.BoundedVariation.HausdorffMeasure
import TauCeti.Analysis.BoundedVariation.OneDimensional.ReducedBoundary
import TauCeti.Analysis.BoundedVariation.Slicing.Basic
import TauCeti.MeasureTheory.Function.Coarea.LineSection
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The reduced boundary of a line section

Let `E` be a real inner product space of dimension `n ≥ 2`, `s ⊆ E` a Lebesgue-measurable set of
finite volume and finite perimeter, and `e` a unit vector. For `y` in the hyperplane `(ℝ ∙ e)ᗮ`
write `s_y = {t | y + t • e ∈ s}` for the line section of `s`. This file proves the slicing
theorem for the reduced boundary: for almost every `y`,

`∂*(s_y) = {t | y + t • e ∈ ∂*s}`,

and at each of these points the outer normal of the section is the sign of `⟪ν_s, e⟫`
(`TauCeti.ae_reducedBoundary_lineSection_eq`, `TauCeti.ae_outerNormal_lineSection_eq_sign`).
Together with `TauCeti.ae_perimeter_lineSection_lt_top` (almost every section has finite
perimeter) and `TauCeti.ae_inner_outerNormal_add_smul_ne_zero` (almost every line meets `∂*s`
transversally), this is Vol'pert's theorem on sections of sets of finite perimeter by lines.

## Strategy

Two signed identities are compared. On the line, the Gauss–Green formula reads
`∫_{s_y} β' = ∑_{t ∈ ∂*(s_y)} β t ν_{s_y} t`
(`TauCeti.Real.integral_deriv_mul_indicator_eq_finsum`).
In `E`, the Gauss–Green formula for the field `ψ e` with `ψ (y + t • e) = α y β t`, Fubini's
theorem in orthogonal line coordinates and the real-valued area formula for the projection of `∂*s`
onto `(ℝ ∙ e)ᗮ` (`TauCeti.setIntegral_abs_inner_outerNormal_mul_eq_integral_finsum`) give
`∫ α y (∫_{s_y} β') dy = ∫ α y ∑_{t : y + t • e ∈ ∂*s} β t sign ⟪ν_s, e⟫ dy` for every smooth
compactly supported `α`. Hence the two finite signed sums of point masses agree for almost every
`y`, tested against countably many bump functions `β`, and both have nonzero weights at each of
their points.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, §18.3 (slicing sets of finite perimeter by lines).
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, §3.11 (slicing of functions of bounded variation).
* F. Cagnetti, M. Colombo, G. De Philippis, F. Maggi, *Rigidity of equality cases in Steiner's
  perimeter inequality*, Anal. PDE **7** (2014), Theorem C in §4.4.
-/

public section

open MeasureTheory Set Module TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {s : Set E}

/-- A finite sum of reals is the difference of the real parts of the sums of its positive and
negative parts in `ℝ≥0∞`. -/
private theorem finsum_mem_eq_toReal_tsum_sub {T : Set ℝ} (hT : T.Finite) (h : ℝ → ℝ) :
    ∑ᶠ t ∈ T, h t = (∑' t : T, ENNReal.ofReal (h t)).toReal -
      (∑' t : T, ENNReal.ofReal (-h t)).toReal := by
  have := hT.fintype
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, tsum_fintype, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

/-- The real-valued area formula for the projection of the reduced boundary, together with the
integrability of its right side. -/
private theorem integrable_finsum_and_setIntegral_eq (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) {g : E → ℝ}
    (hg : AEStronglyMeasurable g (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)))
    (hgi : Integrable (fun x ↦ |⟪outerNormal volume Ω s x, e⟫| * g x)
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    Integrable (fun y : (ℝ ∙ e)ᗮ ↦
        ∑ᶠ t ∈ {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}, g ((y : E) + t • e)) ∧
      ∫ x in reducedBoundary volume Ω s, |⟪outerNormal volume Ω s x, e⟫| * g x
          ∂μHE[finrank ℝ E - 1] =
        ∫ y : (ℝ ∙ e)ᗮ,
          ∑ᶠ t ∈ {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}, g ((y : E) + t • e) := by
  have he0 : e ≠ 0 := ne_zero_of_norm_ne_zero (he ▸ one_ne_zero)
  have hgp := hg.aemeasurable.ennreal_ofReal
  have hgm : AEMeasurable (fun x ↦ ENNReal.ofReal (-g x))
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) :=
    hg.aemeasurable.neg.ennreal_ofReal
  have hA := setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum hn hP he hgp
  have hB := setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum hn hP he hgm
  simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)] at hA
  simp_rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_neg] at hB
  have hAm := aemeasurable_tsum_lineSection_reducedBoundary hP he0 hgp
  have hBm := aemeasurable_tsum_lineSection_reducedBoundary hP he0 hgm
  have hAf := hA ▸ hgi.lintegral_lt_top.ne
  have hBf := hB ▸ hgi.neg.lintegral_lt_top.ne
  have hAi := integrable_toReal_of_lintegral_ne_top hAm hAf
  have hBi := integrable_toReal_of_lintegral_ne_top hBm hBf
  have hL : ∀ᵐ y : (ℝ ∙ e)ᗮ, {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}.Finite :=
    ae_finite_lineSection_of_euclideanHausdorffMeasure he0 volume
      (ne_top_of_le_ne_top hP euclideanHausdorffMeasure_reducedBoundary_le_perimeter)
  have hae := hL.mono fun y hy ↦ finsum_mem_eq_toReal_tsum_sub hy fun t ↦ g ((y : E) + t • e)
  refine ⟨(hAi.sub hBi).congr (hae.mono fun y hy ↦ hy.symm), ?_⟩
  rw [integral_congr_ae hae, integral_sub hAi hBi, integral_toReal hAm (ae_lt_top' hAm hAf),
    integral_toReal hBm (ae_lt_top' hBm hBf), ← hA, ← hB]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgi

/-- In dimension `n ≥ 2`, for a set `s` of finite perimeter in `Ω`, a unit vector `e` and a real
weight `g` on `∂*s` with `|⟪ν_s, e⟫| g` integrable, the finite sums of `g` over the points in which
the lines parallel to `e` meet `∂*s` form an integrable function on `(ℝ ∙ e)ᗮ`. -/
theorem integrable_finsum_lineSection_reducedBoundary (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) {g : E → ℝ}
    (hg : AEStronglyMeasurable g (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)))
    (hgi : Integrable (fun x ↦ |⟪outerNormal volume Ω s x, e⟫| * g x)
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    Integrable fun y : (ℝ ∙ e)ᗮ ↦
      ∑ᶠ t ∈ {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}, g ((y : E) + t • e) :=
  (integrable_finsum_and_setIntegral_eq hn hP he hg hgi).1

/-- **The real-valued area formula for the projection of the reduced boundary onto a
hyperplane.** In dimension `n ≥ 2`, for a set `s` of finite perimeter in `Ω`, a unit vector `e`
and a real weight `g` on `∂*s` with `|⟪ν_s, e⟫| g` integrable,

`∫_{∂*s} |⟪ν_s, e⟫| g dHⁿ⁻¹ = ∫_{(ℝ ∙ e)ᗮ} ∑_{t : y + t • e ∈ ∂*s} g (y + t • e) dy`,

the sums being finite for almost every `y`. -/
theorem setIntegral_abs_inner_outerNormal_mul_eq_integral_finsum (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) {g : E → ℝ}
    (hg : AEStronglyMeasurable g (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)))
    (hgi : Integrable (fun x ↦ |⟪outerNormal volume Ω s x, e⟫| * g x)
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    ∫ x in reducedBoundary volume Ω s, |⟪outerNormal volume Ω s x, e⟫| * g x
        ∂μHE[finrank ℝ E - 1] =
      ∫ y : (ℝ ∙ e)ᗮ,
        ∑ᶠ t ∈ {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}, g ((y : E) + t • e) :=
  (integrable_finsum_and_setIntegral_eq hn hP he hg hgi).2

/-- A bounded measurable weight times `|⟪ν_s, e⟫|` is integrable on the reduced boundary of a set
of finite perimeter. -/
private theorem integrable_abs_inner_outerNormal_mul (hP : perimeter volume Ω s ≠ ∞)
    {e : E} (he : ‖e‖ = 1) {g : E → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x ↦ |⟪outerNormal volume Ω s x, e⟫| * g x)
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) := by
  refine Measure.integrableOn_of_bounded (M := C)
    (ne_top_of_le_ne_top hP euclideanHausdorffMeasure_reducedBoundary_le_perimeter)
    ((continuous_abs.measurable.comp measurable_outerNormal.inner_const).mul
      hg).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_reducedBoundary).mono fun x hx ↦ ?_)
  have h1 : |⟪outerNormal volume Ω s x, e⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans (by rw [norm_outerNormal hx, he, one_mul])
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hC x)

/-- The bump function of the countable separating family, centred at a rational point with
radius `1 / (n + 1)`. -/
private noncomputable def sliceBump (i : ℚ × ℕ) : ContDiffBump ((i.1 : ℚ) : ℝ) where
  rIn := 1 / (2 * ((i.2 : ℝ) + 1))
  rOut := 1 / ((i.2 : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    gcongr
    linarith [(Nat.cast_nonneg i.2 : (0 : ℝ) ≤ i.2)]

/-- Two finite signed sums of point masses on the line that agree against every bump function of
the countable family `sliceBump` have the same weights. -/
private theorem indicator_eq_of_forall_finsum_eq {P L : Set ℝ} (hP : P.Finite) (hL : L.Finite)
    {c d : ℝ → ℝ}
    (h : ∀ i, ∑ᶠ t ∈ P, sliceBump i t * c t = ∑ᶠ t ∈ L, sliceBump i t * d t) :
    P.indicator c = L.indicator d := by
  funext t₀
  -- A ball around `t₀` missing the other points of `P ∪ L`.
  have hU : ((P ∪ L) \ {t₀})ᶜ ∈ nhds t₀ :=
    ((hP.union hL).sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show t₀ - 1 / ((n : ℝ) + 1) < t₀ + 1 / ((n : ℝ) + 1)
    by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  have hq : dist t₀ q < 1 / ((n : ℝ) + 1) := by
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
  set β := sliceBump (q, n)
  have hβ₀ : β t₀ ≠ 0 := (β.pos_of_mem_ball (by simpa [β, sliceBump] using hq)).ne'
  -- The bump vanishes at every other point of `P ∪ L`.
  have hβ (t : ℝ) (ht : t ∈ P ∪ L) (htt : t ≠ t₀) : β t = 0 := by
    refine β.zero_of_le_dist (not_lt.1 fun h ↦ hball ?_ ⟨ht, htt⟩)
    rw [Metric.mem_ball]
    calc dist t t₀ ≤ dist t (q : ℝ) + dist (q : ℝ) t₀ := dist_triangle _ _ _
      _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
          rw [dist_comm (q : ℝ)]; exact add_lt_add (by simpa [β, sliceBump] using h) hq
      _ < δ := by linarith
  have hsingle {A : Set ℝ} (hA : A ⊆ P ∪ L) (f : ℝ → ℝ) :
      ∑ᶠ t ∈ A, β t * f t = β t₀ * A.indicator f t₀ := by
    rw [finsum_mem_def, finsum_eq_single _ t₀ fun t ht ↦ ?_, indicator_mul_right]
    by_cases htA : t ∈ A
    · simp [indicator_of_mem htA, hβ t (hA htA) ht]
    · simp [indicator_of_notMem htA]
  have h' := h (q, n)
  rw [hsingle subset_union_left, hsingle subset_union_right] at h'
  exact mul_left_cancel₀ hβ₀ h'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The product test function `ψ (y + t • e) = α y β t` in orthogonal line coordinates, with its
derivative along `e`. -/
private theorem exists_contDiff_line_mul {e : E} (he : ‖e‖ = 1) {α : (ℝ ∙ e)ᗮ → ℝ}
    (hα : ContDiff ℝ 1 α) (hαc : HasCompactSupport α) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβc : HasCompactSupport β) :
    ∃ ψ : E → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      (∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ), ψ ((y : E) + t • e) = α y * β t) ∧
      ∀ (y : (ℝ ∙ e)ᗮ) (t : ℝ), fderiv ℝ ψ ((y : E) + t • e) e = α y * deriv β t := by
  set Φ := orthogonalLineEquiv e he with hΦdef
  set ψ : E → ℝ := fun x ↦ α (Φ.symm x).1 * β (Φ.symm x).2
  have hψ : ContDiff ℝ 1 ψ :=
    (hα.comp (contDiff_fst.comp Φ.symm.contDiff)).mul (hβ.comp (contDiff_snd.comp Φ.symm.contDiff))
  have hψΦ (y : (ℝ ∙ e)ᗮ) (t : ℝ) : ψ ((y : E) + t • e) = α y * β t := by
    simp only [ψ]
    rw [← orthogonalLineEquiv_apply e he y t, ← hΦdef, Φ.symm_apply_apply]
  refine ⟨ψ, hψ, ?_, hψΦ, fun y t ↦ ?_⟩
  · have h : HasCompactSupport fun p : (ℝ ∙ e)ᗮ × ℝ ↦ α p.1 * β p.2 :=
      HasCompactSupport.intro (hαc.isCompact.prod hβc.isCompact) fun p hp ↦ by
        rcases not_and_or.1 (mem_prod.not.1 hp) with h | h
        · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
    exact h.comp_homeomorph Φ.symm.toHomeomorph
  · have h₁ : HasDerivAt (fun τ : ℝ ↦ ψ ((y : E) + τ • e)) (fderiv ℝ ψ ((y : E) + t • e) e) t := by
      convert (hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const e).const_add (y : E)) using 1 <;> simp [Function.comp_def]
    have h₂ : HasDerivAt (fun τ : ℝ ↦ ψ ((y : E) + τ • e)) (α y * deriv β t) t := by
      simp_rw [hψΦ]
      exact (hβ.differentiable one_ne_zero t).hasDerivAt.const_mul (α y)
    exact h₁.unique h₂

/-- The function `β' ⟪e, x⟫ 1_s x`, whose integrals along the lines parallel to `e` are the
integrals of `β'` over the line sections, is integrable when `s` has finite volume. -/
private theorem integrable_deriv_inner_mul_indicator (hs : NullMeasurableSet s)
    (hfin : volume s ≠ ∞) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (hβc : HasCompactSupport β) (e : E) :
    Integrable fun x ↦ deriv β ⟪e, x⟫ * s.indicator 1 x := by
  have hβ' := hβ.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hβ'.bounded_above_of_compact_support hβc.deriv
  exact ((integrableOn_const hfin).integrable_indicator₀ hs).bdd_mul
    (hβ'.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    (.of_forall fun x ↦ hC _)

/-- The signed slicing identity tested against `α ⊗ β`: by Fubini's theorem, the Gauss–Green
formula for `ψ (y + t • e) = α y β t` and the area formula, the integrals of `β'` over the line
sections and the signed sums of `β` over the points on `∂*s` have the same pairing with `α`. -/
private theorem integral_mul_integral_deriv_lineSection_eq (hn : 2 ≤ finrank ℝ E)
    (hs : NullMeasurableSet s) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞)
    {e : E} (he : ‖e‖ = 1) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (hβc : HasCompactSupport β)
    {α : (ℝ ∙ e)ᗮ → ℝ} (hα : ContDiff ℝ 1 α) (hαc : HasCompactSupport α) :
    ∫ y, α y * ∫ t, deriv β t * {t : ℝ | (y : E) + t • e ∈ s}.indicator 1 t =
      ∫ y, α y * ∑ᶠ t ∈ {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume ⊤ s},
        β t * Real.sign ⟪outerNormal volume ⊤ s ((y : E) + t • e), e⟫ := by
  set Φ := orthogonalLineEquiv e he
  obtain ⟨Cα, hCα⟩ := hα.continuous.bounded_above_of_compact_support hαc
  obtain ⟨ψ, hψ, hψc, hψΦ, hψd⟩ := exists_contDiff_line_mul he hα hαc hβ hβc
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hgm : Measurable fun x ↦ ψ x * Real.sign ⟪outerNormal volume ⊤ s x, e⟫ :=
    hψ.continuous.measurable.mul (measurable_real_sign.comp measurable_outerNormal.inner_const)
  have hgi := integrable_abs_inner_outerNormal_mul hP he hgm (C := Cψ) fun x ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sign_le_one _)).trans (hCψ x)
  calc ∫ y, α y * ∫ t, deriv β t * {t : ℝ | (y : E) + t • e ∈ s}.indicator 1 t
      = ∫ p : (ℝ ∙ e)ᗮ × ℝ, α p.1 * (deriv β ⟪e, Φ p⟫ * s.indicator 1 (Φ p))
          ∂(volume.prod volume) := by
        refine Eq.trans ?_ (integral_mul_integral_line_eq
          (integrable_deriv_inner_mul_indicator hs hfin hβ hβc e) e he
          hα.continuous.aestronglyMeasurable hCα)
        simp only [inner_add_smul e he, ← Set.indicator_one_line]
    _ = ∫ x, fderiv ℝ ψ x e * s.indicator 1 x := by
        rw [← (measurePreserving_orthogonalLineEquiv e he).integral_comp
          Φ.toHomeomorph.measurableEmbedding]
        congr 1 with ⟨y, t⟩
        simp only [Φ, orthogonalLineEquiv_apply, hψd, inner_add_smul e he]
        ring
    _ = ∫ x in reducedBoundary volume ⊤ s, |⟪outerNormal volume ⊤ s x, e⟫| *
          (ψ x * Real.sign ⟪outerNormal volume ⊤ s x, e⟫) ∂μHE[finrank ℝ E - 1] := by
        rw [integral_fderiv_apply_mul_indicator_eq_setIntegral_mul_inner_outerNormal hn
          (LocallyIntegrable.indicator₀ (locallyIntegrable_const 1) hs) hP hψ hψc e]
        congr 1 with x
        linear_combination ψ x * (Real.abs_mul_sign ⟪outerNormal volume ⊤ s x, e⟫).symm
    _ = _ := by
        rw [setIntegral_abs_inner_outerNormal_mul_eq_integral_finsum hn hP he
          hgm.aestronglyMeasurable hgi]
        congr 1 with y
        rw [mul_finsum_mem]
        refine finsum_mem_congr rfl fun t _ ↦ ?_
        rw [hψΦ, mul_assoc]

/-- The signed slicing identity tested against one function `β` along the lines: for almost
every `y`, the integral of `β'` over the section `s_y` is the sum of `β t sign ⟪ν_s, e⟫` over the
points in which the line through `y` meets `∂*s`. -/
private theorem ae_integral_deriv_mul_indicator_lineSection_eq (hn : 2 ≤ finrank ℝ E)
    (hs : NullMeasurableSet s) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞)
    {e : E} (he : ‖e‖ = 1) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (hβc : HasCompactSupport β) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, ∫ t, deriv β t * {t : ℝ | (y : E) + t • e ∈ s}.indicator 1 t =
      ∑ᶠ t ∈ {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume ⊤ s},
        β t * Real.sign ⟪outerNormal volume ⊤ s ((y : E) + t • e), e⟫ := by
  -- Both sides are integrable functions of `y`.
  have ha : Integrable fun y : (ℝ ∙ e)ᗮ ↦
      ∫ t, deriv β t * {t : ℝ | (y : E) + t • e ∈ s}.indicator 1 t :=
    ((measurePreserving_orthogonalLineEquiv e he).integrable_comp_of_integrable
      (integrable_deriv_inner_mul_indicator hs hfin hβ hβc e)).integral_prod_left.congr
      (.of_forall fun y ↦ by
        simp only [Function.comp_apply, orthogonalLineEquiv_apply, inner_add_smul e he,
          ← Set.indicator_one_line])
  obtain ⟨C, hC⟩ := hβ.continuous.bounded_above_of_compact_support hβc
  have hm : Measurable fun x : E ↦
      β ⟪e, x⟫ * Real.sign ⟪outerNormal volume ⊤ s x, e⟫ :=
    (hβ.continuous.measurable.comp (measurable_const.inner measurable_id)).mul
      (measurable_real_sign.comp measurable_outerNormal.inner_const)
  have hb := integrable_finsum_lineSection_reducedBoundary hn hP he hm.aestronglyMeasurable
    (integrable_abs_inner_outerNormal_mul hP he hm (C := C) fun x ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sign_le_one _)).trans (hC _))
  simp only [inner_add_smul e he] at hb
  -- They have the same pairing with every smooth compactly supported `α`.
  exact ae_eq_of_integral_contDiff_smul_eq ha.locallyIntegrable hb.locallyIntegrable
    fun α hα hαc ↦ by
      simpa only [smul_eq_mul] using integral_mul_integral_deriv_lineSection_eq hn hs hfin hP he
        hβ hβc (hα.of_le (mod_cast le_top)) hαc

/-- The weights of the two signed point-mass sums on almost every line agree: the indicator of
`∂*(s_y)` weighted by the outer normal of the section is the indicator of the points of the line
on `∂*s` weighted by the sign of `⟪ν_s, e⟫`. -/
private theorem ae_indicator_outerNormal_lineSection_eq (hn : 2 ≤ finrank ℝ E)
    (hs : NullMeasurableSet s) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞)
    {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ,
      (reducedBoundary volume ⊤ {t : ℝ | (y : E) + t • e ∈ s}).indicator
          (outerNormal volume ⊤ {t : ℝ | (y : E) + t • e ∈ s}) =
        {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume ⊤ s}.indicator
          fun t ↦ Real.sign ⟪outerNormal volume ⊤ s ((y : E) + t • e), e⟫ := by
  have he0 : e ≠ 0 := ne_zero_of_norm_ne_zero (he ▸ one_ne_zero)
  have hab : ∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ i : ℚ × ℕ,
      ∫ t, deriv (sliceBump i) t * {t : ℝ | (y : E) + t • e ∈ s}.indicator 1 t =
        ∑ᶠ t ∈ {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume ⊤ s},
          sliceBump i t * Real.sign ⟪outerNormal volume ⊤ s ((y : E) + t • e), e⟫ :=
    ae_all_iff.2 fun i ↦ ae_integral_deriv_mul_indicator_lineSection_eq hn hs hfin hP he
      ((sliceBump i).contDiff) (sliceBump i).hasCompactSupport
  filter_upwards [hab, ae_nullMeasurableSet_lineSection e he hs,
    ae_perimeter_lineSection_lt_top hs hfin hP e he,
    ae_finite_lineSection_of_euclideanHausdorffMeasure he0 volume
      (ne_top_of_le_ne_top hP euclideanHausdorffMeasure_reducedBoundary_le_perimeter)]
    with y hy hm hper hL
  refine indicator_eq_of_forall_finsum_eq (Real.finite_reducedBoundary hm hper.ne) hL fun i ↦ ?_
  rw [← Real.integral_deriv_mul_indicator_eq_finsum hm hper.ne (sliceBump i).contDiff
    (sliceBump i).hasCompactSupport, hy i]
  rfl

/-- On almost every line, the reduced boundary of the section is the set of parameters of the
points on `∂*s`, and the outer normal of the section is the sign of `⟪ν_s, e⟫` there. -/
private theorem ae_reducedBoundary_lineSection_eq_and (hn : 2 ≤ finrank ℝ E)
    (hs : NullMeasurableSet s) (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞)
    {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, reducedBoundary volume ⊤ {t : ℝ | (y : E) + t • e ∈ s} =
        {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume ⊤ s} ∧
      ∀ t ∈ reducedBoundary volume ⊤ {t : ℝ | (y : E) + t • e ∈ s},
        outerNormal volume ⊤ {t : ℝ | (y : E) + t • e ∈ s} t =
          Real.sign ⟪outerNormal volume ⊤ s ((y : E) + t • e), e⟫ := by
  filter_upwards [ae_indicator_outerNormal_lineSection_eq hn hs hfin hP he,
    ae_inner_outerNormal_add_smul_ne_zero hn hP he] with y hy htr
  have hmem (t : ℝ) : t ∈ reducedBoundary volume ⊤ {t : ℝ | (y : E) + t • e ∈ s} ↔
      t ∈ {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume ⊤ s} := by
    have h := congrFun hy t
    constructor
    · intro ht
      by_contra ht'
      rw [indicator_of_mem ht, indicator_of_notMem ht'] at h
      simpa [h] using norm_outerNormal ht
    · intro ht
      by_contra ht'
      rw [indicator_of_notMem ht', indicator_of_mem ht] at h
      exact htr t ht (Real.sign_eq_zero_iff.1 h.symm)
  refine ⟨Set.ext hmem, fun t ht ↦ ?_⟩
  have h := congrFun hy t
  rwa [indicator_of_mem ht, indicator_of_mem ((hmem t).1 ht)] at h

/-- **The slicing theorem for the reduced boundary.** In dimension `n ≥ 2`, let `s` be a
Lebesgue-measurable set of finite volume and finite perimeter and `e` a unit vector. For almost
every `y ∈ (ℝ ∙ e)ᗮ`, the reduced boundary of the line section `{t | y + t • e ∈ s}` consists of
the parameters of the points in which the line through `y` parallel to `e` meets `∂*s`. -/
theorem ae_reducedBoundary_lineSection_eq (hn : 2 ≤ finrank ℝ E) (hs : NullMeasurableSet s)
    (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, reducedBoundary volume ⊤ {t : ℝ | (y : E) + t • e ∈ s} =
      {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume ⊤ s} :=
  (ae_reducedBoundary_lineSection_eq_and hn hs hfin hP he).mono fun _ h ↦ h.1

/-- **The outer normal of a line section.** In dimension `n ≥ 2`, let `s` be a
Lebesgue-measurable set of finite volume and finite perimeter and `e` a unit vector. For almost
every `y ∈ (ℝ ∙ e)ᗮ`, at every point `t` of the reduced boundary of the line section
`{t | y + t • e ∈ s}` the outer normal of the section is the sign of `⟪ν_s (y + t • e), e⟫`. -/
theorem ae_outerNormal_lineSection_eq_sign (hn : 2 ≤ finrank ℝ E) (hs : NullMeasurableSet s)
    (hfin : volume s ≠ ∞) (hP : perimeter volume ⊤ s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ t ∈ reducedBoundary volume ⊤ {t : ℝ | (y : E) + t • e ∈ s},
      outerNormal volume ⊤ {t : ℝ | (y : E) + t • e ∈ s} t =
        Real.sign ⟪outerNormal volume ⊤ s ((y : E) + t • e), e⟫ :=
  (ae_reducedBoundary_lineSection_eq_and hn hs hfin hP he).mono fun _ h ↦ h.2

end TauCeti
