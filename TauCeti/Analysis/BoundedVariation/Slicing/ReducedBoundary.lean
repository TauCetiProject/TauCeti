/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentialFDeriv
import TauCeti.Analysis.BoundedVariation.HausdorffMeasure
import TauCeti.Analysis.BoundedVariation.Rectifiable
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.AreaFormula
import TauCeti.MeasureTheory.Function.Coarea.LineSection
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal.OfReal
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Lines parallel to a direction meet the reduced boundary transversally

Let `E` be a real inner product space of dimension `n ≥ 2`, `Ω ⊆ E` open, and `s` a set of finite
perimeter in `Ω`, with reduced boundary `∂*s` (`TauCeti.reducedBoundary volume Ω s`) and
measure-theoretic outer normal `ν_s` (`TauCeti.outerNormal volume Ω s`). Fix a unit vector `e`.
Every point of `E` is `y + t • e` for a unique `y ∈ (ℝ ∙ e)ᗮ` and `t : ℝ`, and the line through
`y` meets `∂*s` in the points with parameters in the line section
`{t | y + t • e ∈ ∂*s}`.

This file proves the area formula for the projection of `∂*s` onto the hyperplane `(ℝ ∙ e)ᗮ`:

`∫_{∂*s} |⟪ν_s, e⟫| w dHⁿ⁻¹ = ∫_{(ℝ ∙ e)ᗮ} ∑_{t : y + t • e ∈ ∂*s} w (y + t • e) dy`

for every a.e. measurable weight `w ≥ 0`
(`TauCeti.setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum`). The same formula holds for a
real weight `g` with `|⟪ν_s, e⟫| g` integrable, the inner sums being finite for almost every `y`
(`TauCeti.setIntegral_abs_inner_outerNormal_mul_eq_integral_finsum`) and integrable in `y`
(`TauCeti.integrable_finsum_lineSection_reducedBoundary`); every bounded measurable `g` is such a
weight (`TauCeti.integrable_abs_inner_outerNormal_mul`).

The area formula has the following consequences for almost every line:

* the number of points in which the line through `y` meets `∂*s` integrates to
  `∫_{∂*s} |⟪ν_s, e⟫| dHⁿ⁻¹ ≤ P(s; Ω)`
  (`TauCeti.setLIntegral_abs_inner_outerNormal_eq_lintegral_encard`,
  `TauCeti.lintegral_encard_lineSection_reducedBoundary_le_perimeter`); that almost every line
  meets `∂*s` in finitely many points already follows from `Hⁿ⁻¹(∂*s) ≤ P(s; Ω)`
  (`TauCeti.euclideanHausdorffMeasure_reducedBoundary_le_perimeter`) and
  `TauCeti.ae_finite_lineSection_of_euclideanHausdorffMeasure`;
* for almost every `y` the line meets `∂*s` only transversally, `⟪ν_s (y + t • e), e⟫ ≠ 0` at each
  point of intersection (`TauCeti.ae_inner_outerNormal_add_smul_ne_zero`), although the part of
  `∂*s` where `ν_s` is orthogonal to `e` may have positive `Hⁿ⁻¹`-measure;
* over a Borel set `G` of the hyperplane, the reciprocal cosines `|⟪ν_s, e⟫|⁻¹` summed over the
  intersection points integrate to the `Hⁿ⁻¹`-measure of the transversal part of `∂*s` above `G`
  (`TauCeti.setLIntegral_tsum_inv_abs_inner_outerNormal_eq`).

These are the transversality and counting statements of the slicing theorem for sets of finite
perimeter. The reduced boundary depends only on the a.e. class of `s` in `Ω`
(`TauCeti.reducedBoundary_congr_ae`), so all of them pass unchanged to a.e. equal sets.

The proof applies the tangential area formula on countably rectifiable sets
(`LocallyLipschitzOn.lintegral_tangentialJacobian_mul_eq_lintegral_tsum`) to the orthogonal
projection onto `(ℝ ∙ e)ᗮ`. De Giorgi's theorem makes `∂*s` countably `(n - 1)`-rectifiable
(`TauCeti.countablyRectifiable_reducedBoundary`) with approximate tangent plane `(ℝ ∙ ν_s)ᗮ`
(`TauCeti.isApproximateTangentPlane_reducedBoundary`), so the tangential Jacobian of the
projection is the Jacobian of the projection between the hyperplanes `(ℝ ∙ ν_s)ᗮ` and
`(ℝ ∙ e)ᗮ`, which is `|⟪ν_s, e⟫|` (`LinearMap.normDet_domRestrict_orthogonalProjectionOnto`). The
fibre of the projection over `y` is the line through `y` parallel to `e`, and on the hyperplane
`(ℝ ∙ e)ᗮ` the `(n - 1)`-dimensional Hausdorff measure is its volume.

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, §18.3 (slicing sets of finite perimeter by lines).
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, §3.11 and Theorem 2.93 (area formula on rectifiable
  sets).
* H. Federer, *Geometric Measure Theory*, Springer, 1969, 3.2.20 and 4.5.9.
-/

public section

open MeasureTheory Set Module TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {s : Set E}

/-- A set of finite perimeter has reduced boundary of finite `Hⁿ⁻¹`-measure. -/
private theorem isFiniteMeasure_restrict_reducedBoundary (hP : perimeter volume Ω s ≠ ∞) :
    IsFiniteMeasure (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) :=
  isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top hP euclideanHausdorffMeasure_reducedBoundary_le_perimeter)

/-- **The tangential Jacobian of the projection onto a hyperplane along the reduced boundary.** In
dimension `n ≥ 2`, at `Hⁿ⁻¹`-almost every point `x` of the reduced boundary of a set of finite
perimeter, the orthogonal projection onto `(ℝ ∙ e)ᗮ` has tangential Jacobian `|⟪ν_s x, e⟫|` along
`∂*s`. -/
theorem ae_tangentialJacobian_orthogonalProjectionOnto_reducedBoundary
    (hn : 2 ≤ finrank ℝ E) (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ x ∂μHE[finrank ℝ E - 1], x ∈ reducedBoundary volume Ω s →
      tangentialJacobian (finrank ℝ E - 1) (reducedBoundary volume Ω s)
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x = |⟪outerNormal volume Ω s x, e⟫| := by
  have := isFiniteMeasure_restrict_reducedBoundary hP
  filter_upwards [(countablyRectifiable_reducedBoundary (μ := volume) (Ω := Ω) (s := s)
    ).ae_existsUnique_isApproximateTangentPlane
    measurableSet_reducedBoundary.nullMeasurableSet] with x hu hx
  have hT := isApproximateTangentPlane_reducedBoundary hn hx
  rw [(ℝ ∙ e)ᗮ.orthogonalProjectionOnto.hasFDerivAt.hasFDerivWithinAt.tangentialJacobian_eq
      (hu hx), hT.approximateTangentPlane_eq fun Q hQ => (hu hx).unique hQ hT,
    LinearMap.normDet_domRestrict_orthogonalProjectionOnto (norm_outerNormal hx) he]

/-- The tangential area formula for the projection onto `(ℝ ∙ e)ᗮ` along `∂*s`, with the fibres
written as line sections and the target measure as volume, together with the measurability of its
right side. -/
private theorem aemeasurable_tsum_and_setLIntegral_eq_lintegral_tsum
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : e ≠ 0) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    AEMeasurable (fun y : (ℝ ∙ e)ᗮ =>
        ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}, w ((y : E) + (t : ℝ) • e))
        volume ∧
      ∫⁻ x in reducedBoundary volume Ω s, ENNReal.ofReal (tangentialJacobian (finrank ℝ E - 1)
          (reducedBoundary volume Ω s) (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x) * w x
          ∂μHE[finrank ℝ E - 1] =
        ∫⁻ y : (ℝ ∙ e)ᗮ, ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s},
          w ((y : E) + (t : ℝ) • e) := by
  have := isFiniteMeasure_restrict_reducedBoundary hP
  have hvol : (μHE[finrank ℝ E - 1] : Measure (ℝ ∙ e)ᗮ) = volume := by
    rw [← Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hg : LocallyLipschitzOn (reducedBoundary volume Ω s) (ℝ ∙ e)ᗮ.orthogonalProjectionOnto :=
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.lipschitzWith.locallyLipschitz.locallyLipschitzOn
  have hE := countablyRectifiable_reducedBoundary (μ := volume) (Ω := Ω) (s := s)
  have hEm : NullMeasurableSet (reducedBoundary volume Ω s) μHE[finrank ℝ E - 1] :=
    measurableSet_reducedBoundary.nullMeasurableSet
  have hm := hg.aemeasurable_tsum_fiber hE hEm hw
  have heq := hg.lintegral_tangentialJacobian_mul_eq_lintegral_tsum hE hEm hw
  rw [hvol] at hm heq
  simp_rw [tsum_inter_preimage_orthogonalProjectionOnto_singleton he _ w] at hm heq
  exact ⟨hm, heq⟩

/-- The line sums of an a.e. measurable weight over the points where the lines parallel to `e`
meet the reduced boundary form an a.e. measurable function on `(ℝ ∙ e)ᗮ`, for any nonzero `e`. -/
theorem aemeasurable_tsum_lineSection_reducedBoundary (hP : perimeter volume Ω s ≠ ∞)
    {e : E} (he : e ≠ 0) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    AEMeasurable (fun y : (ℝ ∙ e)ᗮ =>
      ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}, w ((y : E) + (t : ℝ) • e))
      volume :=
  (aemeasurable_tsum_and_setLIntegral_eq_lintegral_tsum hP he hw).1

/-- **The area formula for the projection of the reduced boundary onto a hyperplane.** In
dimension `n ≥ 2`, for a set `s` of finite perimeter in `Ω`, a unit vector `e` and an a.e.
measurable weight `w ≥ 0` on `∂*s`,

`∫_{∂*s} |⟪ν_s, e⟫| w dHⁿ⁻¹ = ∫_{(ℝ ∙ e)ᗮ} ∑_{t : y + t • e ∈ ∂*s} w (y + t • e) dy`. -/
theorem setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) {w : E → ℝ≥0∞}
    (hw : AEMeasurable w (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))) :
    ∫⁻ x in reducedBoundary volume Ω s,
        ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫| * w x ∂μHE[finrank ℝ E - 1] =
      ∫⁻ y : (ℝ ∙ e)ᗮ, ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s},
        w ((y : E) + (t : ℝ) • e) := by
  rw [← (aemeasurable_tsum_and_setLIntegral_eq_lintegral_tsum hP (ne_zero_of_norm_ne_zero
    (he ▸ one_ne_zero)) hw).2]
  refine setLIntegral_congr_fun_ae measurableSet_reducedBoundary ?_
  filter_upwards [ae_tangentialJacobian_orthogonalProjectionOnto_reducedBoundary hn hP he]
    with x hx hxs
  rw [hx hxs]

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
  have hae := hL.mono fun y hy ↦ hy.finsum_mem_eq_toReal_tsum_ofReal_sub fun t ↦ g ((y : E) + t • e)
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

/-- For a set `s` of finite perimeter in `Ω`, a vector `e` and an a.e. strongly measurable, a.e.
bounded weight `g` on `∂*s`, the function `|⟪ν_s, e⟫| g` is `Hⁿ⁻¹`-integrable on `∂*s`. -/
theorem integrable_abs_inner_outerNormal_mul (hP : perimeter volume Ω s ≠ ∞) (e : E) {g : E → ℝ}
    (hg : AEStronglyMeasurable g (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)))
    {C : ℝ} (hC : ∀ᵐ x ∂μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s), ‖g x‖ ≤ C) :
    Integrable (fun x ↦ |⟪outerNormal volume Ω s x, e⟫| * g x)
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) := by
  have := isFiniteMeasure_restrict_reducedBoundary hP
  refine (Integrable.of_bound hg C hC).bdd_mul (c := ‖e‖)
    (continuous_abs.measurable.comp measurable_outerNormal.inner_const).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_reducedBoundary).mono fun x hx ↦ ?_)
  simpa [norm_outerNormal hx] using abs_real_inner_le_norm (outerNormal volume Ω s x) e

/-- **Counting the intersections of lines with the reduced boundary.** In dimension `n ≥ 2`, for a
set `s` of finite perimeter in `Ω` and a unit vector `e`, the number of points in which the line
through `y` parallel to `e` meets `∂*s` integrates over `(ℝ ∙ e)ᗮ` to
`∫_{∂*s} |⟪ν_s, e⟫| dHⁿ⁻¹`. -/
theorem setLIntegral_abs_inner_outerNormal_eq_lintegral_encard (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∫⁻ x in reducedBoundary volume Ω s,
        ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫| ∂μHE[finrank ℝ E - 1] =
      ∫⁻ y : (ℝ ∙ e)ᗮ, {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}.encard := by
  simpa only [Pi.one_apply, mul_one, ENNReal.tsum_set_one] using
    setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum hn hP he (w := 1) aemeasurable_const

/-- In dimension `n ≥ 2`, the number of points in which the lines parallel to a unit vector `e`
meet the reduced boundary of a set `s` integrates over `(ℝ ∙ e)ᗮ` to at most the perimeter of `s`
in `Ω`. -/
theorem lintegral_encard_lineSection_reducedBoundary_le_perimeter (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∫⁻ y : (ℝ ∙ e)ᗮ, {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s}.encard ≤
      perimeter volume Ω s := by
  rw [← setLIntegral_abs_inner_outerNormal_eq_lintegral_encard hn hP he]
  refine (setLIntegral_mono' measurableSet_reducedBoundary fun x hx => ?_).trans
    ((setLIntegral_one _).trans_le euclideanHausdorffMeasure_reducedBoundary_le_perimeter)
  refine ENNReal.ofReal_le_one.2 ((abs_real_inner_le_norm _ _).trans ?_)
  rw [norm_outerNormal hx, he, one_mul]

/-- **Almost every line meets the reduced boundary transversally.** In dimension `n ≥ 2`, for a
set `s` of finite perimeter in `Ω` and a unit vector `e`, for almost every `y ∈ (ℝ ∙ e)ᗮ` the outer
normal is not orthogonal to `e` at any point in which the line through `y` parallel to `e` meets
`∂*s`. -/
theorem ae_inner_outerNormal_add_smul_ne_zero (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ, ∀ t : ℝ, (y : E) + t • e ∈ reducedBoundary volume Ω s →
      ⟪outerNormal volume Ω s ((y : E) + t • e), e⟫ ≠ 0 := by
  set Z := {x : E | ⟪outerNormal volume Ω s x, e⟫ = 0}
  have hZ : MeasurableSet Z :=
    measurableSet_eq_fun measurable_outerNormal.inner_const measurable_const
  have hw : AEMeasurable (Z.indicator (1 : E → ℝ≥0∞))
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) :=
    (measurable_one.indicator hZ).aemeasurable
  have h0 := setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum hn hP he hw
  -- The weight vanishes where `|⟪ν_s, e⟫|` does not, so the left side of the area formula is `0`.
  have hzero (x : E) : ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫| * Z.indicator 1 x = 0 := by
    by_cases hx : ⟪outerNormal volume Ω s x, e⟫ = 0 <;> simp [Z, hx]
  rw [lintegral_congr hzero, lintegral_zero, eq_comm, lintegral_eq_zero_iff'
    (aemeasurable_tsum_lineSection_reducedBoundary hP
      (ne_zero_of_norm_ne_zero (he ▸ one_ne_zero)) hw)] at h0
  filter_upwards [h0] with y hy t ht
  simpa [Z] using tsum_eq_zero_iff.1 hy ⟨t, ht⟩

/-- **Reciprocal cosines integrate to the transversal area.** In dimension `n ≥ 2`, for a set `s`
of finite perimeter in `Ω`, a unit vector `e` and a measurable set `G ⊆ (ℝ ∙ e)ᗮ`, summing
`|⟪ν_s, e⟫|⁻¹` over the points in which the line through `y` parallel to `e` meets `∂*s` and
integrating over `y ∈ G` gives the `Hⁿ⁻¹`-measure of the part of `∂*s` above `G` at which `ν_s` is
not orthogonal to `e`. -/
theorem setLIntegral_tsum_inv_abs_inner_outerNormal_eq (hn : 2 ≤ finrank ℝ E)
    (hP : perimeter volume Ω s ≠ ∞) {e : E} (he : ‖e‖ = 1) {G : Set (ℝ ∙ e)ᗮ}
    (hG : MeasurableSet G) :
    ∫⁻ y in G, ∑' t : {t : ℝ | (y : E) + t • e ∈ reducedBoundary volume Ω s},
        ENNReal.ofReal |⟪outerNormal volume Ω s ((y : E) + (t : ℝ) • e), e⟫|⁻¹ =
      μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s ∩
        (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' G ∩ {x | ⟪outerNormal volume Ω s x, e⟫ ≠ 0}) := by
  have hc : Measurable fun x => ⟪outerNormal volume Ω s x, e⟫ :=
    measurable_outerNormal.inner_const
  have hπ : Measurable (ℝ ∙ e)ᗮ.orthogonalProjectionOnto :=
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.continuous.measurable
  have hw : Measurable fun x => G.indicator 1 ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x) *
      ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫|⁻¹ :=
    ((measurable_one.indicator hG).comp hπ).mul
      (continuous_abs.measurable.comp hc).inv.ennreal_ofReal
  set T := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' G ∩ {x | ⟪outerNormal volume Ω s x, e⟫ ≠ 0}
  have hT : MeasurableSet T :=
    (hG.preimage hπ).inter (measurableSet_eq_fun hc measurable_const).compl
  -- On the left of the area formula, the weight times `|⟪ν_s, e⟫|` is the indicator of `T`.
  have hleft (x : E) : ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫| *
      (G.indicator 1 ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x) *
        ENNReal.ofReal |⟪outerNormal volume Ω s x, e⟫|⁻¹) = T.indicator 1 x := by
    by_cases hx : (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x ∈ G
    · by_cases hcx : ⟪outerNormal volume Ω s x, e⟫ = 0
      · simp [T, hx, hcx]
      · simp [T, hx, hcx, ENNReal.mul_inv_cancel]
    · simp [T, hx]
  -- On the right, every point of the line through `y` projects to `y`.
  have h := setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum hn hP he hw.aemeasurable
  simp only [hleft, Submodule.orthogonalProjectionOnto_add_smul, ENNReal.tsum_mul_left] at h
  rw [lintegral_indicator_one hT, Measure.restrict_apply hT] at h
  have hset : reducedBoundary volume Ω s ∩ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto ⁻¹' G ∩
      {x | ⟪outerNormal volume Ω s x, e⟫ ≠ 0} = T ∩ reducedBoundary volume Ω s := by
    ext x
    simp only [T, mem_inter_iff]
    tauto
  rw [← lintegral_indicator hG, hset, h]
  congr 1 with y
  by_cases hy : y ∈ G <;> simp [hy]

end TauCeti
