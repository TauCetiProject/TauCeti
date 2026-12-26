/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.MeasureTheory.Function.Lp.WeightedPrecomposition
import TauCeti.MeasureTheory.Integral.Dilation
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Patching right inverses of first-order operators on `W^{1,p}`

Let `U` be an open subset of the plane with a conformal weight `ρ`, covered by finitely many
overlapping *pieces*: parts on which the metric of `U` is comparable to that of a model domain `Uᵢ`
with a weight `ρᵢ`, moved by a homothety `w ↦ cᵢ + aᵢ w` of the plane. This is the shape of a
Riemann surface with a long neck, such as the four-punctured sphere obtained by plumbing two pairs
of pants. If a first-order operator `D` on `U` is close to an operator `Dᵢ` of the model domain on
every piece, and the operators `Dᵢ` have bounded right inverses, then `D` has a bounded right
inverse, with a bound depending only on the constants of the comparison. The domain `U` and the
homotheties may vary with a neck length without changing the bound, as gluing needs.

**Patches.** The structure `TauCeti.ConformalSobolev.IsPatch` collects what is asked of a piece
`(U₁, ρ₁)`, moved to `U` by `w ↦ c + a w`, together with a cutoff `β` supported over it and a set
`A` on which `β = 1`: over the support of `β` the metrics `ρ` and `a⁻² ρ₁((z - c) / a)` are
comparable up to the factor `C`, and `β` varies slowly, its derivative having length at most `δ` in
the metric of `U`. Only real homotheties are considered: they preserve the frame `∂s, ∂t` up to the
scale, so that orthonormal jets are carried to orthonormal jets by a scalar, the *ratio of scales*
`κ(z) = a⁻¹ √ρ₁((z - c) / a) / √ρ(z)` (`TauCeti.ConformalSobolev.patchRatio`), and the operators on
the two sides are compared through `M(z)(v, κ v', κ v'') ≈ κ M₁((z - c) / a)(v, v', v'')`.

**The patched inverse.** Let the sets `Aᵢ` partition `U`. For `g ∈ Lᵖ(U)`, restrict `g` to `Aᵢ`,
move it to the piece, solve there by the right inverse `Qᵢ`, and move the solution back to `U` cut
off by `βᵢ`. The sum of these local solutions solves `D ξ = g` up to an error of size `O(δ) ‖g‖`:
the mismatch of `D` and `Dᵢ` on the support of `βᵢ`, and the derivative of `βᵢ`. For `δ` small the
Neumann series corrects it to an exact right inverse
(`ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_le_half`). No cutoff is applied to
`g`, so nothing is asked of the operators beyond the bounds of their coefficients, and the statement
holds for every exponent `1 ≤ p`.

The gluing estimates for a cylinder glued into an end
(`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`)
do not apply here, since no piece of a plumbed sphere is a cylinder.

## Main definitions

* `TauCeti.ConformalSobolev.patchRatio`: the ratio of scales of a homothety between two weighted
  domains.
* `TauCeti.ConformalSobolev.IsPatch`: a weighted domain moved by a homothety is a patch of another
  one, for a cutoff `β`, a set `A` and constants `C`, `δ`.

## Main results

* `TauCeti.ConformalSobolev.exists_pos_forall_exists_rightInverse_jetOperator_of_isPatch`: right
  inverses of operators on finitely many patches give a right inverse on the patched domain, with a
  bound that depends only on the constants.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on approximate right inverses obtained by cutting off right inverses of the two pieces.
* S. K. Donaldson and P. B. Kronheimer, *The geometry of four-manifolds*, Section 7.2, on the same
  construction for connected sums along long necks.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U U₁ : Set (ℝ × ℝ)} {ρ ρ₁ : ℝ × ℝ → ℝ} {a : ℝ} {c : ℝ × ℝ} {β : ℝ × ℝ → ℝ}
  {A : Set (ℝ × ℝ)} {C δ : ℝ}

/-! ### Patches -/

/-- The **ratio of scales** `κ(z) = a⁻¹ √ρ₁((z - c) / a) / √ρ(z)` of the homothety `w ↦ c + a w`
from a domain with the weight `ρ₁` to one with the weight `ρ`: the homothety carries the derivative
of a map in the orthonormal frame of `ρ₁` at `(z - c) / a` to `κ(z)` times the derivative of the
transported map in the orthonormal frame of `ρ` at `z`. -/
def patchRatio (ρ ρ₁ : ℝ × ℝ → ℝ) (a : ℝ) (c z : ℝ × ℝ) : ℝ :=
  a⁻¹ * √(ρ₁ (a⁻¹ • (z - c))) / √(ρ z)

theorem patchRatio_def (ρ ρ₁ : ℝ × ℝ → ℝ) (a : ℝ) (c z : ℝ × ℝ) :
    patchRatio ρ ρ₁ a c z = a⁻¹ * √(ρ₁ (a⁻¹ • (z - c))) / √(ρ z) :=
  (rfl)

/-- **A patch of a weighted domain.** The domain `U₁` with the weight `ρ₁`, moved by the homothety
`w ↦ c + a w` of the plane, is a patch of the domain `U` with the weight `ρ`, for the cutoff `β`,
the set `A` on which it is used, the comparison constant `C` and the slope `δ`, if the support of
`β` in `U` and in the moved domain is the same set, and over it the two metrics are comparable up to
`C` and `β` has slope at most `δ` in the metric of `U`. -/
structure IsPatch (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) (U₁ : Set (ℝ × ℝ)) (ρ₁ : ℝ × ℝ → ℝ) (a : ℝ)
    (c : ℝ × ℝ) (β : ℝ × ℝ → ℝ) (A : Set (ℝ × ℝ)) (C δ : ℝ) : Prop where
  /-- The homothety is invertible. -/
  ne_zero : a ≠ 0
  /-- The support of the cutoff in `U` lies in the moved domain. -/
  mem : ∀ z ∈ U, z ∈ tsupport β → a⁻¹ • (z - c) ∈ U₁
  /-- The cutoff is `C²` on the moved domain. -/
  contDiffOn : ContDiffOn ℝ 2 β {z | a⁻¹ • (z - c) ∈ U₁}
  /-- The support of the cutoff in the moved domain lies in `U`. -/
  mem_of_mem_tsupport : ∀ z ∈ tsupport β, a⁻¹ • (z - c) ∈ U₁ → z ∈ U
  /-- The cutoff is at most `1` in absolute value. -/
  abs_le_one : ∀ z ∈ U, |β z| ≤ 1
  /-- The set on which the cutoff is used is measurable. -/
  measurableSet : MeasurableSet A
  /-- The cutoff is `1` where it is used. -/
  eq_one : ∀ z ∈ U, z ∈ A → β z = 1
  /-- Over the support of the cutoff the weight of `U` is at most `C` times the moved weight. -/
  weight_le : ∀ z ∈ U, z ∈ tsupport β → ρ z ≤ C * ((a ^ 2)⁻¹ * ρ₁ (a⁻¹ • (z - c)))
  /-- Over the support of the cutoff the moved weight is at most `C` times the weight of `U`. -/
  le_weight : ∀ z ∈ U, z ∈ tsupport β → (a ^ 2)⁻¹ * ρ₁ (a⁻¹ • (z - c)) ≤ C * ρ z
  /-- The slope of the cutoff in the metric of `U` is at most `δ`. -/
  abs_fderiv_le : ∀ z ∈ U, z ∈ tsupport β →
    |fderiv ℝ β z (1, 0)| ≤ δ * √(ρ z) ∧ |fderiv ℝ β z (0, 1)| ≤ δ * √(ρ z)

namespace IsPatch

/-- The square of the ratio of scales is the ratio of the transported weight to the weight. -/
private theorem sq_patchRatio (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {z : ℝ × ℝ} (hz : z ∈ U) (hzβ : z ∈ tsupport β) :
    patchRatio ρ ρ₁ a c z ^ 2 = (a ^ 2)⁻¹ * ρ₁ (a⁻¹ • (z - c)) / ρ z := by
  rw [patchRatio_def, div_pow, mul_pow, Real.sq_sqrt (hρ₁.pos _ (h.mem z hz hzβ)).le,
    Real.sq_sqrt (hρ.pos z hz).le, inv_pow]

/-- The ratio of scales is at most `C` in absolute value on the support of the cutoff. -/
theorem abs_patchRatio_le (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁) (hC : 1 ≤ C)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {z : ℝ × ℝ} (hz : z ∈ U) (hzβ : z ∈ tsupport β) :
    |patchRatio ρ ρ₁ a c z| ≤ C := by
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  rw [sq_patchRatio hρ hρ₁ h hz hzβ, div_le_iff₀ (hρ.pos z hz)]
  exact (h.le_weight z hz hzβ).trans (mul_le_mul_of_nonneg_right (by nlinarith) (hρ.pos z hz).le)

/-- The ratio of scales does not vanish. -/
private theorem patchRatio_ne_zero (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {z : ℝ × ℝ} (hz : z ∈ U) (hzβ : z ∈ tsupport β) :
    patchRatio ρ ρ₁ a c z ≠ 0 := by
  rw [patchRatio_def]
  exact div_ne_zero (mul_ne_zero (inv_ne_zero h.ne_zero)
    (Real.sqrt_pos.2 (hρ₁.pos _ (h.mem z hz hzβ))).ne') (Real.sqrt_pos.2 (hρ.pos z hz)).ne'

/-- The inverse of the ratio of scales is at most `C` in absolute value on the support of the
cutoff. -/
private theorem abs_inv_patchRatio_le (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁) (hC : 1 ≤ C)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {z : ℝ × ℝ} (hz : z ∈ U) (hzβ : z ∈ tsupport β) :
    |(patchRatio ρ ρ₁ a c z)⁻¹| ≤ C := by
  have hp : 0 < (a ^ 2)⁻¹ * ρ₁ (a⁻¹ • (z - c)) :=
    mul_pos (by have := h.ne_zero; positivity) (hρ₁.pos _ (h.mem z hz hzβ))
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  rw [inv_pow, sq_patchRatio hρ hρ₁ h hz hzβ, inv_div, div_le_iff₀ hp]
  exact (h.weight_le z hz hzβ).trans (mul_le_mul_of_nonneg_right (by nlinarith) hp.le)

/-- The ratio of scales is continuous over the support of the cutoff. -/
private theorem continuousOn_patchRatio (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) :
    ContinuousOn (patchRatio ρ ρ₁ a c) (U ∩ tsupport β) := by
  simp only [funext (patchRatio_def ρ ρ₁ a c)]
  refine (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
    (hρ₁.continuousOn.comp (by fun_prop)
      fun z (hz : z ∈ U ∩ tsupport β) ↦ h.mem z hz.1 hz.2))).div
    (Real.continuous_sqrt.comp_continuousOn (hρ.continuousOn.mono inter_subset_left))
    fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz.1)).ne'

/-! ### Change of variables -/

/-- The area of a measurable set is the integral of the weight over the part of the set in `U`. -/
private theorem areaMeasure_apply (hU : MeasurableSet U) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) :
    areaMeasure U ρ s = ∫⁻ z, (s ∩ U).indicator (fun z ↦ ENNReal.ofReal (ρ z)) z := by
  rw [areaMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs,
    lintegral_indicator (hs.inter hU)]

/-- The change of variables along the homothety of a patch. -/
private theorem lintegral_comp_inv_smul_sub (F : ℝ × ℝ → ℝ≥0∞) (ha : a ≠ 0) (c : ℝ × ℝ) :
    ∫⁻ z, F (a⁻¹ • (z - c)) = ENNReal.ofReal (a ^ 2) * ∫⁻ w, F w := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [lintegral_sub_right_eq_self (fun z ↦ F (a⁻¹ • z)) c,
    Measure.lintegral_comp_inv_smul volume F ha, Module.finrank_prod, Module.finrank_self,
    one_add_one_eq_two, abs_of_nonneg (sq_nonneg a)]

/-- The inverse homothety of a patch pushes the area of `U` over the support of the cutoff forward
to at most `C` times the area of the piece. -/
private theorem map_restrict_areaMeasure_le (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁)
    (hC : 0 ≤ C) (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) :
    ((areaMeasure U ρ).restrict (tsupport β)).map (fun z ↦ a⁻¹ • (z - c)) ≤
      ENNReal.ofReal C • areaMeasure U₁ ρ₁ := by
  have ha := h.ne_zero
  have hθ : Measurable fun z : ℝ × ℝ ↦ a⁻¹ • (z - c) := by fun_prop
  have hT : MeasurableSet (tsupport β) := (isClosed_tsupport β).measurableSet
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply hθ hs, Measure.restrict_apply (hθ hs), smul_apply, smul_eq_mul,
    areaMeasure_apply hρ.isOpen.measurableSet ((hθ hs).inter hT),
    areaMeasure_apply hρ₁.isOpen.measurableSet hs]
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (C * (a ^ 2)⁻¹) *
        (s ∩ U₁).indicator (fun z ↦ ENNReal.ofReal (ρ₁ z)) (a⁻¹ • (z - c)) := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ (fun z ↦ a⁻¹ • (z - c)) ⁻¹' s ∩ tsupport β ∩ U
        swap
        · rw [indicator_of_notMem hz]
          exact zero_le
        obtain ⟨⟨hzs, hzT⟩, hzU⟩ := id hz
        rw [indicator_of_mem hz,
          indicator_of_mem (show a⁻¹ • (z - c) ∈ s ∩ U₁ from ⟨hzs, h.mem z hzU hzT⟩),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]
        exact ENNReal.ofReal_le_ofReal (h.weight_le z hzU hzT)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_comp_inv_smul_sub _ ha c, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- The homothety of a patch pushes the area of the piece over the support of the cutoff forward to
at most `C` times the area of `U`. -/
private theorem map_restrict_areaMeasure_preimage_le (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁)
    (hC : 0 ≤ C) (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) :
    ((areaMeasure U₁ ρ₁).restrict ((fun w ↦ c + a • w) ⁻¹' tsupport β)).map (fun w ↦ c + a • w) ≤
      ENNReal.ofReal C • areaMeasure U ρ := by
  have ha := h.ne_zero
  have he : Measurable fun w : ℝ × ℝ ↦ c + a • w := by fun_prop
  have hθe (w : ℝ × ℝ) : a⁻¹ • (c + a • w - c) = w := by
    rw [add_sub_cancel_left, inv_smul_smul₀ ha]
  have hT : MeasurableSet (tsupport β) := (isClosed_tsupport β).measurableSet
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply he hs, Measure.restrict_apply (he hs), smul_apply, smul_eq_mul,
    areaMeasure_apply hρ₁.isOpen.measurableSet ((he hs).inter (he hT)),
    areaMeasure_apply hρ.isOpen.measurableSet hs]
  set G := (s ∩ U).indicator fun z ↦ ENNReal.ofReal (ρ z)
  have hG : ∫⁻ z, G z = ENNReal.ofReal (a ^ 2) * ∫⁻ w, G (c + a • w) := by
    rw [← lintegral_comp_inv_smul_sub (fun w ↦ G (c + a • w)) ha c]
    simp only [smul_inv_smul₀ ha, add_sub_cancel]
  calc _ ≤ ∫⁻ w, ENNReal.ofReal (C * a ^ 2) * G (c + a • w) := by
        refine lintegral_mono fun w ↦ ?_
        by_cases hw : w ∈ (fun w ↦ c + a • w) ⁻¹' s ∩ (fun w ↦ c + a • w) ⁻¹' tsupport β ∩ U₁
        swap
        · rw [indicator_of_notMem hw]
          exact zero_le
        obtain ⟨⟨hws, hwT⟩, hwU⟩ := id hw
        have hU : c + a • w ∈ U := h.mem_of_mem_tsupport _ hwT (by rwa [hθe])
        have hle := h.le_weight _ hU hwT
        rw [hθe, inv_mul_le_iff₀ (by positivity)] at hle
        rw [indicator_of_mem hw, show G (c + a • w) = ENNReal.ofReal (ρ (c + a • w)) from
            indicator_of_mem (show c + a • w ∈ s ∩ U from ⟨hws, hU⟩) _,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hle.trans_eq (by ring))
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hG, ENNReal.ofReal_mul hC, mul_assoc]

/-! ### Moving sections of a piece -/

/-- The coefficient by which the orthonormal jet of a section `ξ` of the piece is carried to that of
`β ξ((· - c) / a)`: the derivative components are multiplied by the ratio of scales, and the product
rule for the cutoff is applied, as in `TauCeti.ConformalSobolev.cutoffCoeff`. -/
private def jetCoeff (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (ρ ρ₁ : ℝ × ℝ → ℝ)
    (a : ℝ) (c : ℝ × ℝ) (β : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  β z • ((ContinuousLinearMap.fst ℝ V (V × V)).prod
      (patchRatio ρ ρ₁ a c z • ContinuousLinearMap.snd ℝ V (V × V))) +
    (ContinuousLinearMap.inr ℝ V (V × V)).comp
      (((fderiv ℝ β z (1, 0) / √(ρ z)) • ContinuousLinearMap.inl ℝ V V +
        (fderiv ℝ β z (0, 1) / √(ρ z)) • ContinuousLinearMap.inr ℝ V V).comp
          (ContinuousLinearMap.fst ℝ V (V × V)))

/-- The jet coefficient of a patch, on a jet. -/
private theorem jetCoeff_apply (z : ℝ × ℝ) (y : V × V × V) :
    jetCoeff V ρ ρ₁ a c β z y =
      β z • (y.1, patchRatio ρ ρ₁ a c z • y.2.1, patchRatio ρ ρ₁ a c z • y.2.2) +
        (0, (fderiv ℝ β z (1, 0) / √(ρ z)) • y.1, (fderiv ℝ β z (0, 1) / √(ρ z)) • y.1) := by
  simp [jetCoeff, Prod.smul_def]

/-- A test section of the piece, moved to `U` and cut off, is a test section of `U`. -/
private theorem smul_comp_mem_testSection (hρ₁ : IsWeight U₁ ρ₁)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U₁) :
    (fun z ↦ β z • ξ (a⁻¹ • (z - c))) ∈ testSection V U := by
  obtain ⟨hξ2, hξc, hξU⟩ := mem_testSection_iff.1 hξ
  have hθ : Continuous fun z : ℝ × ℝ ↦ a⁻¹ • (z - c) := by fun_prop
  have he : Continuous fun w : ℝ × ℝ ↦ c + a • w := by fun_prop
  have hθe (z : ℝ × ℝ) : c + a • (a⁻¹ • (z - c)) = z := by
    rw [smul_inv_smul₀ h.ne_zero, add_sub_cancel]
  -- Off the image of the support of `ξ` the transported section vanishes.
  have hcl : IsClosed ((fun z : ℝ × ℝ ↦ a⁻¹ • (z - c)) ⁻¹' tsupport ξ) :=
    (isClosed_tsupport ξ).preimage hθ
  have hsupp : tsupport (fun z ↦ β z • ξ (a⁻¹ • (z - c))) ⊆
      tsupport β ∩ (fun z ↦ a⁻¹ • (z - c)) ⁻¹' tsupport ξ :=
    subset_inter (tsupport_smul_subset_left β _)
      (closure_minimal (fun z hz ↦ subset_tsupport ξ (right_ne_zero_of_smul hz)) hcl)
  refine mem_testSection_iff.2 ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, ?_, fun z hz ↦
    h.mem_of_mem_tsupport z (hsupp hz).1 (hξU (hsupp hz).2)⟩
  · by_cases hz : a⁻¹ • (z - c) ∈ tsupport ξ
    · exact (h.contDiffOn.contDiffAt ((hρ₁.isOpen.preimage hθ).mem_nhds (hξU hz))).smul
        (hξ2.contDiffAt.comp z (by fun_prop))
    · refine contDiffAt_const (c := (0 : V)).congr_of_eventuallyEq ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
  · refine HasCompactSupport.of_support_subset_isCompact (hξc.isCompact.image he) fun z hz ↦ ?_
    exact ⟨a⁻¹ • (z - c), subset_tsupport ξ (right_ne_zero_of_smul hz), hθe z⟩

/-- The jet coefficient vanishes off the support of the cutoff. -/
private theorem jetCoeff_eq_zero_of_notMem {z : ℝ × ℝ} (hz : z ∉ tsupport β) :
    jetCoeff V ρ ρ₁ a c β z = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.1 hz
  ext y <;> simp [jetCoeff_apply, h.fderiv_eq, h.eq_of_nhds]

/-- The orthonormal jet of a section of the piece, moved to `U` and cut off. -/
private theorem orthonormalJet_smul_comp (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {ξ : ℝ × ℝ → V} (hξ : Differentiable ℝ ξ) {z : ℝ × ℝ}
    (hz : z ∈ U) :
    orthonormalJet ρ (fun z ↦ β z • ξ (a⁻¹ • (z - c))) z =
      jetCoeff V ρ ρ₁ a c β z (orthonormalJet ρ₁ ξ (a⁻¹ • (z - c))) := by
  by_cases hzβ : z ∈ tsupport β
  swap
  · rw [jetCoeff_eq_zero_of_notMem hzβ, zero_apply]
    exact orthonormalJet_eq_zero_of_notMem_tsupport fun h' ↦
      hzβ (tsupport_smul_subset_left β _ h')
  have hθ : HasFDerivAt (fun z : ℝ × ℝ ↦ a⁻¹ • (z - c)) (a⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))
      z := ((hasFDerivAt_id z).sub_const c).const_smul a⁻¹
  have hβ : DifferentiableAt ℝ β z :=
    (h.contDiffOn.contDiffAt ((hρ₁.isOpen.preimage (by fun_prop)).mem_nhds
      (h.mem z hz hzβ))).differentiableAt two_ne_zero
  have hs : √(ρ₁ (a⁻¹ • (z - c))) ≠ 0 := (Real.sqrt_pos.2 (hρ₁.pos _ (h.mem z hz hzβ))).ne'
  have hs' : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.pos z hz)).ne'
  have ha := h.ne_zero
  have hd (v : ℝ × ℝ) : fderiv ℝ (fun z ↦ β z • ξ (a⁻¹ • (z - c))) z v =
      (β z * a⁻¹) • fderiv ℝ ξ (a⁻¹ • (z - c)) v + fderiv ℝ β z v • ξ (a⁻¹ • (z - c)) := by
    have hd := (hβ.hasFDerivAt.fun_smul ((hξ _).hasFDerivAt.comp z hθ)).fderiv
    simp only [Function.comp_def] at hd
    rw [hd]
    simp [smul_smul]
  rw [orthonormalJet_apply, orthonormalJet_apply, jetCoeff_apply, patchRatio_def, hd, hd]
  set r := √(ρ₁ (a⁻¹ • (z - c)))
  refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;>
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_add, smul_smul]
    congr 2 <;> field_simp

/-- The jet coefficient is at most `C + δ`. -/
private theorem norm_jetCoeff_le (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁) (hC : 1 ≤ C)
    (hδ : 0 ≤ δ) (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {z : ℝ × ℝ} (hz : z ∈ U) :
    ‖jetCoeff V ρ ρ₁ a c β z‖ ≤ C + δ := by
  by_cases hzβ : z ∈ tsupport β
  swap
  · rw [jetCoeff_eq_zero_of_notMem hzβ, norm_zero]
    linarith
  have hs := Real.sqrt_pos.2 (hρ.pos z hz)
  have hκ := h.abs_patchRatio_le hρ hρ₁ hC hz hzβ
  have hβ := h.abs_le_one z hz
  obtain ⟨hd₁, hd₂⟩ := h.abs_fderiv_le z hz hzβ
  -- A derivative component of the jet is multiplied by at most `C`, and the value by at most `δ`.
  have key (d : ℝ) (hd : |d| ≤ δ * √(ρ z)) (v w : V) (y : V × V × V) (hv : ‖v‖ ≤ ‖y‖)
      (hw : ‖w‖ ≤ ‖y‖) :
      ‖β z • patchRatio ρ ρ₁ a c z • v + (d / √(ρ z)) • w‖ ≤ (C + δ) * ‖y‖ := by
    have hd' : |d / √(ρ z)| ≤ δ := by rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      add_mul]
    refine add_le_add ?_ (mul_le_mul hd' hw (norm_nonneg _) hδ)
    calc |β z| * (|patchRatio ρ ρ₁ a c z| * ‖v‖) ≤ 1 * (C * ‖y‖) :=
          mul_le_mul hβ (mul_le_mul hκ hv (norm_nonneg _) (by linarith)) (by positivity)
            zero_le_one
      _ = C * ‖y‖ := one_mul _
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y ↦ ?_
  rw [jetCoeff_apply, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero]
  have hy₂ : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le _).trans (norm_snd_le _)
  have hy₃ : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le _).trans (norm_snd_le _)
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨key _ hd₁ _ _ y hy₂ (norm_fst_le y),
    key _ hd₂ _ _ y hy₃ (norm_fst_le y)⟩⟩
  rw [norm_smul, Real.norm_eq_abs]
  calc |β z| * ‖y.1‖ ≤ 1 * ‖y‖ := mul_le_mul hβ (norm_fst_le y) (norm_nonneg _) zero_le_one
    _ ≤ (C + δ) * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The jet coefficient is almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_jetCoeff (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) :
    AEStronglyMeasurable (jetCoeff V ρ ρ₁ a c β) (areaMeasure U ρ) := by
  have hO : IsOpen {z : ℝ × ℝ | a⁻¹ • (z - c) ∈ U₁} := hρ₁.isOpen.preimage (by fun_prop)
  have hT : MeasurableSet (U ∩ tsupport β) :=
    hρ.isOpen.measurableSet.inter (isClosed_tsupport β).measurableSet
  have hTO : U ∩ tsupport β ⊆ {z : ℝ × ℝ | a⁻¹ • (z - c) ∈ U₁} := fun z hz ↦ h.mem z hz.1 hz.2
  have hβc : ContinuousOn β (U ∩ tsupport β) := h.contDiffOn.continuousOn.mono hTO
  have hdβ (v : ℝ × ℝ) : ContinuousOn (fun z ↦ fderiv ℝ β z v / √(ρ z)) (U ∩ tsupport β) :=
    (((h.contDiffOn.continuousOn_fderiv_of_isOpen hO one_le_two).mono hTO).clm_apply
      continuousOn_const).div
        (Real.continuous_sqrt.comp_continuousOn (hρ.continuousOn.mono inter_subset_left))
      fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz.1)).ne'
  have hc : ContinuousOn (jetCoeff V ρ ρ₁ a c β) (U ∩ tsupport β) := by
    unfold jetCoeff
    refine (hβc.smul ?_).add (continuousOn_const.clm_comp ((((hdβ _).smul continuousOn_const).add
      ((hdβ _).smul continuousOn_const)).clm_comp continuousOn_const))
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
      (continuousOn_const.prodMk ((h.continuousOn_patchRatio hρ hρ₁).smul continuousOn_const))
  -- Off the support of the cutoff the jet coefficient vanishes.
  refine AEStronglyMeasurable.mono_ac areaMeasure_absolutelyContinuous
    (((aestronglyMeasurable_indicator_iff hT).2 (hc.aestronglyMeasurable hT)).restrict.congr ?_)
  filter_upwards [ae_restrict_mem hρ.isOpen.measurableSet] with z hz
  refine indicator_apply_eq_self.2 fun hzT ↦ jetCoeff_eq_zero_of_notMem fun hzβ ↦ hzT ⟨hz, hzβ⟩

/-- The norm factor `C^(1/p)` of a change of measure by `C ≥ 1` is at most `C`. -/
private theorem toReal_ofReal_rpow_le (hC : 1 ≤ C) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (ENNReal.ofReal C ^ (1 / p).toReal).toReal ≤ C := by
  have hp : (1 / p).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (show 1 / p ≤ 1 by simpa using ENNReal.inv_le_one.2 (Fact.out : 1 ≤ p))
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by linarith)]
  simpa using Real.rpow_le_rpow_of_exponent_le hC hp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Almost everywhere statements on a piece are read almost everywhere on the support of the
cutoff. -/
private theorem ae_comp (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁) (hC : 0 ≤ C)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {P : ℝ × ℝ → Prop} (hP : ∀ᵐ w ∂areaMeasure U₁ ρ₁, P w) :
    ∀ᵐ z ∂areaMeasure U ρ, z ∈ tsupport β → P (a⁻¹ • (z - c)) := by
  refine (ae_restrict_iff' (isClosed_tsupport β).measurableSet).1 ?_
  exact (QuasiMeasurePreserving.of_map_le_smul
    (show AEMeasurable (fun z : ℝ × ℝ ↦ a⁻¹ • (z - c)) _ by fun_prop)
    (h.map_restrict_areaMeasure_le hρ hρ₁ hC)).ae hP

/-- **Moving sections of a piece to the patched domain.** The operator `ξ ↦ β ξ((· - c) / a)` from
`W^{1,p}_0` of the piece to `W^{1,p}_0(U)`, given on orthonormal jets by the jet coefficient. -/
private theorem exists_transplant (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁) (hC : 1 ≤ C)
    (hδ : 0 ≤ δ) (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) :
    ∃ T : W1p V U₁ ρ₁ p →L[ℝ] W1p V U ρ p,
      (∀ x, (T x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
        fun z ↦ jetCoeff V ρ ρ₁ a c β z
          ((x : Lp (V × V × V) p (areaMeasure U₁ ρ₁)) (a⁻¹ • (z - c)))) ∧
      ‖T‖ ≤ (C + δ) * C := by
  have hC₀ : 0 ≤ C := by linarith
  have hU := hρ.isOpen.measurableSet
  obtain ⟨T, hT, hTn⟩ := Lp.exists_weightedComp (p := p) (μ := areaMeasure U ρ)
    (ν := areaMeasure U₁ ρ₁) (θ := fun z ↦ a⁻¹ • (z - c)) (s := tsupport β)
    (isClosed_tsupport β).measurableSet.nullMeasurableSet (by fun_prop) ENNReal.ofReal_ne_top
    (h.map_restrict_areaMeasure_le hρ hρ₁ hC₀) (h.aestronglyMeasurable_jetCoeff (V := V) hρ hρ₁)
    (B := C + δ) (by linarith)
    ((ae_areaMeasure_mem hU).mono fun z hz ↦ h.norm_jetCoeff_le hρ hρ₁ hC hδ hz)
    (.of_forall fun z hz ↦ jetCoeff_eq_zero_of_notMem hz)
  have hmem (x : W1p V U₁ ρ₁ p) : T x ∈ W1p V U ρ p := by
    have hcl : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
      rw [coe_W1p p hρ]
      exact isClosed_closure
    induction x using W1p_induction p hρ₁ with
    | hP => exact hcl.preimage (T.continuous.comp continuous_subtypeVal)
    | h ξ =>
      have hη := h.smul_comp_mem_testSection hρ₁ ξ.property
      have heq : T (jetLp p hρ₁ ξ) = jetLp p hρ ⟨_, hη⟩ := by
        refine Lp.ext ?_
        filter_upwards [hT (jetLp p hρ₁ ξ), coeFn_jetLp p hρ ⟨_, hη⟩, ae_areaMeasure_mem hU,
          h.ae_comp hρ hρ₁ hC₀ (coeFn_jetLp p hρ₁ ξ)] with z h₁ h₂ hz h₃
        rw [h₁, h₂, h.orthonormalJet_smul_comp hρ hρ₁
          ((mem_testSection_iff.1 ξ.property).1.differentiable two_ne_zero) hz]
        by_cases hzβ : z ∈ tsupport β
        · rw [h₃ hzβ]
        · rw [jetCoeff_eq_zero_of_notMem hzβ, zero_apply, zero_apply]
      rw [coe_toW1p, heq]
      exact jetLp_mem_W1p p hρ _
  refine ⟨(T.comp (W1p V U₁ ρ₁ p).subtypeL).codRestrict _ hmem, fun x ↦ hT x, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have := (T.le_of_opNorm_le (hTn.trans (mul_le_mul_of_nonneg_left (toReal_ofReal_rpow_le hC)
    (by linarith))) (x : Lp (V × V × V) p (areaMeasure U₁ ρ₁)))
  rw [← Submodule.norm_coe, ← Submodule.norm_coe x]
  exact this

/-- **Moving the right-hand side to a piece.** The operator from `Lᵖ(U)` to `Lᵖ` of the piece which,
over the support of the cutoff, restricts a function to `A`, divides it by the ratio of scales and
reads it through the homothety. -/
private theorem exists_restrict (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁) (hC : 1 ≤ C)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) :
    ∃ P : Lp W p (areaMeasure U ρ) →L[ℝ] Lp W p (areaMeasure U₁ ρ₁),
      (∀ g, ∀ᵐ w ∂areaMeasure U₁ ρ₁, c + a • w ∈ tsupport β →
        P g w = A.indicator (fun z ↦ (patchRatio ρ ρ₁ a c z)⁻¹ • g z) (c + a • w)) ∧
      ‖P‖ ≤ C * C := by
  have hC₀ : 0 ≤ C := by linarith
  have he : Continuous fun w : ℝ × ℝ ↦ c + a • w := by fun_prop
  have hθe (w : ℝ × ℝ) : a⁻¹ • (c + a • w - c) = w := by
    rw [add_sub_cancel_left, inv_smul_smul₀ h.ne_zero]
  have hU (w : ℝ × ℝ) (hw : w ∈ U₁) (hwβ : c + a • w ∈ tsupport β) : c + a • w ∈ U :=
    h.mem_of_mem_tsupport _ hwβ (by rwa [hθe])
  have hT : MeasurableSet ((fun w ↦ c + a • w) ⁻¹' tsupport β) :=
    he.measurable (isClosed_tsupport β).measurableSet
  -- The part of the piece on which the restriction does not vanish.
  set E := (fun w ↦ c + a • w) ⁻¹' A ∩ (fun w ↦ c + a • w) ⁻¹' tsupport β ∩ U₁
  have hE : MeasurableSet E :=
    ((he.measurable h.measurableSet).inter hT).inter hρ₁.isOpen.measurableSet
  set N : ℝ × ℝ → W →L[ℝ] W := E.indicator fun w ↦
    (patchRatio ρ ρ₁ a c (c + a • w))⁻¹ • ContinuousLinearMap.id ℝ W
  have hN : AEStronglyMeasurable N (areaMeasure U₁ ρ₁) := by
    refine ((aestronglyMeasurable_indicator_iff hE).2 ?_).mono_ac (areaMeasure_absolutelyContinuous
      |>.trans Measure.restrict_le_self.absolutelyContinuous)
    have hEU : MapsTo (fun w ↦ c + a • w) E (U ∩ tsupport β) := fun w hw ↦
      ⟨hU w hw.2 hw.1.2, hw.1.2⟩
    exact ((((h.continuousOn_patchRatio hρ hρ₁).comp he.continuousOn hEU).inv₀ fun w hw ↦
      h.patchRatio_ne_zero hρ hρ₁ (hEU hw).1 (hEU hw).2).smul
        continuousOn_const).aestronglyMeasurable hE
  have hNB (w : ℝ × ℝ) : ‖N w‖ ≤ C := by
    by_cases hw : w ∈ E
    · rw [show N w = _ from indicator_of_mem hw _, norm_smul, Real.norm_eq_abs]
      calc _ ≤ C * 1 := mul_le_mul (h.abs_inv_patchRatio_le hρ hρ₁ hC (hU w hw.2 hw.1.2) hw.1.2)
            ContinuousLinearMap.norm_id_le (norm_nonneg _) hC₀
        _ = C := mul_one C
    · rwa [show N w = _ from indicator_of_notMem hw _, norm_zero]
  obtain ⟨P, hP, hPn⟩ := Lp.exists_weightedComp (p := p) (μ := areaMeasure U₁ ρ₁)
    (ν := areaMeasure U ρ) (θ := fun w ↦ c + a • w) hT.nullMeasurableSet (by fun_prop)
    ENNReal.ofReal_ne_top (h.map_restrict_areaMeasure_preimage_le hρ hρ₁ hC₀) hN hC₀
    (.of_forall hNB) (.of_forall fun w hw ↦ indicator_of_notMem (fun hw' : w ∈ E ↦ hw hw'.1.2) _)
  refine ⟨P, fun g ↦ ?_, hPn.trans (mul_le_mul_of_nonneg_left (toReal_ofReal_rpow_le hC) hC₀)⟩
  filter_upwards [hP g, ae_areaMeasure_mem hρ₁.isOpen.measurableSet] with w hw hwU hwβ
  rw [hw]
  by_cases hwA : c + a • w ∈ A
  · rw [show N w = _ from indicator_of_mem (show w ∈ E from ⟨⟨hwA, hwβ⟩, hwU⟩) _,
      indicator_of_mem hwA, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
  · rw [show N w = _ from indicator_of_notMem (fun hw' : w ∈ E ↦ hwA hw'.1.1) _,
      indicator_of_notMem hwA, zero_apply]

/-- The operator `M` on a transported jet, minus the transported operator `M₁`, is small. -/
private theorem norm_apply_jetCoeff_sub_le (hρ : IsWeight U ρ)
    (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {z : ℝ × ℝ} (hz : z ∈ U) (hzβ : z ∈ tsupport β)
    {m m₁ : V × V × V →L[ℝ] W} {B : ℝ} (hδ : 0 ≤ δ) (hm : ‖m‖ ≤ B)
    (hmm : ∀ y : V × V × V, ‖m (y.1, patchRatio ρ ρ₁ a c z • y.2.1,
      patchRatio ρ ρ₁ a c z • y.2.2) - patchRatio ρ ρ₁ a c z • m₁ y‖ ≤ δ * ‖y‖)
    (y : V × V × V) :
    ‖m (jetCoeff V ρ ρ₁ a c β z y) - β z • patchRatio ρ ρ₁ a c z • m₁ y‖ ≤
      δ * (1 + B) * ‖y‖ := by
  have hs := Real.sqrt_pos.2 (hρ.pos z hz)
  have hd (d : ℝ) (hd : |d| ≤ δ * √(ρ z)) : ‖(d / √(ρ z)) • y.1‖ ≤ δ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs]
    exact mul_le_mul ((div_le_iff₀ hs).2 hd) (norm_fst_le y) (norm_nonneg _) hδ
  obtain ⟨hd₁, hd₂⟩ := h.abs_fderiv_le z hz hzβ
  rw [jetCoeff_apply, map_add, map_smul, add_sub_right_comm, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, mul_add, mul_one, add_mul]
  refine add_le_add ?_ ?_
  · exact (mul_le_of_le_one_left (norm_nonneg _) (h.abs_le_one z hz)).trans (hmm y)
  · refine (m.le_opNorm _).trans ?_
    have h0 : ‖((0 : V), (fderiv ℝ β z (1, 0) / √(ρ z)) • y.1,
        (fderiv ℝ β z (0, 1) / √(ρ z)) • y.1)‖ ≤ δ * ‖y‖ :=
      norm_prod_le_iff.2 ⟨by rw [norm_zero]; positivity, norm_prod_le_iff.2 ⟨hd _ hd₁, hd _ hd₂⟩⟩
    calc _ ≤ B * (δ * ‖y‖) := mul_le_mul hm h0 (norm_nonneg _) ((norm_nonneg _).trans hm)
      _ = _ := by ring

/-- **The error of a local solution.** Let `x` be a jet on the piece solving `M₁ x = κ⁻¹ g` where
the cutoff set `A` is met and `M₁ x = 0` elsewhere on the support of the cutoff, let `Tx` be its
transport to the patched domain and `Ix` its reading on the support of the cutoff. Then `M Tx` is
the restriction of `g` to `A`, up to `δ (1 + B)` times `Ix`. -/
private theorem norm_jetOperator_sub_indicator_le (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (h : IsPatch U ρ U₁ ρ₁ a c β A C δ)
    {M M₁ : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (areaMeasure U ρ)) {B : ℝ}
    (hMB : ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ B)
    (hMM : ∀ᵐ z ∂areaMeasure U ρ, z ∈ tsupport β → ∀ y : V × V × V,
      ‖M z (y.1, patchRatio ρ ρ₁ a c z • y.2.1, patchRatio ρ ρ₁ a c z • y.2.2) -
        patchRatio ρ ρ₁ a c z • M₁ (a⁻¹ • (z - c)) y‖ ≤ δ * ‖y‖)
    {x : Lp (V × V × V) p (areaMeasure U₁ ρ₁)} {Tx Ix : Lp (V × V × V) p (areaMeasure U ρ)}
    {g : Lp W p (areaMeasure U ρ)}
    (hTx : Tx =ᵐ[areaMeasure U ρ] fun z ↦ jetCoeff V ρ ρ₁ a c β z (x (a⁻¹ • (z - c))))
    (hIx : Ix =ᵐ[areaMeasure U ρ] fun z ↦
      (tsupport β).indicator (fun _ ↦ ContinuousLinearMap.id ℝ (V × V × V)) z (x (a⁻¹ • (z - c))))
    (hxae : ∀ᵐ w ∂areaMeasure U₁ ρ₁, c + a • w ∈ tsupport β →
      M₁ w (x w) = A.indicator (fun z ↦ (patchRatio ρ ρ₁ a c z)⁻¹ • g z) (c + a • w)) :
    ‖jetOperator p (areaMeasure U ρ) M Tx - Lp.indicatorMultiplication ℝ p h.measurableSet g‖ ≤
      δ * (1 + B) * ‖Ix‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (jetOperator p (areaMeasure U ρ) M
      Tx)
      (Lp.indicatorMultiplication ℝ p h.measurableSet g),
    coeFn_jetOperator hM Tx, hTx,
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) h.measurableSet g, hIx,
    h.ae_comp hρ hρ₁ hC hxae, hMM, hMB, ae_areaMeasure_mem hρ.isOpen.measurableSet]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hz
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅]
  by_cases hzβ : z ∈ tsupport β
  swap
  · -- Off the support of the cutoff both sides vanish.
    have hzA : z ∉ A := fun hzA ↦ hzβ (subset_tsupport β (by
      rw [Function.mem_support, h.eq_one z hz hzA]; exact one_ne_zero))
    simp [jetCoeff_eq_zero_of_notMem hzβ, hzA, hzβ]
  have h₆' := h₆ hzβ (by rwa [smul_inv_smul₀ h.ne_zero, add_sub_cancel])
  rw [smul_inv_smul₀ h.ne_zero, add_sub_cancel] at h₆'
  have hA : A.indicator g z = β z • patchRatio ρ ρ₁ a c z • M₁ (a⁻¹ • (z - c))
      (x (a⁻¹ • (z - c))) := by
    rw [h₆']
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA, indicator_of_mem hzA, h.eq_one z hz hzA, one_smul,
        smul_inv_smul₀ (h.patchRatio_ne_zero hρ hρ₁ hz hzβ)]
    · rw [indicator_of_notMem hzA, indicator_of_notMem hzA, smul_zero, smul_zero]
  rw [hA, indicator_of_mem hzβ, ContinuousLinearMap.id_apply]
  exact h.norm_apply_jetCoeff_sub_le hρ hz hzβ hδ h₈ (h₇ hzβ) _

/-- **The local solution on a patch.** Cutting off the solution of the equation of the piece for the
restriction of `g` to `A` gives a section `S g` of `U` with `M (S g) = 1_A g` up to an error of size
`O(δ) ‖g‖`. -/
private theorem exists_local_solution (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁) (hC : 1 ≤ C)
    (hδ : 0 ≤ δ) (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {M M₁ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ)) {B K : ℝ} (hB : 0 ≤ B)
    (hMB : ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ B) (hM₁ : MemLp M₁ ∞ (areaMeasure U₁ ρ₁))
    (hMM : ∀ᵐ z ∂areaMeasure U ρ, z ∈ tsupport β → ∀ y : V × V × V,
      ‖M z (y.1, patchRatio ρ ρ₁ a c z • y.2.1, patchRatio ρ ρ₁ a c z • y.2.2) -
        patchRatio ρ ρ₁ a c z • M₁ (a⁻¹ • (z - c)) y‖ ≤ δ * ‖y‖)
    {Q : Lp W p (areaMeasure U₁ ρ₁) →L[ℝ] W1p V U₁ ρ₁ p}
    (hQ : ((jetOperator p (areaMeasure U₁ ρ₁) M₁).comp (W1p V U₁ ρ₁ p).subtypeL).comp Q =
      ContinuousLinearMap.id ℝ _) (hQK : ‖Q‖ ≤ K) :
    ∃ S : Lp W p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p, ‖S‖ ≤ (C + δ) * C * K * (C * C) ∧
      ∀ g, ‖jetOperator p (areaMeasure U ρ) M (S g : Lp (V × V × V) p (areaMeasure U ρ)) -
        Lp.indicatorMultiplication ℝ p h.measurableSet g‖ ≤
          δ * (1 + B) * C * K * (C * C) * ‖g‖ := by
  have hC₀ : 0 ≤ C := by linarith
  have hK : 0 ≤ K := Q.opNorm_nonneg.trans hQK
  have hT := (isClosed_tsupport β).measurableSet
  obtain ⟨T, hT', hTn⟩ := h.exists_transplant (V := V) (p := p) hρ hρ₁ hC hδ
  obtain ⟨P, hP, hPn⟩ := h.exists_restrict (W := W) (p := p) hρ hρ₁ hC
  -- The jets of the piece, read on the support of the cutoff.
  obtain ⟨I, hI, hIn⟩ := Lp.exists_weightedComp (p := p) (μ := areaMeasure U ρ)
    (ν := areaMeasure U₁ ρ₁) (θ := fun z ↦ a⁻¹ • (z - c)) (s := tsupport β)
    hT.nullMeasurableSet (by fun_prop) ENNReal.ofReal_ne_top
    (h.map_restrict_areaMeasure_le hρ hρ₁ hC₀)
    (N := (tsupport β).indicator fun _ ↦ ContinuousLinearMap.id ℝ (V × V × V))
    (aestronglyMeasurable_const.indicator hT) zero_le_one
    (.of_forall fun z ↦ (norm_indicator_le_norm_self _ _).trans ContinuousLinearMap.norm_id_le)
    (.of_forall fun z hz ↦ indicator_of_notMem hz _)
  have hQP (g : Lp W p (areaMeasure U ρ)) : ‖Q (P g)‖ ≤ K * (C * C) * ‖g‖ := by
    refine (Q.le_of_opNorm_le hQK _).trans ?_
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left (P.le_of_opNorm_le hPn g) hK
  refine ⟨T.comp (Q.comp P), ?_, fun g ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    refine (T.le_of_opNorm_le hTn _).trans ?_
    calc _ ≤ (C + δ) * C * (K * (C * C) * ‖g‖) :=
          mul_le_mul_of_nonneg_left (hQP g) (by positivity)
      _ = _ := by ring
  set x := Q (P g)
  -- On the piece the local solution solves the equation.
  have hx : jetOperator p (areaMeasure U₁ ρ₁) M₁ (x : Lp (V × V × V) p (areaMeasure U₁ ρ₁)) =
      P g := congr($hQ (P g))
  have hxae : ∀ᵐ w ∂areaMeasure U₁ ρ₁, c + a • w ∈ tsupport β →
      M₁ w ((x : Lp (V × V × V) p (areaMeasure U₁ ρ₁)) w) =
        A.indicator (fun z ↦ (patchRatio ρ ρ₁ a c z)⁻¹ • g z) (c + a • w) := by
    filter_upwards [coeFn_jetOperator hM₁ (x : Lp (V × V × V) p (areaMeasure U₁ ρ₁)), hP g]
      with w h₁ h₂ hw
    rw [← h₂ hw, ← h₁, hx]
  refine (h.norm_jetOperator_sub_indicator_le hρ hρ₁ hC₀ hδ hM hMB hMM (hT' x) (hI x) hxae).trans
    ?_
  have hIx := (I.le_of_opNorm_le (hIn.trans (mul_le_mul_of_nonneg_left
    (toReal_ofReal_rpow_le hC) zero_le_one)) (x : Lp (V × V × V) p (areaMeasure U₁ ρ₁)))
  rw [one_mul, Submodule.norm_coe] at hIx
  calc _ ≤ δ * (1 + B) * (C * (K * (C * C) * ‖g‖)) := by
        exact mul_le_mul_of_nonneg_left (hIx.trans (mul_le_mul_of_nonneg_left (hQP g) hC₀))
          (by positivity)
    _ = _ := by ring

/-- The coefficient field on the patched domain is bounded in terms of that of a piece on the
support of its cutoff. -/
private theorem norm_le_of_mem (hρ : IsWeight U ρ) (hρ₁ : IsWeight U₁ ρ₁) (hC : 1 ≤ C)
    (hδ₁ : δ ≤ 1) (h : IsPatch U ρ U₁ ρ₁ a c β A C δ) {z : ℝ × ℝ} (hz : z ∈ U)
    (hzβ : z ∈ tsupport β) {m m₁ : V × V × V →L[ℝ] W} {B : ℝ} (hm₁ : ‖m₁‖ ≤ B)
    (hmm : ∀ y : V × V × V, ‖m (y.1, patchRatio ρ ρ₁ a c z • y.2.1,
      patchRatio ρ ρ₁ a c z • y.2.2) - patchRatio ρ ρ₁ a c z • m₁ y‖ ≤ δ * ‖y‖) :
    ‖m‖ ≤ (1 + C * B) * C := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hm₁
  have hκ := h.patchRatio_ne_zero hρ hρ₁ hz hzβ
  have hκC := h.abs_patchRatio_le hρ hρ₁ hC hz hzβ
  have hκC' := h.abs_inv_patchRatio_le hρ hρ₁ hC hz hzβ
  set κ := patchRatio ρ ρ₁ a c z
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  -- Rescale the derivative components of the jet.
  set y' : V × V × V := (y.1, κ⁻¹ • y.2.1, κ⁻¹ • y.2.2)
  have hy' : ‖y'‖ ≤ C * ‖y‖ := by
    have hd {v : V} (hv : ‖v‖ ≤ ‖y‖) : ‖κ⁻¹ • v‖ ≤ C * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hκC' hv (norm_nonneg _) (by linarith)
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2
      ⟨hd ((norm_fst_le _).trans (norm_snd_le _)), hd ((norm_snd_le _).trans (norm_snd_le _))⟩⟩
    exact (norm_fst_le y).trans (le_mul_of_one_le_left (norm_nonneg _) hC)
  have hyy : (y'.1, κ • y'.2.1, κ • y'.2.2) = y := by simp [y', smul_inv_smul₀ hκ]
  have hm := hmm y'
  rw [hyy] at hm
  have hm₁' : ‖κ • m₁ y'‖ ≤ C * (B * ‖y'‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hκC (m₁.le_of_opNorm_le hm₁ y') (norm_nonneg _) (by linarith)
  calc ‖m y‖ ≤ ‖κ • m₁ y'‖ + ‖m y - κ • m₁ y'‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ C * (B * ‖y'‖) + 1 * ‖y'‖ :=
        add_le_add hm₁' (hm.trans (mul_le_mul_of_nonneg_right hδ₁ (norm_nonneg _)))
    _ = (1 + C * B) * ‖y'‖ := by ring
    _ ≤ (1 + C * B) * (C * ‖y‖) := mul_le_mul_of_nonneg_left hy' (by positivity)
    _ = _ := by ring

end IsPatch

/-! ### Right inverses from patches -/

/-- The restrictions of an `Lᵖ` function to the members of a finite measurable partition of `U` add
up to the function. -/
private theorem sum_indicatorMultiplication_eq {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hU : MeasurableSet U) {A : ι → Set (ℝ × ℝ)} (hAm : ∀ i, MeasurableSet (A i))
    (hA : ∀ z ∈ U, ∃! i, z ∈ A i) (g : Lp W p (areaMeasure U ρ)) :
    ∑ i, Lp.indicatorMultiplication ℝ p (hAm i) g = g := by
  refine Lp.ext ?_
  filter_upwards [ae_areaMeasure_mem hU, Lp.coeFn_fun_finsetSum Finset.univ fun i ↦
    Lp.indicatorMultiplication ℝ p (hAm i) g,
    ae_all_iff.2 fun i ↦ Lp.indicatorMultiplication_ae (𝕜 := ℝ) (hAm i) g] with z hz h₁ h₂
  obtain ⟨i, hi, huniq⟩ := hA z hz
  rw [h₁, Finset.sum_eq_single i, h₂ i, indicator_of_mem hi]
  · intro j _ hj
    rw [h₂ j, indicator_of_notMem fun hzj ↦ hj (huniq j hzj)]
  · simp

/-- The coefficient field on the patched domain is bounded in terms of those of the pieces. -/
private theorem ae_norm_le_of_forall_isPatch {ι : Type*} [Countable ι] (hρ : IsWeight U ρ)
    {U₁ : ι → Set (ℝ × ℝ)} {ρ₁ : ι → ℝ × ℝ → ℝ} (hρ₁ : ∀ i, IsWeight (U₁ i) (ρ₁ i)) (hC : 1 ≤ C)
    (hδ₁ : δ ≤ 1) {a : ι → ℝ} {c : ι → ℝ × ℝ} {β : ι → ℝ × ℝ → ℝ} {A : ι → Set (ℝ × ℝ)}
    (h : ∀ i, IsPatch U ρ (U₁ i) (ρ₁ i) (a i) (c i) (β i) (A i) C δ) (hA : ∀ z ∈ U, ∃! i, z ∈ A i)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} {M₁ : ι → ℝ × ℝ → V × V × V →L[ℝ] W} {B : ℝ}
    (hM₁B : ∀ i, ∀ᵐ w ∂areaMeasure (U₁ i) (ρ₁ i), ‖M₁ i w‖ ≤ B)
    (hMM : ∀ i, ∀ᵐ z ∂areaMeasure U ρ, z ∈ tsupport (β i) → ∀ y : V × V × V,
      ‖M z (y.1, patchRatio ρ (ρ₁ i) (a i) (c i) z • y.2.1,
          patchRatio ρ (ρ₁ i) (a i) (c i) z • y.2.2) -
        patchRatio ρ (ρ₁ i) (a i) (c i) z • M₁ i ((a i)⁻¹ • (z - c i)) y‖ ≤ δ * ‖y‖) :
    ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ (1 + C * B) * C := by
  filter_upwards [ae_areaMeasure_mem hρ.isOpen.measurableSet, ae_all_iff.2 hMM, ae_all_iff.2 fun i ↦
    (h i).ae_comp hρ (hρ₁ i) (by linarith) (hM₁B i)] with z hz h₁ h₂
  obtain ⟨i, hi, -⟩ := hA z hz
  have hzβ : z ∈ tsupport (β i) := subset_tsupport _ (by
    rw [Function.mem_support, (h i).eq_one z hz hi]; exact one_ne_zero)
  exact (h i).norm_le_of_mem hρ (hρ₁ i) hC hδ₁ hz hzβ (h₂ i hzβ) (h₁ i hzβ)

/-- **Patching right inverses.** For every comparison constant `C ≥ 1`, bound `B` of the
coefficients and bound `K` of the right inverses there are a tolerance `δ > 0` and a constant `C'`,
depending only on them and on the number of pieces, with the following property. Let `U` be a domain
with a weight `ρ`, let finitely many domains `Uᵢ` with weights `ρᵢ`, moved by the homotheties `w ↦
cᵢ + aᵢ w`, be patches of `U` for cutoffs `βᵢ` of slope at most `δ` and sets `Aᵢ` which partition
`U` (`TauCeti.ConformalSobolev.IsPatch`), and let `M` and `Mᵢ` be coefficient fields on orthonormal
jets over `U` and `Uᵢ`, with `‖Mᵢ‖ ≤ B`, which match over the support of `βᵢ` up to `δ`: for the
ratio of scales `κᵢ` (`TauCeti.ConformalSobolev.patchRatio`),

`‖M(z)(v, κᵢ v', κᵢ v'') - κᵢ Mᵢ((z - cᵢ) / aᵢ)(v, v', v'')‖ ≤ δ ‖(v, v', v'')‖`.

If the first-order operators `Dᵢ : W^{1,p}_0(Uᵢ, V) → Lᵖ(Uᵢ, W)` of the `Mᵢ` have right inverses of
norm at most `K`, then the operator `D : W^{1,p}_0(U, V) → Lᵖ(U, W)` of `M` has a right inverse of
norm at most `C'`. In particular the bound does not change along a family of domains, such as the
plumbed spheres of growing neck length, whose pieces have the same constants. -/
theorem exists_pos_forall_exists_rightInverse_jetOperator_of_isPatch
    (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (ι : Type*) [Finite ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {C : ℝ} (hC : 1 ≤ C) {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ δ > 0, ∃ C' : ℝ, ∀ {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (_ : IsWeight U ρ)
      {U₁ : ι → Set (ℝ × ℝ)} {ρ₁ : ι → ℝ × ℝ → ℝ} (_ : ∀ i, IsWeight (U₁ i) (ρ₁ i))
      {a : ι → ℝ} {c : ι → ℝ × ℝ} {β : ι → ℝ × ℝ → ℝ} {A : ι → Set (ℝ × ℝ)}
      (_ : ∀ i, IsPatch U ρ (U₁ i) (ρ₁ i) (a i) (c i) (β i) (A i) C δ)
      (_ : ∀ z ∈ U, ∃! i, z ∈ A i)
      {M : ℝ × ℝ → V × V × V →L[ℝ] W} (_ : AEStronglyMeasurable M (areaMeasure U ρ))
      {M₁ : ι → ℝ × ℝ → V × V × V →L[ℝ] W} (_ : ∀ i, MemLp (M₁ i) ∞ (areaMeasure (U₁ i) (ρ₁ i)))
      (_ : ∀ i, ∀ᵐ w ∂areaMeasure (U₁ i) (ρ₁ i), ‖M₁ i w‖ ≤ B)
      (_ : ∀ i, ∀ᵐ z ∂areaMeasure U ρ, z ∈ tsupport (β i) → ∀ y : V × V × V,
        ‖M z (y.1, patchRatio ρ (ρ₁ i) (a i) (c i) z • y.2.1,
            patchRatio ρ (ρ₁ i) (a i) (c i) z • y.2.2) -
          patchRatio ρ (ρ₁ i) (a i) (c i) z • M₁ i ((a i)⁻¹ • (z - c i)) y‖ ≤ δ * ‖y‖)
      {Q : ∀ i, Lp W p (areaMeasure (U₁ i) (ρ₁ i)) →L[ℝ] W1p V (U₁ i) (ρ₁ i) p}
      (_ : ∀ i, ((jetOperator p (areaMeasure (U₁ i) (ρ₁ i)) (M₁ i)).comp
        (W1p V (U₁ i) (ρ₁ i) p).subtypeL).comp (Q i) = ContinuousLinearMap.id ℝ _)
      (_ : ∀ i, ‖Q i‖ ≤ K),
      ∃ Q' : Lp W p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
        ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).comp Q' =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q'‖ ≤ C' := by
  cases nonempty_fintype ι
  -- The bound of `M`, and the tolerance for which the patched inverse is an approximate one.
  set B' := (1 + C * B) * C
  have hB' : 0 ≤ B' := by positivity
  set D := (Fintype.card ι : ℝ) * ((1 + B') * C * K * (C * C))
  have hD : 0 ≤ D := by positivity
  refine ⟨min 1 (2 * (D + 1))⁻¹, by positivity,
    2 * ((Fintype.card ι : ℝ) * ((C + 1) * C * K * (C * C))), ?_⟩
  set δ := min 1 (2 * (D + 1))⁻¹
  have hδ₀ : 0 ≤ δ := by positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδD : D * δ ≤ 1 / 2 := by
    calc D * δ ≤ (D + 1) * (2 * (D + 1))⁻¹ :=
          mul_le_mul (by linarith) (min_le_right _ _) hδ₀ (by positivity)
      _ = 1 / 2 := by field_simp
  intro U ρ hρ U₁ ρ₁ hρ₁ a c β A h hA M hM M₁ hM₁ hM₁B hMM Q hQ hQK
  have hU := hρ.isOpen.measurableSet
  have hMB := ae_norm_le_of_forall_isPatch hρ hρ₁ hC hδ₁ h hA hM₁B hMM
  have hM' : MemLp M ∞ (areaMeasure U ρ) := memLp_top_of_bound hM B' hMB
  choose S hSn hS using fun i ↦ (h i).exists_local_solution hρ (hρ₁ i) hC hδ₀ hM' hB' hMB
    (hM₁ i) (hMM i) (hQ i) (hQK i)
  -- The sum of the local solutions is an approximate right inverse.
  have happ : ‖((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).comp (∑ i, S i) -
      ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_).trans hδD
    have hg : (((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL).comp (∑ i, S i) -
        ContinuousLinearMap.id ℝ (Lp W p (areaMeasure U ρ))) g =
          ∑ i, (jetOperator p (areaMeasure U ρ) M (S i g : Lp (V × V × V) p (areaMeasure U ρ)) -
            Lp.indicatorMultiplication ℝ p (h i).measurableSet g) := by
      rw [Finset.sum_sub_distrib, sum_indicatorMultiplication_eq hU _ hA g]
      simp
    rw [hg]
    refine (norm_sum_le_of_le _ fun i _ ↦ hS i g).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  obtain ⟨Q', hQ', hQ'n⟩ := ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_le_half
    _ (∑ i, S i) happ
  refine ⟨Q', hQ', hQ'n.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)⟩
  refine (norm_sum_le_of_le _ fun i _ ↦ (hSn i).trans ?_).trans_eq
    (b := ∑ _ : ι, (C + 1) * C * K * (C * C)) (by simp)
  gcongr

end TauCeti.ConformalSobolev
