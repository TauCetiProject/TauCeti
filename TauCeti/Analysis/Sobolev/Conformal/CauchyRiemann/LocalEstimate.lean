/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.WeakJet
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.Conformal.Averaging
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Estimate
import TauCeti.Analysis.Sobolev.WeakDeriv.Dilation
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Interior estimates for Cauchy–Riemann operators on the balls of a conformal metric

Let `ρ` be a conformal weight on an open set `U` of the plane. A coefficient field `M` on jets is a
**Cauchy–Riemann field** (`TauCeti.ConformalSobolev.IsCauchyRiemannField`) of complex structures `J`
when it is bounded and has the principal part of `∂s + J ∂t`, so that the first-order operator of
`M` on orthonormal jets is `ρ^(-1/2) (∂s + J ∂t) + A` for a bounded field `A`, and when `J` is
bounded with bounded gradient in the metric. Linearized Floer operators are of this form.

Suppose that `ρ` stays within a constant factor of `ρ z` on the ball of radius `c / √(ρ z)` about
every point `z` of `U`. This file proves, for `1 < p < ∞`, the interior estimate

`‖f‖_{Lᵖ(B'(z))} ≤ K (‖M f‖_{Lᵖ(B(z))} + ‖ξ‖_{L²(B(z))})`

for weak jets `f = (ξ, ξ_s, ξ_t)`, where `B(z)` is that ball and `B'(z)` the ball of half the
radius, with a constant `K` independent of `z`
(`TauCeti.ConformalSobolev.IsCauchyRiemannField.exists_eLpNorm_restrict_ball_le`).

**Proof.** In the coordinate `w ↦ z + (c / √(ρ z)) w` on the unit square, the operator becomes a
Cauchy–Riemann operator whose coefficients are bounded independently of `z`, and the area measure
is comparable with Lebesgue measure. The estimate is then the interior estimate for Cauchy–Riemann
operators with rough coefficients, which is uniform in the bound of the coefficients.

## Main definitions

* `TauCeti.ConformalSobolev.IsCauchyRiemannField`: Cauchy–Riemann coefficient fields.

## Main results

* `TauCeti.ConformalSobolev.isCauchyRiemannField_const`: bounded coefficient fields with the
  principal part of a constant complex structure.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.exists_eLpNorm_restrict_ball_le`: the interior
  estimate on the balls of the metric.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.4
  and Section 3.1, on elliptic estimates for real linear Cauchy–Riemann operators.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {c C : ℝ} {p : ℝ≥0∞}

/-! ### The rescaled coordinate on a ball -/

section Rescale

/-- The coordinate `w ↦ r w + z` from the complex plane, in its real coordinates, onto the plane. -/
private def rescale (r : ℝ) (z : ℝ × ℝ) (w : ℂ) : ℝ × ℝ := r • Complex.equivRealProdCLM w + z

/-- The rescaled coordinate carries Lebesgue measure to `r⁻²` times Lebesgue measure. -/
private theorem map_rescale {r : ℝ} (hr : 0 < r) (z : ℝ × ℝ) :
    (volume : Measure ℂ).map (rescale r z) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h : rescale r z = (· + z) ∘ (r • ·) ∘ Complex.equivRealProdCLM := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
    Complex.equivRealProdCLM.continuous.measurable,
    Complex.measurePreserving_equivRealProdCLM.map_eq,
    Measure.map_addHaar_smul _ hr.ne', Measure.map_smul _ (by fun_prop), map_add_right_eq_self,
    Module.finrank_prod, Module.finrank_self, abs_of_nonneg (by positivity)]

private theorem continuous_rescale (r : ℝ) (z : ℝ × ℝ) : Continuous (rescale r z) :=
  (Complex.equivRealProdCLM.continuous.const_smul r).add continuous_const

/-- The unit square in the complex plane, the preimage of the ball of radius `r` about `z`. -/
private def unitSquare (t : ℝ) : Opens ℂ :=
  ⟨Complex.equivRealProdCLM ⁻¹' ball 0 t, isOpen_ball.preimage Complex.equivRealProdCLM.continuous⟩

private theorem preimage_rescale_ball {r : ℝ} (hr : 0 < r) (z : ℝ × ℝ) (t : ℝ) :
    rescale r z ⁻¹' ball z (r * t) = unitSquare t := by
  ext w
  simp [rescale, unitSquare, abs_of_pos hr, hr]

private theorem map_rescale_restrict {r : ℝ} (hr : 0 < r) (z : ℝ × ℝ) (t : ℝ) :
    (volume.restrict (unitSquare t : Set ℂ)).map (rescale r z) =
      ENNReal.ofReal (r ^ 2)⁻¹ • volume.restrict (ball z (r * t)) := by
  rw [← preimage_rescale_ball hr z, ← Measure.restrict_map (continuous_rescale r z).measurable
    measurableSet_ball, map_rescale hr, Measure.restrict_smul]

/-- On a measurable subset of `U`, the area measure is Lebesgue measure with the density `ρ`. -/
private theorem restrict_areaMeasure_eq {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsU : s ⊆ U) :
    (areaMeasure U ρ).restrict s =
      (volume.restrict s).withDensity fun z ↦ ENNReal.ofReal (ρ z) := by
  rw [areaMeasure_def, restrict_withDensity hs, Measure.restrict_restrict hs, inter_eq_left.2 hsU]

section Compare

variable (hρ : IsWeight U ρ) (hc : 0 < c)
  (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
  {z : ℝ × ℝ} (hz : z ∈ U) {t : ℝ} (ht : t ≤ 1)

include hρ hc hC hz

omit hc hC in
private theorem radius_sq : (c / √(ρ z)) ^ 2 = c ^ 2 / ρ z := by
  rw [div_pow, Real.sq_sqrt (hρ.pos z hz).le]

include ht in
omit hC in
private theorem ball_mul_subset : ball z (c / √(ρ z) * t) ⊆ ball z (c / √(ρ z)) :=
  ball_subset_ball (mul_le_of_le_one_right (div_pos hc (Real.sqrt_pos.2 (hρ.pos z hz))).le ht)

include ht in
/-- Lebesgue measure in the rescaled coordinate of a ball is at most a constant times the area. -/
private theorem map_rescale_restrict_le :
    (volume.restrict (unitSquare t : Set ℂ)).map (rescale (c / √(ρ z)) z) ≤
      ENNReal.ofReal (C / c ^ 2) • (areaMeasure U ρ).restrict (ball z (c / √(ρ z) * t)) := by
  have hC0 : 0 < C := one_pos.trans_le (hρ.one_le_of_ball hc hC hz)
  have hpos := hρ.pos z hz
  have hsub := ball_mul_subset hρ hc hz ht
  rw [map_rescale_restrict (div_pos hc (Real.sqrt_pos.2 hpos)), restrict_areaMeasure_eq
    measurableSet_ball fun y hy ↦ (hC z hz y (hsub hy)).1, radius_sq hρ hz]
  calc ENNReal.ofReal (c ^ 2 / ρ z)⁻¹ • volume.restrict (ball z (c / √(ρ z) * t))
      = ENNReal.ofReal (C / c ^ 2) • (volume.restrict (ball z (c / √(ρ z) * t))).withDensity
          fun _ ↦ ENNReal.ofReal (ρ z / C) := by
        rw [withDensity_const, smul_smul, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
    _ ≤ _ := by
        gcongr
        exact withDensity_mono ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
          ENNReal.ofReal_le_ofReal ((div_le_iff₀' hC0).2 (hC z hz y (hsub hy)).2.2))

include ht in
/-- The area of a ball is at most a constant times Lebesgue measure in the rescaled coordinate. -/
private theorem restrict_le_map_rescale :
    (areaMeasure U ρ).restrict (ball z (c / √(ρ z) * t)) ≤ ENNReal.ofReal (C * c ^ 2) •
      (volume.restrict (unitSquare t : Set ℂ)).map (rescale (c / √(ρ z)) z) := by
  have hC0 : 0 < C := one_pos.trans_le (hρ.one_le_of_ball hc hC hz)
  have hpos := hρ.pos z hz
  have hsub := ball_mul_subset hρ hc hz ht
  rw [map_rescale_restrict (div_pos hc (Real.sqrt_pos.2 hpos)), restrict_areaMeasure_eq
    measurableSet_ball fun y hy ↦ (hC z hz y (hsub hy)).1, radius_sq hρ hz, smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  refine (withDensity_mono (g := fun _ ↦ ENNReal.ofReal (C * ρ z))
    ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
      ENNReal.ofReal_le_ofReal (hC z hz y (hsub hy)).2.1)).trans_eq ?_
  rw [withDensity_const]
  congr 2
  field_simp

/-- The rescaled coordinate of a ball is quasi-measure-preserving into the area measure. -/
private theorem quasiMeasurePreserving_rescale :
    QuasiMeasurePreserving (rescale (c / √(ρ z)) z)
      (volume.restrict (unitSquare 1 : Set ℂ)) (areaMeasure U ρ) :=
  ⟨(continuous_rescale _ _).aemeasurable,
    ((Measure.absolutelyContinuous_of_le (map_rescale_restrict_le hρ hc hC hz le_rfl)).trans
      (Measure.smul_absolutelyContinuous (c := ENNReal.ofReal (C / c ^ 2)))).trans
        Measure.restrict_le_self.absolutelyContinuous⟩

include ht in
/-- The `L^q` norm in the rescaled coordinate is at most a constant times the norm on the ball. -/
private theorem eLpNorm_comp_rescale_le {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞} (hq : q ≠ ∞)
    {G : ℝ × ℝ → E} (hG : AEStronglyMeasurable G (areaMeasure U ρ)) :
    eLpNorm (G ∘ rescale (c / √(ρ z)) z) q (volume.restrict (unitSquare t : Set ℂ)) ≤
      ENNReal.ofReal (C / c ^ 2) ^ (1 / q).toReal *
        eLpNorm G q ((areaMeasure U ρ).restrict (ball z (c / √(ρ z) * t))) := by
  have hle := map_rescale_restrict_le hρ hc hC hz ht
  have hGm := (hG.restrict (s := ball z (c / √(ρ z) * t)))
  rw [← eLpNorm_map_measure ((hGm.smul_measure _).mono_measure hle)
    (continuous_rescale _ _).aemeasurable]
  refine (eLpNorm_mono_measure G hle).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top hq _ _ hGm, smul_eq_mul]

include ht in
/-- The `L^q` norm on the ball is at most a constant times the norm in the rescaled coordinate. -/
private theorem eLpNorm_restrict_ball_le {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    (hq : q ≠ ∞) {G : ℝ × ℝ → E} (hG : AEStronglyMeasurable G (areaMeasure U ρ)) :
    eLpNorm G q ((areaMeasure U ρ).restrict (ball z (c / √(ρ z) * t))) ≤
      ENNReal.ofReal (C * c ^ 2) ^ (1 / q).toReal *
        eLpNorm (G ∘ rescale (c / √(ρ z)) z) q (volume.restrict (unitSquare t : Set ℂ)) := by
  have hGm : AEStronglyMeasurable G
      ((volume.restrict (unitSquare t : Set ℂ)).map (rescale (c / √(ρ z)) z)) :=
    ((hG.restrict (s := ball z (c / √(ρ z) * t))).smul_measure _).mono_measure
      (map_rescale_restrict_le hρ hc hC hz ht)
  rw [← eLpNorm_map_measure hGm (continuous_rescale _ _).aemeasurable]
  refine (eLpNorm_mono_measure G (restrict_le_map_rescale hρ hc hC hz ht)).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top hq _ _ hGm, smul_eq_mul]

/-- The factor `r √ρ` between the plane and the metric is bounded above and below on the ball. -/
private theorem radius_mul_sqrt_le {y : ℝ × ℝ} (hy : y ∈ ball z (c / √(ρ z))) :
    c / √(ρ z) * √(ρ y) ≤ c * √C ∧ 1 ≤ √C / c * (c / √(ρ z) * √(ρ y)) := by
  have hC0 : 0 < C := one_pos.trans_le (hρ.one_le_of_ball hc hC hz)
  have hs := Real.sqrt_pos.2 (hρ.pos z hz)
  obtain ⟨-, h₁, h₂⟩ := hC z hz y hy
  have h₁' := Real.sqrt_le_sqrt h₁
  have h₂' := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_mul hC0.le] at h₁' h₂'
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁' hc.le
  · rw [show √C / c * (c / √(ρ z) * √(ρ y)) = √C * √(ρ y) / √(ρ z) by field_simp, le_div_iff₀ hs,
      one_mul]
    exact h₂'

end Compare

end Rescale

/-! ### Cauchy–Riemann fields and the local estimate -/

/-- A coefficient field `M` on jets is a **Cauchy–Riemann field** of the complex structures `J` over
`U`, for the metric `ρ (ds² + dt²)`, when it is essentially bounded and `M (0, b, d) = b + J d`, so
that `M` applied to the orthonormal jet of `ξ` is `ρ^(-1/2) (∂s ξ + J ∂t ξ) + S ξ` for a bounded
field `S`, and when `J² = -1` and `J` is `C¹` on `U`, bounded and with bounded gradient in the
metric. -/
structure IsCauchyRiemannField [NormedSpace ℝ V] (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V →L[ℝ] V) (M : ℝ × ℝ → V × V × V →L[ℝ] V) : Prop where
  /-- The complex structures are `C¹` on `U`. -/
  contDiffOn : ContDiffOn ℝ 1 J U
  /-- The complex structures square to `-1`. -/
  mul_self : ∀ z ∈ U, J z * J z = -1
  /-- The complex structures and their gradient in the metric are bounded. -/
  exists_norm_le : ∃ B : ℝ, ∀ z ∈ U, ‖J z‖ ≤ B ∧ ‖fderiv ℝ J z‖ ≤ B * √(ρ z)
  /-- The coefficient field is essentially bounded. -/
  memLp : MemLp M ∞ (areaMeasure U ρ)
  /-- The principal part of the coefficient field is that of `∂s + J ∂t`. -/
  apply_eq : ∀ᵐ z ∂areaMeasure U ρ, ∀ b d, M z (0, b, d) = b + J z d

/-- A coefficient field which is essentially bounded for Lebesgue measure on `U` and has the
principal part of `∂s + J₀ ∂t`, for a constant complex structure `J₀`, is a Cauchy–Riemann field. -/
theorem isCauchyRiemannField_const [NormedSpace ℝ V] {J₀ : V →L[ℝ] V} (hJ₀ : J₀ * J₀ = -1)
    {M : ℝ × ℝ → V × V × V →L[ℝ] V} (hM : MemLp M ∞ (volume.restrict U))
    (hprin : ∀ᵐ z ∂volume.restrict U, ∀ b d, M z (0, b, d) = b + J₀ d) :
    IsCauchyRiemannField U ρ (fun _ ↦ J₀) M where
  contDiffOn := contDiffOn_const
  mul_self _ _ := hJ₀
  exists_norm_le := ⟨‖J₀‖, fun z _ ↦ ⟨le_rfl, by
    rw [fderiv_const_apply]
    exact ContinuousLinearMap.opNorm_zero.trans_le (by positivity)⟩⟩
  memLp := MeasureTheory.MemLp.mono_ac_top hM areaMeasure_absolutelyContinuous
  apply_eq := areaMeasure_absolutelyContinuous.ae_le hprin

section Estimate

variable [InnerProductSpace ℝ V]

/-- The weak derivative of the value of a weak jet in the rescaled coordinate of a ball. -/
private theorem IsWeakJet.hasWeakFDerivOn_rescale {hU : IsOpen U} {f : ℝ × ℝ → V × V × V}
    (hf : IsWeakJet hU ρ f) {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} (hzU : ball z r ⊆ U) :
    HasWeakFDerivOn volume (unitSquare 1) (fun w ↦ (f (rescale r z w)).1) fun w ↦
      (r • jetForm ρ f (rescale r z w)).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h₁ := (isWeakJet_iff.1 hf).comp_add_right (h := z) (V := ⟨ball 0 r, isOpen_ball⟩)
    fun y hy ↦ hzU (by simpa using hy)
  have h₂ := h₁.comp_smul (U := ⟨ball 0 1, isOpen_ball⟩) hr.ne' fun y hy ↦ by
    simpa [norm_smul, abs_of_pos hr, hr] using hy
  exact h₂.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := volume)
    (U := unitSquare 1) Complex.equivRealProdCLM fun w hw ↦ hw

/-- The rescaled coordinate preserves local `Lᵖ` membership. -/
private theorem memLpLoc_comp_rescale {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    {G : ℝ × ℝ → E} (hG : MemLpLoc q U G) {r : ℝ} (hr : 0 < r) {z : ℝ × ℝ} (hzU : ball z r ⊆ U) :
    MemLpLoc q (unitSquare 1 : Set ℂ) fun w ↦ G (rescale r z w) := by
  let Φ : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight z))
  have h : (volume : Measure ℂ).map Φ = ENNReal.ofReal (r ^ 2)⁻¹ • volume := map_rescale hr z
  have h' := (Φ.memLpLoc_comp_iff (p := q) (U := U) (f := G) (μ := volume)).2 (by
    rw [h, memLpLoc_smul_measure_iff (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top]
    exact hG)
  refine h'.mono_set fun w hw ↦ hzU ?_
  rw [← mul_one r]
  exact (preimage_rescale_ball hr z 1).ge hw

/-- The zeroth-order coefficient of a coefficient field on jets, in the rescaled coordinate of a
ball. -/
private def rescaledZeroth (ρ : ℝ × ℝ → ℝ) (M : ℝ × ℝ → V × V × V →L[ℝ] V) (r : ℝ) (z : ℝ × ℝ)
    (w : ℂ) : V →L[ℝ] V :=
  (r * √(ρ (rescale r z w))) • (M (rescale r z w)).comp (ContinuousLinearMap.inl ℝ V (V × V))

/-- The rescaled complex structures have uniformly bounded norm and gradient. -/
private theorem norm_comp_rescale_le (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    {J : ℝ × ℝ → V →L[ℝ] V} (hJ : ContDiffOn ℝ 1 J U) {B : ℝ}
    (hB : ∀ z ∈ U, ‖J z‖ ≤ B ∧ ‖fderiv ℝ J z‖ ≤ B * √(ρ z)) {z : ℝ × ℝ} (hz : z ∈ U) :
    ContDiffOn ℝ 1 (J ∘ rescale (c / √(ρ z)) z) (unitSquare 1 : Set ℂ) ∧
      ∀ w ∈ (unitSquare 1 : Set ℂ), ‖(J ∘ rescale (c / √(ρ z)) z) w‖ ≤ B ∧
        ‖fderiv ℝ (J ∘ rescale (c / √(ρ z)) z) w‖ ≤
          B * (c * √C) * ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ := by
  have hr : 0 < c / √(ρ z) := div_pos hc (Real.sqrt_pos.2 (hρ.pos z hz))
  have hmem : ∀ w ∈ (unitSquare 1 : Set ℂ), rescale (c / √(ρ z)) z w ∈ ball z (c / √(ρ z)) :=
    fun w hw ↦ by simpa using (preimage_rescale_ball hr z 1).ge hw
  have hd : ∀ w, HasFDerivAt (rescale (c / √(ρ z)) z)
      ((c / √(ρ z)) • (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) w := fun w ↦ by
    unfold rescale
    exact ((Complex.equivRealProdCLM.hasFDerivAt (x := w)).const_smul (c / √(ρ z))).add_const z
  have hsmooth : ContDiff ℝ 1 (rescale (c / √(ρ z)) z) :=
    (Complex.equivRealProdCLM.contDiff.const_smul _).add contDiff_const
  refine ⟨hJ.comp hsmooth.contDiffOn fun w hw ↦ (hC z hz _ (hmem w hw)).1, fun w hw ↦ ?_⟩
  have hU := (hC z hz _ (hmem w hw)).1
  obtain ⟨h₁, h₂⟩ := hB _ hU
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h₁
  refine ⟨h₁, ?_⟩
  have hJd := ((hJ.contDiffAt (hρ.isOpen.mem_nhds hU)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hJd.comp w (hd w)).fderiv]
  have h₃ := (radius_mul_sqrt_le hρ hc hC hz (hmem w hw)).1
  calc ‖(fderiv ℝ J (rescale (c / √(ρ z)) z w)).comp
        ((c / √(ρ z)) • (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))‖
      ≤ B * √(ρ (rescale (c / √(ρ z)) z w)) * (c / √(ρ z) *
          ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        gcongr
    _ = B * (c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w))) *
          ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ := by ring
    _ ≤ _ := by gcongr

/-- The zeroth-order coefficient of a Cauchy–Riemann field in the rescaled coordinates of the balls
of the metric is bounded, uniformly in the ball. -/
private theorem eLpNorm_rescaledZeroth_le {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : MemLp M ∞ (areaMeasure U ρ)) (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    {z : ℝ × ℝ} (hz : z ∈ U) :
    AEStronglyMeasurable (rescaledZeroth ρ M (c / √(ρ z)) z)
        (volume.restrict (unitSquare 1 : Set ℂ)) ∧
      eLpNorm (rescaledZeroth ρ M (c / √(ρ z)) z) ∞ (volume.restrict (unitSquare 1 : Set ℂ)) ≤
        ENNReal.ofReal (c * √C * ((eLpNorm M ∞ (areaMeasure U ρ)).toReal *
          ‖ContinuousLinearMap.inl ℝ V (V × V)‖)) := by
  have hr : 0 < c / √(ρ z) := div_pos hc (Real.sqrt_pos.2 (hρ.pos z hz))
  have hmem : ∀ w ∈ (unitSquare 1 : Set ℂ), rescale (c / √(ρ z)) z w ∈ ball z (c / √(ρ z)) :=
    fun w hw ↦ by simpa using (preimage_rescale_ball hr z 1).ge hw
  have hq := quasiMeasurePreserving_rescale hρ hc hC hz
  have hΩ := (unitSquare 1).isOpen.measurableSet
  have hcont : ContinuousOn (fun w ↦ c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w)))
      (unitSquare 1 : Set ℂ) :=
    continuousOn_const.mul (hρ.continuousOn.comp (continuous_rescale _ _).continuousOn
      fun w hw ↦ (hC z hz _ (hmem w hw)).1).sqrt
  have hmeas : AEStronglyMeasurable (rescaledZeroth ρ M (c / √(ρ z)) z)
      (volume.restrict (unitSquare 1 : Set ℂ)) :=
    (hcont.aestronglyMeasurable hΩ).smul
      (((ContinuousLinearMap.compL ℝ V (V × V × V) V).flip
        (ContinuousLinearMap.inl ℝ V (V × V))).continuous.comp_aestronglyMeasurable
          (hM.aestronglyMeasurable.comp_quasiMeasurePreserving hq))
  refine ⟨hmeas, (eLpNorm_exponent_top hmeas).trans_le (eLpNormEssSup_le_of_ae_bound ?_)⟩
  have hS := hq.ae (ae_le_eLpNormEssSup (f := M) (μ := areaMeasure U ρ))
  filter_upwards [hS, ae_restrict_mem hΩ] with w hw hwΩ
  have hle : ‖M (rescale (c / √(ρ z)) z w)‖ ≤ (eLpNorm M ∞ (areaMeasure U ρ)).toReal := by
    refine (toReal_eNorm (M (rescale (c / √(ρ z)) z w))).symm.trans_le ?_
    exact ENNReal.toReal_mono hM.eLpNorm_ne_top (hw.trans eLpNormEssSup_le_eLpNorm_top)
  rw [rescaledZeroth, norm_smul, Real.norm_of_nonneg (by positivity)]
  have := (radius_mul_sqrt_le hρ hc hC hz (hmem w hwΩ)).1
  gcongr
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)

/-- The coefficients of a Cauchy–Riemann field in the rescaled coordinates of the balls of the
metric are bounded in `W^{1,∞} × L^∞`, uniformly in the ball. -/
private theorem IsCauchyRiemannField.exists_rescale_coefficients [FiniteDimensional ℝ V]
    {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V} (hM : IsCauchyRiemannField U ρ J M)
    (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y) :
    ∃ N : ℝ≥0, ∀ z ∈ U,
      IsSobolevCRCoefficients ∞ (unitSquare 1) (J ∘ rescale (c / √(ρ z)) z)
          (fderiv ℝ (J ∘ rescale (c / √(ρ z)) z)) (rescaledZeroth ρ M (c / √(ρ z)) z) ∧
        eLpNormWkp ∞ (unitSquare 1 : Set ℂ) 1 (J ∘ rescale (c / √(ρ z)) z) ≤ N ∧
        eLpNorm (rescaledZeroth ρ M (c / √(ρ z)) z) ∞
          (volume.restrict (unitSquare 1 : Set ℂ)) ≤ N := by
  obtain ⟨B, hB⟩ := hM.exists_norm_le
  refine ⟨Real.toNNReal B +
    Real.toNNReal (B * (c * √C) * ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖) +
    Real.toNNReal (c * √C * ((eLpNorm M ∞ (areaMeasure U ρ)).toReal *
      ‖ContinuousLinearMap.inl ℝ V (V × V)‖)), fun z hz ↦ ?_⟩
  obtain ⟨hJ, hb⟩ := norm_comp_rescale_le hρ hc hC hM.contDiffOn hB hz
  obtain ⟨-, hS⟩ := eLpNorm_rescaledZeroth_le hM.memLp hρ hc hC hz
  have hΩ := (unitSquare 1).isOpen
  have hmem := ae_restrict_mem (μ := (volume : Measure ℂ)) hΩ.measurableSet
  have hJd := hJ.hasWeakFDerivOn_fderiv (μ := volume)
  have h₁ := eLpNorm_le_of_ae_bound (p := ∞) (hJ.continuousOn.aestronglyMeasurable
    hΩ.measurableSet) (hmem.mono fun w hw ↦ (hb w hw).1)
  have h₂m := (hJ.continuousOn_fderiv_of_isOpen hΩ le_rfl).aestronglyMeasurable
    (μ := (volume : Measure ℂ)) hΩ.measurableSet
  have h₂ := eLpNorm_le_of_ae_bound (p := ∞) h₂m (hmem.mono fun w hw ↦ (hb w hw).2)
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at h₁ h₂
  refine ⟨⟨hJd, hJ.continuousOn.memLpLoc,
    (hJ.continuousOn_fderiv_of_isOpen hΩ le_rfl).memLpLoc,
    ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
      (hS.trans_lt ENNReal.ofReal_lt_top)).memLpLoc⟩, ?_, ?_⟩
  · rw [eLpNormWkp_succ_eq_of_hasWeakFDerivOn (k := 0) hJd, eLpNormWkp_zero]
    exact (add_le_add h₁ h₂).trans (by push_cast; exact le_self_add)
  · exact hS.trans (by push_cast; exact le_add_self)

/-- The derivative recorded by a jet, in the rescaled coordinate of a ball. -/
private def rescaledForm (ρ : ℝ × ℝ → ℝ) (f : ℝ × ℝ → V × V × V) (r : ℝ) (z : ℝ × ℝ) (w : ℂ) :
    ℂ →L[ℝ] V :=
  (r • jetForm ρ f (rescale r z w)).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)

private theorem rescaledForm_one (f : ℝ × ℝ → V × V × V) (r : ℝ) (z : ℝ × ℝ) (w : ℂ) :
    rescaledForm ρ f r z w 1 = (r * √(ρ (rescale r z w))) • (f (rescale r z w)).2.1 := by
  have h : Complex.equivRealProdCLM 1 = (1, 0) := by simp
  change r • jetForm ρ f (rescale r z w) (Complex.equivRealProdCLM 1) = _
  rw [h, jetForm_apply, mul_smul]
  simp

private theorem rescaledForm_I (f : ℝ × ℝ → V × V × V) (r : ℝ) (z : ℝ × ℝ) (w : ℂ) :
    rescaledForm ρ f r z w Complex.I =
      (r * √(ρ (rescale r z w))) • (f (rescale r z w)).2.2 := by
  have h : Complex.equivRealProdCLM Complex.I = (0, 1) := by simp
  change r • jetForm ρ f (rescale r z w) (Complex.equivRealProdCLM Complex.I) = _
  rw [h, jetForm_apply, mul_smul]
  simp

/-- In the rescaled coordinate of a ball, the value of a jet `f` solves the Cauchy–Riemann equation
with right-hand side `r √ρ M f`. -/
private theorem IsCauchyRiemannField.ae_rescale {J : ℝ × ℝ → V →L[ℝ] V}
    {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hM : IsCauchyRiemannField U ρ J M) (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    (f : ℝ × ℝ → V × V × V) {z : ℝ × ℝ} (hz : z ∈ U) :
    ∀ᵐ w ∂volume.restrict (unitSquare 1 : Set ℂ),
      rescaledForm ρ f (c / √(ρ z)) z w 1 + (J ∘ rescale (c / √(ρ z)) z) w
          (rescaledForm ρ f (c / √(ρ z)) z w Complex.I) +
          rescaledZeroth ρ M (c / √(ρ z)) z w (f (rescale (c / √(ρ z)) z w)).1 =
        (c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w))) •
          M (rescale (c / √(ρ z)) z w) (f (rescale (c / √(ρ z)) z w)) := by
  filter_upwards [(quasiMeasurePreserving_rescale hρ hc hC hz).ae hM.apply_eq] with w hw
  set x := rescale (c / √(ρ z)) z w with hx
  have h : f x = ((f x).1, 0, 0) + (0, (f x).2.1, (f x).2.2) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hS : rescaledZeroth ρ M (c / √(ρ z)) z w (f x).1 =
      (c / √(ρ z) * √(ρ x)) • M x ((f x).1, 0, 0) := rfl
  rw [rescaledForm_one, rescaledForm_I, hS, ← hx, Function.comp_apply, ← hx]
  conv_rhs => rw [h, map_add, hw]
  rw [map_smul, smul_add, smul_add]
  abel

/-- On the ball, the norm of a jet is bounded by its value and its derivative in the rescaled
coordinate. -/
private theorem norm_comp_rescale_jet_le (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    (f : ℝ × ℝ → V × V × V) {z : ℝ × ℝ} (hz : z ∈ U) {w : ℂ} (hw : w ∈ (unitSquare 1 : Set ℂ)) :
    ‖f (rescale (c / √(ρ z)) z w)‖ ≤ ‖(f (rescale (c / √(ρ z)) z w)).1‖ +
      √C / c * ‖rescaledForm ρ f (c / √(ρ z)) z w‖ := by
  have hr : 0 < c / √(ρ z) := div_pos hc (Real.sqrt_pos.2 (hρ.pos z hz))
  have hmem : rescale (c / √(ρ z)) z w ∈ ball z (c / √(ρ z)) := by
    simpa using (preimage_rescale_ball hr z 1).ge hw
  have h₁ := (radius_mul_sqrt_le hρ hc hC hz hmem).2
  have key : ∀ (v : V) (a : ℂ), ‖a‖ = 1 → rescaledForm ρ f (c / √(ρ z)) z w a =
      (c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w))) • v →
        ‖v‖ ≤ √C / c * ‖rescaledForm ρ f (c / √(ρ z)) z w‖ := fun v a ha hv ↦ by
    calc ‖v‖ ≤ (√C / c * (c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w)))) * ‖v‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h₁
      _ = √C / c * ‖rescaledForm ρ f (c / √(ρ z)) z w a‖ := by
          rw [hv, norm_smul, Real.norm_of_nonneg (by positivity)]
          ring
      _ ≤ √C / c * ‖rescaledForm ρ f (c / √(ρ z)) z w‖ := by
          gcongr
          simpa [ha] using (rescaledForm ρ f (c / √(ρ z)) z w).le_opNorm a
  have hn := norm_nonneg (f (rescale (c / √(ρ z)) z w)).1
  have h₂ := key _ 1 (by simp) (rescaledForm_one f _ z w)
  refine norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (by positivity), norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact h₂.trans (le_add_of_nonneg_left hn)
  · exact (key _ Complex.I (by simp) (rescaledForm_I f _ z w)).trans (le_add_of_nonneg_left hn)

private theorem isCompact_closure_unitSquare_half :
    IsCompact (closure (unitSquare 2⁻¹ : Set ℂ)) ∧
      closure (unitSquare 2⁻¹ : Set ℂ) ⊆ unitSquare 1 := by
  have h : closure (unitSquare 2⁻¹ : Set ℂ) ⊆
      Complex.equivRealProdCLM ⁻¹' closedBall (0 : ℝ × ℝ) 2⁻¹ :=
    closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage Complex.equivRealProdCLM.continuous)
  exact ⟨(Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure h,
    h.trans (preimage_mono (closedBall_subset_ball (by norm_num)))⟩

/-- The interior estimate for a Cauchy–Riemann field in the rescaled coordinates. -/
private theorem IsCauchyRiemannField.exists_eLpNormWkp_rescale_le [FiniteDimensional ℝ V]
    {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V} (hM : IsCauchyRiemannField U ρ J M)
    (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ (q : ℝ≥0∞) (f : ℝ × ℝ → V × V × V), 2 ≤ q → IsWeakJet hρ.isOpen ρ f →
      MemLp f q (areaMeasure U ρ) → MemLp (fun z ↦ M z (f z)) p (areaMeasure U ρ) → ∀ z ∈ U,
        eLpNormWkp p (unitSquare 2⁻¹ : Set ℂ) 1 (fun w ↦ (f (rescale (c / √(ρ z)) z w)).1) ≤
          N * (eLpNorm (fun w ↦ (c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w))) •
              M (rescale (c / √(ρ z)) z w) (f (rescale (c / √(ρ z)) z w))) p
                (volume.restrict (unitSquare 1 : Set ℂ)) +
            eLpNorm (fun w ↦ (f (rescale (c / √(ρ z)) z w)).1) 2
              (volume.restrict (unitSquare 1 : Set ℂ))) := by
  obtain ⟨N, hN⟩ := hM.exists_rescale_coefficients hρ hc hC
  obtain ⟨K, hK⟩ := exists_eLpNormWkp_one_le_of_isWeakCRSolution_of_le (V := V) (p := ∞) (q := 2)
    (r := p) (Ω := unitSquare 1) (by simp) (by simp) hp hpt le_top
    isCompact_closure_unitSquare_half.1 isCompact_closure_unitSquare_half.2 N
  refine ⟨K, fun q f hq hf hfq hg z hz ↦ ?_⟩
  obtain ⟨hco, hJN, hSN⟩ := hN z hz
  have hr : 0 < c / √(ρ z) := div_pos hc (Real.sqrt_pos.2 (hρ.pos z hz))
  have hzU : ball z (c / √(ρ z)) ⊆ U := fun y hy ↦ (hC z hz y hy).1
  have hmem : ∀ w ∈ (unitSquare 1 : Set ℂ), rescale (c / √(ρ z)) z w ∈ ball z (c / √(ρ z)) :=
    fun w hw ↦ by simpa using (preimage_rescale_ball hr z 1).ge hw
  have hcont : ContinuousOn (fun w ↦ c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w)))
      (unitSquare 1 : Set ℂ) :=
    continuousOn_const.mul (hρ.continuousOn.comp (continuous_rescale _ _).continuousOn
      fun w hw ↦ hzU (hmem w hw)).sqrt
  have hη : MemLpLoc p (unitSquare 1 : Set ℂ)
      (fun w ↦ (c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w))) •
        M (rescale (c / √(ρ z)) z w) (f (rescale (c / √(ρ z)) z w))) :=
    (memLpLoc_comp_rescale (memLpLoc_of_memLp_areaMeasure hρ hg) hr hzU).continuousOn_smul hcont
  have hξ : MemLpLoc 2 (unitSquare 1 : Set ℂ) (fun w ↦ (f (rescale (c / √(ρ z)) z w)).1) :=
    memLpLoc_comp_rescale ((memLpLoc_of_memLp_areaMeasure hρ
      ((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' hfq)).mono_exponent hq) hr hzU
  have hD : MemLpLoc 2 (unitSquare 1 : Set ℂ) (rescaledForm ρ f (c / √(ρ z)) z) :=
    ((memLpLoc_comp_rescale ((memLpLoc_jetForm hρ hfq).mono_exponent hq) hr hzU).const_smul
      (c / √(ρ z))).clm_comp ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V).flip
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
  have hco₂ : IsSobolevCRCoefficients 2 (unitSquare 1) (J ∘ rescale (c / √(ρ z)) z)
      (fderiv ℝ (J ∘ rescale (c / √(ρ z)) z)) (rescaledZeroth ρ M (c / √(ρ z)) z) :=
    ⟨hco.hasWeakFDerivOn, hco.memLpLoc_coeff.mono_exponent le_top,
      hco.memLpLoc_deriv.mono_exponent le_top, hco.memLpLoc_zeroth.mono_exponent le_top⟩
  have hsol := (hco₂.isWeakCRSolution_iff_ae (by simp [ENNReal.inv_two_add_inv_two])
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top (hf.hasWeakFDerivOn_rescale hr hzU) hξ hD).2
      (hM.ae_rescale hρ hc hC f hz)
  exact hK _ _ _ _ _ hsol hco ((ae_restrict_mem (unitSquare 1).isOpen.measurableSet).mono
    fun w hw ↦ hM.mul_self _ (hzU (hmem w hw))) hJN hSN hη

/-- A weak jet in the rescaled coordinate of a ball is bounded by the Sobolev norm of its value. -/
private theorem eLpNorm_comp_rescale_jet_le (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    (hp : 1 ≤ p) {f : ℝ × ℝ → V × V × V} (hf : IsWeakJet hρ.isOpen ρ f)
    (hfm : AEStronglyMeasurable f (areaMeasure U ρ)) {z : ℝ × ℝ} (hz : z ∈ U) :
    eLpNorm (f ∘ rescale (c / √(ρ z)) z) p (volume.restrict (unitSquare 2⁻¹ : Set ℂ)) ≤
      (1 + ENNReal.ofReal (√C / c)) * eLpNormWkp p (unitSquare 2⁻¹ : Set ℂ) 1
        (fun w ↦ (f (rescale (c / √(ρ z)) z w)).1) := by
  have hr : 0 < c / √(ρ z) := div_pos hc (Real.sqrt_pos.2 (hρ.pos z hz))
  have hzU : ball z (c / √(ρ z)) ⊆ U := fun y hy ↦ (hC z hz y hy).1
  have hq₁ := quasiMeasurePreserving_rescale hρ hc hC hz
  have hle : unitSquare 2⁻¹ ≤ unitSquare 1 :=
    preimage_mono (ball_subset_ball (by norm_num))
  have hD : HasWeakFDerivOn volume (unitSquare 2⁻¹) (fun w ↦ (f (rescale (c / √(ρ z)) z w)).1)
      (rescaledForm ρ f (c / √(ρ z)) z) := (hf.hasWeakFDerivOn_rescale hr hzU).mono hle
  have hm₁ : AEStronglyMeasurable (fun w ↦ (f (rescale (c / √(ρ z)) z w)).1)
      (volume.restrict (unitSquare 2⁻¹ : Set ℂ)) := hD.locallyIntegrableOn.aestronglyMeasurable
  have hm : AEStronglyMeasurable (f ∘ rescale (c / √(ρ z)) z)
      (volume.restrict (unitSquare 2⁻¹ : Set ℂ)) :=
    (hfm.comp_quasiMeasurePreserving hq₁).mono_measure (Measure.restrict_mono hle le_rfl)
  have hDm : AEStronglyMeasurable (rescaledForm ρ f (c / √(ρ z)) z)
      (volume.restrict (unitSquare 2⁻¹ : Set ℂ)) :=
    hD.locallyIntegrableOn_deriv.aestronglyMeasurable
  refine (eLpNorm_mono_ae_real (g := (fun w ↦ ‖(f (rescale (c / √(ρ z)) z w)).1‖) +
    (√C / c) • fun w ↦ ‖rescaledForm ρ f (c / √(ρ z)) z w‖) hm
      ((ae_restrict_mem (unitSquare 2⁻¹).isOpen.measurableSet).mono fun w hw ↦
        norm_comp_rescale_jet_le hρ hc hC f hz (hle hw))).trans
    ((eLpNorm_add_le hp).trans ?_)
  rw [eLpNormWkp_succ_eq_of_hasWeakFDerivOn (k := 0) hD, eLpNormWkp_zero, add_mul, one_mul,
    eLpNorm_norm _ hm₁]
  refine add_le_add le_self_add ((eLpNorm_const_smul_le).trans ?_)
  rw [eLpNorm_norm _ hDm, Real.eNorm_of_nonneg (by positivity)]
  gcongr
  exact le_add_self

/-- The right-hand side `M f` in the rescaled coordinate of a ball. -/
private theorem eLpNorm_smul_comp_rescale_le (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    (hpt : p ≠ ∞) {g : ℝ × ℝ → V} (hg : AEStronglyMeasurable g (areaMeasure U ρ)) {z : ℝ × ℝ}
    (hz : z ∈ U) :
    eLpNorm (fun w ↦ (c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w))) •
      g (rescale (c / √(ρ z)) z w)) p (volume.restrict (unitSquare 1 : Set ℂ)) ≤
      ENNReal.ofReal (c * √C) * ENNReal.ofReal (C / c ^ 2) ^ (1 / p).toReal *
        eLpNorm g p ((areaMeasure U ρ).restrict (ball z (c / √(ρ z)))) := by
  have hr : 0 < c / √(ρ z) := div_pos hc (Real.sqrt_pos.2 (hρ.pos z hz))
  have hmem : ∀ w ∈ (unitSquare 1 : Set ℂ), rescale (c / √(ρ z)) z w ∈ ball z (c / √(ρ z)) :=
    fun w hw ↦ by simpa using (preimage_rescale_ball hr z 1).ge hw
  have hq₁ := quasiMeasurePreserving_rescale hρ hc hC hz
  have hcont : ContinuousOn (fun w ↦ c / √(ρ z) * √(ρ (rescale (c / √(ρ z)) z w)))
      (unitSquare 1 : Set ℂ) :=
    continuousOn_const.mul (hρ.continuousOn.comp (continuous_rescale _ _).continuousOn
      fun w hw ↦ (hC z hz _ (hmem w hw)).1).sqrt
  refine (eLpNorm_mono_ae (g := (c * √C) • (g ∘ rescale (c / √(ρ z)) z))
    ((hcont.aestronglyMeasurable (unitSquare 1).isOpen.measurableSet).smul
      (hg.comp_quasiMeasurePreserving hq₁))
      ((ae_restrict_mem (unitSquare 1).isOpen.measurableSet).mono fun w hw ↦ ?_)).trans
    (eLpNorm_const_smul_le.trans ?_)
  · have := (radius_mul_sqrt_le hρ hc hC hz (hmem w hw)).1
    rw [Pi.smul_apply, Pi.smul_apply', norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    gcongr
  · rw [Real.eNorm_of_nonneg (by positivity), mul_assoc]
    gcongr
    simpa using eLpNorm_comp_rescale_le hρ hc hC hz le_rfl hpt hg

/-- **Interior estimate on the balls of the metric.** For a Cauchy–Riemann field `M` over a weight
of bounded geometry and `1 < p < ∞`, the `Lᵖ` norm of a weak jet `f = (ξ, ξ_s, ξ_t)` over a small
ball of the metric is at most a constant times the `Lᵖ` norm of `M f` and the `L²` norm of `ξ` over
a larger concentric ball. The constant does not depend on the ball. -/
theorem IsCauchyRiemannField.exists_eLpNorm_restrict_ball_le [FiniteDimensional ℝ V]
    {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V} (hM : IsCauchyRiemannField U ρ J M)
    (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (q : ℝ≥0∞) (f : ℝ × ℝ → V × V × V), 2 ≤ q → IsWeakJet hρ.isOpen ρ f →
      MemLp f q (areaMeasure U ρ) → MemLp (fun z ↦ M z (f z)) p (areaMeasure U ρ) → ∀ z ∈ U,
        eLpNorm f p ((areaMeasure U ρ).restrict (ball z (c / 2 / √(ρ z)))) ≤
          K * (eLpNorm (fun z ↦ M z (f z)) p
              ((areaMeasure U ρ).restrict (ball z (c / √(ρ z)))) +
            eLpNorm (fun z ↦ (f z).1) 2 ((areaMeasure U ρ).restrict (ball z (c / √(ρ z))))) := by
  obtain ⟨N, hN⟩ := hM.exists_eLpNormWkp_rescale_le hρ hc hC hp hpt
  set a₁ : ℝ≥0∞ := ENNReal.ofReal (C * c ^ 2) ^ (1 / p).toReal
  set a₂ : ℝ≥0∞ := ENNReal.ofReal (√C / c)
  set a₃ : ℝ≥0∞ := ENNReal.ofReal (c * √C) * ENNReal.ofReal (C / c ^ 2) ^ (1 / p).toReal
  set a₄ : ℝ≥0∞ := ENNReal.ofReal (C / c ^ 2) ^ (1 / (2 : ℝ≥0∞)).toReal
  refine ⟨a₁ * ((1 + a₂) * (N * (a₃ + a₄))), by finiteness, fun q f hq hf hfq hg z hz ↦ ?_⟩
  have hfm := hfq.aestronglyMeasurable
  have h₁ := eLpNorm_comp_rescale_jet_le hρ hc hC hp.le hf hfm hz
  have h₂ := eLpNorm_smul_comp_rescale_le hρ hc hC hpt hg.aestronglyMeasurable hz
  have h₃ : eLpNorm (fun w ↦ (f (rescale (c / √(ρ z)) z w)).1) 2
      (volume.restrict (unitSquare 1 : Set ℂ)) ≤
        a₄ * eLpNorm (fun z ↦ (f z).1) 2 ((areaMeasure U ρ).restrict (ball z (c / √(ρ z)))) := by
    simpa [a₄, Function.comp_def] using eLpNorm_comp_rescale_le hρ hc hC hz le_rfl (q := 2)
      ENNReal.ofNat_ne_top (G := fun z ↦ (f z).1) hfm.fst
  have h₀ := eLpNorm_restrict_ball_le hρ hc hC hz (t := 2⁻¹) (by norm_num) hpt hfm
  rw [show c / √(ρ z) * 2⁻¹ = c / 2 / √(ρ z) by ring] at h₀
  refine h₀.trans ?_
  rw [mul_assoc a₁, mul_assoc (1 + a₂), mul_assoc (N : ℝ≥0∞)]
  gcongr
  refine h₁.trans ?_
  gcongr
  refine (hN q f hq hf hfq hg z hz).trans ?_
  gcongr
  refine (add_le_add h₂ h₃).trans ?_
  rw [mul_add, add_mul, add_mul]
  gcongr
  · exact le_self_add
  · exact le_add_self

end Estimate

end TauCeti.ConformalSobolev
