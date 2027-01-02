/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Manifold.DifferentialForm.Cutoff
import TauCeti.Geometry.Symplectic.TameMetric
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.Topology.Compactness.Compact

/-!
# One-forms along curves ending at a zero

Let `ω` be a nondegenerate two-form on a manifold `M`, let `J(z, x)` be almost complex structures
depending on a parameter `z` in a compact set `D`, tamed by `ω` at the points of a compact set
`Q ⊆ M`, and let `α` be a smooth one-form. If a curve `γ : [a, b] → Q` ends at a point where the
covector `α` vanishes, then the size of `α` at `γ(a)` is at most a multiple of the length of `γ`.
Measured by the energy form `ω(v, J v)`, this is the estimate

`α(v)² ≤ C (b - a) (∫ₐᵇ g) ω(v, J v)` for `v` tangent to `M` at `γ(a)`,

if `ω(γ', J γ') ≤ g` along `γ`, with a constant `C` independent of `γ` and of `z ∈ D`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_sq_apply_le_mul_integral`). It applies to
solutions of the Floer equation whose boundary lies in the zero set of a primitive of `ω`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 4.4,
  for the isoperimetric argument in which such estimates are used.
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped Interval Manifold NNReal

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {P : Type*} [TopologicalSpace P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {D : Set P} {Q : Set M}

/-- The case of `exists_forall_sq_apply_le_mul_integral` for curves starting near a point `x₀` of
`Q`. -/
private theorem IsNondegenerate.exists_mem_nhds_forall_sq_apply_le_mul_integral [T2Space M]
    (hω : ω.IsNondegenerate) (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x)) (α : SmoothForm I M ℝ 1)
    {x₀ : M} (hx₀ : x₀ ∈ Q) :
    ∃ V ∈ 𝓝 x₀, ∃ C ≥ 0, ∀ z ∈ D, ∀ ⦃γ : ℝ → M⦄ ⦃g : ℝ → ℝ⦄ ⦃a b : ℝ⦄, a ≤ b →
      ContMDiff 𝓘(ℝ, ℝ) I 1 γ → γ a ∈ V → (∀ s ∈ Icc a b, γ s ∈ Q) →
      IntervalIntegrable g volume a b →
      (∀ s ∈ Icc a b, hω.symplecticFormAt (γ s) (Manifold.curveVelocity I γ s)
        (J z (γ s) (Manifold.curveVelocity I γ s)) ≤ g s) → α.val (γ b) = 0 →
      ∀ v : TangentSpace I (γ a), (α.val (γ a) fun _ ↦ v) ^ 2 ≤
        C * ((b - a) * ∫ s in a..b, g s) * hω.symplecticFormAt (γ a) v (J z (γ a) v) := by
  obtain ⟨c, hc, hcb⟩ :=
    hω.exists_pos_eventually_mul_norm_chart_sq_le hD (hJ x₀ hx₀) fun z hz ↦ hJt z hz x₀ hx₀
  set T := trivializationAt E (TangentSpace I) x₀
  obtain ⟨F, hF, hF0, hFα⟩ := α.exists_contMDiff_forall_norm_apply_le x₀
  have hF1 : ContMDiff I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) 1 F := hF.of_le (by exact_mod_cast le_top)
  obtain ⟨c', hc', hFb⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le hD hQ hJ hJt hF1
  refine ⟨_, hcb.and hFα, (c * c')⁻¹, by positivity, ?_⟩
  rintro z hz γ g a b hab hγ ⟨hcv, hαv⟩ hγQ hg hle hb v
  set A := T.continuousLinearMapAt ℝ (γ a) v
  have hαA : |α.val (γ a) fun _ ↦ v| ≤ ‖F (γ a)‖ * ‖A‖ := by
    simpa only [Real.norm_eq_abs, Fin.prod_univ_one] using hαv fun _ ↦ v
  -- The squared length of `F ∘ γ` from `γ b`, where `F` vanishes, is at most `(b - a) ∫ g / c'`.
  have hFγ : ContDiff ℝ 1 (F ∘ γ) := (hF1.comp hγ).contDiff
  have hFγ' := (hFγ.continuous_deriv le_rfl).norm.pow 2
  have hint : ∫ s in a..b, ‖deriv (F ∘ γ) s‖ ^ 2 ≤ ∫ s in a..b, c'⁻¹ * g s :=
    intervalIntegral.integral_mono_on hab (hFγ'.intervalIntegrable a b)
      (hg.const_mul c'⁻¹) fun s hs ↦ by
        rw [Manifold.deriv_comp_curve (hF1.mdifferentiableAt one_ne_zero)
          (hγ.mdifferentiableAt one_ne_zero), ← div_eq_inv_mul, le_div_iff₀' hc']
        exact (hFb z hz _ (hγQ s hs) _).trans (hle s hs)
  have hFa : ‖F (γ a)‖ ^ 2 ≤ (b - a) * ∫ s in a..b, c'⁻¹ * g s := by
    have h := (hFγ.continuous.continuousOn.norm_sub_sq_le_mul_integral_norm_deriv_sq hab
      (hFγ.differentiable one_ne_zero).differentiableOn (hFγ'.intervalIntegrable a b)).trans
      (mul_le_mul_of_nonneg_left hint (sub_nonneg.2 hab))
    simpa only [Function.comp_apply, hF0 _ hb, zero_sub, norm_neg] using h
  rw [intervalIntegral.integral_const_mul] at hFa
  have hA : ‖A‖ ^ 2 ≤ c⁻¹ * hω.symplecticFormAt (γ a) v (J z (γ a) v) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hc]
    exact hcv z hz v
  calc (α.val (γ a) fun _ ↦ v) ^ 2 ≤ (‖F (γ a)‖ * ‖A‖) ^ 2 :=
        sq_le_sq.2 (hαA.trans (le_abs_self _))
    _ = ‖F (γ a)‖ ^ 2 * ‖A‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul hFa hA (sq_nonneg _) ((sq_nonneg _).trans hFa)
    _ = _ := by rw [mul_inv]; ring

/-- **A one-form along a curve ending at a zero.** Let `Q ⊆ M` be compact and let the structures
`J(z, x)`, for `z` in a compact set `D`, be continuous in the charts at the points of `Q` and tamed
by `ω` at the points of `Q`. For a smooth one-form `α` there is a constant `C` such that, for every
`C¹` curve `γ` with `γ([a, b]) ⊆ Q` ending at a point where the covector `α` vanishes, and every
integrable `g` with `ω(γ', J(z, γ) γ') ≤ g` on `[a, b]`, where `z ∈ D`, the tangent vectors `v` at
`γ(a)` satisfy `α(v)² ≤ C (b - a) (∫ₐᵇ g) ω(v, J(z, γ(a)) v)`. -/
theorem IsNondegenerate.exists_forall_sq_apply_le_mul_integral [T2Space M]
    (hω : ω.IsNondegenerate) (hD : IsCompact D) (hQ : IsCompact Q)
    (hJ : ∀ x ∈ Q, ContinuousOn (Floer.almostComplexInChartAt I x J)
      (D ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ x ∈ Q, (hω.symplecticFormAt x).Tames (J z x)) (α : SmoothForm I M ℝ 1) :
    ∃ C ≥ 0, ∀ z ∈ D, ∀ ⦃γ : ℝ → M⦄ ⦃g : ℝ → ℝ⦄ ⦃a b : ℝ⦄, a ≤ b → ContMDiff 𝓘(ℝ, ℝ) I 1 γ →
      (∀ s ∈ Icc a b, γ s ∈ Q) → IntervalIntegrable g volume a b →
      (∀ s ∈ Icc a b, hω.symplecticFormAt (γ s) (Manifold.curveVelocity I γ s)
        (J z (γ s) (Manifold.curveVelocity I γ s)) ≤ g s) → α.val (γ b) = 0 →
      ∀ v : TangentSpace I (γ a), (α.val (γ a) fun _ ↦ v) ^ 2 ≤
        C * ((b - a) * ∫ s in a..b, g s) * hω.symplecticFormAt (γ a) v (J z (γ a) v) := by
  have h0 {z : P} (hz : z ∈ D) {y : M} (hy : y ∈ Q) (w : TangentSpace I y) :
      0 ≤ hω.symplecticFormAt y w (J z y w) :=
    SymplecticForm.Tames.symplecticForm_apply_apply_self_nonneg (hJt z hz y hy) w
  -- The constants near the points of `Q` combine into one, for curves indexed by `γ a`.
  obtain ⟨C, hC⟩ := hQ.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
    (p := fun (C : ℝ≥0) x ↦ ∀ z ∈ D, ∀ ⦃γ : ℝ → M⦄ ⦃g : ℝ → ℝ⦄ ⦃a b : ℝ⦄, a ≤ b →
      ContMDiff 𝓘(ℝ, ℝ) I 1 γ → γ a = x → (∀ s ∈ Icc a b, γ s ∈ Q) →
      IntervalIntegrable g volume a b →
      (∀ s ∈ Icc a b, hω.symplecticFormAt (γ s) (Manifold.curveVelocity I γ s)
        (J z (γ s) (Manifold.curveVelocity I γ s)) ≤ g s) → α.val (γ b) = 0 →
      ∀ v : TangentSpace I (γ a), (α.val (γ a) fun _ ↦ v) ^ 2 ≤
        C * ((b - a) * ∫ s in a..b, g s) * hω.symplecticFormAt (γ a) v (J z (γ a) v))
    (fun C C' hCC' x h z hz γ g a b hab hγ hx hγQ hg hle hb v ↦
      (h z hz hab hγ hx hγQ hg hle hb v).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hCC') <| mul_nonneg (sub_nonneg.2 hab) <|
          intervalIntegral.integral_nonneg hab fun s hs ↦ (h0 hz (hγQ s hs) _).trans (hle s hs))
        (h0 hz (hγQ a (left_mem_Icc.2 hab)) v))
    fun x₀ hx₀ ↦ by
      obtain ⟨V, hV, C, hC, h⟩ :=
        hω.exists_mem_nhds_forall_sq_apply_le_mul_integral hD hQ hJ hJt α hx₀
      lift C to ℝ≥0 using hC
      exact ⟨C, mem_nhdsWithin_of_mem_nhds <| mem_of_superset hV fun x hx z hz γ g a b hab hγ hax ↦
        h z hz hab hγ (hax ▸ hx)⟩
  exact ⟨C, C.coe_nonneg, fun z hz γ g a b hab hγ hγQ ↦
    hC _ (hγQ a (left_mem_Icc.2 hab)) z hz hab hγ rfl hγQ⟩

end TauCeti.SmoothTwoForm
