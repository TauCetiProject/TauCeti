/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.Conformal.Height
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.Conformal.Cutoff
import TauCeti.Data.ENNReal.Absorption

/-!
# Small solutions of nonlinear first-order equations vanish

Let `U` be an open subset of the plane with a conformal metric `ρ (ds² + dt²)` and a height function
(`TauCeti.ConformalSobolev.IsHeight`), such as a punctured sphere with cylindrical ends. Consider a
quasilinear first-order equation

`ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0`

for maps `ξ : U → V`, where `ξ₁` and `ξ₂` are the derivatives along the orthonormal frame of the
metric, `A` and `G` are `C¹` in `ξ` uniformly in `z`, and `G(z, 0) = 0`. If the linearization at the
solution `0` is injective with closed range on `W^{1,p}_0(U)` for some `1 < p < ∞`, then `0` is
isolated in the topology of uniform convergence on `U`: a `C¹` solution that is uniformly small
vanishes. By the implicit function theorem `0` is isolated in `W^{1,p}_0(U)` for `p > 2`. The point
here is that a solution near `0` in `C⁰` need not be known to decay at the ends of `U`, or to be in
`W^{1,p}`.

## The proof

A solution `ξ` with `‖ξ‖ ≤ ε` satisfies the linearized equation up to an error that is at most
`η ‖j‖`, where `j` is the jet of `ξ` and `η → 0` as `ε → 0`. By composing the height function with
functions on the line there are cutoffs `χ n` which exhaust `U` with gradients tending to `0` in
`Lᵖ` (`TauCeti.ConformalSobolev.IsHeight.exists_cutoff_tendsto_eLpNorm`); this is where `p > 1` is
used. The operator is bounded below on `W^{1,p}_0(U)`, so for small `η` the norm of the jet of
`χ n ξ` is at most a constant times `ε` times the norm of the gradient of `χ n`. This tends to `0`,
so `ξ = 0`.

## Main results

In the namespace `TauCeti.ConformalSobolev`:

* `IsHeight.exists_pos_forall_eqOn_zero`: bounded maps that solve an injective linear equation with
  closed range up to a small multiple of their jet vanish.
* `IsHeight.exists_pos_forall_eqOn_zero_of_isUniformlyC1On`: small solutions of a quasilinear
  equation vanish if the linearization at `0` is injective with closed range.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A, on the implicit function theorem, and
  Section 3.1, on its application to the Cauchy-Riemann operator.
* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409-447, on Fredholm operators on manifolds with
  cylindrical ends.
-/

public section

open Function MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Cutting a jet `v` off by `χ` changes `χ(z) v` by at most the gradient of `χ` in the metric times
the value of the jet. -/
private theorem norm_cutoffCoeff_sub_smul_le (χ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (v : V × V × V) :
    ‖cutoffCoeff V ρ χ z v - χ z • v‖ ≤ (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ * ‖v.1‖ := by
  have h (e : ℝ × ℝ) (he : ‖e‖ ≤ 1) :
      ‖(fderiv ℝ χ z e / √(ρ z)) • v.1‖ ≤ (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖ * ‖v.1‖ := by
    rw [norm_smul, norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
    gcongr
    exact ((fderiv ℝ χ z).le_opNorm_of_le he).trans_eq (mul_one _)
  rw [cutoffCoeff_apply, Prod.smul_def, Prod.mk_sub_mk, Prod.smul_def, Prod.mk_sub_mk, sub_self,
    add_sub_cancel_left, add_sub_cancel_left]
  exact max_le (by simpa using by positivity) (max_le (h _ (by simp)) (h _ (by simp)))

/-- If the coefficient field `M` is small on the jet `v` with value of norm at most `R`, then its
value on the jet cut off by `χ` is bounded by that jet and the gradient of `χ`. -/
private theorem norm_apply_cutoffCoeff_le {M : V × V × V →L[ℝ] W} {χ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    {v : V × V × V} {η C R : ℝ} (hη : 0 ≤ η) (hC : ‖M‖ ≤ C) (hR : ‖v.1‖ ≤ R)
    (hM : ‖M v‖ ≤ η * ‖v‖) :
    ‖M (cutoffCoeff V ρ χ z v)‖ ≤ η * ‖cutoffCoeff V ρ χ z v‖ +
      (η + C) * R * ((√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖) := by
  set h := cutoffCoeff V ρ χ z v
  set g := (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖
  have he : ‖h - χ z • v‖ ≤ g * R := (norm_cutoffCoeff_sub_smul_le χ z v).trans (by gcongr)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  calc ‖M h‖ = ‖χ z • M v + M (h - χ z • v)‖ := by rw [← map_smul, ← map_add, add_sub_cancel]
    _ ≤ ‖χ z‖ * (η * ‖v‖) + C * (g * R) := by
        refine norm_add_le_of_le ?_ ((M.le_opNorm _).trans (by gcongr))
        rw [norm_smul]
        gcongr
    _ = η * ‖h - (h - χ z • v)‖ + C * (g * R) := by rw [sub_sub_cancel, norm_smul]; ring
    _ ≤ η * (‖h‖ + g * R) + C * (g * R) := by
        gcongr
        exact norm_sub_le_of_le le_rfl he
    _ = _ := by ring

variable [CompleteSpace V]

/-- The orthonormal jet of a `C¹` map, cut off by a `C¹` function with compact support in `U`, is an
element of `W^{1,p}_0(U)`. -/
private theorem exists_toLp_cutoffCoeff_orthonormalJet_mem_W1p (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 1 ξ U) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ∃ h : MemLp (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ),
      h.toLp _ ∈ W1p V U ρ p := by
  have h : MemLp (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ) := by
    refine memLp_areaMeasure_of_continuousOn hρ ((continuousOn_cutoffCoeff hρ.continuousOn hρ.pos
      hχ.continuous.continuousOn (hχ.continuous_fderiv one_ne_zero).continuousOn).clm_apply
        (continuousOn_orthonormalJet hρ hξ)) hχc hχU (fun z hz ↦ ?_) p
    rw [cutoffCoeff_of_eventuallyEq (b := 0) (notMem_tsupport_iff_eventuallyEq.1 hz)]
    simp
  exact ⟨h, ((isWeakJet_orthonormalJet hρ hξ).cutoffCoeff hρ hχ.contDiffOn one_ne_zero).toLp_mem_W1p
    hρ hτ hpt h⟩

/-- **The cut-off jet of an approximate solution.** Let `ξ` be bounded by `R` and satisfy
`‖M z (j z)‖ ≤ η ‖j z‖` for its orthonormal jet `j`. If the first-order operator of `M` is bounded
below by `1 / K` on `W^{1,p}_0(U)` and `K η ≤ 1 / 2`, then the `Lᵖ` norm of the jet cut off by `χ`
is at most a constant times that of the gradient of `χ` in the metric. -/
private theorem eLpNorm_cutoffCoeff_orthonormalJet_le (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (areaMeasure U ρ)) {K : ℝ≥0}
    (hK : AntilipschitzWith K ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL))
    {C η R : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ C) (hη : 0 ≤ η)
    (hKη : (K : ℝ≥0∞) * ENNReal.ofReal η ≤ 2⁻¹) {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 1 ξ U)
    (hR : ∀ z ∈ U, ‖ξ z‖ ≤ R)
    (hMξ : ∀ z ∈ U, ‖M z (orthonormalJet ρ ξ z)‖ ≤ η * ‖orthonormalJet ρ ξ z‖) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    eLpNorm (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ) ≤
      2 * (K * (ENNReal.ofReal ((η + C) * |R|) *
        eLpNorm (fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖) p (areaMeasure U ρ))) := by
  set μ := areaMeasure U ρ
  set h : ℝ × ℝ → V × V × V := fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)
  set g : ℝ × ℝ → ℝ := fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖
  obtain ⟨hh, hhW⟩ := exists_toLp_cutoffCoeff_orthonormalJet_mem_W1p hρ hτ hpt hξ hχ hχc hχU
  set x : W1p V U ρ p := ⟨hh.toLp h, hhW⟩
  have hgm : AEStronglyMeasurable g μ := (hρ.aemeasurable.sqrt.inv.mul
    (hχ.continuous_fderiv one_ne_zero).norm.aemeasurable).aestronglyMeasurable
  -- The operator is bounded below by `1 / K`, and small on `x`.
  have h₁ : eLpNorm h p μ ≤ K * eLpNorm (jetOperator p μ M (x : Lp (V × V × V) p μ)) p μ := by
    have := hK x 0
    rw [map_zero, edist_zero_right, edist_zero_right, ← Lp.eNorm_def,
      ← eLpNorm_congr_ae hh.coeFn_toLp, ← Lp.eNorm_def] at *
    exact this
  suffices eLpNorm (jetOperator p μ M (x : Lp (V × V × V) p μ)) p μ ≤
      ENNReal.ofReal ((η + C) * |R|) * eLpNorm g p μ + ENNReal.ofReal η * eLpNorm h p μ by
    have h₂ := ENNReal.le_two_mul_of_le_add_mul_of_le_mul_add (L := 0) (c := 1)
      hh.eLpNorm_ne_top (h₁.trans_eq (zero_add _).symm) (this.trans_eq (one_mul _).symm)
      (by rwa [mul_one])
    rwa [zero_add, mul_one] at h₂
  rw [add_comm]
  calc _ ≤ eLpNorm (fun z ↦ η * ‖h z‖ + (η + C) * |R| * g z) p μ := by
        refine eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) ?_
        filter_upwards [coeFn_jetOperator hM (x : Lp (V × V × V) p μ), hh.coeFn_toLp, hC,
          ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet] with z hz₁ hz₂ hz₃ hz
        rw [hz₁, hz₂]
        refine norm_apply_cutoffCoeff_le hη hz₃ ?_ (hMξ z hz)
        simpa only [orthonormalJet_apply] using (hR z hz).trans (le_abs_self R)
    _ ≤ eLpNorm (fun z ↦ η * ‖h z‖) p μ + eLpNorm (fun z ↦ (η + C) * |R| * g z) p μ :=
        eLpNorm_add_le Fact.out
    _ ≤ _ := by
        gcongr
        · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hh.aestronglyMeasurable.norm.const_mul η)
            (.of_forall fun z ↦ by rw [norm_mul, norm_norm, Real.norm_of_nonneg hη]) p
        · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hgm.const_mul _) (.of_forall fun z ↦ by
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]) p

variable [CompleteSpace W]

/-- **Bounded approximate solutions of an injective first-order equation vanish.** Let `U` have a
height function for the metric `ρ (ds² + dt²)`, let `1 < p < ∞`, and let `M` be a bounded field of
coefficients whose first-order operator `D` is injective with closed range on `W^{1,p}_0(U)`. Then
there is `η > 0` such that a bounded `C¹` map `ξ` on `U` with `‖M z (j z)‖ ≤ η ‖j z‖` for its
orthonormal jet `j` vanishes. No decay of `ξ` at the ends of `U` is assumed, nor that its jet is in
`Lᵖ`; the bound of `ξ` may be arbitrary. -/
theorem IsHeight.exists_pos_forall_eqOn_zero (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    (hp : 1 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ))
    (hinj : Injective ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL))
    (hclosed : IsClosed (range ((jetOperator p (areaMeasure U ρ) M).comp
      (W1p V U ρ p).subtypeL))) :
    ∃ η > 0, ∀ {ξ : ℝ × ℝ → V} {R : ℝ}, ContDiffOn ℝ 1 ξ U → (∀ z ∈ U, ‖ξ z‖ ≤ R) →
      (∀ z ∈ U, ‖M z (orthonormalJet ρ ξ z)‖ ≤ η * ‖orthonormalJet ρ ξ z‖) → EqOn ξ 0 U := by
  obtain ⟨K, hK⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ hinj hclosed
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ C :=
    ⟨_, lpNorm_nonneg, ae_le_lpNorm_exponent_top hM⟩
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1, hχt⟩ := hτ.exists_cutoff_tendsto_eLpNorm hρ hp hpt
  have hη : (0 : ℝ) < (2 * (K + 1))⁻¹ := by positivity
  have hKη : (K : ℝ≥0∞) * ENNReal.ofReal (2 * (K + 1))⁻¹ ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_inv, mul_left_comm]
    exact mul_le_of_le_one_right (by norm_num) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  refine ⟨_, hη, fun {ξ R} hξ hR hMξ ↦ ?_⟩
  -- The jets cut off by `χ n` tend to `0` in `Lᵖ`, as the gradients of the `χ n` do.
  have hlim : Tendsto (fun n ↦
      eLpNorm ((fun z ↦ cutoffCoeff V ρ (χ n) z (orthonormalJet ρ ξ z)) - 0) p (areaMeasure U ρ))
      atTop (𝓝 0) := by
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_cutoffCoeff_orthonormalJet_le hρ hτ hpt hM hK hC0 hC hη.le hKη hξ hR hMξ
        (hχ n) (hχc n) (hχU n)
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hχt
      (.inr ENNReal.ofReal_ne_top)) (.inr ENNReal.coe_ne_top)) (.inr ENNReal.ofNat_ne_top)
  -- They converge to the jet of `ξ` pointwise, so the latter vanishes.
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (one_pos.trans hp).ne'
    hlim).exists_seq_tendsto_ae
  refine eqOn_zero_of_ae_orthonormalJet_eq_zero hρ hξ.continuousOn ?_
  filter_upwards [hae, ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet] with z hz hzU
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hz
  filter_upwards [hφ.tendsto_atTop.eventually (hχ1 z hzU)] with n hn
  rw [cutoffCoeff_of_eventuallyEq hn]
  simp

/-- **Small solutions of a quasilinear first-order equation vanish.** Let `U` have a height function
for the metric `ρ (ds² + dt²)`, let `1 < p < ∞`, and let `A z y` and `G z y` be `C¹` in `y` near
`0`, uniformly in `z ∈ U`, with `A z 0` bounded and `G z 0 = 0`. If the linearization at `0` of the
equation `ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0`, in which `ξ₁` and `ξ₂` are the derivatives of `ξ` along
the orthonormal frame of the metric, is injective with closed range on `W^{1,p}_0(U)`, then every
`C¹` solution that is small enough uniformly on `U` vanishes. -/
theorem IsHeight.exists_pos_forall_eqOn_zero_of_isUniformlyC1On (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hp : 1 < p) (hpt : p ≠ ∞) {r C : ℝ} (hr : 0 < r)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : IsUniformlyC1On U (ball 0 r) A)
    (hA0 : ∀ z ∈ U, ‖A z 0‖ ≤ C) (hG : IsUniformlyC1On U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hinj : Injective ((jetOperator p (areaMeasure U ρ)
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V U ρ p).subtypeL))
    (hclosed : IsClosed (range ((jetOperator p (areaMeasure U ρ)
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V U ρ p).subtypeL))) :
    ∃ ε > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiffOn ℝ 1 ξ U → (∀ z ∈ U, ‖ξ z‖ < ε) →
      (∀ z ∈ U, (orthonormalJet ρ ξ z).2.1 + A z (ξ z) (orthonormalJet ρ ξ z).2.2 +
        G z (ξ z) = 0) → EqOn ξ 0 U := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨L, hL⟩ := hA.exists_norm_fderiv_le
  obtain ⟨L', hL'⟩ := hG.exists_norm_fderiv_le
  have hM : MemLp (fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)) ∞ (areaMeasure U ρ) := by
    have hU := hρ.isOpen.measurableSet
    have hc : MapsTo (fun z : ℝ × ℝ ↦ (z, (0 : V))) U (U ×ˢ ball 0 r) := fun z hz ↦ ⟨hz, h0⟩
    exact memLp_top_firstOrderJetCoeff
      (memLp_top_of_bound (((hA.continuousOn.comp (by fun_prop) hc).aestronglyMeasurable
        hU).mono_ac areaMeasure_absolutelyContinuous) C ((ae_areaMeasure_mem hU).mono hA0))
      (memLp_top_of_bound (((hG.continuousOn_fderiv.comp (by fun_prop) hc).aestronglyMeasurable
        hU).mono_ac areaMeasure_absolutelyContinuous) L'
          ((ae_areaMeasure_mem hU).mono fun z hz ↦ hL' z hz 0 h0))
  obtain ⟨η, hη, h⟩ := hτ.exists_pos_forall_eqOn_zero hρ hp hpt hM hinj hclosed
  obtain ⟨δ, hδ, hδG⟩ := hG.uniformEquicontinuousOn_fderiv
    |>.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt (G := fun z : U ↦ G z)
      (fun z y hy ↦ (hG.differentiableAt z z.property y hy).hasFDerivAt) (half_pos hη)
  refine ⟨min (min δ r) (η / 2 / (L + 1)), by positivity, fun {ξ} hξ hξε hsol ↦
    h hξ (fun z hz ↦ (hξε z hz).le) fun z hz ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (hξε z hz)
  have hy : ξ z ∈ ball (0 : V) r := mem_ball_zero_iff.2 (h₁.trans_le (min_le_right _ _))
  set j := orthonormalJet ρ ξ z
  have hj : j.1 = ξ z := by simp only [j, orthonormalJet_apply]
  have hj₁ : ‖ξ z‖ ≤ ‖j‖ := norm_le_norm_orthonormalJet ρ ξ z
  have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  -- The change of the leading coefficient is at most `η / 2`.
  have hAL : ‖A z 0 - A z (ξ z)‖ ≤ η / 2 := by
    rw [norm_sub_rev]
    calc ‖A z (ξ z) - A z 0‖ ≤ L * ‖ξ z - 0‖ :=
          Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (hA.differentiableAt z hz)
            (hL z hz) (convex_ball 0 r) h0 hy
      _ ≤ (L + 1) * (η / 2 / (L + 1)) := by
          rw [sub_zero]
          gcongr
          linarith
      _ = η / 2 := mul_div_cancel₀ _ (by positivity)
  have hGξ : ‖G z (ξ z) - G z 0 - fderiv ℝ (G z) 0 (ξ z)‖ ≤ η / 2 * ‖ξ z‖ := by
    simpa using hδG ⟨z, hz⟩ 0 (min δ r) (min_le_left _ _) (ball_subset_ball (min_le_right _ _))
      (ξ z) (mem_ball_zero_iff.2 h₁) 0 (mem_ball_self (lt_min hδ hr))
  have key : firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0) j =
      (A z 0 - A z (ξ z)) j.2.2 - (G z (ξ z) - G z 0 - fderiv ℝ (G z) 0 (ξ z)) := by
    rw [firstOrderJetCoeff_apply, hj, hG0 z hz, sub_apply, sub_zero, ← sub_eq_zero, ← hsol z hz]
    abel
  rw [key]
  calc _ ≤ η / 2 * ‖j‖ + η / 2 * ‖j‖ := norm_sub_le_of_le
        ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
        (hGξ.trans (by gcongr))
    _ = η * ‖j‖ := by ring

end TauCeti.ConformalSobolev
