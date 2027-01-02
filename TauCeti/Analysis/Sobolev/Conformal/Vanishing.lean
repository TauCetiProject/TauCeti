/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.Conformal.Height
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Data.ENNReal.Absorption
import TauCeti.MeasureTheory.Function.Lp.Complete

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
* `memLp_top_firstOrderJetCoeff_of_isUniformlyC1On`: the linearization at `0` of a quasilinear
  equation has bounded coefficients.
* `IsHeight.exists_pos_forall_eqOn_zero_of_isUniformlyC1On`: small solutions of a quasilinear
  equation vanish if the linearization at `0` is injective with closed range.
* `IsHeight.exists_pos_forall_exists_norm_le_of_isUniformlyC1On`: uniformly small solutions are
  small in `W^{1,p}_0(U)` if the linearization at `0` has closed range and finite-dimensional
  kernel.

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

omit [Fact (1 ≤ p)] in
/-- The orthonormal jet of a `C¹` map, cut off by a `C¹` function with compact support in `U`, is a
weak jet in `Lᵖ`. -/
private theorem memLp_cutoffCoeff_orthonormalJet (hρ : IsWeight U ρ) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 1 ξ U) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    MemLp (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ) ∧
      IsWeakJet hρ.isOpen ρ fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z) := by
  refine ⟨memLp_areaMeasure_of_continuousOn hρ ((continuousOn_cutoffCoeff hρ.continuousOn hρ.pos
    hχ.continuous.continuousOn (hχ.continuous_fderiv one_ne_zero).continuousOn).clm_apply
      (continuousOn_orthonormalJet hρ hξ)) hχc hχU (fun z hz ↦ ?_) p,
    (isWeakJet_orthonormalJet hρ hξ).cutoffCoeff hρ hχ.contDiffOn one_ne_zero⟩
  rw [cutoffCoeff_of_eventuallyEq (b := 0) (notMem_tsupport_iff_eventuallyEq.1 hz)]
  simp

/-- **The cut-off jet of an approximate solution.** Let `ξ` be bounded by `R` and satisfy
`‖M z (j z)‖ ≤ η ‖j z‖` for its orthonormal jet `j`. Suppose that the first-order operator of `M`
satisfies the a priori estimate `‖h‖ ≤ K (‖M h‖ + ‖h.1‖_{Lᵖ(L)})` for weak jets `h` in `Lᵖ`, with
`K η ≤ 1 / 2`. Then the `Lᵖ` norm of the jet cut off by `χ` is at most a constant times that of `ξ`
over `L` plus a constant times that of the gradient of `χ` in the metric. -/
private theorem eLpNorm_cutoffCoeff_orthonormalJet_le (hρ : IsWeight U ρ)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : AEStronglyMeasurable M (areaMeasure U ρ))
    {K : ℝ≥0∞} {L : Set (ℝ × ℝ)}
    (hK : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isOpen ρ h → MemLp h p (areaMeasure U ρ) →
      eLpNorm h p (areaMeasure U ρ) ≤ K * (eLpNorm (fun z ↦ M z (h z)) p (areaMeasure U ρ) +
        eLpNorm (fun z ↦ (h z).1) p ((areaMeasure U ρ).restrict L)))
    {C η R : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ C) (hη : 0 ≤ η)
    (hKη : K * ENNReal.ofReal η ≤ 2⁻¹) {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 1 ξ U)
    (hR : ∀ z ∈ U, ‖ξ z‖ ≤ R)
    (hMξ : ∀ z ∈ U, ‖M z (orthonormalJet ρ ξ z)‖ ≤ η * ‖orthonormalJet ρ ξ z‖) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ) ≤
      2 * (K * eLpNorm ξ p ((areaMeasure U ρ).restrict L)) +
      2 * (K * (ENNReal.ofReal ((η + C) * |R|) *
        eLpNorm (fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖) p (areaMeasure U ρ))) := by
  set μ := areaMeasure U ρ
  set h : ℝ × ℝ → V × V × V := fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)
  set g : ℝ × ℝ → ℝ := fun z ↦ (√(ρ z))⁻¹ * ‖fderiv ℝ χ z‖
  obtain ⟨hh, hhW⟩ := memLp_cutoffCoeff_orthonormalJet (p := p) hρ hξ hχ hχc hχU
  have hgm : AEStronglyMeasurable g μ := (hρ.aemeasurable.sqrt.inv.mul
    (hχ.continuous_fderiv one_ne_zero).norm.aemeasurable).aestronglyMeasurable
  have hU : ∀ᵐ z ∂μ, z ∈ U := ae_areaMeasure_mem hρ.isOpen.measurableSet
  -- The value of `h` is `χ ξ`, which is at most `ξ`.
  have h₁ : eLpNorm h p μ ≤ K * eLpNorm ξ p (μ.restrict L) +
      K * eLpNorm (fun z ↦ M z (h z)) p μ := by
    refine (hK h hhW hh).trans ?_
    rw [mul_add, add_comm]
    gcongr
    refine eLpNorm_mono_ae hh.aestronglyMeasurable.fst.restrict (.of_forall fun z ↦ ?_)
    have hχz : |χ z| ≤ 1 := abs_le.2 ⟨by linarith [(hχ01 z).1], (hχ01 z).2⟩
    simpa [h, cutoffCoeff_apply, norm_smul, orthonormalJet_apply] using
      mul_le_of_le_one_left (norm_nonneg (ξ z)) hχz
  suffices eLpNorm (fun z ↦ M z (h z)) p μ ≤
      ENNReal.ofReal ((η + C) * |R|) * eLpNorm g p μ + ENNReal.ofReal η * eLpNorm h p μ by
    have h₂ := ENNReal.le_two_mul_of_le_add_mul_of_le_mul_add (c := 1)
      hh.eLpNorm_ne_top h₁ (this.trans_eq (one_mul _).symm) (by rwa [mul_one])
    rwa [mul_one, mul_add] at h₂
  rw [add_comm]
  calc _ ≤ eLpNorm (fun z ↦ η * ‖h z‖ + (η + C) * |R| * g z) p μ := by
        refine eLpNorm_mono_ae_real ((ContinuousLinearMap.id ℝ
          (V × V × V →L[ℝ] W)).aestronglyMeasurable_comp₂ hM hh.aestronglyMeasurable) ?_
        filter_upwards [hC, hU] with z hz₃ hz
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

/-- **The jet of an approximate solution.** Under the a priori estimate of
`eLpNorm_cutoffCoeff_orthonormalJet_le`, there is `η > 0` such that the jet `j` of a bounded `C¹`
map `ξ` on `U` with `‖M z (j z)‖ ≤ η ‖j z‖` is at most `2 K` times `ξ` over `L`, in `Lᵖ` norm. This
follows by exhausting `U` with cutoffs whose gradients tend to `0` in `Lᵖ`. -/
private theorem IsHeight.exists_pos_eLpNorm_orthonormalJet_le (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hp : 1 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ)) {K : ℝ≥0∞} (hKt : K ≠ ∞) {L : Set (ℝ × ℝ)}
    (hK : ∀ h : ℝ × ℝ → V × V × V, IsWeakJet hρ.isOpen ρ h → MemLp h p (areaMeasure U ρ) →
      eLpNorm h p (areaMeasure U ρ) ≤ K * (eLpNorm (fun z ↦ M z (h z)) p (areaMeasure U ρ) +
        eLpNorm (fun z ↦ (h z).1) p ((areaMeasure U ρ).restrict L))) :
    ∃ η > 0, ∀ {ξ : ℝ × ℝ → V} {R : ℝ}, ContDiffOn ℝ 1 ξ U → (∀ z ∈ U, ‖ξ z‖ ≤ R) →
      (∀ z ∈ U, ‖M z (orthonormalJet ρ ξ z)‖ ≤ η * ‖orthonormalJet ρ ξ z‖) →
        eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) ≤
          2 * (K * eLpNorm ξ p ((areaMeasure U ρ).restrict L)) := by
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂areaMeasure U ρ, ‖M z‖ ≤ C :=
    ⟨_, lpNorm_nonneg, ae_le_lpNorm_exponent_top hM⟩
  obtain ⟨χ, hχ, hχc, hχU, hχ01, hχ1, hχt⟩ := hτ.exists_cutoff_tendsto_eLpNorm hρ hp hpt
  have hη : (0 : ℝ) < (2 * (K.toReal + 1))⁻¹ := by positivity
  have hKη : K * ENNReal.ofReal (2 * (K.toReal + 1))⁻¹ ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_toReal hKt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_inv, mul_left_comm]
    exact mul_le_of_le_one_right (by norm_num) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  refine ⟨_, hη, fun {ξ R} hξ hR hMξ ↦ ?_⟩
  -- The jets cut off by `χ n` converge to the jet of `ξ` pointwise.
  refine eLpNorm_le_of_ae_tendsto_of_eLpNorm_le_add (u := atTop)
    (Φ := fun n z ↦ cutoffCoeff V ρ (χ n) z (orthonormalJet ρ ξ z)) ?_ ?_
    (.of_forall fun n ↦ eLpNorm_cutoffCoeff_orthonormalJet_le hρ hM.aestronglyMeasurable hK hC0
      hC hη.le hKη hξ hR hMξ (hχ n) (hχc n) (hχU n) (hχ01 n))
  · filter_upwards [ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hχ1 z hz] with n hn
    rw [cutoffCoeff_of_eventuallyEq hn]
    simp
  · simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hχt
      (.inr ENNReal.ofReal_ne_top)) (.inr hKt)) (.inr ENNReal.ofNat_ne_top)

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
  -- The operator is bounded below by `1 / K`, so the a priori estimate holds with `L = ∅`.
  obtain ⟨η, hη, h⟩ := hτ.exists_pos_eLpNorm_orthonormalJet_le hρ hp hpt hM (L := ∅)
    (ENNReal.coe_ne_top (r := K)) fun h hh hhp ↦ by
      have hx := hK ⟨hhp.toLp h, hh.toLp_mem_W1p hρ hτ hpt hhp⟩ 0
      rw [map_zero, edist_zero_right, edist_zero_right, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, Lp.eNorm_def, ← ofReal_norm, ← Submodule.norm_coe, ofReal_norm,
        Lp.eNorm_toLp] at hx
      refine hx.trans ?_
      gcongr
      refine le_add_right (eLpNorm_congr_ae ?_).le
      filter_upwards [coeFn_jetOperator hM (hhp.toLp h), hhp.coeFn_toLp] with z h₁ h₂
      rw [h₁, h₂]
  refine ⟨η, hη, fun {ξ R} hξ hR hMξ ↦ eqOn_zero_of_ae_orthonormalJet_eq_zero hρ hξ.continuousOn ?_⟩
  have h0 := h hξ hR hMξ
  rw [Measure.restrict_empty, eLpNorm_measure_zero, mul_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff (one_pos.trans hp).ne'] at h0
  exact h0

omit [CompleteSpace V] in
/-- For coefficients `A z y` and `G z y` that are `C¹` in `y` on a ball around `0`, uniformly in
`z ∈ U`, with `A z 0` bounded, the coefficient field of the linearization at `0` of the equation
`ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0` is bounded and measurable. -/
theorem memLp_top_firstOrderJetCoeff_of_isUniformlyC1On (hU : IsOpen U) {r C : ℝ} (hr : 0 < r)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : IsUniformlyC1On U (ball 0 r) A)
    (hA0 : ∀ z ∈ U, ‖A z 0‖ ≤ C) (hG : IsUniformlyC1On U (ball 0 r) G) :
    MemLp (fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)) ∞ (areaMeasure U ρ) := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨L, hL⟩ := hG.exists_norm_fderiv_le
  have hc : MapsTo (fun z : ℝ × ℝ ↦ (z, (0 : V))) U (U ×ˢ ball 0 r) := fun z hz ↦ ⟨hz, h0⟩
  exact memLp_top_firstOrderJetCoeff
    (memLp_top_of_bound (((hA.continuousOn.comp (by fun_prop) hc).aestronglyMeasurable
      hU.measurableSet).mono_ac areaMeasure_absolutelyContinuous) C
        ((ae_areaMeasure_mem hU.measurableSet).mono hA0))
    (memLp_top_of_bound (((hG.continuousOn_fderiv.comp (by fun_prop) hc).aestronglyMeasurable
      hU.measurableSet).mono_ac areaMeasure_absolutelyContinuous) L
        ((ae_areaMeasure_mem hU.measurableSet).mono fun z hz ↦ hL z hz 0 h0))

omit [CompleteSpace V] in
/-- **The linearization controls small solutions of a quasilinear first-order equation.** For
coefficients `A z y` and `G z y` that are `C¹` in `y` near `0`, uniformly in `z ∈ U`, with
`G z 0 = 0`, let `M` be the coefficient field of the linearization at `0`. For every
`η > 0` the small solutions of `ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0` satisfy
`‖M z (j z)‖ ≤ η ‖j z‖` for their orthonormal jets `j`. -/
private theorem exists_pos_forall_norm_firstOrderJetCoeff_le {r : ℝ} (hr : 0 < r)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : IsUniformlyC1On U (ball 0 r) A)
    (hG : IsUniformlyC1On U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0) :
    ∀ η > 0, ∃ ε > 0, ∀ {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}, z ∈ U → ‖ξ z‖ < ε →
        (orthonormalJet ρ ξ z).2.1 + A z (ξ z) (orthonormalJet ρ ξ z).2.2 + G z (ξ z) = 0 →
          ‖firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0) (orthonormalJet ρ ξ z)‖ ≤
            η * ‖orthonormalJet ρ ξ z‖ := by
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨L, hL⟩ := hA.exists_norm_fderiv_le
  intro η hη
  obtain ⟨δ, hδ, hδG⟩ := hG.uniformEquicontinuousOn_fderiv
    |>.exists_pos_norm_image_sub_sub_le_of_hasFDerivAt (G := fun z : U ↦ G z)
      (fun z y hy ↦ (hG.differentiableAt z z.property y hy).hasFDerivAt) (half_pos hη)
  refine ⟨min (min δ r) (η / 2 / (L + 1)), by positivity, fun {ξ z} hz hξε hsol ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hξε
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
    have hj₀ : j.2.1 = -(A z (ξ z) j.2.2 + G z (ξ z)) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hsol)
    rw [firstOrderJetCoeff_apply, hj, hG0 z hz, sub_apply, sub_zero, hj₀]
    abel
  rw [key]
  calc _ ≤ η / 2 * ‖j‖ + η / 2 * ‖j‖ := norm_sub_le_of_le
        ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
        (hGξ.trans (by gcongr))
    _ = η * ‖j‖ := by ring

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
  have hM := memLp_top_firstOrderJetCoeff_of_isUniformlyC1On (ρ := ρ) hρ.isOpen hr hA hA0 hG
  have hsmall := exists_pos_forall_norm_firstOrderJetCoeff_le (ρ := ρ) hr hA hG hG0
  obtain ⟨η, hη, h⟩ := hτ.exists_pos_forall_eqOn_zero hρ hp hpt hM hinj hclosed
  obtain ⟨ε, hε, hεη⟩ := hsmall η hη
  exact ⟨ε, hε, fun hξ hξε hsol ↦ h hξ (fun z hz ↦ (hξε z hz).le) fun z hz ↦
    hεη hz (hξε z hz) (hsol z hz)⟩

/-- **Uniformly small solutions of a quasilinear first-order equation are small in `W^{1,p}`.** Let
`U` have a height function for the metric `ρ (ds² + dt²)`, let `1 < p < ∞`, and let `A z y` and
`G z y` be `C¹` in `y` near `0`, uniformly in `z ∈ U`, with `A z 0` bounded and `G z 0 = 0`. Suppose
that the linearization at `0` of the equation `ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0`, in which `ξ₁` and
`ξ₂` are the derivatives of `ξ` along the orthonormal frame of the metric, has closed range and
finite-dimensional kernel on `W^{1,p}_0(U)`. Then for every `δ > 0` the orthonormal jet of every
`C¹` solution that is small enough uniformly on `U` represents an element of `W^{1,p}_0(U)` of norm
at most `δ`. No decay of the solution at the ends of `U` is assumed. -/
theorem IsHeight.exists_pos_forall_exists_norm_le_of_isUniformlyC1On (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hp : 1 < p) (hpt : p ≠ ∞) {r C : ℝ} (hr : 0 < r)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : IsUniformlyC1On U (ball 0 r) A)
    (hA0 : ∀ z ∈ U, ‖A z 0‖ ≤ C) (hG : IsUniformlyC1On U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hker : FiniteDimensional ℝ ((jetOperator p (areaMeasure U ρ)
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V U ρ p).subtypeL).ker)
    (hclosed : IsClosed (((jetOperator p (areaMeasure U ρ)
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V U ρ p).subtypeL).range :
        Set (Lp V p (areaMeasure U ρ)))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiffOn ℝ 1 ξ U → (∀ z ∈ U, ‖ξ z‖ < ε) →
      (∀ z ∈ U, (orthonormalJet ρ ξ z).2.1 + A z (ξ z) (orthonormalJet ρ ξ z).2.2 +
        G z (ξ z) = 0) →
      ∃ x : W1p V U ρ p, ‖x‖ ≤ δ ∧
        (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ ξ := by
  have hM := memLp_top_firstOrderJetCoeff_of_isUniformlyC1On (ρ := ρ) hρ.isOpen hr hA hA0 hG
  have hsmall := exists_pos_forall_norm_firstOrderJetCoeff_le (ρ := ρ) hr hA hG hG0
  obtain ⟨L, hLU, hL, K, hKt, hK⟩ := hτ.exists_eLpNorm_le_of_isClosed_range hpt hρ hM hker hclosed
  obtain ⟨η, hη, h⟩ := hτ.exists_pos_eLpNorm_orthonormalJet_le hρ hp hpt hM hKt hK
  obtain ⟨ε₀, hε₀, hεη⟩ := hsmall η hη
  -- The `Lᵖ` norm over `L` of a map bounded by `ε` is at most `ε` times a constant.
  set m := 2 * (K * areaMeasure U ρ L ^ p.toReal⁻¹)
  have hm : m ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hKt
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hρ.areaMeasure_lt_top hL hLU).ne))
  have hε₁ : 0 < δ / (m.toReal + 1) := by positivity
  refine ⟨min ε₀ (δ / (m.toReal + 1)), lt_min hε₀ hε₁, fun {ξ} hξ hξε hsol ↦ ?_⟩
  have hb (z) (hz : z ∈ U) : ‖ξ z‖ ≤ δ / (m.toReal + 1) :=
    (hξε z hz).le.trans (min_le_right _ _)
  have hj : eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) ≤ ENNReal.ofReal δ :=
    calc _ ≤ 2 * (K * eLpNorm ξ p ((areaMeasure U ρ).restrict L)) := h hξ hb fun z hz ↦
          hεη hz ((hξε z hz).trans_le (min_le_left _ _)) (hsol z hz)
      _ ≤ 2 * (K * (areaMeasure U ρ L ^ p.toReal⁻¹ * ENNReal.ofReal (δ / (m.toReal + 1)))) := by
          gcongr
          simpa using eLpNorm_le_of_ae_bound (p := p) (μ := (areaMeasure U ρ).restrict L)
            ((hξ.continuousOn.aestronglyMeasurable hρ.isOpen.measurableSet).mono_ac
              areaMeasure_absolutelyContinuous).restrict
            (ae_restrict_of_ae ((ae_areaMeasure_mem hρ.isOpen.measurableSet).mono hb))
      _ = ENNReal.ofReal (m.toReal * (δ / (m.toReal + 1))) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm]
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [mul_div_left_comm]
          exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith)))
  have hjp : MemLp (orthonormalJet ρ ξ) p (areaMeasure U ρ) :=
    (memLp_iff_eLpNorm_of_pos (one_pos.trans hp)).2 (hj.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨hjp.toLp _, (isWeakJet_orthonormalJet hρ hξ).toLp_mem_W1p hρ hτ hpt hjp⟩, ?_,
    hjp.coeFn_toLp⟩
  rw [← Submodule.norm_coe, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hj

end TauCeti.ConformalSobolev
