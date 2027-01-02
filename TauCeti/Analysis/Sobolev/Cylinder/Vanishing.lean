/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.JetOperator.Vanishing
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# Small solutions of nonlinear first-order equations on the cylinder vanish

Consider a quasilinear first-order equation

`∂s ξ + A(z, ξ) ∂t ξ + G(z, ξ) = 0`

for maps `ξ : ℝ × ℝ → V` of period one in `t`, where `A` and `G` are `C¹` in `ξ` uniformly in `z`
and `G(z, 0) = 0`. If the linearization at the solution `0` is injective with closed range on the
Sobolev space `W^{1,p}(ℝ × S¹, V)` for some `1 < p < ∞`, then `0` is isolated in the topology of
uniform convergence: a `C²` solution which is uniformly small vanishes. The solution need not be
known to decay as `s → ±∞`, nor to be in `W^{1,p}`.

The cutoffs `χ n` are functions of `s` which are equal to `1` for `|s| ≤ n + 1` and to `0` for
`|s| > 2 (n + 1)`, with derivative of order `1 / n`; their derivatives tend to `0` in `Lᵖ` for
`p > 1`.

## Main results

In the namespace `TauCeti.CylinderSobolev`:

* `exists_pos_forall_eq_zero`: bounded periodic maps that solve an injective linear equation with
  closed range up to a small multiple of their jet vanish.
* `exists_pos_forall_eq_zero_of_isUniformlyC1On`: small periodic solutions of a quasilinear equation
  vanish if the linearization at `0` is injective with closed range.

The corresponding statements for domains in the plane with a conformal metric are in
`TauCeti.Analysis.Sobolev.Conformal.Vanishing`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A, on the implicit function theorem.
* D. Salamon, *Lectures on Floer homology*, in: Symplectic Geometry and Topology, IAS/Park City
  Math. Ser. 7, AMS, 1999, Sections 2.3-2.4, on the linearized operator on the cylinder.
-/

public section

open Function MeasureTheory Metric Set Filter Topology
open TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {p : ℝ≥0∞}

/-- The strip measure of the part `|s| ≤ R` of the strip is `2 R`. -/
private theorem stripMeasure_abs_fst_le (R : ℝ) :
    stripMeasure {z : ℝ × ℝ | |z.1| ≤ R} = ENNReal.ofReal (2 * R) := by
  have h : {z : ℝ × ℝ | |z.1| ≤ R} = Icc (-R) R ×ˢ univ := by
    ext z
    simp [abs_le]
  rw [h, stripMeasure_eq_prod, Measure.prod_prod]
  simp [two_mul]

/-- **Cutoffs on the cylinder with small derivatives.** For `1 < p < ∞` there are smooth functions
`χ n` of `s`, equal to `1` near every `s` for large `n` and to `0` for `|s|` large, whose
derivatives tend to `0` in `Lᵖ` of the strip. -/
private theorem exists_cutoff_tendsto_eLpNorm (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ χ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ 2 (χ n)) ∧ (∀ n, ∃ R, ∀ s, R ≤ |s| → χ n s = 0) ∧
      (∀ s, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 s] fun _ ↦ 1) ∧
      Tendsto (fun n ↦ eLpNorm (fun z : ℝ × ℝ ↦ deriv (χ n) z.1) p stripMeasure) atTop (𝓝 0) := by
  obtain ⟨C, -, h⟩ := exists_cutoff_fderiv_bound (E := ℝ)
  have hn (n : ℕ) : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  choose χ χ' hχ _ h1 h0 hd hb _ hd0 using fun n : ℕ ↦ h 0 (n + 1) (hn n)
  have hder (n : ℕ) (s : ℝ) : deriv (χ n) s = χ' n s 1 := (hd n s).hasDerivAt.deriv
  refine ⟨χ, fun n ↦ hχ n 2, fun n ↦ ⟨2 * (n + 1) + 1, fun s hs ↦ h0 n s ?_⟩, fun s ↦ ?_, ?_⟩
  · rw [Real.dist_0_eq_abs]
    linarith
  · filter_upwards [(tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop |s|] with n hns
    filter_upwards [isOpen_ball.mem_nhds (show s ∈ ball (0 : ℝ) (n + 1) by simpa using hns)]
      with s' hs' using h1 n s' (ball_subset_closedBall hs')
  · refine tendsto_eLpNorm_zero_of_norm_le_div_of_measure_le (N := fun n : ℕ ↦ (n : ℝ) + 1)
      (B := C) (A := ENNReal.ofReal 4) (s := fun n ↦ {z | |z.1| ≤ 2 * ((n : ℝ) + 1)}) hp hpt
      (fun n ↦ (((hχ n 1).continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) ENNReal.ofReal_ne_top
      (fun n ↦ measurableSet_le (by fun_prop) measurable_const) (fun n ↦ ?_)
      (fun n ↦ .of_forall fun z _ ↦ ?_) fun n ↦ .of_forall fun z hz ↦ ?_
    · rw [stripMeasure_abs_fst_le, ← ENNReal.ofReal_mul (hn n).le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [hder, div_eq_mul_inv]
      simpa using (χ' n z.1).le_of_opNorm_le (hb n z.1) 1
    · rw [hder, hd0 n z.1 (by simpa [Real.dist_0_eq_abs] using hz), zero_apply]

variable [CompleteSpace V] [CompleteSpace W] [Fact (1 ≤ p)]

/-- **Bounded approximate solutions of an injective first-order equation on the cylinder vanish.**
Let `1 < p < ∞`, and let `M` be a bounded field of coefficients whose first-order operator `D` is
injective with closed range on `W^{1,p}(ℝ × S¹, V)`. Then there is `η > 0` such that a bounded `C²`
map `ξ` of period one in `t` with `‖M z (j z)‖ ≤ η ‖j z‖` on the strip `0 ≤ t ≤ 1` for its jet `j`
vanishes. No decay of `ξ` as `s → ±∞` is assumed, nor that its jet is in `Lᵖ`; the bound of `ξ` may
be arbitrary. -/
theorem exists_pos_forall_eq_zero (hp : 1 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure)
    (hinj : Injective ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL))
    (hclosed : IsClosed (range ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL))) :
    ∃ η > 0, ∀ {ξ : ℝ × ℝ → V} {R : ℝ}, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      (∀ z, ‖ξ z‖ ≤ R) → (∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ‖M z (jet ξ z)‖ ≤ η * ‖jet ξ z‖) →
      ξ = 0 := by
  obtain ⟨χ, hχ, hχ0, hχ1, hχt⟩ := exists_cutoff_tendsto_eLpNorm hp hpt
  obtain ⟨η, hη, h⟩ := exists_pos_forall_ae_eq_zero_of_cutoff hM hinj hclosed
  have hS : ∀ᵐ z ∂stripMeasure, z ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)
  refine ⟨η, hη, fun {ξ R} hξ hper hR hMξ ↦ ?_⟩
  have hξd : Differentiable ℝ ξ := hξ.differentiable two_ne_zero
  have hjet (n : ℕ) (z : ℝ × ℝ) : jet (fun w ↦ χ n w.1 • ξ w) z =
      χ n z.1 • jet ξ z + (0, deriv (χ n) z.1 • ξ z, 0) :=
    jet_smul_fst ((hχ n).differentiable two_ne_zero _).hasDerivAt (hξd z)
  have hm (n : ℕ) : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ deriv (χ n) z.1) stripMeasure :=
    (((hχ n).continuous_deriv one_le_two).comp continuous_fst).aestronglyMeasurable
  have hj : jet ξ =ᵐ[stripMeasure] 0 := by
    refine h (h := fun n ↦ jet fun w ↦ χ n w.1 • ξ w) (χ := fun n z ↦ χ n z.1)
      (g := fun n z ↦ R * ‖deriv (χ n) z.1‖) (hS.mono hMξ) (fun n ↦ ?_)
      (fun n ↦ (hm n).norm.const_mul R)
      (fun n ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_) ?_
    · obtain ⟨R', hR'⟩ := hχ0 n
      have hmem : (fun w : ℝ × ℝ ↦ χ n w.1 • ξ w) ∈ testSection V :=
        mem_testSection_iff.2 ⟨((hχ n).comp contDiff_fst).smul hξ, fun s t ↦ by simp [hper],
          R', fun s t hs ↦ by simp [hR' s hs]⟩
      exact ⟨memLp_jet hmem p, jetLp_apply (p := p) (S := testSection V) ⟨_, hmem⟩ ▸
        jetLp_mem_jetClosure (S := testSection V) ⟨_, hmem⟩⟩
    · rw [hjet, add_sub_cancel_left, Prod.norm_mk, Prod.norm_mk, norm_zero,
        max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _), norm_smul, mul_comm R]
      gcongr
      exact hR z
    · filter_upwards [hχ1 z.1] with n hn
      rw [hjet, hn.eq_of_nhds, hn.deriv_eq]
      simp
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
        fun n ↦ eLpNorm_const_smul_le (c := R)
      simpa only [eLpNorm_norm _ (hm _), mul_zero] using
        ENNReal.Tendsto.const_mul (a := ‖R‖ₑ) hχt (.inr eNorm_ne_top)
  refine eq_zero_of_ae_eq_zero hξ.continuous hper (hj.mono fun z hz ↦ ?_)
  simpa [jet_apply] using congrArg Prod.fst hz

/-- **Small solutions of a quasilinear first-order equation on the cylinder vanish.** Let
`1 < p < ∞`, and let `A z y` and `G z y` be `C¹` in `y` near `0`, uniformly in `z`, with `A z 0`
bounded and `G z 0 = 0`. If the linearization at `0` of the equation
`∂s ξ + A(z, ξ) ∂t ξ + G(z, ξ) = 0` is injective with closed range on `W^{1,p}(ℝ × S¹, V)`, then
every `C²` solution of period one in `t` that is small enough uniformly on the cylinder vanishes.
The coefficients `A` and `G` need not be periodic: only their values for `0 ≤ t ≤ 1` enter in the
linearized operator. -/
theorem exists_pos_forall_eq_zero_of_isUniformlyC1On (hp : 1 < p) (hpt : p ≠ ∞) {r C : ℝ}
    (hr : 0 < r) {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
    (hA : IsUniformlyC1On univ (ball 0 r) A) (hA0 : ∀ z, ‖A z 0‖ ≤ C)
    (hG : IsUniformlyC1On univ (ball 0 r) G) (hG0 : ∀ z, G z 0 = 0)
    (hinj : Injective ((jetOperator p stripMeasure
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V p).subtypeL))
    (hclosed : IsClosed (range ((jetOperator p stripMeasure
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V p).subtypeL))) :
    ∃ ε > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      (∀ z, ‖ξ z‖ < ε) →
      (∀ z, fderiv ℝ ξ z (1, 0) + A z (ξ z) (fderiv ℝ ξ z (0, 1)) + G z (ξ z) = 0) → ξ = 0 := by
  have hM := hA.memLp_top_firstOrderJetCoeff (μ := stripMeasure) .univ
    (by rw [Measure.restrict_univ]
        exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    hr (fun z _ ↦ hA0 z) hG
  obtain ⟨η, hη, h⟩ := exists_pos_forall_eq_zero hp hpt hM hinj hclosed
  obtain ⟨ε, hε, hsmall⟩ :=
    hA.exists_pos_forall_norm_firstOrderJetCoeff_le hr hG (fun z _ ↦ hG0 z) hη
  refine ⟨ε, hε, fun {ξ} hξ hper hξε hsol ↦ h hξ hper (fun z ↦ (hξε z).le) fun z _ ↦
    hsmall z (mem_univ z) _ ?_ ?_⟩
  · simpa only [jet_apply] using hξε z
  · simpa only [jet_apply] using hsol z

end TauCeti.CylinderSobolev
