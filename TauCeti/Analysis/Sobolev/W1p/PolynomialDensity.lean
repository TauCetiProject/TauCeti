/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.MvPolynomial.Approximation
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.Lp.UniformApproximation

/-!
# Density of polynomials in `W^{1,p}` of a bounded Lipschitz domain

Let `Ω` be a bounded Lipschitz domain in `EuclideanSpace ℝ ι` and let `1 ≤ p < ∞`. The Sobolev
functions on `Ω` that are restrictions of polynomials are dense in `W^{1,p}(Ω)`
(`TauCeti.W1p.dense_setOf_value_ae_eq_polynomialEvalₗ`). Restrictions of test functions of the whole
space are dense by `TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain`, and
on the compact closure of `Ω` a test function is a uniform limit of polynomials together with its
first derivative, by `ContDiffOn.exists_mvPolynomial_norm_sub_lt_and_norm_fderiv_sub_lt`.

## Main results

* `TauCeti.W1p.dense_setOf_value_ae_eq_polynomialEvalₗ`: polynomials are dense in `W^{1,p}(Ω)`.
-/

public section

open Bornology MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient

namespace TauCeti

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a bounded open set `Ω`, a function of class `C¹` on the whole space is within every `ε > 0`
in `W^{1,p}(Ω)` of a polynomial: the difference is a Sobolev function of norm less than `ε`. -/
private theorem exists_w1p_value_ae_eq_polynomialEvalₗ_sub_norm_lt
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : MvPolynomial ι ℝ) (w : W1p mu Ω p),
      W1p.value w =ᵐ[mu.restrict Ω] polynomialEvalₗ ι q - f ∧ ‖w‖ < ε := by
  have hK : IsCompact (closure (Ω : Set (EuclideanSpace ℝ ι))) := hb.isCompact_closure
  have hfin : IsFiniteMeasure (mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    ⟨by simpa using hb.measure_lt_top⟩
  -- A real function bounded by `δ` on `Ω` has `Lᵖ` norm less than `ε / 2`.
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_eLpNorm_lt_of_ae_eNorm_le (E := ℝ)
    (mu.restrict (Ω : Set (EuclideanSpace ℝ ι))) p (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨q, hq⟩ := hf.contDiffOn.exists_mvPolynomial_norm_sub_lt_and_norm_fderiv_sub_lt
    isOpen_univ hK (subset_univ _) hδ
  have hqs : ContDiff ℝ 1 (polynomialEvalₗ ι q) := MvPolynomial.contDiff_polynomialEvalₗ q
  have hg : ContDiff ℝ 1 (polynomialEvalₗ ι q - f) := hqs.sub hf
  obtain ⟨w, hw, hDw⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := mu)
    (Omega := Ω) (p := p) isOpen_univ hg.contDiffOn hK subset_closure (subset_univ _)
  refine ⟨q, w, hw, ?_⟩
  have hΩm : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ ι)), x ∈ Ω :=
    ae_restrict_mem Ω.isOpen.measurableSet
  have h₁ : eLpNorm (polynomialEvalₗ ι q - f) p (mu.restrict Ω) < ENNReal.ofReal (ε / 2) :=
    hδε _ hg.continuous.aestronglyMeasurable
      (hΩm.mono fun x hx ↦ eNorm_le_coe.2 (hq x (subset_closure hx)).1.le)
  have h₂ : eLpNorm (fderiv ℝ (polynomialEvalₗ ι q - f)) p (mu.restrict Ω) <
      ENNReal.ofReal (ε / 2) := by
    have hDm : AEStronglyMeasurable (fderiv ℝ (polynomialEvalₗ ι q - f)) (mu.restrict Ω) :=
      (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable
    rw [← eLpNorm_norm _ hDm]
    refine hδε _ hDm.norm (hΩm.mono fun x hx ↦ ?_)
    rw [eNorm_norm, fderiv_sub (hqs.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)]
    exact eNorm_le_coe.2 (hq x (subset_closure hx)).2.le
  rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm]
  calc ‖w‖ₑ ≤ eLpNorm (polynomialEvalₗ ι q - f) p (mu.restrict Ω) +
        eLpNorm (fderiv ℝ (polynomialEvalₗ ι q - f)) p (mu.restrict Ω) :=
        W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hw hDw
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add h₁ h₂
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Density of polynomials in `W^{1,p}`.** On a bounded Lipschitz domain `Ω` of
`EuclideanSpace ℝ ι` and for `1 ≤ p < ∞`, the Sobolev functions that agree almost everywhere on `Ω`
with a polynomial are dense in `W^{1,p}(Ω)`. -/
theorem W1p.dense_setOf_value_ae_eq_polynomialEvalₗ [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hp : p ≠ ∞)
    (hΩ : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ ι))) :
    Dense {u : W1p mu Ω p |
      ∃ q : MvPolynomial ι ℝ, W1p.value u =ᵐ[mu.restrict Ω] polynomialEvalₗ ι q} := by
  refine Metric.dense_iff.2 fun u ε hε ↦ ?_
  obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.1
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain (mu := mu) hp hΩ hb) u
    (ε / 2) (half_pos hε)
  obtain ⟨q, w, hw, hwε⟩ := exists_w1p_value_ae_eq_polynomialEvalₗ_sub_norm_lt (mu := mu) (p := p)
    hb (f := φ) (φ.contDiff.of_le (by simp)) (half_pos hε)
  set v := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ)
  have hv : W1p.value v =ᵐ[mu.restrict Ω] φ :=
    (W1p.value_restrictL_ae le_top _).trans (ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae φ))
  refine ⟨v + w, ?_, q, ?_⟩
  · rw [Metric.mem_ball, dist_comm]
    refine (dist_triangle u v _).trans_lt ?_
    rw [dist_self_add_right]
    linarith
  · filter_upwards [W1p.value_add_ae_of_ae_eq hv hw] with x hx
    simpa using hx

end TauCeti
