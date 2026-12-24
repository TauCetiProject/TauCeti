/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Glued.Basic

/-!
# Glued operators on translated sections

Let `M₁` and `M₂` be essentially bounded coefficient fields on the strip `ℝ × [0, 1]`, and let
`D_R` be the first-order operator of the glued field `TauCeti.gluedCoeff M₁ M₂ R`, which is
`M₁(· + R, ·)` on `s < 0` and `M₂(· - R, ·)` on `s ≥ 0`. For a fixed `Lᵖ` section `f`, `p < ∞`,
the translate `f(· + R, ·)` moves with the first piece to the left end of the neck. The operators
`D_R` and `D_{M₁(· + R, ·)}` differ only on `s ≥ 0`, where the translate reads the tail of `f` on
`s ≥ R`. So `D_R (f(· + R, ·)) - (D_{M₁} f)(· + R, ·)` tends to zero in `Lᵖ` as `R → ∞`
(`TauCeti.StripSobolev.tendsto_jetOperator_gluedCoeff_translateLp_sub_left`), and symmetrically for
translates `f(· - R, ·)` and the second piece
(`TauCeti.StripSobolev.tendsto_jetOperator_gluedCoeff_translateLp_sub_right`).

In particular the translates of a section in the kernel of one piece are nearly in the kernel of
the glued operators, without cutting them off at the middle of the neck. Neither convergence of the
fields at the glued ends nor a rate is needed; the convergence is for each section `f`, not uniform
in `f`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Chapter 10,
  on linear gluing.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If two essentially bounded coefficient fields agree off `A`, their operators differ on `f` by
at most the sum of their bounds times the norm of `f` on `A`. -/
private theorem norm_jetOperator_sub_le_indicatorMultiplication {G N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ stripMeasure) (hN : MemLp N ∞ stripMeasure) {B B' : ℝ}
    (hGB : ∀ᵐ z ∂stripMeasure, ‖G z‖ ≤ B) (hNB : ∀ᵐ z ∂stripMeasure, ‖N z‖ ≤ B')
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hGN : ∀ z ∉ A, G z = N z)
    (f : Lp (V × V × V) p stripMeasure) :
    ‖jetOperator p stripMeasure G f - jetOperator p stripMeasure N f‖ ≤
      (B + B') * ‖Lp.indicatorMultiplication ℝ p hA f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (jetOperator p stripMeasure G f) (jetOperator p stripMeasure N f),
    coeFn_jetOperator hG f, coeFn_jetOperator hN f, hGB, hNB,
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA f] with z h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.sub_apply, h₂, h₃, h₆]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, add_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add ((G z).le_of_opNorm_le h₄ _) ((N z).le_of_opNorm_le h₅ _))
  · rw [indicator_of_notMem hz, hGN z hz, sub_self, norm_zero, norm_zero, mul_zero]

omit [NormedSpace ℝ W] in
/-- If `‖g R‖ ≤ B ‖𝟙_{A R} f‖` for sets `A R` on which `f` is eventually at most any prescribed
multiple of its norm, then `g R → 0`. -/
private theorem tendsto_zero_of_norm_le_mul_indicatorMultiplication
    {f : Lp (V × V × V) p stripMeasure} {A : ℝ → Set (ℝ × ℝ)} (hA : ∀ R, MeasurableSet (A R))
    (hf : ∀ θ > 0, ∀ᶠ R in atTop, ‖Lp.indicatorMultiplication ℝ p (hA R) f‖ ≤ θ * ‖f‖)
    {g : ℝ → Lp W p stripMeasure} {B : ℝ}
    (hg : ∀ R, ‖g R‖ ≤ B * ‖Lp.indicatorMultiplication ℝ p (hA R) f‖) :
    Tendsto g atTop (𝓝 0) := by
  have h0 : Tendsto (fun R ↦ ‖Lp.indicatorMultiplication ℝ p (hA R) f‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hf (ε / (‖f‖ + 1)) (by positivity)] with R hR
    rw [dist_zero_right, norm_norm]
    refine hR.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  exact squeeze_zero_norm hg (by simpa using h0.const_mul B)

/-- **The glued operator on a translate of the first piece.** Let `M₁` and `M₂` be essentially
bounded coefficient fields and `p < ∞`. As the neck grows, the glued operator applied to the
translate `f(· + R, ·)` of an `Lᵖ` section approaches the translate of `D_{M₁} f`: the two differ
only on `s ≥ 0`, where the translate reads `f` on `s ≥ R`. -/
theorem tendsto_jetOperator_gluedCoeff_translateLp_sub_left (hp : p ≠ ∞)
    {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure)
    (hM₂ : MemLp M₂ ∞ stripMeasure) (f : Lp (V × V × V) p stripMeasure) :
    Tendsto (fun R : ℝ ↦ jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))
          (translateLp R f) - translateLp R (jetOperator p stripMeasure M₁ f)) atTop (𝓝 0) := by
  have hA (R : ℝ) : MeasurableSet {z : ℝ × ℝ | R ≤ z.1} :=
    measurableSet_le measurable_const measurable_fst
  refine tendsto_zero_of_norm_le_mul_indicatorMultiplication
    (B := lpNorm M₁ ∞ stripMeasure + lpNorm M₂ ∞ stripMeasure + lpNorm M₁ ∞ stripMeasure) hA
    (fun θ hθ ↦ (eventually_forall_norm_indicatorMultiplication_le hp (ℝ ∙ f) hθ).1.mono fun R hR ↦
      hR f (Submodule.mem_span_singleton_self f)) fun R ↦ ?_
  have h := norm_jetOperator_sub_le_indicatorMultiplication
    (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1
    (hM₁.comp_measurePreserving (measurePreserving_add_strip R))
    (memLp_uncurry_gluedCoeff hM₁ hM₂ R).2
    ((measurePreserving_add_strip R).quasiMeasurePreserving.ae (ae_le_lpNorm_exponent_top hM₁))
    (hA 0) (fun z hz ↦ uncurry_gluedCoeff_of_neg M₁ M₂ R (not_le.1 hz)) (translateLp R f)
  rw [← translateLp_indicatorMultiplication (hA R) (hA 0) R (fun z ↦ by simp) f,
    LinearIsometryEquiv.norm_map] at h
  rw [translateLp_jetOperator]
  exact h

/-- **The glued operator on a translate of the second piece.** Let `M₁` and `M₂` be essentially
bounded coefficient fields and `p < ∞`. As the neck grows, the glued operator applied to the
translate `f(· - R, ·)` of an `Lᵖ` section approaches the translate of `D_{M₂} f`: the two differ
only on `s < 0`, where the translate reads `f` on `s < -R`. -/
theorem tendsto_jetOperator_gluedCoeff_translateLp_sub_right (hp : p ≠ ∞)
    {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure)
    (hM₂ : MemLp M₂ ∞ stripMeasure) (f : Lp (V × V × V) p stripMeasure) :
    Tendsto (fun R : ℝ ↦ jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))
          (translateLp (-R) f) - translateLp (-R) (jetOperator p stripMeasure M₂ f)) atTop
      (𝓝 0) := by
  have hA (R : ℝ) : MeasurableSet {z : ℝ × ℝ | z.1 ≤ -R} :=
    measurableSet_le measurable_fst measurable_const
  refine tendsto_zero_of_norm_le_mul_indicatorMultiplication
    (B := lpNorm M₁ ∞ stripMeasure + lpNorm M₂ ∞ stripMeasure + lpNorm M₂ ∞ stripMeasure) hA
    (fun θ hθ ↦ (eventually_forall_norm_indicatorMultiplication_le hp (ℝ ∙ f) hθ).2.mono fun R hR ↦
      hR f (Submodule.mem_span_singleton_self f)) fun R ↦ ?_
  have h := norm_jetOperator_sub_le_indicatorMultiplication
    (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1
    (hM₂.comp_measurePreserving (measurePreserving_add_strip (-R)))
    (memLp_uncurry_gluedCoeff hM₁ hM₂ R).2
    ((measurePreserving_add_strip (-R)).quasiMeasurePreserving.ae
      (ae_le_lpNorm_exponent_top hM₂))
    (hA 0) (fun z hz ↦ uncurry_gluedCoeff_of_nonneg M₁ M₂ R (by
      have hz' : ¬ z.1 ≤ -0 := hz
      rw [neg_zero, not_le] at hz'
      exact hz'.le)) (translateLp (-R) f)
  rw [← translateLp_indicatorMultiplication (hA R) (hA 0) (-R) (fun z ↦ by simp) f,
    LinearIsometryEquiv.norm_map] at h
  rw [translateLp_jetOperator]
  exact h

end TauCeti.StripSobolev
