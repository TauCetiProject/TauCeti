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
  have h₁ := norm_indicatorMultiplication_jetOperator_sub_le hA (δ := B + B') hN hG (by
    filter_upwards [hGB, hNB] with z h h' _
    exact (norm_sub_le _ _).trans (add_le_add h h')) f
  have h₂ := norm_indicatorMultiplication_jetOperator_sub_le hA.compl (δ := 0) hN hG
    (.of_forall fun z hz ↦ by rw [hGN z hz, sub_self, norm_zero]) f
  rw [zero_mul] at h₂
  exact (Lp.norm_le_norm_indicatorMultiplication_add_compl (𝕜 := ℝ) hA _).trans
    ((add_le_add h₁ h₂).trans_eq (add_zero _))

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
  have htail := (Lp.tendsto_norm_indicatorMultiplication (𝕜 := ℝ) hp hA
    (fun _ _ hab _ h ↦ by simp only [mem_ofPred_eq] at h ⊢; linarith)
    (iInter_eq_empty_iff.2 fun z ↦ ⟨z.1 + 1, by simp⟩) f).const_mul
      (lpNorm M₁ ∞ stripMeasure + lpNorm M₂ ∞ stripMeasure + lpNorm M₁ ∞ stripMeasure)
  rw [mul_zero] at htail
  refine squeeze_zero_norm (fun R ↦ ?_) htail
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
  have htail := (Lp.tendsto_norm_indicatorMultiplication (𝕜 := ℝ) hp hA
    (fun _ _ hab _ h ↦ by simp only [mem_ofPred_eq] at h ⊢; linarith)
    (iInter_eq_empty_iff.2 fun z ↦ ⟨1 - z.1, by simp⟩) f).const_mul
      (lpNorm M₁ ∞ stripMeasure + lpNorm M₂ ∞ stripMeasure + lpNorm M₂ ∞ stripMeasure)
  rw [mul_zero] at htail
  refine squeeze_zero_norm (fun R ↦ ?_) htail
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
