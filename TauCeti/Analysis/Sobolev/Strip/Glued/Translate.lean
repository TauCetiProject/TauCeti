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

/-- The tail estimate behind both glued-translate theorems. Let the fields `G R` be bounded by `B`
and agree with the translate `M(· + c R, ·)` off a fixed set `A₀`, which the shift by
`c R` carries onto the sets `A R` of a decreasing family with empty intersection. Then
`D_{G R} (f(· + c R, ·))` approaches `(D_M f)(· + c R, ·)` as `R → ∞`. -/
private theorem tendsto_jetOperator_translateLp_sub_of_eq_off (hp : p ≠ ∞)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ stripMeasure)
    {G : ℝ → ℝ × ℝ → V × V × V →L[ℝ] W} (hG : ∀ R, MemLp (G R) ∞ stripMeasure) {B : ℝ}
    (hGB : ∀ R, ∀ᵐ z ∂stripMeasure, ‖G R z‖ ≤ B) (c : ℝ → ℝ) {A : ℝ → Set (ℝ × ℝ)}
    (hA : ∀ R, MeasurableSet (A R)) (hanti : Antitone A) (hempty : ⋂ R, A R = ∅)
    {A₀ : Set (ℝ × ℝ)} (hAA₀ : ∀ R z, z ∈ A₀ ↔ z + (c R, 0) ∈ A R)
    (hGM : ∀ R z, z ∉ A₀ → G R z = M (z + (c R, 0))) (f : Lp (V × V × V) p stripMeasure) :
    Tendsto (fun R ↦ jetOperator p stripMeasure (G R) (translateLp (c R) f) -
      translateLp (c R) (jetOperator p stripMeasure M f)) atTop (𝓝 0) := by
  have hA₀ : MeasurableSet A₀ := by
    rw [show A₀ = (· + (c 0, 0)) ⁻¹' A 0 from Set.ext (hAA₀ 0)]
    exact measurable_add_const _ (hA 0)
  have htail := (Lp.tendsto_norm_indicatorMultiplication (𝕜 := ℝ) hp hA hanti hempty
    f).const_mul (B + lpNorm M ∞ stripMeasure)
  rw [mul_zero] at htail
  refine squeeze_zero_norm (fun R ↦ ?_) htail
  have hδ : ∀ᵐ z ∂stripMeasure,
      z ∈ A₀ → ‖G R z - M (z + (c R, 0))‖ ≤ B + lpNorm M ∞ stripMeasure := by
    filter_upwards [hGB R, (measurePreserving_add_strip (c R)).quasiMeasurePreserving.ae
      (ae_le_lpNorm_exponent_top hM)] with z h h' _
    exact (norm_sub_le _ _).trans (add_le_add h h')
  have h := norm_jetOperator_sub_le_indicatorMultiplication (hG R)
    (hM.comp_measurePreserving (measurePreserving_add_strip (c R))) hA₀ hδ (.of_forall (hGM R))
    (translateLp (c R) f)
  rw [← translateLp_indicatorMultiplication (hA R) hA₀ (c R) (hAA₀ R) f,
    LinearIsometryEquiv.norm_map] at h
  rw [translateLp_jetOperator]
  exact h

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
  exact tendsto_jetOperator_translateLp_sub_of_eq_off hp hM₁
    (G := fun R ↦ Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))
    (fun R ↦ (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1)
    (fun R ↦ (memLp_uncurry_gluedCoeff hM₁ hM₂ R).2) (fun R ↦ R) hA
    (fun _ _ hab _ h ↦ by simp only [mem_ofPred_eq] at h ⊢; linarith)
    (iInter_eq_empty_iff.2 fun z ↦ ⟨z.1 + 1, by simp⟩) (A₀ := {z | 0 ≤ z.1}) (fun _ _ ↦ by simp)
    (fun R _ hz ↦ uncurry_gluedCoeff_of_neg M₁ M₂ R (not_le.1 hz)) f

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
  have hA (R : ℝ) : MeasurableSet {z : ℝ × ℝ | z.1 < -R} :=
    measurableSet_lt measurable_fst measurable_const
  exact tendsto_jetOperator_translateLp_sub_of_eq_off hp hM₂
    (G := fun R ↦ Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))
    (fun R ↦ (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1)
    (fun R ↦ (memLp_uncurry_gluedCoeff hM₁ hM₂ R).2) (fun R ↦ -R) hA
    (fun _ _ hab _ h ↦ by simp only [mem_ofPred_eq] at h ⊢; linarith)
    (iInter_eq_empty_iff.2 fun z ↦ ⟨1 - z.1, by simp⟩) (A₀ := {z | z.1 < 0}) (fun _ _ ↦ by simp)
    (fun R _ hz ↦ uncurry_gluedCoeff_of_nonneg M₁ M₂ R (not_lt.1 hz)) f

end TauCeti.StripSobolev
