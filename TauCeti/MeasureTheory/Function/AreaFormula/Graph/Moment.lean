/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AreaFormula.Graph.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Comparing graph integrals with integrals on the base

On a Lipschitz normal graph, the integral of a function differs from the integral over the base of
its pullback by the surface factor minus one. When the function is bounded, the error is at most
half its bound times the squared derivative energy. The signed height moments `z.fst * ψ z.snd` of
the graph are the special case bounded by the height bound times the test-function bound.

## Main results

All results are in the namespace `LipschitzWith`.

* `norm_setIntegral_normalGraphEmbedding_image_sub_setIntegral_le_mul_integral_norm_fderiv_sq`:
  the comparison for a bounded function on a Lipschitz normal graph.
* `norm_setIntegral_sub_setIntegral_le_mul_integral_norm_fderiv_sq_of_isometry`:
  the comparison on the image of the graph under an isometry into another space.
* `norm_setIntegral_sub_setIntegral_le_mul_integral_norm_fderiv_sq_add_mul_measureReal_sdiff`:
  the comparison for a finite carrier that agrees with the graph over part of the base.

The corresponding signed height moment bounds for `z.fst * ψ z.snd` are
`abs_setIntegral_normalGraphEmbedding_image_fst_mul_sub_le_mul_integral_norm_fderiv_sq`,
`abs_setIntegral_fst_mul_sub_le_mul_integral_norm_fderiv_sq_of_isometryEquiv`, and
`abs_setIntegral_fst_mul_sub_le_mul_integral_norm_fderiv_sq_add_mul_measureReal_sdiff`.
The last two read the height of an ambient point through the inverse of an isometric equivalence.
-/

public noncomputable section

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal Real

namespace LipschitzWith

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → ℝ} {K : ℝ≥0}

/-! ### Bounded functions -/

section Bounded

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a Lipschitz normal graph over a finite-volume base `D`, replacing Hausdorff measure on the
graph by volume on the base changes the integral of a function bounded by `c` by at most `c / 2`
times the squared derivative energy. -/
theorem norm_setIntegral_normalGraphEmbedding_image_sub_setIntegral_le_mul_integral_norm_fderiv_sq
    (hu : LipschitzWith K u) {D : Set E} (hvol : volume D ≠ ∞) {g : WithLp 2 (ℝ × E) → F} {c : ℝ}
    (hg : ∀ᵐ x, x ∈ D → ‖g (TauCeti.normalGraphEmbedding u x)‖ ≤ c) :
    ‖(∫ z in TauCeti.normalGraphEmbedding u '' D, g z ∂μHE[finrank ℝ E]) -
        ∫ x in D, g (TauCeti.normalGraphEmbedding u x)‖ ≤
      c / 2 * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hvol
  rw [hu.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul]
  by_cases hm : AEStronglyMeasurable (fun x ↦ g (TauCeti.normalGraphEmbedding u x))
      (volume.restrict D)
  · have hb : ∀ᵐ x ∂volume.restrict D, ‖g (TauCeti.normalGraphEmbedding u x)‖ ≤ c :=
      (ae_restrict_iff₀ (hm.norm.nullMeasurableSet_le aestronglyMeasurable_const)).2 hg
    rw [← integral_sub (integrable_sqrt_one_add_norm_fderiv_sq_smul hu hm hb) (.of_bound hm c hb),
      ← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((hu.memLp_norm_fderiv_of_isFiniteMeasure (𝕜 := ℝ) (p := 2)).integrable_sq.const_mul _)
      (hb.mono fun _ hx ↦ Real.norm_sqrt_one_add_sq_smul_sub_le hx)
  · -- Neither integrand is measurable, so both integrals are zero.
    have hj := measurable_sqrt_one_add_norm_fderiv_sq u
    have hm' : ¬AEStronglyMeasurable (fun x ↦ √(1 + ‖fderiv ℝ u x‖ ^ 2) •
        g (TauCeti.normalGraphEmbedding u x)) (volume.restrict D) :=
      mt (aestronglyMeasurable_fun_smul_iff₀ hj.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne')).1 hm
    rw [integral_non_aestronglyMeasurable hm, integral_non_aestronglyMeasurable hm', sub_zero,
      norm_zero]
    have hD : volume D ≠ 0 := fun h ↦ hm <| by
      rw [Measure.restrict_eq_zero.2 h]
      exact aestronglyMeasurable_zero_measure _
    obtain ⟨x, hxD, hx⟩ := ((frequently_ae_mem_iff.2 hD).and_eventually hg).exists
    have hc : 0 ≤ c := (norm_nonneg _).trans (hx hxD)
    positivity

variable {V : Type*} [EMetricSpace V] [MeasurableSpace V] [BorelSpace V]

/-- The comparison between the integral of a bounded function over a Lipschitz normal graph and its
integral over the base is preserved by an isometry of the ambient space, onto or not. -/
theorem norm_setIntegral_sub_setIntegral_le_mul_integral_norm_fderiv_sq_of_isometry
    (hu : LipschitzWith K u) {e : WithLp 2 (ℝ × E) → V} (he : Isometry e) {D : Set E}
    (hvol : volume D ≠ ∞)
    {g : V → F} {c : ℝ} (hg : ∀ᵐ x, x ∈ D → ‖g (e (TauCeti.normalGraphEmbedding u x))‖ ≤ c) :
    ‖(∫ z in e '' (TauCeti.normalGraphEmbedding u '' D), g z ∂μHE[finrank ℝ E]) -
        ∫ x in D, g (e (TauCeti.normalGraphEmbedding u x))‖ ≤
      c / 2 * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  rw [← he.map_euclideanHausdorffMeasure_restrict,
    he.isClosedEmbedding.measurableEmbedding.integral_map]
  exact
    hu.norm_setIntegral_normalGraphEmbedding_image_sub_setIntegral_le_mul_integral_norm_fderiv_sq
      (g := g ∘ e) hvol hg

/-- Compare the integral of a bounded function over a finite carrier `C` with the integral of its
pullback to the base `B` of a Lipschitz graph. Over `D ⊆ B` the carrier is the multiplicity-one
graph, where the error is the Jacobian defect. The two omitted pieces `C \ A` and `B \ D`
contribute their measures times the bound. -/
theorem norm_setIntegral_sub_setIntegral_le_mul_integral_norm_fderiv_sq_add_mul_measureReal_sdiff
    (hu : LipschitzWith K u) {e : WithLp 2 (ℝ × E) → V} (he : Isometry e) {D B : Set E}
    (hDB : D ⊆ B) (hvol : volume B < ∞) (μ : Measure V) {A C : Set V} (hAC : A ⊆ C)
    (hμ : μ C < ∞) (hgraph : A = e '' (TauCeti.normalGraphEmbedding u '' D))
    (hθ : μ.restrict A = (μHE[finrank ℝ E] : Measure V).restrict A) {g : V → F} {c : ℝ}
    (hgC : AEStronglyMeasurable g (μ.restrict C)) (hC : ∀ᵐ z ∂μ, z ∈ C → ‖g z‖ ≤ c)
    (hgB : AEStronglyMeasurable (fun x ↦ g (e (TauCeti.normalGraphEmbedding u x)))
      (volume.restrict B))
    (hB : ∀ᵐ x, x ∈ B → ‖g (e (TauCeti.normalGraphEmbedding u x))‖ ≤ c) :
    ‖(∫ z in C, g z ∂μ) - ∫ x in B, g (e (TauCeti.normalGraphEmbedding u x))‖ ≤
      c / 2 * (∫ x in D, ‖fderiv ℝ u x‖ ^ 2) + c * (μ.real (C \ A) + volume.real (B \ D)) := by
  have h₁ := norm_setIntegral_sub_setIntegral_le_of_norm_le_const hAC hμ hgC hC
  have h₂ := hu.norm_setIntegral_sub_setIntegral_le_mul_integral_norm_fderiv_sq_of_isometry he
    ((measure_mono hDB).trans_lt hvol).ne (hB.mono fun _ hx hxD ↦ hx (hDB hxD))
  rw [← hgraph, ← hθ] at h₂
  have h₃ := norm_setIntegral_sub_setIntegral_le_of_norm_le_const hDB hvol hgB hB
  rw [norm_sub_rev] at h₃
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ z in A, g z ∂μ) _).trans ?_
  linarith [norm_sub_le_norm_sub_add_norm_sub (∫ z in A, g z ∂μ)
    (∫ x in D, g (e (TauCeti.normalGraphEmbedding u x)))
    (∫ x in B, g (e (TauCeti.normalGraphEmbedding u x)))]

end Bounded

/-! ### Signed height moments -/

/-- On a Lipschitz normal graph over a finite-volume base, replacing its Hausdorff measure by base
volume changes a bounded signed height moment by at most half the squared derivative energy times
the height and test bounds. -/
theorem abs_setIntegral_normalGraphEmbedding_image_fst_mul_sub_le_mul_integral_norm_fderiv_sq
    (hu : LipschitzWith K u) {D : Set E} (hvol : volume D ≠ ∞) {q M : ℝ}
    (huq : ∀ᵐ x, x ∈ D → |u x| ≤ q) {ψ : E → ℝ} (hψM : ∀ᵐ x, x ∈ D → |ψ x| ≤ M) :
    |(∫ z in TauCeti.normalGraphEmbedding u '' D, z.fst * ψ z.snd
        ∂μHE[finrank ℝ E]) - ∫ x in D, u x * ψ x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  simp only [← Real.norm_eq_abs] at huq hψM ⊢
  simpa only [normalGraphEmbedding_fst, normalGraphEmbedding_snd] using
    hu.norm_setIntegral_normalGraphEmbedding_image_sub_setIntegral_le_mul_integral_norm_fderiv_sq
      (g := fun z ↦ z.fst * ψ z.snd) hvol
      (by
        filter_upwards [huq, hψM] with x hx hψx hxD
        simpa only [normalGraphEmbedding_fst, normalGraphEmbedding_snd] using
          norm_mul_le_of_le (hx hxD) (hψx hxD))

variable {V : Type*} [EMetricSpace V] [MeasurableSpace V] [BorelSpace V]

/-- Transporting a normal graph by an isometric equivalence preserves the comparison
between its signed surface moment and the base moment. -/
theorem abs_setIntegral_fst_mul_sub_le_mul_integral_norm_fderiv_sq_of_isometryEquiv
    (hu : LipschitzWith K u) (e : WithLp 2 (ℝ × E) ≃ᵢ V) {D : Set E} (hvol : volume D ≠ ∞)
    {q M : ℝ} (huq : ∀ᵐ x, x ∈ D → |u x| ≤ q) {ψ : E → ℝ} (hψM : ∀ᵐ x, x ∈ D → |ψ x| ≤ M) :
    |(∫ z in e '' (TauCeti.normalGraphEmbedding u '' D), (e.symm z).fst * ψ (e.symm z).snd
        ∂μHE[finrank ℝ E]) - ∫ x in D, u x * ψ x| ≤
      (q * M / 2) * ∫ x in D, ‖fderiv ℝ u x‖ ^ 2 := by
  simp only [← Real.norm_eq_abs] at huq hψM ⊢
  simpa only [e.symm_apply_apply, normalGraphEmbedding_fst, normalGraphEmbedding_snd] using
    hu.norm_setIntegral_sub_setIntegral_le_mul_integral_norm_fderiv_sq_of_isometry e.isometry
      (g := fun z ↦ (e.symm z).fst * ψ (e.symm z).snd) hvol
      (by
        filter_upwards [huq, hψM] with x hx hψx hxD
        simpa only [e.symm_apply_apply, normalGraphEmbedding_fst, normalGraphEmbedding_snd] using
          norm_mul_le_of_le (hx hxD) (hψx hxD))

/-- Compare the height moment of a finite carrier with the moment of a Lipschitz height on
its base. On the selected multiplicity-one graph the error is the Jacobian defect. The two
omitted pieces contribute their measures times the height and test bounds. The test function
only needs to be bounded on the base and the projection of the carrier. -/
theorem abs_setIntegral_fst_mul_sub_le_mul_integral_norm_fderiv_sq_add_mul_measureReal_sdiff
    (hu : LipschitzWith K u) (e : WithLp 2 (ℝ × E) ≃ᵢ V) {D B : Set E}
    (hDB : D ⊆ B) (hvol : volume B < ∞) (μ : Measure V) {A C : Set V} (hAC : A ⊆ C)
    (hμ : μ C < ∞) (hgraph : A = e '' (TauCeti.normalGraphEmbedding u '' D))
    (hθ : μ.restrict A = (μHE[finrank ℝ E] : Measure V).restrict A) {q M : ℝ}
    (huq : ∀ᵐ x, x ∈ B → |u x| ≤ q) (hheight : ∀ᵐ z ∂μ, z ∈ C → |(e.symm z).fst| ≤ q)
    {ψ : E → ℝ} (hψ : Measurable ψ) (hψM : ∀ᵐ x, x ∈ B → |ψ x| ≤ M)
    (hψC : ∀ᵐ z ∂μ, z ∈ C → |ψ (e.symm z).snd| ≤ M) :
    |(∫ z in C, (e.symm z).fst * ψ (e.symm z).snd ∂μ) - ∫ x in B, u x * ψ x| ≤
      (q * M / 2) * (∫ x in D, ‖fderiv ℝ u x‖ ^ 2) +
        q * M * (μ.real (C \ A) + volume.real (B \ D)) := by
  have hg : Measurable fun z : V ↦ (e.symm z).fst * ψ (e.symm z).snd :=
    ((WithLp.continuous_fst (p := 2) (α := ℝ) (β := E)).measurable.mul
      (hψ.comp (WithLp.continuous_snd (p := 2) (α := ℝ) (β := E)).measurable)).comp
      e.symm.continuous.measurable
  have hw : Measurable fun x ↦ u x * ψ x := hu.continuous.measurable.mul hψ
  simp only [← Real.norm_eq_abs] at huq hheight hψM hψC ⊢
  have h :=
    hu.norm_setIntegral_sub_setIntegral_le_mul_integral_norm_fderiv_sq_add_mul_measureReal_sdiff
      e.isometry (g := fun z ↦ (e.symm z).fst * ψ (e.symm z).snd) (c := q * M) hDB hvol μ hAC hμ
      hgraph hθ hg.aestronglyMeasurable
      (by
        filter_upwards [hheight, hψC] with z hz hψz hzC
        exact norm_mul_le_of_le (hz hzC) (hψz hzC))
  simp only [e.symm_apply_apply, normalGraphEmbedding_fst, normalGraphEmbedding_snd] at h
  exact h hw.aestronglyMeasurable
    (by
      filter_upwards [huq, hψM] with x hx hψx hxB
      exact norm_mul_le_of_le (hx hxB) (hψx hxB))

end LipschitzWith
