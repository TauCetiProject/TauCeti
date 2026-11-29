/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Affine
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume.Basic
import TauCeti.MeasureTheory.Integral.FiberCardinality

/-!
# Volume under affine subdivision of Lipschitz simplices

When finitely many embedded affine pieces cover a simplex and their common faces have
null image in the target, the volumes of the pieces sum to the original volume. The
formula counts repeated values with their fiber multiplicities and does not depend on
the orientation signs of the pieces.
-/

public section

noncomputable section

open CategoryTheory Convexity MeasureTheory Set
open scoped ENNReal Simplicial

namespace TauCeti.TopCat

variable {Y ι : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Fintype ι]
  {n : ℕ}

local notation "Δ" => StdSimplex ℝ (Fin (n + 1))

/-- A finite affine covering by embedded pieces preserves the total simplex volume whenever
pairwise overlaps have Hausdorff-null image. -/
theorem sum_lipschitzSimplexVolume_compAffine_eq
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌)) (v : ι → Fin (n + 1) → Δ)
    (hinj : ∀ i, Function.Injective (StdSimplex.continuousAffineMapMk (v i)))
    (hcover : (⋃ i, range (StdSimplex.continuousAffineMapMk (v i))) = univ)
    (hnull : ∀ i j, i ≠ j →
      μHE[n] (((_root_.TopCat.of Y).toSSetObjEquiv _ σ.val) ''
        (range (StdSimplex.continuousAffineMapMk (v i)) ∩
          range (StdSimplex.continuousAffineMapMk (v j)))) = 0) :
    ∑ i, lipschitzSimplexVolume (lipschitzSimplexCompAffine σ (v i)) =
      lipschitzSimplexVolume σ := by
  let f := (_root_.TopCat.of Y).toSSetObjEquiv _ σ.val
  let g (i : ι) := StdSimplex.continuousAffineMapMk (v i)
  have hfiber (i : ι) (y : Y) :
      ((f ∘ g i) ⁻¹' {y}).encard = (range (g i) ∩ f ⁻¹' {y}).encard := by
    rw [← (hinj i).encard_image]
    congr 1
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨mem_range_self _, ha⟩
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, ha, rfl⟩
  have hc (i : ι) :
      ⇑((_root_.TopCat.of Y).toSSetObjEquiv _ (lipschitzSimplexCompAffine σ (v i)).val) =
        f ∘ g i := by
    rw [toSSetObjEquiv_lipschitzSimplexCompAffine]
    rfl
  have hm (i : ι) :
      AEMeasurable (fun y ↦ ((range (g i) ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) μHE[n] := by
    have h := measurable_lipschitzSimplex_multiplicity (lipschitzSimplexCompAffine σ (v i))
    simpa only [hc, hfiber] using h.aemeasurable (μ := μHE[n])
  calc
    ∑ i, lipschitzSimplexVolume (lipschitzSimplexCompAffine σ (v i)) =
        ∑ i, ∫⁻ y, ((range (g i) ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[n] := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [lipschitzSimplexVolume_def, hc, hfiber]
    _ = lipschitzSimplexVolume σ := by
      rw [← Measure.lintegral_toENNReal_encard_fiber_iUnion μHE[n] f (fun i ↦ range (g i)) hm
        hnull, hcover]
      simp only [univ_inter, lipschitzSimplexVolume_def]
      rfl

end TauCeti.TopCat
