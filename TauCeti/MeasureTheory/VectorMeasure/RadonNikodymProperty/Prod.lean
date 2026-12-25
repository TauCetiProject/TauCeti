/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# The Radon–Nikodým property of finite products

A finite product of real normed spaces with the Radon–Nikodým property has the Radon–Nikodým
property: the density of a vector measure with values in the product is obtained coordinate by
coordinate. This holds for the property `TauCeti.HasRNPWith` with respect to an arbitrary fixed
measure and for the intrinsic property `TauCeti.HasRNP`, for binary products `X × Y` and for
products `Π i, X i` over a finite type.

These products carry the supremum norm. The `Lᵖ` products `WithLp p (X × Y)` and `PiLp p X` are
isomorphic to them as topological vector spaces, so they have the property as well.

Completeness of the factors is not assumed. If some factor is incomplete, then its Radon–Nikodým
property with respect to `μ` leaves no nonzero vector measure of finite variation absolutely
continuous with respect to `μ`, in any space.

## Main results

* `TauCeti.HasRNPWith.prod`, `TauCeti.HasRNP.prod`: binary products.
* `TauCeti.HasRNPWith.pi`, `TauCeti.HasRNP.pi`: products over a finite type.
* `TauCeti.HasRNPWith.withLpProd`, `TauCeti.HasRNP.withLpProd`: binary `Lᵖ` products.
* `TauCeti.HasRNPWith.piLp`, `TauCeti.HasRNP.piLp`: `Lᵖ` products over a finite type.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter III.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

section Prod

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The product of two normed spaces with the Radon–Nikodým property with respect to `μ` has the
Radon–Nikodým property with respect to `μ`. -/
theorem HasRNPWith.prod (hX : HasRNPWith X μ) (hY : HasRNPWith Y μ) : HasRNPWith (X × Y) μ := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  by_cases hm : m = 0
  · exact ⟨0, integrable_zero _ _ _, by rw [hm, withDensityᵥ_zero]⟩
  have hvar : m.variation ≠ 0 := mt VectorMeasure.variation_eq_zero.1 hm
  have : CompleteSpace X := hX.completeSpace hvar hac
  have : CompleteSpace Y := hY.completeSpace hvar hac
  obtain ⟨f, hf, hmf⟩ := hX.exists_density (VectorMeasure.mapRangeL (.fst ℝ X Y) m)
    ((VectorMeasure.variation_mapRangeL_absolutelyContinuous _ m).trans hac)
  obtain ⟨g, hg, hmg⟩ := hY.exists_density (VectorMeasure.mapRangeL (.snd ℝ X Y) m)
    ((VectorMeasure.variation_mapRangeL_absolutelyContinuous _ m).trans hac)
  refine ⟨fun s => (f s, g s), hf.prodMk hg, ?_⟩
  ext1 A hA
  rw [withDensityᵥ_apply (hf.prodMk hg) hA, integral_pair hf.integrableOn hg.integrableOn,
    ← withDensityᵥ_apply hf hA, ← withDensityᵥ_apply hg hA, ← hmf, ← hmg]
  simp [VectorMeasure.mapRangeL_apply]

/-- The product of two normed spaces with the Radon–Nikodým property has the Radon–Nikodým
property. -/
theorem HasRNP.prod (hX : HasRNP X) (hY : HasRNP Y) : HasRNP (X × Y) :=
  hasRNP_def.2 ((hasRNP_def.1 hX).prod (hasRNP_def.1 hY))

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The `Lᵖ` product of two normed spaces with the Radon–Nikodým property with respect to `μ` has
the Radon–Nikodým property with respect to `μ`. -/
theorem HasRNPWith.withLpProd (hX : HasRNPWith X μ) (hY : HasRNPWith Y μ) :
    HasRNPWith (WithLp p (X × Y)) μ :=
  (WithLp.prodContinuousLinearEquiv p ℝ X Y).hasRNPWith_iff.2 (hX.prod hY)

/-- The `Lᵖ` product of two normed spaces with the Radon–Nikodým property has the Radon–Nikodým
property. -/
theorem HasRNP.withLpProd (hX : HasRNP X) (hY : HasRNP Y) : HasRNP (WithLp p (X × Y)) :=
  hasRNP_def.2 ((hasRNP_def.1 hX).withLpProd p (hasRNP_def.1 hY))

end Prod

section Pi

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)]
  [∀ i, NormedSpace ℝ (X i)]

/-- A finite product of normed spaces with the Radon–Nikodým property with respect to `μ` has the
Radon–Nikodým property with respect to `μ`. -/
theorem HasRNPWith.pi (hX : ∀ i, HasRNPWith (X i) μ) : HasRNPWith (∀ i, X i) μ := by
  refine hasRNPWith_def.2 fun m _ hac => ?_
  by_cases hm : m = 0
  · exact ⟨0, integrable_zero _ _ _, by rw [hm, withDensityᵥ_zero]⟩
  have (i : ι) : CompleteSpace (X i) :=
    (hX i).completeSpace (mt VectorMeasure.variation_eq_zero.1 hm) hac
  choose f hf hmf using fun i => (hX i).exists_density
    (VectorMeasure.mapRangeL (ContinuousLinearMap.proj (R := ℝ) i) m)
    ((VectorMeasure.variation_mapRangeL_absolutelyContinuous _ m).trans hac)
  have hF : Integrable (fun s i => f i s) μ := .of_eval hf
  refine ⟨fun s i => f i s, hF, ?_⟩
  ext1 A hA
  funext i
  rw [withDensityᵥ_apply hF hA, eval_integral fun i => (hf i).integrableOn,
    ← withDensityᵥ_apply (hf i) hA, ← hmf i, VectorMeasure.mapRangeL_apply,
    ContinuousLinearMap.proj_apply]

/-- A finite product of normed spaces with the Radon–Nikodým property has the Radon–Nikodým
property. -/
theorem HasRNP.pi (hX : ∀ i, HasRNP (X i)) : HasRNP (∀ i, X i) :=
  hasRNP_def.2 (.pi fun i => hasRNP_def.1 (hX i))

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A finite `Lᵖ` product of normed spaces with the Radon–Nikodým property with respect to `μ` has
the Radon–Nikodým property with respect to `μ`. -/
theorem HasRNPWith.piLp (hX : ∀ i, HasRNPWith (X i) μ) : HasRNPWith (PiLp p X) μ :=
  (PiLp.continuousLinearEquiv p ℝ X).hasRNPWith_iff.2 (.pi hX)

/-- A finite `Lᵖ` product of normed spaces with the Radon–Nikodým property has the Radon–Nikodým
property. -/
theorem HasRNP.piLp (hX : ∀ i, HasRNP (X i)) : HasRNP (PiLp p X) :=
  hasRNP_def.2 (.piLp p fun i => hasRNP_def.1 (hX i))

end Pi

end TauCeti
