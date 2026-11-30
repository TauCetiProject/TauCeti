/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Holomorphic
import TauCeti.Analysis.Analytic.Order
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Finite zero support of holomorphic line sections

On a compact preconnected complex curve, a holomorphic section with a nonzero value has
finitely many zeros, each of finite analytic order. Its positive finite-order support is
exactly its zero set.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℂ)]
  {σ : ∀ x, V x}

/-- The preferred chart reading of a section holomorphic near a point is analytic there. -/
theorem analyticAt_preferredChartReading {x : X}
    (hσ : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) 1 (fun y ↦ TotalSpace.mk' F y (σ y)) x) :
    AnalyticAt ℂ (preferredChartReading ℂ F σ x) (chartAt ℂ x x) := by
  have h := ((trivializationAt F V x).contMDiffAt_section_iff (IB := 𝓘(ℂ)) (n := 1)
    (mem_baseSet_trivializationAt F V x)).1 hσ
  exact analyticAt_comp_chartAt_symm
    ((contMDiffAt_iff_eventually_mdifferentiableAt one_ne_zero).1 h)

end General

variable {L : X → Type*} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
  [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
  [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle 1 ℂ L 𝓘(ℂ)]
  {σ : ∀ x, L x}

/-- The extended order of the preferred chart reading is positive precisely at a zero of
a holomorphic section. -/
theorem analyticOrderAt_preferredChartReading_pos_iff {x : X}
    (hσ : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1 (fun y ↦ TotalSpace.mk' ℂ y (σ y)) x) :
    0 < analyticOrderAt (preferredChartReading ℂ ℂ σ x) (chartAt ℂ x x) ↔ σ x = 0 := by
  rw [pos_iff_ne_zero, (analyticAt_preferredChartReading hσ).analyticOrderAt_ne_zero,
    preferredChartReading_chartAt ℂ ℂ σ (mem_chart_source ℂ x)]
  exact (trivializationAt ℂ L x).snd_apply_eq_zero_iff ℂ (v := TotalSpace.mk' ℂ x (σ x))
    (mem_baseSet_trivializationAt ℂ L x)

variable [CompactSpace X] [PreconnectedSpace X]

/-- A holomorphic line section with a nonzero value on a compact preconnected curve
has finitely many zeros. -/
theorem finite_setOf_section_eq_zero_of_contMDiff
    (hσ : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1 (fun y ↦ TotalSpace.mk' ℂ y (σ y)))
    (hne : ∃ y, σ y ≠ 0) : {x | σ x = 0}.Finite := by
  let : ConnectedSpace X := ConnectedSpace.mk (toPreconnectedSpace := inferInstance)
    (hne.elim fun x _ ↦ ⟨x⟩)
  let : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L
  refine finite_setOf_section_eq_zero_of_eventually_eq_mul (chartAt ℂ) (trivializationAt ℂ L)
    (mem_chart_source ℂ) (mem_baseSet_trivializationAt ℂ L) (fun x ↦ ?_) hne
  exact ⟨fun _ ↦ 1, preferredChartReading ℂ ℂ σ x, continuousAt_const, one_ne_zero,
    analyticAt_preferredChartReading (hσ x), .of_forall fun _ ↦ (one_mul _).symm⟩

/-- The preferred chart reading of a nonzero holomorphic line section on a compact
preconnected curve has finite analytic order at every point. -/
theorem analyticOrderAt_preferredChartReading_ne_top_of_contMDiff
    (hσ : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1 (fun y ↦ TotalSpace.mk' ℂ y (σ y)))
    (hne : ∃ y, σ y ≠ 0) (x : X) :
    analyticOrderAt (preferredChartReading ℂ ℂ σ x) (chartAt ℂ x x) ≠ ⊤ := by
  let c := chartAt ℂ x
  let e := trivializationAt ℂ L x
  have hcx : x ∈ c.source := mem_chart_source ℂ x
  have hcenter : c x ∈ c.target ∩ c.symm ⁻¹' e.baseSet := by
    refine ⟨c.map_source hcx, ?_⟩
    rw [Set.mem_preimage, c.left_inv hcx]
    exact mem_baseSet_trivializationAt ℂ L x
  have hf := (finite_setOf_section_eq_zero_of_contMDiff hσ hne).image c
  refine analyticOrderAt_ne_top_of_zeros_subset (U := c.target ∩ c.symm ⁻¹' e.baseSet)
    (S := hf.toFinset) (c.isOpen_inter_preimage_symm e.open_baseSet) hcenter fun w hw h0 ↦ ?_
  rw [Finite.mem_toFinset]
  exact ⟨c.symm w, (e.snd_apply_eq_zero_iff ℂ (v := TotalSpace.mk' ℂ (c.symm w) (σ (c.symm w)))
    hw.2).1 h0, c.right_inv hw.1⟩

/-- The support of the natural multiplicities of a nonzero holomorphic line section
is its finite zero set. -/
theorem setOf_analyticOrderNatAt_preferredChartReading_pos_eq_setOf_section_eq_zero
    (hσ : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1 (fun y ↦ TotalSpace.mk' ℂ y (σ y)))
    (hne : ∃ y, σ y ≠ 0) :
    {x | 0 < analyticOrderNatAt (preferredChartReading ℂ ℂ σ x) (chartAt ℂ x x)} =
      {x | σ x = 0} := by
  ext x
  have h := analyticOrderAt_preferredChartReading_pos_iff (hσ x)
  have hcast :=
    ENat.natCast_toNat (analyticOrderAt_preferredChartReading_ne_top_of_contMDiff hσ hne x)
  rw [← hcast] at h
  exact_mod_cast h

end TauCeti
