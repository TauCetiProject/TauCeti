/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Holomorphic

/-!
# The degree of a section with complex zeros

A local power factorization of a continuous section determines its local index for the
canonical complex orientations. On a compact Riemann surface the indices sum to the
Euler number of the line bundle. Continuous nonzero factors allow the theorem to apply to
sections expressed in smooth frames.
-/

public noncomputable section

open Bundle Module Set Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℂ) 1 X]
  {L : X → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
  [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)] [∀ x, TopologicalSpace (L x)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L

/-- A centered power of order `k` multiplied by a continuous nonzero factor has local
section index `k`, in the preferred complex charts of the surface and the line bundle. -/
theorem sectionIndex_eq_of_eventuallyEq_pow_mul
    {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (x : X) {k : ℕ} {g : ℂ → ℂ}
    (hg : ContinuousAt g (chartAt ℂ x x)) (hg₀ : g (chartAt ℂ x x) ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      preferredChartReading ℂ ℂ s x z = g z * (z - chartAt ℂ x x) ^ k) :
    (VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
        (VectorBundleOrientation.complex ℂ L)).sectionIndex
      Complex.finrank_real_complex (complexHomologicalOrientation X) hs x = (k : ℤ) := by
  let o := VectorBundleOrientation.reindex (finCongr (by rw [finrank_self]))
    (VectorBundleOrientation.complex ℂ L)
  let φ := chartAt ℂ x
  let e := trivializationAt ℂ L x
  have hA : AnalyticAt ℂ (fun z : ℂ ↦ z - φ x) (φ x) := by fun_prop
  have hOrd : analyticOrderNatAt ((fun z : ℂ ↦ z - φ x) ^ k) (φ x) = k := by
    rw [analyticOrderNatAt_pow hA k]
    simp [analyticOrderNatAt]
  rw [o.sectionIndex_eq_analyticOrderNatAt_of_eventually_eq_mul Complex.finrank_real_complex
    (complexHomologicalOrientation X) hs e φ (mem_baseSet_trivializationAt ℂ L x)
    (mem_chart_source ℂ x) (Eventually.of_forall fun y hy ↦
      VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ e hy)
    (localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := 1) x) (mem_chart_source ℂ x))
    hg hg₀ (hA.pow k) hfac, hOrd]

/-- The Euler number is the sum of the orders in local power factorizations of a continuous
line-bundle section with finitely many zeros on a compact Riemann surface. -/
theorem evalFundamentalClass_complexEulerClass_eq_sum_of_eventuallyEq_pow_mul [CompactSpace X]
    {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hZ : {x | s x = 0}.Finite) (k : X → ℕ)
    (hfac : ∀ x, s x = 0 → ∃ g : ℂ → ℂ,
      ContinuousAt g (chartAt ℂ x x) ∧ g (chartAt ℂ x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        preferredChartReading ℂ ℂ s x z = g z * (z - chartAt ℂ x x) ^ k x) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X)
      (complexEulerClass ℂ L (r := 0) (finrank_self ℂ))).down =
        ∑ x ∈ hZ.toFinset, (k x : ℤ) := by
  rw [complexEulerClass_def,
    VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex _ _
      (complexHomologicalOrientation X) hs Complex.finrank_real_complex hZ]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨g, hg, hg₀, h⟩ := hfac x (hZ.mem_toFinset.1 hx)
  exact sectionIndex_eq_of_eventuallyEq_pow_mul hs x hg hg₀ h

/-- The first Chern class of a complex line evaluates on the fundamental class as the sum
of the local orders of a section with the given power factorizations. -/
theorem evalFundamentalClass_firstChernClass_eq_sum_of_eventuallyEq_pow_mul [CompactSpace X]
    {s : ∀ x, L x} (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hZ : {x | s x = 0}.Finite) (k : X → ℕ)
    (hfac : ∀ x, s x = 0 → ∃ g : ℂ → ℂ,
      ContinuousAt g (chartAt ℂ x x) ∧ g (chartAt ℂ x x) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        preferredChartReading ℂ ℂ s x z = g z * (z - chartAt ℂ x x) ^ k x) :
    ((complexHomologicalOrientation X).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id X) (firstChernClass ℂ L)).down =
        ∑ x ∈ hZ.toFinset, (k x : ℤ) := by
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def]
  exact evalFundamentalClass_complexEulerClass_eq_sum_of_eventuallyEq_pow_mul hs hZ k hfac

end TauCeti
