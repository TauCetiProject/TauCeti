/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing.Bilinear
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Section

/-!
# Metric pairings of native Sobolev sections

The real fibre inner product and the Hilbert–Schmidt inner product on
vector-valued one-forms give continuous bilinear Sobolev pairings at
conjugate exponents. Their values integrate the actual fibre metric
applied to any two representatives, for arbitrary finite Sobolev orders.
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace TauCeti.SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

section Inner

variable [IsContinuousRiemannianBundle F V] (A : FiniteBundleAtlas E M F V)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuousOn_chartBilinear_inner (i : Fin A.n) :
    ContinuousOn (chartBilinear A (fun x ↦ innerSL ℝ (E := V x)) i)
      (closure (A.dom i)) := by
  refine continuousOn_clm_apply.2 fun a ↦ ?_
  have hBase := A.closure_dom_subset_baseSet i
  refine ((A.triv i).continuousOn_innerSL_comp_symmL hBase
    (((A.triv i).continuousOn_mk_symmL (𝕜 := ℝ) a).mono hBase)).congr fun x _ ↦ ?_
  ext b
  simp only [chartBilinear, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure E} [μ.IsAddHaarMeasure] {ν : Measure M}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] {k l : ℕ}

/-- Integrating the real fibre inner product gives a bounded Sobolev pairing. -/
def innerPairingL (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) :
    SobolevSection A μ p k →L[ℝ] SobolevSection A μ q l →L[ℝ] ℝ :=
  pairingL (continuousOn_chartBilinear_inner A) hν

/-- The real metric pairing can be read on any two Sobolev representatives. -/
theorem innerPairingL_apply (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν)
    {u : SobolevSection A μ p k} {v : SobolevSection A μ q l}
    {s t : ∀ x, V x} (hs : Represents u s) (ht : Represents v t) :
    innerPairingL A hν u v = ∫ x, inner ℝ (s x) (t x) ∂ν :=
  pairingL_apply (continuousOn_chartBilinear_inner A) hν hs ht

end Inner

section HilbertSchmidt

private def hilbertSchmidtBilinear {W G : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] :
    (W →L[ℝ] G) →L[ℝ] (W →L[ℝ] G) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (E := G)).bilinearComp
    (ContinuousLinearMap.apply ℝ G (stdOrthonormalBasis ℝ W i))
    (ContinuousLinearMap.apply ℝ G (stdOrthonormalBasis ℝ W i))

private theorem hilbertSchmidtBilinear_apply {W G : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (s t : W →L[ℝ] G) :
    hilbertSchmidtBilinear s t = s.hilbertSchmidtInner t := by
  simp [hilbertSchmidtBilinear, ContinuousLinearMap.hilbertSchmidtInner_eq_sum s t
    (stdOrthonormalBasis ℝ W)]

variable [IsManifold 𝓘(ℝ, E) 1 M] [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (TangentSpace 𝓘(ℝ, E) : M → Type _)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 F V]

variable (B : FiniteBundleAtlas E M (E →L[ℝ] F)
  (fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x))

private theorem continuousOn_chartBilinear_hilbertSchmidt (i : Fin B.n) :
    ContinuousOn (chartBilinear B
      (fun x ↦ hilbertSchmidtBilinear (W := TangentSpace 𝓘(ℝ, E) x) (G := V x)) i)
      (closure (B.dom i)) := by
  refine continuousOn_clm_apply.2 fun a ↦ ?_
  refine (((B.triv i).continuousOn_hilbertSchmidtInnerL_comp_symmL (B.triv i).open_baseSet
    subset_rfl ((B.triv i).continuousOn_mk_symmL (𝕜 := ℝ) a)).mono
      (B.closure_dom_subset_baseSet i)).congr fun x _ ↦ ?_
  ext b
  simp only [chartBilinear, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, hilbertSchmidtBilinear_apply,
    ContinuousLinearMap.hilbertSchmidtInnerL_apply]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure E} [μ.IsAddHaarMeasure] {ν : Measure M}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] {k l : ℕ}

/-- Integrating the Hilbert–Schmidt inner product gives a bounded pairing of Sobolev one-forms. -/
def hilbertSchmidtPairingL (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν) :
    SobolevSection B μ p k →L[ℝ] SobolevSection B μ q l →L[ℝ] ℝ :=
  pairingL (A := B) (μ := μ) (p := p) (q := q) (k := k) (l := l)
    (β := fun x ↦ hilbertSchmidtBilinear (W := TangentSpace 𝓘(ℝ, E) x) (G := V x))
    (continuousOn_chartBilinear_hilbertSchmidt B) hν

/-- The Hilbert–Schmidt pairing integrates the fibre inner products of any two representatives. -/
theorem hilbertSchmidtPairingL_apply (hν : IsPositiveDensityMeasure 𝓘(ℝ, E) ν)
    {u : SobolevSection B μ p k} {v : SobolevSection B μ q l}
    {s t : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
    (hs : Represents u s) (ht : Represents v t) :
    hilbertSchmidtPairingL B hν u v = ∫ x, (s x).hilbertSchmidtInner (t x) ∂ν := by
  rw [hilbertSchmidtPairingL, pairingL_apply _ hν hs ht]
  simp only [hilbertSchmidtBilinear_apply]

end HilbertSchmidt

end TauCeti.SobolevSection
