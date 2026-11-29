/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
import TauCeti.Topology.VectorBundle.Riemannian.Basic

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

section Trivialization

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V]

private theorem continuousOn_trivializationSection (e : Trivialization F (π F V))
    [e.IsLinear ℝ] (a : F) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (e.symmL ℝ x a)) e.baseSet := by
  have h : ContinuousOn (fun x ↦ TotalSpace.mk' F x (e.symm x a)) e.baseSet :=
    e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, mem_univ a⟩
  exact h.congr (fun x hx ↦ by rw [e.symmL_apply hx])

end Trivialization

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
  refine continuousOn_clm_apply.2 fun a ↦ continuousOn_clm_apply.2 fun b ↦ ?_
  simp only [chartBilinear, ContinuousLinearMap.bilinearComp_apply]
  exact ((continuousOn_trivializationSection (A.triv i) a).inner_bundle
    (continuousOn_trivializationSection (A.triv i) b)).mono (A.closure_dom_subset_baseSet i)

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

omit [FiniteDimensional ℝ F] in
private theorem continuousOn_hilbertSchmidtInner {U : Set M} (hU : IsOpen U)
    {s t : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
    (hs : ContinuousOn (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (s x)) U)
    (ht : ContinuousOn (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (t x)) U) :
    ContinuousOn (fun x ↦ (s x).hilbertSchmidtInner (t x)) U := by
  have hman : IsManifold 𝓘(ℝ, E) (0 + 1) M := by rwa [zero_add]
  have hs' := (contMDiffOn_zero_iff (I := 𝓘(ℝ, E))
    (I' := (𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] F))).2 hs
  have ht' := (contMDiffOn_zero_iff (I := 𝓘(ℝ, E))
    (I' := (𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] F))).2 ht
  refine (contMDiffOn_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ))).1 fun x hx ↦ ?_
  exact ((hs'.contMDiffAt (hU.mem_nhds hx)).hilbertSchmidtInner_bundle
    (ht'.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

variable (B : FiniteBundleAtlas E M (E →L[ℝ] F)
  (fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x))

private theorem continuousOn_chartBilinear_hilbertSchmidt (i : Fin B.n) :
    ContinuousOn (chartBilinear B
      (fun x ↦ hilbertSchmidtBilinear (W := TangentSpace 𝓘(ℝ, E) x) (G := V x)) i)
      (closure (B.dom i)) := by
  refine continuousOn_clm_apply.2 fun a ↦ continuousOn_clm_apply.2 fun b ↦ ?_
  simp only [chartBilinear, ContinuousLinearMap.bilinearComp_apply, hilbertSchmidtBilinear_apply]
  exact (continuousOn_hilbertSchmidtInner (B.triv i).open_baseSet
    (continuousOn_trivializationSection (B.triv i) a)
    (continuousOn_trivializationSection (B.triv i) b)).mono (B.closure_dom_subset_baseSet i)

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
