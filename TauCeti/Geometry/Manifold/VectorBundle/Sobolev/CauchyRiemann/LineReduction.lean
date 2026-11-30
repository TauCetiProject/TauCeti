/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LineSplitting.FirstChernClass
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Existence

/-!
# The Cauchy–Riemann index on a closed surface reduces to complex lines

For a smooth complex bundle of rank `n + 1` over a closed Riemann surface, the smooth orthogonal
splitting produces a line subbundle `L` with the same first Chern class. The index of a smooth
real Cauchy–Riemann operator on the bundle is the index of an operator on `L` plus `n` times
the index of `∂bar` on complex functions. The formula holds on arbitrary finite bundle atlases.
In rank zero the index vanishes.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.exists_lineSubbundle_index_sobolevL`: reduction of the
  index and first Chern class to a smooth line subbundle.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_zero_of_finrank_eq_zero`: the index in
  rank zero.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.1.10 (ii), p. 583, and its proof.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

section LineReduction

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealLineReduction : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instFiniteDimensionalComplexLineReduction : FiniteDimensional ℂ F :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ F

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a closed Riemann surface, a smooth complex bundle of rank `n + 1` admits a smooth line
subbundle `L` with the same first Chern class and a smooth real Cauchy–Riemann operator on `L`.
For `1 < p < ∞` and arbitrary finite atlases, the index on the original bundle is `n` times the
index of `∂bar` on functions plus the index of the constructed operator on `L`. -/
theorem exists_lineSubbundle_index_sobolevL {n : ℕ} (hn : finrank ℂ F = n + 1)
    (A : FiniteBundleAtlas ℂ M F V)
    {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ (L : ∀ x, Submodule ℂ (V x))
      (hL : HasLocalContMDiffSubbundleFrames 𝓘(ℝ, ℂ) ∞ F (Fin 1) L),
      letI := subbundleTopology F (F' := Fin 1 → ℂ) L
      letI := hL.fiberBundle
      letI := hL.vectorBundle
      letI := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) fun x ↦ L x
      letI := hL.contMDiffVectorBundle
      letI := VectorBundle.continuousSMul ℝ (Fin 1 → ℂ) fun x ↦ L x
      lineFirstChernClass (Fin 1 → ℂ) (fun x ↦ L x) (by simp) = firstChernClass F V ∧
      ∃ (Dₗ : (Π x : M, L x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] L x)
        (hDₗ : IsRealCauchyRiemannOperator (Fin 1 → ℂ) (ofComplexManifold ℂ M) Dₗ)
        (hDₗs : ContMDiffCovariantDerivativeOn (Fin 1 → ℂ) ∞ Dₗ univ),
        ∀ (B : FiniteBundleAtlas ℂ M ℂ (Trivial M ℂ))
          (C : FiniteBundleAtlas ℂ M (Fin 1 → ℂ) (fun x ↦ L x)),
          (hD.sobolevL A hDs volume p).index =
            n * ((ofComplexManifold ℂ M).isRealCauchyRiemannOperator_dbarFunction.sobolevL B
              ((ofComplexManifold ℂ M).contMDiffCovariantDerivativeOn_dbarFunction le_rfl)
              volume p).index + (hDₗ.sobolevL C hDₗs volume p).index := by
  let := A.compactSpace
  let := VectorBundle.continuousSMul ℂ F V
  obtain ⟨g, hI, s, hs, hon, hL, _⟩ :=
    exists_trivialProdLineSubbundle_diffeomorph (X := ℂ) (V := V) hn
      (by simp [Complex.finrank_real_complex])
  let L := g.orthogonalSpanFamily hI s
  let := subbundleTopology F (F' := Fin 1 → ℂ) L
  let := hL.fiberBundle
  let := hL.vectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) fun x ↦ L x
  let := hL.contMDiffVectorBundle
  let := VectorBundle.continuousSMul ℝ (Fin 1 → ℂ) fun x ↦ L x
  let := VectorBundle.continuousSMul ℂ (Fin 1 → ℂ) fun x ↦ L x
  obtain ⟨Dₗ, hDₗ, hDₗs⟩ :=
    exists_isRealCauchyRiemannOperator_contMDiffCovariantDerivativeOn
      (ofComplexManifold ℂ M) (F := Fin 1 → ℂ) (V := fun x ↦ L x) (n := ⊤) (k := ∞) (by simp)
  refine ⟨L, hL, g.lineFirstChernClass_orthogonalSpanFamily hI s hs hL hon, Dₗ, hDₗ, hDₗs,
    fun B C ↦ ?_⟩
  obtain ⟨A', hA'⟩ :=
    FiniteBundleAtlas.exists_closure_dom_subset_baseSet (Fin 1 → ℂ) (fun x ↦ L x)
      (E := ℂ) (F := F) (V := V)
  have hDbar := (ofComplexManifold ℂ M).isRealCauchyRiemannOperator_dbarFunction (F := ℂ)
  have hDbarSmooth :=
    (ofComplexManifold ℂ M).contMDiffCovariantDerivativeOn_dbarFunction (F := ℂ) le_rfl
  have hΦ := g.contMDiff_trivialProdOrthogonalSpanFamilyEquiv_symm hI s hs hL hon
  rw [hD.index_sobolevL_eq_of_atlas A' A hDs volume hp_top,
    index_sobolevL_eq_mul_add_of_bundleEquiv_trivialProd A' hA' hΦ hD hDs hDₗ hDₗs hp hp_top,
    hDbar.index_sobolevL_eq_of_atlas B (A'.ofBaseSet (A'.closure_dom_subset_baseSet_trivial ℂ))
      hDbarSmooth volume hp_top,
    hDₗ.index_sobolevL_eq_of_atlas C (A'.ofBaseSet hA') hDₗs volume hp_top]

end LineReduction

section RankZero

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealRankZero : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instFiniteDimensionalComplexRankZero : FiniteDimensional ℂ F :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ F

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A real Cauchy–Riemann operator on a rank zero bundle has index zero. Its Sobolev realization
has zero domain and codomain for every additive Haar measure and every exponent `1 ≤ p ≤ ∞`. -/
theorem index_sobolevL_eq_zero_of_finrank_eq_zero (hF : finrank ℂ F = 0)
    (A : FiniteBundleAtlas ℂ M F V)
    {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    (hD.sobolevL A hDs μ p).index = 0 := by
  have hFR : finrank ℝ F = 0 := by rw [← Module.finrank_mul_finrank ℝ ℂ F, hF, mul_zero]
  have : Subsingleton F := (Module.finrank_eq_zero_iff_of_free ℝ F).mp hFR
  have : Subsingleton (ℂ →L[ℝ] F) :=
    ⟨fun f g ↦ ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : Subsingleton (SobolevSection A μ p 1) :=
    A.sectionChartData.subsingleton_sobolevSections_of_finrank_eq_zero μ p 1 hFR
  have : Subsingleton (SobolevSection A.tangentHom μ p 0) :=
    A.tangentHom.sectionChartData.subsingleton_sobolevSections_of_finrank_eq_zero μ p 0
      (Module.finrank_eq_zero_of_subsingleton _ _)
  have : Subsingleton (zeroOneSobolevSections A μ p 0) := inferInstance
  simp [ContinuousLinearMap.index_eq_finrank_sub, Module.finrank_eq_zero_of_subsingleton]

end RankZero

end IsRealCauchyRiemannOperator

end TauCeti
