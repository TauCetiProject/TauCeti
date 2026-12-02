/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CharacteristicSet
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Microlocality
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Pseudodifferential.ProperSupport.Adjoint
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Microlocal elliptic regularity for pseudodifferential operators between bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles
over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`).
Its transpose `T ↦ T ∘ P` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) acts on the real
functionals on the bundle tests of `F`, for instance on distributional sections of a bundle, and
does not enlarge wave front sets
(`TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_subset`). This file proves the
converse inclusion off the characteristic set (Hörmander III, §18.1):

* `TauCeti.BundleTest.IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM_of_notMem`: if
  `T ∘ P` is microlocally smooth at a nonzero covector `ξ` and neither `ξ` nor `-ξ` lies in the
  characteristic set `Char(P)` (`TauCeti.sectionClassicalCharacteristicSet`), then `T` is
  microlocally smooth at `ξ`;
* `TauCeti.BundleTest.waveFrontSet_subset_waveFrontSet_sectionPseudodifferentialDualCLM_union`:
  `WF(T) ⊆ WF(T ∘ P) ∪ Char(P) ∪ -Char(P)`.

The same holds on the Sobolev scale, where the transpose loses at most `m` orders of microlocal
regularity (`TauCeti.BundleTest.IsMicrolocallySobolevAt.sectionPseudodifferentialDualCLM`) and off
the characteristic set gains them back:

* `TauCeti.BundleTest.IsMicrolocallySobolevAt.of_sectionPseudodifferentialDualCLM_of_notMem`: if
  `T ∘ P` is microlocally `H^s` at a nonzero covector `ξ` and neither `ξ` nor `-ξ` lies in
  `Char(P)`, then `T` is microlocally `H^{s + m}` at `ξ`;
* `sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_union`, in the
  namespace `TauCeti.BundleTest`: `WF_{s + m}(T) ⊆ WF_s(T ∘ P) ∪ Char(P) ∪ -Char(P)`, for every
  real `s`.

No a priori regularity of `T` is assumed in either form.

The reflected characteristic set cannot be omitted. `T` is a real functional on complex sections,
so its wave front set is symmetric (`TauCeti.BundleTest.mk_neg_mem_waveFrontSet_iff`), while the
characteristic set of a pseudodifferential operator need not be. On the trivial line bundle over
the circle, the projection `P` onto the nonnegative Fourier modes is characteristic exactly at the
negative covectors. For a distribution `u` all of whose Fourier modes are positive, such as
`∑_{k > 0} e^{ikθ}`, the real functional `T s = Re ∫ u s` satisfies `T ∘ P = 0`, while `T` is
singular at the positive covectors over `θ = 0`, which are not characteristic. For differential
operators the principal symbol at `-ξ` is `(-1)ᵐ` times that at `ξ`, and the two characteristic
sets agree.

## The argument

Fix a chart `c` at `x` over which both bundles are trivial, by frames `tE` and `tF`. A cutoff
`ρ` equal to `1` near `x` and compactly supported in the chart source splits
`T = ρ T + (1 - ρ) T`. The second term vanishes near `x`, so by the microlocality of the transpose
its image under `P` is microlocally smooth at `ξ`; hence we may replace `T` by `ρ T`. Then `T` only
sees the chart, and `T ∘ P` is read through a single matrix-valued chart symbol `a` of `P`
(`TauCeti.exists_quantizeSchwartzValue_eq_apply_chartCutoffSection`), whose kernel is supported
near the diagonal
(`TauCeti.exists_hasNearDiagonalKernel_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`).

After identifying the model fibres with Euclidean spaces, the chart components of `T` are the real
parts `Re ⟪w, U⟫` of the components of one vector-valued distribution `U` on `ℝⁿ`, the real Riesz
representative (`InnerProductSpace.reRiesz`) of the local representative of `T`. Pairing `U`
with `Op(a) (φ v)` gives the component of `T ∘ P` along `v`, so near the point the real parts of
the components of `Op(a*) U`, for the adjoint symbol `a*` (`TauCeti.Symbol.properAdjoint`), are
the chart components of `T ∘ P`. Microlocal elliptic regularity of systems for real parts,
`TauCeti.Symbol.isMicrolocallySmoothAt_re_inner_of_quantizeDistribution`, then applies, since the
characteristic set of `a*` is that of `a`, which is the characteristic set of `P` read in the chart
(`TauCeti.mk_mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet`). The Sobolev
statements run the same chart argument with its Sobolev form,
`TauCeti.Symbol.isMicrolocallySobolevAt_re_inner_of_quantizeDistribution`; there the transpose of
`(1 - ρ) T` is microlocally `H^s` at `ξ` because `(1 - ρ) T` is microlocally `H^{s + m}` there.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles, their characteristic sets,
  and microlocal elliptic regularity).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (`WF(u) ⊆ WF(Pu) ∪ Char(P)`).
* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997,
  §11.1 (the `H^s` wave front set).
-/

public section

noncomputable section

open Bundle Set Filter Function TopologicalSpace ContMDiffSection Complex InnerProductSpace
open scoped ContDiff Manifold Distributions SchwartzMap CompactConvergenceCLM Topology

namespace TauCeti

variable {n : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

namespace BundleTest

open Bundle.Trivialization

/-! ### Reading the transpose in one chart -/

omit [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F] in
/-- **A functional as a vector-valued distribution in a chart.** Let `c` be a chart over which `F`
is trivialized by `tF`, `θ` a cutoff supported in the chart target, and `e : W ≃L[ℂ] W'` an
isomorphism onto a complex inner product space. Some `W'`-valued distribution `U` on `ℝⁿ` has as
the real parts `Re ⟪w, U⟫` of its components the components of `T` along `e⁻¹ w`, cut off by `θ`
and extended by zero, and its pairing with a `W'`-valued test function `g` has real part `T` of the
extension of `θ (e⁻¹ ∘ g)` through the chart and the frame. -/
private theorem exists_re_inner_eq_and_re_innerPairing_eq {W' : Type*} [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] [CompleteSpace W'] [FiniteDimensional ℂ W'] (e : W ≃L[ℂ] W')
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    ∃ U : 𝓓'((⊤ : Opens (CoordinateSpace n)), W'),
      (∀ w, Distribution.mapCLM (ofRealCLM ∘L reCLM)
          (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U) =
        Distribution.cutoffCLM hθ hθs (tF.chartComponent c hc hcF T (e.symm w))) ∧
      ∀ g : 𝓓((⊤ : Opens (CoordinateSpace n)), W'), re (U.innerPairing g) =
        T (tF.chartTestCLM c hc hcF (TestFunction.cutoffCLM hθ hθs
          (TestFunction.postcompCLM ((e.symm : W' →L[ℂ] W).restrictScalars ℝ) g))) := by
  set D := Distribution.cutoffCLM hθ hθs (tF.chartDistributionCLM c hc hcF T)
  have hD (φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ)) (w : W) : D φ w =
      T (tF.chartTestCLM c hc hcF (TestFunction.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℝ w) (TestFunction.cutoffCLM hθ hθs φ))) := by
    simp [D]
  refine ⟨Distribution.mapCLM (reRiesz e) D, fun w ↦ ?_, fun g ↦ ?_⟩
  · ext φ
    simp [re_inner_reRiesz, hD]
  · set b := Module.finBasis ℝ W'
    rw [Distribution.innerPairing_eq_sum_basis b, re_sum]
    simp only [Distribution.mapCLM_apply, re_inner_reRiesz, hD, ← map_sum]
    congr 2
    -- Expand `e⁻¹ (g y)` in the real basis `b`.
    ext y
    simp only [_root_.sum_apply, TestFunction.postcompCLM_apply, comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, TestFunction.cutoffCLM_apply,
      ContinuousLinearMap.coe_restrictScalars']
    conv_rhs => rw [← b.sum_repr (g y), map_sum, Finset.smul_sum]
    simp [mul_smul]

omit [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F] in
/-- Over the chart target, the component of `ρ T` cut off by a function `θ` equal to `1` on the
image of the support of `ρ` is the component of `ρ T` itself. -/
private theorem restrictCLM_cutoffCLM_chartComponent_smulLeftDualCLM
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hθ1 : ∀ p ∈ tsupport ρ, θ (c p) = 1)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) (w : W) :
    (Distribution.restrictCLM (Distribution.cutoffCLM hθ hθs
      (tF.chartComponent c hc hcF (smulLeftDualCLM ρ T) w)) : 𝓓'(⟨c.target, c.open_target⟩, ℂ)) =
      tF.chartComponent c hc hcF (smulLeftDualCLM ρ T) w := by
  ext φ
  rw [Distribution.restrictCLM_apply, Distribution.cutoffCLM_apply, chartComponent_apply,
    chartComponent_apply, smulLeftDualCLM_apply, smulLeftDualCLM_apply,
    tF.smulLeftCLM_chartTestCLM_congr c hc hcF ρ fun p hp ↦ ?_]
  simp [TestFunction.cutoffCLM_apply, hθ1 p (subset_tsupport _ hp)]

/-- **The transpose of `ρ T` on a chart test.** Let `a` be the chart symbol of `P` with output
cutoff `Θ` and input cutoff `χ`, in a chart `c` over which `E` and `F` are trivialized by `tE` and
`tF`, with `Θ` equal to `1` over the support of `ρ`. On the extension of `φ v`, for `χ = 1` on the
support of `φ`, the transpose of `ρ T` is `ρ T` applied to the extension of `Θ` times a test
function `g` equal to `Op(a) u`, for a Schwartz function `u` agreeing with `φ v` on the chart
target. -/
private theorem sectionPseudodifferentialDualCLM_smulLeftDualCLM_chartTestCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {Θ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} {a : ClassicalSymbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        Θ y • tF.continuousLinearMapAt ℂ (c.symm y)
          (P (tE.chartCutoffSection hc hcE χ u) (c.symm y)))
    (hΘs : tsupport Θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ c.source)
    (hΘ1 : ∀ p ∈ tsupport ρ, Θ (c p) = 1) (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ)
    {φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hχφ : ∀ y ∈ tsupport φ, χ y = 1) (v : V)
    {u : 𝓢(CoordinateSpace n, V)} (hu : ∀ y ∈ c.target, u y = φ y • v)
    {g : 𝓓((⊤ : Opens (CoordinateSpace n)), W)}
    (hg : ∀ y, g y = quantizeSchwartzValue a.toSymbol.coefficient u y) :
    sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T)
        (tE.chartTestCLM c (contMDiffOn_of_mem_maximalAtlas hc) hcE
          (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)) =
      smulLeftDualCLM ρ T (tF.chartTestCLM c (contMDiffOn_of_mem_maximalAtlas hc) hcF
        (TestFunction.cutoffCLM Θ.contDiff hΘs g)) := by
  rw [sectionPseudodifferentialDualCLM_apply, smulLeftDualCLM_apply, smulLeftDualCLM_apply]
  congr 1
  ext p
  rw [smulLeftCLM_apply, smulLeftCLM_apply, sectionPseudodifferentialCLM_apply]
  by_cases hρp : ρ p = 0
  · simp [hρp]
  have hpρ : p ∈ tsupport ρ := subset_tsupport _ hρp
  have hpc : p ∈ c.source := hρ hpρ
  rw [chartTestCLM_apply_of_mem _ _ _ _ _ hpc, TestFunction.cutoffCLM_apply, hg, ha,
    c.left_inv hpc, hΘ1 p hpρ, one_smul, one_smul, val_symm_chartTestCLM,
    ← tE.chartCutoffSection_eq_val_chartTestSection hc hcE hχφ v hu,
    tF.continuousLinearMapAt_apply_of_mem ℂ (hcF hpc),
    ← tF.continuousLinearMapAt_apply_of_mem ℝ (hcF hpc),
    tF.symmL_continuousLinearMapAt (R := ℝ) (hcF hpc)]

/-! ### Microlocal elliptic regularity -/

section ChartSymbol

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] {hcE : c.source ⊆ tE.baseSet}
  {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF]
  {Θ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)}
  {a : ClassicalSymbol n V W m}
  {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
  [FiniteDimensional ℂ V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']
  [FiniteDimensional ℂ W'] {eV : V ≃L[ℂ] V'} {eW : W ≃L[ℂ] W'}
  {Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')}

/-- **The transpose in a chart through the adjoint chart symbol.** Let `a` be the chart symbol of
`P` with output cutoff `Θ` and input cutoff `χ`, `a'` its image under fixed isomorphisms `eV`, `eW`
of the model fibres with complex inner product spaces, `b` the adjoint symbol of `a'`, and `U` a
vector-valued distribution whose pairings have real parts given by `ρ T` on the extensions of
`Θ (eW⁻¹ ∘ g)`. Over an open set `B` on which `χ = 1`, the real part of the component of `Op(b) U`
along `v` is the component of the transpose of `ρ T` along `eV⁻¹ v`. -/
private theorem restrictCLM_re_inner_quantizeDistribution_eq [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hcF : c.source ⊆ tF.baseSet)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        Θ y • tF.continuousLinearMapAt ℂ (c.symm y)
          (P (tE.chartCutoffSection hc hcE χ u) (c.symm y)))
    (hΘs : tsupport Θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ c.source)
    (hΘ1 : ∀ p ∈ tsupport ρ, Θ (c p) = 1) (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ)
    {B : Opens (CoordinateSpace n)} (hBt : B ≤ ⟨c.target, c.open_target⟩)
    (hB1 : ∀ y ∈ B, χ y = 1) (hΦ : ∀ A, Φ A = (eW : W →L[ℂ] W') ∘L A ∘L (eV.symm : V' →L[ℂ] V))
    {R : ℝ} (ha' : (a.map Φ).toSymbol.HasNearDiagonalKernel R)
    (hb : ((a.map Φ).properAdjoint ha').toSymbol.HasNearDiagonalKernel (R + 1))
    {U : 𝓓'((⊤ : Opens (CoordinateSpace n)), W')}
    (hU : ∀ g, re (U.innerPairing g) = smulLeftDualCLM ρ T (tF.chartTestCLM c
      (contMDiffOn_of_mem_maximalAtlas hc) hcF (TestFunction.cutoffCLM Θ.contDiff hΘs
        (TestFunction.postcompCLM ((eW.symm : W' →L[ℂ] W).restrictScalars ℝ) g))))
    (v : V') :
    (Distribution.restrictCLM (Distribution.mapCLM (ofRealCLM ∘L reCLM)
      (Distribution.mapCLM ((innerSL ℂ v).restrictScalars ℝ)
        (Symbol.quantizeDistribution hb U))) : 𝓓'(B, ℂ)) =
      Distribution.restrictCLM (tE.chartComponent c (contMDiffOn_of_mem_maximalAtlas hc) hcE
        (sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T)) (eV.symm v)) := by
  -- `Op(b)` is the formal adjoint of `Op(a')`, and `Op(b)* = Op(a')`.
  have hadj : Symbol.adjointTestFunctionCLM hb = Symbol.quantizeTestFunctionCLM ha' := by
    rw [← Symbol.quantizeTestFunctionCLM_properAdjoint hb (lt_add_one _)]
    refine ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun y ↦ ?_
    simp only [Symbol.quantizeTestFunctionCLM_apply, ClassicalSymbol.toSymbol_properAdjoint]
    rw [Symbol.properAdjoint_properAdjoint ha' (lt_add_one R)]
  ext φ'
  set φ : 𝓓(⟨c.target, c.open_target⟩, ℝ) := TestFunction.monoCLM ℝ φ'
  have hχφ (y : CoordinateSpace n) (hy : y ∈ tsupport φ) : χ y = 1 :=
    hB1 y (φ'.tsupport_subset (by simpa [φ, hBt] using hy))
  set w := TestFunction.postcompCLM (𝕜 := ℝ) (ContinuousLinearMap.toSpanSingleton ℝ v)
    (TestFunction.monoCLM ℝ φ' : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ))
  -- `Op(b) U` paired with `φ v` is `U` paired with `Op(a') (φ v) = eW ∘ Op(a) (φ eV⁻¹ v)`.
  rw [Distribution.restrictCLM_apply, Distribution.restrictCLM_apply, Distribution.mapCLM_apply,
    Distribution.mapCLM_apply, chartComponent_apply,
    sectionPseudodifferentialDualCLM_smulLeftDualCLM_chartTestCLM hP hc hcE hcF ha hΘs hρ hΘ1 T
      hχφ (eV.symm v)
      (u := (w.hasCompactSupport.toSchwartzMap w.contDiff).postcompCLM (eV.symm : V' →L[ℂ] V))
      (fun y _ ↦ ?_)
      (g := TestFunction.postcompCLM ((eW.symm : W' →L[ℂ] W).restrictScalars ℝ)
        (Symbol.quantizeTestFunctionCLM ha' w)) (fun y ↦ ?_)]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      innerSL_apply_apply, reCLM_apply, ofRealCLM_apply]
    rw [Symbol.inner_quantizeDistribution_apply, hadj, hU]
  · simp [w, φ, hBt]
  · simp [Symbol.coefficient_map_eq_comp_comp _ _ hΦ, Symbol.quantizeSchwartzValue_comp_comp]

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [FiniteDimensional ℂ V']
  [FiniteDimensional ℂ W'] in
/-- **The characteristic set of the adjoint chart symbol.** In the setting of
`restrictCLM_re_inner_quantizeDistribution_eq`, at a point `x` of the chart source where `Θ χ`
does not vanish, a covector `ξ` at `x` which is not characteristic for `P` gives a point
`(c x, η)`, for `ξ` read in the chart as `η`, which is not characteristic for the adjoint symbol
`b` of `a'`. -/
private theorem notMem_characteristicSet_properAdjoint_map
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hcF : c.source ⊆ tF.baseSet)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        Θ y • tF.continuousLinearMapAt ℂ (c.symm y)
          (P (tE.chartCutoffSection hc hcE χ u) (c.symm y)))
    {x : M} (hxc : x ∈ c.source) (hΘχ : Θ (c x) * χ (c x) ≠ 0)
    (hΦ : ∀ A, Φ A = (eW : W →L[ℂ] W') ∘L A ∘L (eV.symm : V' →L[ℂ] V)) {R : ℝ}
    (ha' : (a.map Φ).toSymbol.HasNearDiagonalKernel R)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P) :
    (c x, (toDual ℝ (CoordinateSpace n)).symm
      (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) ∉
        ((a.map Φ).properAdjoint ha').toSymbol.characteristicSet := by
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  -- `ξ` is `⟪η, ·⟫ ∘ dc_x` for its reading `η` in the chart.
  have hξη : (innerSL ℝ ((toDual ℝ (CoordinateSpace n)).symm
      (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x)))).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x) = ξ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_symm_apply]
    exact congrArg ξ (c.mfderiv_symm_apply_mfderiv_apply hxc
      (mdifferentiableAt_of_mem_maximalAtlas hc₁ hxc)
      (mdifferentiableAt_symm_of_mem_maximalAtlas hc₁ (c.map_source hxc)) v)
  rw [← hξη, mk_mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet hP hcF ha hxc
    hΘχ] at hξ
  -- The principal symbol of `b` is the adjoint of `eW ∘ a_m ∘ eV⁻¹`.
  rw [ClassicalSymbol.mem_characteristicSet_toSymbol_iff] at hξ ⊢
  rwa [ClassicalSymbol.principal_properAdjoint, HomogeneousSymbol.coefficient_adjoint,
    ContinuousLinearMap.isInvertible_adjoint_iff, ClassicalSymbol.principal_map,
    HomogeneousSymbol.coefficient_map, hΦ, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]

end ChartSymbol

/-- **The transpose of `ρ T` in a chart, read through the adjoint chart symbol.** Let `c` be a
chart at `x` over which `E` and `F` are trivial, `ρ` a smooth function with compact support in the
chart source not vanishing at `x`, and `ξ` a covector at `x` such that neither `ξ` nor `-ξ` is
characteristic for `P`, read in the chart as `η`. After identifying the model fibres with Euclidean
spaces `V'` and `W'`, there are a `W'`-valued distribution `U` on `ℝⁿ`, a symbol `b` with values in
`W' →L[ℂ] V'` whose quantization has kernel supported near the diagonal, and an open neighbourhood
`B` of `c x` in the chart target such that:

* neither `(c x, η)` nor `(c x, -η)` is a characteristic point of `b`;
* over `B`, the real part of every component of `Op(b) U` is a chart component of the transpose of
  `ρ T`;
* over the chart target, every chart component of `ρ T` is the real part of a component of `U`. -/
private theorem exists_chartComponent_eq_re_inner [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρc : IsCompact (tsupport ρ))
    (hρ : tsupport ρ ⊆ c.source) {x : M} (hρx : ρ x ≠ 0)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P)
    (hPξ' : TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m P) :
    ∃ (R : ℝ) (b : Symbol n (EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))
        (EuclideanSpace ℂ (Fin (Module.finrank ℂ V))) m) (hb : b.HasNearDiagonalKernel R)
      (U : 𝓓'((⊤ : Opens (CoordinateSpace n)), EuclideanSpace ℂ (Fin (Module.finrank ℂ W))))
      (B : Opens (CoordinateSpace n)), B ≤ ⟨c.target, c.open_target⟩ ∧ c x ∈ B ∧
      (c x, (toDual ℝ (CoordinateSpace n)).symm
        (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) ∉
          b.characteristicSet ∧
      (c x, -(toDual ℝ (CoordinateSpace n)).symm
        (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) ∉
          b.characteristicSet ∧
      (∀ v, ∃ v₀ : V, (Distribution.restrictCLM (Distribution.mapCLM (ofRealCLM ∘L reCLM)
          (Distribution.mapCLM ((innerSL ℂ v).restrictScalars ℝ)
            (Symbol.quantizeDistribution hb U))) : 𝓓'(B, ℂ)) =
        Distribution.restrictCLM (tE.chartComponent c (contMDiffOn_of_mem_maximalAtlas hc) hcE
          (sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T)) v₀)) ∧
      ∀ w : W, ∃ w', (Distribution.restrictCLM (Distribution.mapCLM (ofRealCLM ∘L reCLM)
          (Distribution.mapCLM ((innerSL ℂ w').restrictScalars ℝ) U)) :
            𝓓'(⟨c.target, c.open_target⟩, ℂ)) =
        tF.chartComponent c (contMDiffOn_of_mem_maximalAtlas hc) hcF (smulLeftDualCLM ρ T) w := by
  have hxc : x ∈ c.source := hρ (subset_tsupport _ hρx)
  have hcd := contMDiffOn_of_mem_maximalAtlas hc
  -- Cutoffs `Θ = 1` over the support of `ρ`, and `χ = 1` on a neighbourhood `B` of `c x`.
  obtain ⟨Θ, hΘ1⟩ := c.exists_testFunction_forall_mem_eq_one hρc hρ
  have hΘs : tsupport Θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target :=
    inter_subset_left.trans Θ.tsupport_subset
  obtain ⟨χ, B, hBt, hyB, hB1⟩ := TestFunction.exists_opens_le_forall_eq_one (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) (c.map_source hxc)
  have hΘχ : Θ (c x) * χ (c x) ≠ 0 := by simp [hΘ1 x (subset_tsupport _ hρx), hB1 _ hyB]
  -- The chart symbol `a` of `P`, its image `a'` between Euclidean model fibres, and the adjoint
  -- symbol `b` of `a'`.
  obtain ⟨a, ha⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection hc tE hcE hP tF hcF Θ χ
  obtain ⟨R, hR⟩ :=
    exists_hasNearDiagonalKernel_of_quantizeSchwartzValue_eq_apply_chartCutoffSection hc tE hcE tF
      ha
  let eV : V ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let eW : W ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let Φ := (eV.arrowCongr eW).toContinuousLinearMap.restrictScalars ℝ
  have hΦ (A : V →L[ℂ] W) : Φ A = (eW : W →L[ℂ] _) ∘L A ∘L (eV.symm : _ →L[ℂ] V) := by
    ext; simp [Φ]
  have ha' : (a.map Φ).toSymbol.HasNearDiagonalKernel R :=
    (ClassicalSymbol.toSymbol_map Φ a).symm ▸ hR.map _ _ hΦ
  have hb : ((a.map Φ).properAdjoint ha').toSymbol.HasNearDiagonalKernel (R + 1) :=
    (ClassicalSymbol.toSymbol_properAdjoint _ ha').symm ▸ ha'.properAdjoint (lt_add_one R)
  -- `ρ T` as a vector-valued distribution `U` in the chart.
  obtain ⟨U, hU, hUg⟩ := exists_re_inner_eq_and_re_innerPairing_eq eW hcd hcF Θ.contDiff hΘs
    (smulLeftDualCLM ρ T)
  refine ⟨R + 1, _, hb, U, B, hBt, hyB,
    notMem_characteristicSet_properAdjoint_map hP hcF ha hxc hΘχ hΦ ha' hPξ,
    fun h ↦ notMem_characteristicSet_properAdjoint_map hP hcF ha hxc hΘχ hΦ ha' hPξ' <| by
      rw [← map_neg] at h
      exact ContinuousLinearMap.neg_comp ξ
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x)) ▸ h,
    fun v ↦ ⟨eV.symm v,
      restrictCLM_re_inner_quantizeDistribution_eq hP hcF ha hΘs hρ hΘ1 T hBt hB1 hΦ ha' hb hUg v⟩,
    fun w ↦ ⟨eW w, ?_⟩⟩
  rw [hU, eW.symm_apply_apply, restrictCLM_cutoffCLM_chartComponent_smulLeftDualCLM hcd hcF
    Θ.contDiff hΘs hΘ1]

/-- **Microlocal elliptic regularity in a chart.** Let `c` be a chart at `x` over which `E` and
`F` are trivial, and `ρ` a smooth function with compact support in the chart source not vanishing
at `x`. If the transpose of `ρ T` is microlocally smooth at a nonzero covector `ξ` at `x`, and
neither `ξ` nor `-ξ` is characteristic for `P`, then `ρ T` is microlocally smooth at `ξ`. -/
private theorem isMicrolocallySmoothAt_smulLeftDualCLM_of_sectionPseudodifferentialDualCLM
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρc : IsCompact (tsupport ρ))
    (hρ : tsupport ρ ⊆ c.source) {x : M} (hρx : ρ x ≠ 0)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P)
    (hPξ' : TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m P)
    (h : IsMicrolocallySmoothAt (sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T)) x ξ) :
    IsMicrolocallySmoothAt (smulLeftDualCLM ρ T) x ξ := by
  have hxc : x ∈ c.source := hρ (subset_tsupport _ hρx)
  have hcd := contMDiffOn_of_mem_maximalAtlas hc
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas hc
  obtain ⟨R, b, hb, U, B, hBt, hyB, hbξ, hbξ', hY, hU⟩ :=
    exists_chartComponent_eq_re_inner hP hc hcE hcF hρc hρ hρx T hPξ hPξ'
  -- Microlocal elliptic regularity for the real parts of the components of `U` and of `Op(b) U`,
  -- which are the chart components of `ρ T` and, near `c x`, of its transpose.
  have hreg := Symbol.isMicrolocallySmoothAt_re_inner_of_quantizeDistribution hb U
    ((OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs hxc).not.2 hξ)
    hbξ hbξ' fun v ↦ by
      obtain ⟨v₀, hv₀⟩ := hY v
      rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff (Ω' := B) le_top hyB, hv₀,
        Distribution.isMicrolocallySmoothAt_restrictCLM_iff hBt hyB]
      exact (isMicrolocallySmoothAt_iff _ hcd hcs hcE hxc ξ).1 h v₀
  refine (isMicrolocallySmoothAt_iff _ hcd hcs hcF hxc ξ).2 fun w ↦ ?_
  obtain ⟨w', hw'⟩ := hU w
  rw [← hw', Distribution.isMicrolocallySmoothAt_restrictCLM_iff le_top (c.map_source hxc)]
  exact hreg w'

/-- **Microlocal Sobolev elliptic regularity in a chart.** Let `c` be a chart at `x` over which
`E` and `F` are trivial, and `ρ` a smooth function with compact support in the chart source not
vanishing at `x`. If the transpose of `ρ T` is microlocally `H^s` at a nonzero covector `ξ` at
`x`, and neither `ξ` nor `-ξ` is characteristic for `P`, then `ρ T` is microlocally `H^{s + m}` at
`ξ`. -/
private theorem isMicrolocallySobolevAt_smulLeftDualCLM_of_sectionPseudodifferentialDualCLM
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρc : IsCompact (tsupport ρ))
    (hρ : tsupport ρ ⊆ c.source) {x : M} (hρx : ρ x ≠ 0)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P)
    (hPξ' : TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m P) {s : ℝ}
    (h : IsMicrolocallySobolevAt s
      (sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T)) x ξ) :
    IsMicrolocallySobolevAt (s + m) (smulLeftDualCLM ρ T) x ξ := by
  have hxc : x ∈ c.source := hρ (subset_tsupport _ hρx)
  have hcd := contMDiffOn_of_mem_maximalAtlas hc
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas hc
  obtain ⟨R, b, hb, U, B, hBt, hyB, hbξ, hbξ', hY, hU⟩ :=
    exists_chartComponent_eq_re_inner hP hc hcE hcF hρc hρ hρx T hPξ hPξ'
  -- Microlocal Sobolev elliptic regularity for the real parts of the components of `U` and of
  -- `Op(b) U`, which are the chart components of `ρ T` and, near `c x`, of its transpose.
  have hreg := Symbol.isMicrolocallySobolevAt_re_inner_of_quantizeDistribution hb U
    ((OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs hxc).not.2 hξ)
    hbξ hbξ' (s := s) fun v ↦ by
      obtain ⟨v₀, hv₀⟩ := hY v
      rw [← Distribution.isMicrolocallySobolevAt_restrictCLM_iff (Ω' := B) le_top hyB, hv₀,
        Distribution.isMicrolocallySobolevAt_restrictCLM_iff hBt hyB]
      exact (isMicrolocallySobolevAt_iff _ hcd hcs hcE hxc ξ).1 h v₀
  refine (isMicrolocallySobolevAt_iff _ hcd hcs hcF hxc ξ).2 fun w ↦ ?_
  obtain ⟨w', hw'⟩ := hU w
  rw [← hw', Distribution.isMicrolocallySobolevAt_restrictCLM_iff le_top (c.map_source hxc)]
  exact hreg w'

omit [FiniteDimensional ℂ W] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [VectorBundle ℂ W F] in
/-- A smooth function `ρ` with compact support in an open set `O ∋ x`, equal to `1` near `x`: then
`ρ T` and `T` differ by `(1 - ρ) T`, and `x` lies outside the support of `1 - ρ`. -/
private theorem exists_smulLeftDualCLM_eq_sub {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    ∃ ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯, IsCompact (tsupport ρ) ∧ tsupport ρ ⊆ O ∧
      ρ x ≠ 0 ∧ x ∉ tsupport ⇑(1 - ρ) ∧ smulLeftDualCLM ρ T = T - smulLeftDualCLM (1 - ρ) T := by
  obtain ⟨ρ, hρ, hρ1, hρc, hρs, -⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, CoordinateSpace n) hO
      (singleton_subset_iff.2 hx)
  rw [nhdsSet_singleton] at hρ1
  let ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨ρ, hρ⟩
  refine ⟨ρ', hρc.isCompact, hρs, by simp [ρ', hρ1.self_of_nhds],
    notMem_tsupport_iff_eventuallyEq.2 (hρ1.mono fun y hy ↦ ?_), ?_⟩
  · rw [ContMDiffMap.coe_sub]
    simp [ρ', hy]
  · rw [eq_sub_iff_add_eq, ← _root_.add_apply, ← smulLeftDualCLM_add, add_sub_cancel,
      smulLeftDualCLM_one]

/-- **Microlocal elliptic regularity for pseudodifferential operators between bundles**
(Hörmander III, §18.1). Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator and `ξ` a
nonzero covector at `x` such that neither `ξ` nor `-ξ` is characteristic for `P`. If the transpose
`T ∘ P` of a functional `T` on the bundle tests of `F` is microlocally smooth at `ξ`, then so is
`T`. -/
theorem IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM_of_notMem
    [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P)
    (hPξ' : TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m P)
    (h : IsMicrolocallySmoothAt (BundleTest.sectionPseudodifferentialDualCLM P hP T) x ξ) :
    IsMicrolocallySmoothAt T x ξ := by
  -- A chart `c` at `x` over which both bundles are trivial, and a cutoff `ρ` equal to `1` near `x`
  -- with compact support in the chart source.
  obtain ⟨c, hc, hxc, hcE, hcF⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  obtain ⟨ρ, hρc, hρs, hρx, hx1, hT⟩ := exists_smulLeftDualCLM_eq_sub c.open_source hxc T
  -- `(1 - ρ) T` vanishes near `x`, so its transpose is microlocally smooth at `ξ`, and so is the
  -- transpose of `ρ T = T - (1 - ρ) T`.
  have h' : IsMicrolocallySmoothAt
      (BundleTest.sectionPseudodifferentialDualCLM P hP (BundleTest.smulLeftDualCLM ρ T))
      x ξ := by
    rw [hT, map_sub, sub_eq_add_neg, ← neg_one_smul ℝ]
    exact h.add (((isMicrolocallySmoothAt_smulLeftDualCLM_of_notMem_tsupport T hx1 ξ)
      |>.sectionPseudodifferentialDualCLM hP hξ).smul (-1))
  rw [← isMicrolocallySmoothAt_smulLeftDualCLM_iff hρx]
  exact isMicrolocallySmoothAt_smulLeftDualCLM_of_sectionPseudodifferentialDualCLM hP hc hcE hcF
    hρc hρs hρx hξ hPξ hPξ' h'

/-- **Microlocal elliptic regularity for pseudodifferential operators between bundles**
(Hörmander III, §18.1). For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` and a real
functional `T` on the bundle tests of `F`, `WF(T) ⊆ WF(T ∘ P) ∪ Char(P) ∪ -Char(P)`, where
`-Char(P)` consists of the covectors `ξ` with `-ξ ∈ Char(P)`. -/
theorem waveFrontSet_subset_waveFrontSet_sectionPseudodifferentialDualCLM_union
    [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) T ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) ∪
        sectionClassicalCharacteristicSet m P ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  intro p hp
  obtain ⟨hp0, hpT⟩ := mem_waveFrontSet_iff.1 hp
  by_contra hmem
  simp only [mem_union, not_or] at hmem
  obtain ⟨⟨hWF, hc⟩, hc'⟩ := hmem
  exact hpT (IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM_of_notMem hP hp0 hc
    hc' (not_not.1 fun h ↦ hWF (mem_waveFrontSet_iff.2 ⟨hp0, h⟩)))

/-- **Microlocal Sobolev elliptic regularity for pseudodifferential operators between bundles**
(Hörmander III, §18.1). Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order
`m` and `ξ` a nonzero covector at `x` such that neither `ξ` nor `-ξ` is characteristic for `P`. If
the transpose `T ∘ P` of a functional `T` on the bundle tests of `F` is microlocally `H^s` at `ξ`,
then `T` is microlocally `H^{s + m}` at `ξ`. No a priori regularity of `T` is assumed. -/
theorem IsMicrolocallySobolevAt.of_sectionPseudodifferentialDualCLM_of_notMem
    [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hPξ : TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P)
    (hPξ' : TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m P) {s : ℝ}
    (h : IsMicrolocallySobolevAt s (BundleTest.sectionPseudodifferentialDualCLM P hP T) x ξ) :
    IsMicrolocallySobolevAt (s + m) T x ξ := by
  -- A chart `c` at `x` over which both bundles are trivial, and a cutoff `ρ` equal to `1` near `x`
  -- with compact support in the chart source.
  obtain ⟨c, hc, hxc, hcE, hcF⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  obtain ⟨ρ, hρc, hρs, hρx, hx1, hT⟩ := exists_smulLeftDualCLM_eq_sub c.open_source hxc T
  -- `(1 - ρ) T` vanishes near `x`, so its transpose is microlocally `H^s` at `ξ`, and so is the
  -- transpose of `ρ T = T - (1 - ρ) T`.
  have h' : IsMicrolocallySobolevAt s
      (BundleTest.sectionPseudodifferentialDualCLM P hP (BundleTest.smulLeftDualCLM ρ T))
      x ξ := by
    have h₁ := (isMicrolocallySobolevAt_smulLeftDualCLM_of_notMem_tsupport (s + m) T hx1 ξ)
      |>.sectionPseudodifferentialDualCLM hP hξ
    rw [add_sub_cancel_right] at h₁
    rw [hT, map_sub, sub_eq_add_neg, ← neg_one_smul ℝ]
    exact h.add (h₁.smul (-1))
  rw [← isMicrolocallySobolevAt_smulLeftDualCLM_iff hρx]
  exact isMicrolocallySobolevAt_smulLeftDualCLM_of_sectionPseudodifferentialDualCLM hP hc hcE hcF
    hρc hρs hρx hξ hPξ hPξ' h'

/-- **Microlocal Sobolev elliptic regularity for pseudodifferential operators between bundles**
(Hörmander III, §18.1). For a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`,
a real functional `T` on the bundle tests of `F` and every real `s`,
`WF_{s + m}(T) ⊆ WF_s(T ∘ P) ∪ Char(P) ∪ -Char(P)`, where `-Char(P)` consists of the covectors
`ξ` with `-ξ ∈ Char(P)`. -/
theorem sobolevWaveFrontSet_subset_sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_union
    [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (s : ℝ)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s + m) T ⊆
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (sectionPseudodifferentialDualCLM P hP T) ∪
        sectionClassicalCharacteristicSet m P ∪
          {p | TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P} := by
  intro p hp
  obtain ⟨hp0, hpT⟩ := mem_sobolevWaveFrontSet_iff.1 hp
  by_contra hmem
  simp only [mem_union, not_or] at hmem
  obtain ⟨⟨hWF, hc⟩, hc'⟩ := hmem
  exact hpT (IsMicrolocallySobolevAt.of_sectionPseudodifferentialDualCLM_of_notMem hP hp0 hc
    hc' (not_not.1 fun h ↦ hWF (mem_sobolevWaveFrontSet_iff.2 ⟨hp0, h⟩)))

end BundleTest

end TauCeti
