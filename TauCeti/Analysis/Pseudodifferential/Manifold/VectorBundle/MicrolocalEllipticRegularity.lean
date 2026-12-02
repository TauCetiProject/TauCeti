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
# Microlocal elliptic regularity and elliptic test operators between bundles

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

Conversely, **elliptic test operators detect the regular covectors** of `T`. If a nonzero covector
`ξ` at `x` lies outside `WF(T)`, some classical pseudodifferential operator `Q : Γ(F) → Γ(F)` of
order `0`, characteristic neither at `ξ` nor at `-ξ`, makes `T ∘ Q` smooth
(`TauCeti.BundleTest.exists_notMem_sectionClassicalCharacteristicSet_and_waveFrontSet_eq_empty`).
With microlocal elliptic regularity this identifies the Fourier-decay definition of the wave front
set with the definition by elliptic test operators
(`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM`): `ξ ∉ WF(T)`
exactly when such a `Q` exists.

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

The test operator of a regular covector `ξ` is built in the same chart. As `T` is real, it is
smooth at `-ξ` too, so `U` is smooth over a neighbourhood of `c x` and an open cone containing the
readings `±η₀` of `±ξ`. A properly supported Euclidean test symbol `cE` of order `0`, the identity
at `(c x, ±η₀)` and living in that region, makes `Op(cE) S` smooth for every `S` smooth there
(`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`).
`Q` is the chart quantization of its adjoint symbol `cE*`, localized by cutoffs `φ₁` and `ψ₁`
equal to `1` near `c x`. Near `c x` its chart symbol is `cE*`, so `Q` is characteristic at neither
`±ξ`; and the adjoint of its chart symbol quantizes `U` to `ψ₁ Op(cE) (φ₁ U)`, which is smooth, so
the chart components of `T ∘ Q` are smooth over the support of `ψ₁`, outside which `T ∘ Q`
vanishes.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles, their characteristic sets,
  and microlocal elliptic regularity).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (`WF(u) ⊆ WF(Pu) ∪ Char(P)`, and Proposition 7.3 and Corollary 7.4: the wave front set by elliptic
  test operators).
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

/-! ### Elliptic test operators

If `T` is smooth at `±ξ`, read in a chart `c` and frame as the `W'`-valued distribution `U`, a
Euclidean test symbol `cE` of order `0` which is the identity at the readings `±η₀` of `±ξ` and
lives where `U` is smooth makes `Op(cE) U` smooth
(`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty`).
The test operator `Q` is the chart quantization of the adjoint symbol `cE*`, localized by cutoffs
`φ₁` and `ψ₁`. Its transpose acts on `T` in the chart through `Op(b)`, for the adjoint `b` of its
chart symbol, and `Op(b) U = ψ₁ Op(cE) (φ₁ U)` is smooth. -/

section TestOperator

omit [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F] in
/-- The chart reading `U` of a functional `T`, whose real parts `Re ⟪w, U⟫` are the cut-off chart
components of `T`, is smooth at the reading in the chart of every covector at which `T` is smooth.
-/
private theorem notMem_vectorWaveFrontSet_of_isMicrolocallySmoothAt {W' : Type*}
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] (e : W ≃L[ℂ] W')
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hcd : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    {U : 𝓓'((⊤ : Opens (CoordinateSpace n)), W')}
    (hU : ∀ w, Distribution.mapCLM (ofRealCLM ∘L reCLM)
        (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U) =
      Distribution.cutoffCLM hθ hθs (tF.chartComponent c hcd hcF T (e.symm w)))
    {x : M} (hx : x ∈ c.source) {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hζ : IsMicrolocallySmoothAt T x ζ) :
    (c x, (toDual ℝ (CoordinateSpace n)).symm
      (ζ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) ∉
        U.vectorWaveFrontSet := fun hp ↦ by
  obtain ⟨ℓ, hℓ⟩ := Distribution.mem_vectorWaveFrontSet_iff.1 hp
  obtain ⟨-, -, hns⟩ := Distribution.mem_waveFrontSet_iff.1 hℓ
  -- `⟪w, U⟫ = Re ⟪w, U⟫ + i Re ⟪i w, U⟫`, and the real parts are cut-off chart components of `T`.
  have h (w : W') : (Distribution.mapCLM (ofRealCLM ∘L reCLM)
      (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U)).IsMicrolocallySmoothAt (c x)
        ((toDual ℝ (CoordinateSpace n)).symm
          (ζ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) := by
    rw [hU]
    exact IsMicrolocallyAt.cutoffCLM_chartComponent
      Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt hcd hcs hcF hθ hθs _ hx
      EventuallyEq.rfl (isMicrolocallySmoothAt_def.1 hζ)
  exact hns (Distribution.mapCLM_eq_re_inner_add_I_smul_re_inner ℓ U ▸ (h _).add ((h _).smul I))

/-- A distribution smooth at `(x₀, η₀)` and at `(x₀, -η₀)` is smooth on `U₀ × Γ`, for an open
neighbourhood `U₀` of `x₀` and an open cone `Γ` containing every nonzero multiple of `η₀`. -/
private theorem exists_isOpen_cone_forall_notMem_vectorWaveFrontSet_span {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {U : 𝓓'((⊤ : Opens (CoordinateSpace n)), X)} {x₀ η₀ : CoordinateSpace n} (hη₀ : η₀ ≠ 0)
    (hp : (x₀, η₀) ∉ U.vectorWaveFrontSet) (hm : (x₀, -η₀) ∉ U.vectorWaveFrontSet) :
    ∃ U₀ Γ : Set (CoordinateSpace n), IsOpen U₀ ∧ x₀ ∈ U₀ ∧ IsOpen Γ ∧
      (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      (∀ η ∈ ((ℝ ∙ η₀ : Submodule ℝ (CoordinateSpace n)) : Set (CoordinateSpace n)), η ≠ 0 →
        η ∈ Γ) ∧ ∀ y ∈ U₀, ∀ η ∈ Γ, (y, η) ∉ U.vectorWaveFrontSet := by
  obtain ⟨Up, Γp, hUp, hxUp, -, hΓp, hηΓp, hΓpc, hUΓp⟩ :=
    Distribution.exists_isOpen_cone_forall_notMem_vectorWaveFrontSet trivial hη₀ hp
  obtain ⟨Um, Γm, hUm, hxUm, -, hΓm, hηΓm, hΓmc, hUΓm⟩ :=
    Distribution.exists_isOpen_cone_forall_notMem_vectorWaveFrontSet trivial (neg_ne_zero.2 hη₀)
      hm
  refine ⟨Up ∩ Um, Γp ∪ Γm, hUp.inter hUm, ⟨hxUp, hxUm⟩, hΓp.union hΓm,
    fun t ht η hη ↦ hη.imp (hΓpc t ht η) (hΓmc t ht η), fun η hη hη0 ↦ ?_,
    fun y hy η hη ↦ hη.elim (hUΓp y hy.1 η) (hUΓm y hy.2 η)⟩
  -- A positive multiple of `η₀` lies in `Γp`, a negative one in `Γm`.
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hη
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact Or.inr (by simpa using hΓmc (-t) (neg_pos.2 ht) _ hηΓm)
  · simp at hη0
  · exact Or.inl (hΓpc t ht _ hηΓp)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **The chart symbol of a chart quantization.** Let `a` be the chart symbol, for an output cutoff
`Θ` and an input cutoff `χ`, of the chart quantization of `a₀` localized by `φ₁` and `ψ₁`. If
`Θ = 1` on the support of `φ₁` and `χ = 1` on that of `ψ₁`, then `Op(a) u = φ₁ Op(a₀) (ψ₁ u)`. -/
private theorem quantizeSchwartzValue_eq_smul_of_sectionChartQuantization
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {φ₁ ψ₁ Θ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hφ₁ : c.symm '' tsupport φ₁ ⊆ tF.baseSet)
    (hψ₁ : c.symm '' tsupport ψ₁ ⊆ tF.baseSet) {a₀ a : ClassicalSymbol n W W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, W)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        Θ y • tF.continuousLinearMapAt ℂ (c.symm y)
          (c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ a₀
            (tF.chartCutoffSection hc hcF χ u) (c.symm y)))
    (hΘ : ∀ y ∈ tsupport φ₁, Θ y = 1) (hχ : ∀ y ∈ tsupport ψ₁, χ y = 1)
    (u v : 𝓢(CoordinateSpace n, W)) (huv : ∀ z, v z = ψ₁ z • u z) (y : CoordinateSpace n) :
    quantizeSchwartzValue a.toSymbol.coefficient u y =
      φ₁ y • quantizeSchwartzValue a₀.toSymbol.coefficient v y := by
  -- The input of `Op(a₀)` is `ψ₁ χ u = ψ₁ u = v`.
  have hv : c.sectionCutoffPushforwardSchwartz hc tF ψ₁ hψ₁ (tF.chartCutoffSection hc hcF χ u) =
      v := by
    refine SchwartzMap.ext fun z ↦ ?_
    rw [OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz_apply, huv]
    by_cases hz : z ∈ tsupport ψ₁
    · have hzt : z ∈ c.target := ψ₁.tsupport_subset hz
      rw [tF.chartCutoffSection_apply_of_mem hc hcF _ _ (c.map_target hzt), c.right_inv hzt,
        hχ z hz, one_smul, ← tF.symmL_apply (R := ℂ) (hcF (c.map_target hzt)),
        tF.continuousLinearMapAt_symmL (hcF (c.map_target hzt))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [ha]
  by_cases hy : y ∈ c.target
  · rw [OpenPartialHomeomorph.sectionChartQuantization_apply_of_mem _ _ _ _ _ _ _ _ _
      (c.map_target hy), c.right_inv hy, tF.continuousLinearMapAt_symmL (hcF (c.map_target hy)),
      smul_smul, hv]
    by_cases hyφ : y ∈ tsupport φ₁
    · rw [hΘ y hyφ, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hyφ, mul_zero]
  · have hΘy : Θ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (Θ.tsupport_subset h)
    have hφy : φ₁ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (φ₁.tsupport_subset h)
    simp [hΘy, hφy]

/-- **Locally equal quantizations have equal symbols.** If `Op(a) u (y) = φ(y) Op(a₀) (ψ u) (y)`
for all Schwartz `u`, where `φ(y) = 1`, `ψ = 1` within distance `r` of `y`, and `Op(a₀)` has kernel
supported within distance `r` of the diagonal, then `a(y, ·) = a₀(y, ·)`. -/
private theorem coefficient_eq_of_quantizeSchwartzValue_eq_smul {V' : Type*}
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [CompleteSpace V'] {a a₀ : Symbol n V' V' m}
    {r : ℝ} (ha₀ : a₀.HasNearDiagonalKernel r) {Ω : Opens (CoordinateSpace n)} {ψ : 𝓓(Ω, ℝ)}
    {φ : CoordinateSpace n → ℝ} {y : CoordinateSpace n} (hφ : φ y = 1)
    (hψ : ∀ z ∈ Metric.ball y r, ψ z = 1)
    (h : ∀ u v : 𝓢(CoordinateSpace n, V'), (∀ z, v z = ψ z • u z) →
      quantizeSchwartzValue a.coefficient u y = φ y • quantizeSchwartzValue a₀.coefficient v y)
    (η : CoordinateSpace n) : a.coefficient (y, η) = a₀.coefficient (y, η) := by
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice y
  obtain ⟨C₀, -, hC₀⟩ := a₀.exists_bound_coefficient_slice y
  refine eq_of_forall_quantizeSchwartzValue_eq (a.continuous_coefficient_slice y)
    (a₀.continuous_coefficient_slice y) hC hC₀ (fun u _ ↦ ?_) η
  set v := (ψ.smulSchwartzMap u).hasCompactSupport.toSchwartzMap (ψ.smulSchwartzMap u).contDiff
  rw [h u v fun z ↦ by simp [v, TestFunction.smulSchwartzMap_apply], hφ, one_smul]
  -- `u - v` vanishes within distance `r` of `y`, where `Op(a₀)` does not see it.
  have h0 : quantizeSchwartzValue a₀.coefficient (u - v) y = 0 :=
    Symbol.hasNearDiagonalKernel_iff.1 ha₀ _ y fun z hz ↦ by
      simp [v, TestFunction.smulSchwartzMap_apply, hψ z hz]
  have hadd := quantizeSchwartzValue_add_right
    (a₀.continuous_coefficient_slice y).aestronglyMeasurable hC₀ (u - v) v
  rw [sub_add_cancel, h0, zero_add] at hadd
  exact hadd.symm

/-- **The adjoint of a localized adjoint.** If `Op(a') = φ₁ Op(cE*) ψ₁` on test functions, then on
distributions the adjoint `b` of `a'` acts by `Op(b) U = ψ₁ Op(cE) (φ₁ U)`. -/
private theorem quantizeDistribution_properAdjoint_eq_smulLeftCLM {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [FiniteDimensional ℂ X]
    {a' cE : ClassicalSymbol n X X 0} {R ε r : ℝ} (ha' : a'.toSymbol.HasNearDiagonalKernel R)
    (hb : (a'.properAdjoint ha').toSymbol.HasNearDiagonalKernel (R + 1))
    (hcE : cE.toSymbol.HasNearDiagonalKernel ε) (hεr : ε < r)
    (hcE' : (cE.properAdjoint hcE).toSymbol.HasNearDiagonalKernel r)
    {φ₁ ψ₁ : CoordinateSpace n → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (htest : ∀ g, Symbol.quantizeTestFunctionCLM ha' g = TestFunction.smulLeftCLM hφ₁
      (Symbol.quantizeTestFunctionCLM hcE' (TestFunction.smulLeftCLM hψ₁ g)))
    (U : 𝓓'((⊤ : Opens (CoordinateSpace n)), X)) :
    Symbol.quantizeDistribution hb U = Distribution.smulLeftCLM hψ₁
      (Symbol.quantizeDistribution hcE (Distribution.smulLeftCLM hφ₁ U)) := by
  -- `Op(b)` and `Op(cE)` are the formal adjoints of `Op(a')` and `Op(cE*)`.
  have hadj : Symbol.adjointTestFunctionCLM hb = Symbol.quantizeTestFunctionCLM ha' := by
    rw [← Symbol.quantizeTestFunctionCLM_properAdjoint hb (lt_add_one _)]
    refine ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun y ↦ ?_
    simp only [Symbol.quantizeTestFunctionCLM_apply, ClassicalSymbol.toSymbol_properAdjoint]
    rw [Symbol.properAdjoint_properAdjoint ha' (lt_add_one R)]
  have hadjE : Symbol.adjointTestFunctionCLM hcE = Symbol.quantizeTestFunctionCLM hcE' := by
    rw [← Symbol.quantizeTestFunctionCLM_properAdjoint hcE hεr]
    refine ContinuousLinearMap.ext fun φ ↦ TestFunction.ext fun y ↦ ?_
    simp only [Symbol.quantizeTestFunctionCLM_apply, ClassicalSymbol.toSymbol_properAdjoint]
  ext1 φ
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [Symbol.inner_quantizeDistribution_apply, hadj, htest, Distribution.smulLeftCLM_apply,
    Symbol.inner_quantizeDistribution_apply, hadjE, Distribution.innerPairing_smulLeftCLM]
  congr 3
  refine TestFunction.ext fun y ↦ ?_
  simp [TestFunction.smulLeftCLM_apply, smul_smul]

/-- **The transpose of a chart quantization only sees `T` over its output.** If `ρ = 1` on the
image `c⁻¹(supp φ₁)` of the output cutoff, then `T ∘ Q = (ρ T) ∘ Q` for the chart quantization `Q`
of `a₀` localized by `φ₁` and `ψ₁`. -/
private theorem sectionPseudodifferentialDualCLM_sectionChartQuantization_smulLeftDualCLM
    [SigmaCompactSpace M] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF]
    {φ₁ ψ₁ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hφ₁ : c.symm '' tsupport φ₁ ⊆ tF.baseSet)
    (hψ₁ : c.symm '' tsupport ψ₁ ⊆ tF.baseSet) {a₀ : ClassicalSymbol n W W m}
    (hQ : c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ a₀ ∈
      sectionClassicalPseudodifferentialOperators m)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ y ∈ tsupport φ₁, ρ (c.symm y) = 1)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    sectionPseudodifferentialDualCLM _ hQ T =
      sectionPseudodifferentialDualCLM _ hQ (smulLeftDualCLM ρ T) := by
  ext s
  rw [sectionPseudodifferentialDualCLM_apply, sectionPseudodifferentialDualCLM_apply,
    smulLeftDualCLM_apply]
  congr 1
  ext p
  rw [smulLeftCLM_apply, sectionPseudodifferentialCLM_apply]
  by_cases hp : p ∈ c.symm '' tsupport φ₁
  · obtain ⟨y, hy, rfl⟩ := hp
    rw [hρ y hy, one_smul]
  · rw [ContMDiffSection.eq_zero_of_notMem_tsupport _ fun h ↦ hp
      (OpenPartialHomeomorph.tsupport_sectionChartQuantization_subset _ _ _ _ _ _ _ _ _ h),
      smul_zero]

/-- **The transpose of a chart quantization lives over its input.** The transpose `T ∘ Q` of the
chart quantization `Q` of `a₀` localized by `φ₁` and `ψ₁` vanishes off `c⁻¹(supp ψ₁)`. -/
private theorem notMem_dsupport_sectionPseudodifferentialDualCLM_sectionChartQuantization
    [SigmaCompactSpace M] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF]
    {φ₁ ψ₁ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hφ₁ : c.symm '' tsupport φ₁ ⊆ tF.baseSet)
    (hψ₁ : c.symm '' tsupport ψ₁ ⊆ tF.baseSet) {a₀ : ClassicalSymbol n W W m}
    (hQ : c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ a₀ ∈
      sectionClassicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) {y : M}
    (hy : y ∉ c.symm '' tsupport ψ₁) :
    y ∉ dsupport (sectionPseudodifferentialDualCLM _ hQ T) := by
  refine notMem_dsupport_iff.2 ⟨(c.symm '' tsupport ψ₁)ᶜ,
    (c.isCompact_symm_image_tsupport ψ₁).isClosed.isOpen_compl, hy,
    isVanishingOn_iff.2 fun s hs ↦ ?_⟩
  -- A test vanishing over `c⁻¹(supp ψ₁)` is sent to `0`.
  have hQs : sectionPseudodifferentialCLM _ hQ s = 0 := by
    ext p
    rw [sectionPseudodifferentialCLM_apply, OpenPartialHomeomorph.sectionChartQuantization_eq_zero
      _ _ _ _ _ _ _ _ fun q hq ↦ ?_]
    · rfl
    -- The section of the bundle test `s` has the values of `s`.
    have hval : ((ofCompactlySupported _ W F).symm s).val q = s q := by
      conv_rhs => rw [← (ofCompactlySupported _ W F).apply_symm_apply s]
      rfl
    rw [hval]
    by_contra hsq
    exact hs (subset_closure hsq) hq
  rw [sectionPseudodifferentialDualCLM_apply, hQs, map_zero]

omit [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **The test operator is not characteristic where `a₀` is elliptic.** Let `a` be the chart
symbol, for cutoffs `Θ` and `χ` equal to `1` on the supports of `φ₁` and `ψ₁`, of the chart
quantization `Q` of `a₀` localized by `φ₁` and `ψ₁`, where `φ₁ = 1` within distance `r` of `c x`,
`ψ₁ = 1` within distance `2 r`, and `Op(a₀)` has kernel supported within distance `r` of the
diagonal. Then near `c x` the symbol `a` is `a₀`, so a covector at `x` reading in the chart as `η`
is not characteristic for `Q` when the principal symbol of `a₀` is invertible at `(c x, η)`. -/
private theorem mk_notMem_sectionClassicalCharacteristicSet_sectionChartQuantization
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {φ₁ ψ₁ Θ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hφ₁ : c.symm '' tsupport φ₁ ⊆ tF.baseSet)
    (hψ₁ : c.symm '' tsupport ψ₁ ⊆ tF.baseSet) {a₀ a : ClassicalSymbol n W W m}
    (hQ : c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ a₀ ∈
      sectionClassicalPseudodifferentialOperators m)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, W)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        Θ y • tF.continuousLinearMapAt ℂ (c.symm y)
          (c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ a₀
            (tF.chartCutoffSection hc hcF χ u) (c.symm y)))
    (hΘ : ∀ y ∈ tsupport φ₁, Θ y = 1) (hχ : ∀ y ∈ tsupport ψ₁, χ y = 1) {r : ℝ} (hr : 0 < r)
    (ha₀ : a₀.toSymbol.HasNearDiagonalKernel r) {x : M} (hx : x ∈ c.source)
    (hφ₁1 : ∀ y ∈ Metric.ball (c x) r, φ₁ y = 1)
    (hψ₁1 : ∀ y ∈ Metric.ball (c x) (2 * r), ψ₁ y = 1) {η : CoordinateSpace n}
    (hη : η ≠ 0 → (a₀.principal.coefficient (c x, η)).IsInvertible) :
    TotalSpace.mk x ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x)) ∉
      sectionClassicalCharacteristicSet m
        (c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ a₀) := by
  have hKC := quantizeSchwartzValue_eq_smul_of_sectionChartQuantization hc hcF hφ₁ hψ₁ ha hΘ hχ
  -- `a = a₀` near `c x`: there `φ₁ = 1`, and `ψ₁ = 1` within distance `r` of the position.
  have haa₀ : ∀ᶠ y in 𝓝 (c x), ∀ η, a.toSymbol.coefficient (y, η) =
      a₀.toSymbol.coefficient (y, η) := by
    filter_upwards [Metric.ball_mem_nhds (c x) hr] with y hy η
    refine coefficient_eq_of_quantizeSchwartzValue_eq_smul ha₀ (ψ := ψ₁) (hφ₁1 y hy)
      (fun z hz ↦ hψ₁1 z ?_) (fun u v huv ↦ hKC u v huv y) η
    rw [Metric.mem_ball] at hy hz ⊢
    linarith [dist_triangle z y (c x)]
  have hcx : c x ∈ Metric.ball (c x) r := Metric.mem_ball_self hr
  have hφx : c x ∈ tsupport φ₁ := subset_tsupport _ (show φ₁ (c x) ≠ 0 by
    rw [hφ₁1 _ hcx]; exact one_ne_zero)
  have hψx : c x ∈ tsupport ψ₁ := subset_tsupport _ (show ψ₁ (c x) ≠ 0 by
    rw [hψ₁1 _ (Metric.ball_subset_ball (by linarith) hcx)]; exact one_ne_zero)
  have hΘχ : Θ (c x) * χ (c x) ≠ 0 := by
    rw [hΘ _ hφx, hχ _ hψx, one_mul]
    exact one_ne_zero
  rw [mk_mem_sectionClassicalCharacteristicSet_iff_mem_characteristicSet hQ hcF ha hx hΘχ,
    Symbol.mem_characteristicSet_congr haa₀, ClassicalSymbol.mem_characteristicSet_toSymbol_iff,
    not_and, not_not]
  exact hη

/-- **The transpose of the test operator is smooth.** Let `a` be the chart symbol of the chart
quantization `Q` for an output cutoff `Θ`, equal to `1` over the support of `ρ`, and an input
cutoff `χ`, equal to `1` on an open set `B` containing the support of `ψ₁`, let `b` be the adjoint
of `a` read in `W'`, and `U` the reading of `ρ T` in the chart. If `Op(b) U` is smooth, then so is
the transpose `(ρ T) ∘ Q`. -/
private theorem waveFrontSet_sectionPseudodifferentialDualCLM_sectionChartQuantization_eq_empty
    [SigmaCompactSpace M] {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    [CompleteSpace W'] [FiniteDimensional ℂ W'] (eW : W ≃L[ℂ] W')
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {φ₁ ψ₁ Θ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hφ₁ : c.symm '' tsupport φ₁ ⊆ tF.baseSet)
    (hψ₁ : c.symm '' tsupport ψ₁ ⊆ tF.baseSet) {a₀ a : ClassicalSymbol n W W m}
    (hQ : c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ a₀ ∈
      sectionClassicalPseudodifferentialOperators m)
    (ha : ∀ (u : 𝓢(CoordinateSpace n, W)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        Θ y • tF.continuousLinearMapAt ℂ (c.symm y)
          (c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ a₀
            (tF.chartCutoffSection hc hcF χ u) (c.symm y)))
    (hΘs : tsupport Θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρs : tsupport ρ ⊆ c.source)
    (hΘ1 : ∀ p ∈ tsupport ρ, Θ (c p) = 1) (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ)
    {B : Opens (CoordinateSpace n)} (hBt : B ≤ ⟨c.target, c.open_target⟩)
    (hB1 : ∀ y ∈ B, χ y = 1) (hψB : tsupport ψ₁ ⊆ B) {Φ : (W →L[ℂ] W) →L[ℝ] (W' →L[ℂ] W')}
    (hΦ : ∀ A, Φ A = (eW : W →L[ℂ] W') ∘L A ∘L (eW.symm : W' →L[ℂ] W)) {R : ℝ}
    (ha' : (a.map Φ).toSymbol.HasNearDiagonalKernel R)
    (hb : ((a.map Φ).properAdjoint ha').toSymbol.HasNearDiagonalKernel (R + 1))
    {U : 𝓓'((⊤ : Opens (CoordinateSpace n)), W')}
    (hU : ∀ g, re (U.innerPairing g) = smulLeftDualCLM ρ T (tF.chartTestCLM c
      (contMDiffOn_of_mem_maximalAtlas hc) hcF (TestFunction.cutoffCLM Θ.contDiff hΘs
        (TestFunction.postcompCLM ((eW.symm : W' →L[ℂ] W).restrictScalars ℝ) g))))
    (hWF : (Symbol.quantizeDistribution hb U).vectorWaveFrontSet = ∅) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM _ hQ
      (smulLeftDualCLM ρ T)) = ∅ := by
  have hcd := contMDiffOn_of_mem_maximalAtlas hc
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas hc
  refine eq_empty_iff_forall_notMem.2 fun ⟨y, ζ⟩ hp ↦ (mem_waveFrontSet_iff.1 hp).2 ?_
  by_cases hy : y ∈ c.symm '' tsupport ψ₁
  · -- Over the support of `ψ₁` the chart components of `(ρ T) ∘ Q` are real parts of the
    -- components of `Op(b) U`.
    obtain ⟨z, hz, rfl⟩ := hy
    have hzt : z ∈ c.target := ψ₁.tsupport_subset hz
    have hζ' := (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs
      (c.map_target hzt)).not.2 (mem_waveFrontSet_iff.1 hp).1
    refine (isMicrolocallySmoothAt_iff _ hcd hcs hcF (c.map_target hzt) ζ).2 fun v₀ ↦ ?_
    rw [c.right_inv hzt] at hζ' ⊢
    rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff hBt (hψB hz),
      ← eW.symm_apply_apply v₀, ← restrictCLM_re_inner_quantizeDistribution_eq hQ hcF ha hΘs hρs
        hΘ1 T hBt hB1 hΦ ha' hb hU (eW v₀),
      Distribution.isMicrolocallySmoothAt_restrictCLM_iff le_top (hψB hz)]
    have hsm (η : CoordinateSpace n) (hη : η ≠ 0) : (Distribution.mapCLM
        ((innerSL ℂ (eW v₀)).restrictScalars ℝ) (Symbol.quantizeDistribution hb U)
        ).IsMicrolocallySmoothAt z η :=
      Distribution.isMicrolocallySmoothAt_of_notMem_waveFrontSet trivial hη fun h ↦
        notMem_empty _ (hWF ▸ Distribution.waveFrontSet_mapCLM_subset_vectorWaveFrontSet _ _ h)
    exact (hsm _ hζ').re (hsm _ (neg_ne_zero.2 hζ'))
  · -- Elsewhere `(ρ T) ∘ Q` vanishes.
    exact isMicrolocallySmoothAt_of_notMem_dsupport
      (notMem_dsupport_sectionPseudodifferentialDualCLM_sectionChartQuantization hc hφ₁ hψ₁ hQ
        _ hy) ζ

end TestOperator

/-- **Elliptic test operators detect regular covectors of functionals on bundle tests.** Let `T` be
a real functional on the bundle tests of `F`, for instance a distributional section of a bundle,
and `ξ` a nonzero covector at `x` outside the wave front set of `T`. Some classical
pseudodifferential operator `Q : Γ(F) → Γ(F)` of order `0`, characteristic neither at `ξ` nor at
`-ξ`, makes the transpose `T ∘ Q` smooth. -/
theorem exists_notMem_sectionClassicalCharacteristicSet_and_waveFrontSet_eq_empty
    [SigmaCompactSpace M] {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hT : TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T) :
    ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q ∧
      TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 Q ∧
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  -- Step 1. A chart `c` at `x` over which `F` is trivial, a cutoff `ρ` with compact support in the
  -- chart source, equal to `1` on an open neighbourhood `O` of `x`, and `ρ T` read in the chart as
  -- a `W'`-valued distribution `U` through a cutoff `Θ` equal to `1` over the support of `ρ`.
  obtain ⟨c, hc, hxc, hcF, -⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ W F W F x
  have hcd := contMDiffOn_of_mem_maximalAtlas hc
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas hc
  obtain ⟨ρ, hρc, hρs, -, hx1, -⟩ := exists_smulLeftDualCLM_eq_sub c.open_source hxc T
  set O := (tsupport ⇑(1 - ρ))ᶜ
  have hρO (p : M) (hp : p ∈ O) : ρ p = 1 := by
    have h := image_eq_zero_of_notMem_tsupport hp
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at h
    exact h.symm
  obtain ⟨Θ, hΘ1⟩ := c.exists_testFunction_forall_mem_eq_one hρc hρs
  have hΘs : tsupport Θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target :=
    inter_subset_left.trans Θ.tsupport_subset
  let eW : W ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨U, hU, hUg⟩ := exists_re_inner_eq_and_re_innerPairing_eq eW hcd hcF Θ.contDiff hΘs
    (smulLeftDualCLM ρ T)
  -- Step 2. `U` is smooth at the readings `±η₀` of `±ξ`, hence on `U₀ × Γ` for a neighbourhood
  -- `U₀` of `c x` and an open cone `Γ` containing the nonzero points of the line `ℝ η₀`.
  set η₀ := (toDual ℝ (CoordinateSpace n)).symm
    (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))
  have hη₀ : η₀ ≠ 0 :=
    (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs hxc).not.2 hξ
  have hTζ (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (hζ : TotalSpace.mk x ζ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T) (hζ0 : ζ ≠ 0) :
      (c x, (toDual ℝ (CoordinateSpace n)).symm
        (ζ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) ∉
          U.vectorWaveFrontSet :=
    notMem_vectorWaveFrontSet_of_isMicrolocallySmoothAt eW hcd hcs hcF Θ.contDiff hΘs hU hxc
      ((not_not.1 fun h ↦ hζ (mem_waveFrontSet_iff.2 ⟨hζ0, h⟩)).smulLeftDualCLM ρ)
  have hUm : (c x, -η₀) ∉ U.vectorWaveFrontSet := by
    convert hTζ (-ξ) (mk_neg_mem_waveFrontSet_iff.not.2 hT) (neg_ne_zero.2 hξ) using 2
    rw [← map_neg]
    congr 1
  obtain ⟨U₀, Γ, hU₀, hxU₀, hΓ, hΓc, hFΓ, hU₀Γ⟩ :=
    exists_isOpen_cone_forall_notMem_vectorWaveFrontSet_span hη₀ (hTζ ξ hT hξ) hUm
  -- Step 3. A radius `r` with the ball of radius `4 r` about `c x` in the chart target over `O`,
  -- and a properly supported test symbol `cE` of order `0`, the identity over `(c x, ±η₀)` and
  -- making `Op(cE) S` smooth for every `S` smooth where `U` is. Its adjoint read back in `W` is
  -- `a₀`, whose kernel is supported within distance `r` of the diagonal.
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' O) :=
    c.isOpen_inter_preimage_symm (_root_.isClosed_tsupport _).isOpen_compl
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO (c x) ⟨c.map_source hxc, by
    simpa [c.left_inv hxc, O] using hx1⟩
  obtain ⟨r, hr, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ 4 * r = δ := ⟨δ / 4, by positivity, by ring⟩
  obtain ⟨cE, hcE, hcE1, hcET⟩ :=
    Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_eq_empty
      (V := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) isCompact_singleton hU₀
      (singleton_subset_iff.2 hxU₀) (Submodule.isClosed_of_finiteDimensional _)
      (fun t _ η hη ↦ Submodule.smul_mem _ t hη) hΓ hΓc hFΓ (half_pos hr)
  let Ψ := (eW.symm.arrowCongr eW.symm).toContinuousLinearMap.restrictScalars ℝ
  have hΨ (A : EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) :
      Ψ A = (eW.symm : _ →L[ℂ] W) ∘L A ∘L (eW : W →L[ℂ] _) := by
    ext; simp [Ψ]
  set a₀ := (cE.properAdjoint hcE).map Ψ
  have hcE' : (cE.properAdjoint hcE).toSymbol.HasNearDiagonalKernel r :=
    (ClassicalSymbol.toSymbol_properAdjoint _ hcE).symm ▸ hcE.properAdjoint (half_lt_self hr)
  have ha₀ : a₀.toSymbol.HasNearDiagonalKernel r :=
    (ClassicalSymbol.toSymbol_map Ψ _).symm ▸ hcE'.map _ _ hΨ
  -- Step 4. Cutoffs `φ₁ = 1` near the closed ball of radius `r` about `c x` and `ψ₁ = 1` near that
  -- of radius `2 r`, both supported in the ball of radius `δ`, `χ = 1` on an open set `B`
  -- containing the support of `ψ₁`, the test operator `Q`, the chart quantization of `a₀`
  -- localized by `φ₁` and `ψ₁`, and its chart symbol `a` for the output cutoff `Θ` and the input
  -- cutoff `χ`.
  obtain ⟨φ₁, -, hφ₁1, hφ₁δ⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) (isCompact_closedBall (c x) r) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith)) fun y hy ↦ (hδO hy).1
  obtain ⟨ψ₁, -, hψ₁1, -⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) (isCompact_closedBall (c x) (2 * r)) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by linarith)) fun y hy ↦ (hδO hy).1
  obtain ⟨χ, hχ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) ψ₁.hasCompactSupport.isCompact ψ₁.tsupport_subset
  obtain ⟨B₀, hB₀, hψB₀, hB₀1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  set B : Opens (CoordinateSpace n) := ⟨B₀ ∩ c.target, hB₀.inter c.open_target⟩
  have hBt : B ≤ ⟨c.target, c.open_target⟩ := fun _ hy ↦ hy.2
  have hB1 (y : CoordinateSpace n) (hy : y ∈ B) : χ y = 1 := hB₀1 hy.1
  set tF := trivializationAt W F x
  have hφ₁F : c.symm '' tsupport φ₁ ⊆ tF.baseSet :=
    (c.symm_image_tsupport_subset_source φ₁).trans hcF
  have hψ₁F : c.symm '' tsupport ψ₁ ⊆ tF.baseSet :=
    (c.symm_image_tsupport_subset_source ψ₁).trans hcF
  set Q := c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁F hψ₁F a₀
  have hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0 :=
    c.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators hc tF tF φ₁ ψ₁ hφ₁F
      hψ₁F a₀
  obtain ⟨a, ha⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection hc tF hcF hQ tF hcF Θ χ
  obtain ⟨R, hR⟩ :=
    exists_hasNearDiagonalKernel_of_quantizeSchwartzValue_eq_apply_chartCutoffSection hc tF hcF tF
      ha
  -- Step 5. `Q` is characteristic neither at `ξ` nor at `-ξ`: their readings `±η₀` lie on the
  -- line `ℝ η₀`, where the principal symbol of `a₀`, the adjoint of that of `cE`, is the identity.
  have hΘφ₁ (y : CoordinateSpace n) (hy : y ∈ tsupport φ₁) : Θ y = 1 := by
    have h1 := hΘ1 (c.symm y) (subset_tsupport _ (show ρ (c.symm y) ≠ 0 by
      rw [hρO _ (hδO (hφ₁δ hy)).2]; exact one_ne_zero))
    rwa [c.right_inv (hδO (hφ₁δ hy)).1] at h1
  have hχψ₁ (y : CoordinateSpace n) (hy : y ∈ tsupport ψ₁) : χ y = 1 :=
    hB1 y ⟨hψB₀ hy, ψ₁.tsupport_subset hy⟩
  have hQη (η : CoordinateSpace n) (hη : η ∈ ((ℝ ∙ η₀ : Submodule ℝ (CoordinateSpace n)) :
      Set (CoordinateSpace n))) : TotalSpace.mk x ((innerSL ℝ η).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x)) ∉ sectionClassicalCharacteristicSet 0 Q := by
    refine mk_notMem_sectionClassicalCharacteristicSet_sectionChartQuantization hc hcF hφ₁F hψ₁F
      hQ ha hΘφ₁ hχψ₁ hr ha₀ hxc
      (fun y hy ↦ hφ₁1.self_of_nhdsSet y (Metric.ball_subset_closedBall hy))
      (fun y hy ↦ hψ₁1.self_of_nhdsSet y (Metric.ball_subset_closedBall hy)) fun hη0 ↦ ?_
    rw [ClassicalSymbol.principal_map, HomogeneousSymbol.coefficient_map, hΨ,
      ClassicalSymbol.principal_properAdjoint, HomogeneousSymbol.coefficient_adjoint,
      hcE1 (c x) rfl η hη hη0]
    simpa using ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))))
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  have hξη : (innerSL ℝ η₀).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x) = ξ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_symm_apply, η₀]
    exact congrArg ξ (c.mfderiv_symm_apply_mfderiv_apply hxc
      (mdifferentiableAt_of_mem_maximalAtlas hc₁ hxc)
      (mdifferentiableAt_symm_of_mem_maximalAtlas hc₁ (c.map_source hxc)) v)
  refine ⟨Q, hQ, hξη ▸ hQη η₀ (Submodule.mem_span_singleton_self η₀), ?_, ?_⟩
  · have h := hQη (-η₀) (Submodule.neg_mem _ (Submodule.mem_span_singleton_self η₀))
    rwa [map_neg, ContinuousLinearMap.neg_comp, hξη] at h
  -- Step 7. `T ∘ Q = (ρ T) ∘ Q`, and the adjoint `b` of `a` read in `W'` quantizes `U` to
  -- `ψ₁ Op(cE) (φ₁ U)`, which is smooth.
  rw [sectionPseudodifferentialDualCLM_sectionChartQuantization_smulLeftDualCLM hc hφ₁F hψ₁F hQ
    (fun y hy ↦ hρO _ (hδO (hφ₁δ hy)).2) T]
  let Φ := (eW.arrowCongr eW).toContinuousLinearMap.restrictScalars ℝ
  have hΦ (A : W →L[ℂ] W) : Φ A = (eW : W →L[ℂ] _) ∘L A ∘L (eW.symm : _ →L[ℂ] W) := by
    ext; simp [Φ]
  have ha' : (a.map Φ).toSymbol.HasNearDiagonalKernel R :=
    (ClassicalSymbol.toSymbol_map Φ a).symm ▸ hR.map _ _ hΦ
  have hb : ((a.map Φ).properAdjoint ha').toSymbol.HasNearDiagonalKernel (R + 1) :=
    (ClassicalSymbol.toSymbol_properAdjoint _ ha').symm ▸ ha'.properAdjoint (lt_add_one R)
  have htest
      (g : 𝓓((⊤ : Opens (CoordinateSpace n)), EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))) :
      Symbol.quantizeTestFunctionCLM ha' g = TestFunction.smulLeftCLM φ₁.contDiff
        (Symbol.quantizeTestFunctionCLM hcE' (TestFunction.smulLeftCLM ψ₁.contDiff g)) := by
    refine TestFunction.ext fun y ↦ ?_
    set g₁ := TestFunction.smulLeftCLM ψ₁.contDiff g
    rw [Symbol.quantizeTestFunctionCLM_apply, TestFunction.smulLeftCLM_apply,
      Symbol.quantizeTestFunctionCLM_apply, ClassicalSymbol.toSymbol_map,
      Symbol.coefficient_map_eq_comp_comp _ _ hΦ, Symbol.quantizeSchwartzValue_comp_comp,
      quantizeSchwartzValue_eq_smul_of_sectionChartQuantization hc hcF hφ₁F hψ₁F ha hΘφ₁ hχψ₁ _
        ((g₁.hasCompactSupport.toSchwartzMap g₁.contDiff).postcompCLM (eW.symm : _ →L[ℂ] W))
        fun z ↦ by simp [g₁, TestFunction.smulLeftCLM_apply],
      ContinuousLinearMap.map_smul_of_tower, ClassicalSymbol.toSymbol_map,
      Symbol.coefficient_map_eq_comp_comp _ _ hΨ, Symbol.quantizeSchwartzValue_comp_comp]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    congr 2
    refine SchwartzMap.ext fun z ↦ ?_
    simp
  have hWF : (Symbol.quantizeDistribution hb U).vectorWaveFrontSet = ∅ := by
    rw [quantizeDistribution_properAdjoint_eq_smulLeftCLM ha' hb hcE (half_lt_self hr) hcE'
      φ₁.contDiff ψ₁.contDiff htest U]
    refine eq_empty_of_subset_empty ((Distribution.vectorWaveFrontSet_smulLeftCLM_subset _ _).trans
      (inter_subset_left.trans (hcET _ fun y hy η hη h ↦ ?_).subset))
    exact hU₀Γ y hy η hη (Distribution.vectorWaveFrontSet_smulLeftCLM_subset _ _ h).1
  -- Step 8. So the transpose of `ρ T` is smooth.
  exact waveFrontSet_sectionPseudodifferentialDualCLM_sectionChartQuantization_eq_empty eW hc hcF
    hφ₁F hψ₁F hQ ha hΘs hρs hΘ1 T hBt hB1 (fun y hy ↦ ⟨hψB₀ hy, ψ₁.tsupport_subset hy⟩) hΦ ha'
    hb hUg hWF

/-- **The wave front set of a functional on bundle tests by elliptic test operators.** A nonzero
covector `ξ` at `x` lies outside the wave front set of a real functional `T` on the bundle tests of
`F` exactly when some classical pseudodifferential operator `Q : Γ(F) → Γ(F)` of order `0`,
characteristic neither at `ξ` nor at `-ξ`, makes the transpose `T ∘ Q` smooth. This identifies the
Fourier-decay definition of the wave front set with the definition by elliptic test operators. -/
theorem notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T ↔
      ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q ∧
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 Q ∧
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  refine ⟨exists_notMem_sectionClassicalCharacteristicSet_and_waveFrontSet_eq_empty hξ,
    fun ⟨Q, hQ, hQξ, hQξ', hWF⟩ hp ↦ (mem_waveFrontSet_iff.1 hp).2 ?_⟩
  refine IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM_of_notMem hQ hξ hQξ hQξ'
    (not_not.1 fun h ↦ ?_)
  have hmem := mem_waveFrontSet_iff.2 ⟨hξ, h⟩
  rw [hWF] at hmem
  exact hmem

end BundleTest

end TauCeti
