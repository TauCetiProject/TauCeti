/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CharacteristicSet
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Microlocality
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.Analysis.Pseudodifferential.ProperSupport.Adjoint
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart.Frequency
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexLinear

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

Conversely, **elliptic test operators detect the regular covectors** of `T`. If a covector `ξ` at
`x` lies outside `WF(T)`, some classical pseudodifferential operator `Q : Γ(F) → Γ(F)` of
order `0`, characteristic neither at `ξ` nor at `-ξ`, makes `T ∘ Q` smooth
(`TauCeti.BundleTest.exists_sectionPseudodifferentialDualCLM_of_notMem_waveFrontSet`).
With microlocal elliptic regularity this identifies the Fourier-decay definition of the wave front
set with the definition by elliptic test operators
(`TauCeti.BundleTest.notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM`): `ξ ∉ WF(T)`
exactly when such a `Q` exists.

The same holds for the `H^s` wave front set, with test operators of any real order `m`: if `ξ` lies
outside `WF_s(T)`, some classical pseudodifferential operator `Q : Γ(F) → Γ(F)` of order `m`,
characteristic neither at `ξ` nor at `-ξ`, makes `T ∘ Q` microlocally `H^{s - m}` at every covector
(`TauCeti.BundleTest.exists_sectionPseudodifferentialDualCLM_of_notMem_sobolevWaveFrontSet`), and
with microlocal Sobolev elliptic regularity `ξ ∉ WF_s(T)` exactly when such a `Q` exists
(`TauCeti.BundleTest.notMem_sobolevWaveFrontSet_iff_exists_sectionPseudodifferentialDualCLM`). For
`m = s` this is the classical description of `WF_s(T)` by operators of order `s` mapping `T` to a
functional that is microlocally `L²` everywhere.

The reflected characteristic set cannot be omitted. `T` is a real functional on complex sections,
so its wave front set is symmetric (`TauCeti.BundleTest.mk_neg_mem_waveFrontSet_iff`), while the
characteristic set of a pseudodifferential operator need not be. On the trivial line bundle over
the circle, the projection `P` onto the nonnegative Fourier modes is characteristic exactly at the
negative covectors. For a distribution `u` all of whose Fourier modes are positive, such as
`∑_{k > 0} e^{ikθ}`, the real functional `T s = Re ∫ u s` satisfies `T ∘ P = 0`, while `T` is
singular at the positive covectors over `θ = 0`, which are not characteristic. For differential
operators the principal symbol at `-ξ` is `(-1)ᵐ` times that at `ξ`, and the two characteristic
sets agree. For complex-valued functionals which are conjugate-linear or complex-linear, one of the
two sets suffices
(`TauCeti.BundleTest.waveFrontSet_subset_union_sectionClassicalCharacteristicSet_of_conjLinear`),
and the test operators only need to be noncharacteristic at one of `±ξ`
(`notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM_of_conjLinear`, in the same
namespace).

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
at `(c x, ±η₀)` and living in that region, has `WF(Op(cE) S)` inside it for every `S`
(`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_subset`).
`Q` is the chart quantization of its adjoint symbol `cE*`, localized by cutoffs `φ₁` and `ψ₁`
equal to `1` near `c x`. Near `c x` its chart symbol is `cE*`, so `Q` is characteristic at neither
`±ξ`; and the adjoint of its chart symbol quantizes `U` to `ψ₁ Op(cE) (φ₁ U)`, whose singularities
lie in that region among those of `U`, so it is smooth. Hence the chart components of `T ∘ Q` are
smooth over the support of `ψ₁`, outside which `T ∘ Q` vanishes. For the `H^s` wave front set the
argument is the same, since `Op(cE)` does not enlarge `H^s` wave front sets either; the chart
reading is shared through an invariant notion of microlocal regularity
(`Distribution.IsInvariantMicrolocalRegularity`). A test operator `Q₀` of order `0` gives one of
order `m`, `Q₀ ∘ Λ` for an elliptic `Λ : Γ(F) → Γ(F)` of order `m`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isSectionClassicalElliptic`):
`Λ` keeps the characteristic set of `Q₀`, and its transpose costs at most `m` orders of
microlocal regularity.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators between sections of vector bundles, their characteristic sets,
  and microlocal elliptic regularity).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (`WF(u) ⊆ WF(Pu) ∪ Char(P)`, and Proposition 7.3 and Corollary 7.4: the wave front set by elliptic
  test operators).
* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997,
  §11.1 (the `H^s` wave front set, and its definition by operators of order `s` mapping into
  `L²_loc`).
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
    simpa only [ClassicalSymbol.toSymbol_properAdjoint] using
      Symbol.adjointTestFunctionCLM_properAdjoint ha' (lt_add_one R)
  ext φ'
  set φ : 𝓓(⟨c.target, c.open_target⟩, ℝ) := TestFunction.monoCLM ℝ φ'
  have hχφ (y : CoordinateSpace n) (hy : y ∈ tsupport φ) : χ y = 1 :=
    hB1 y (φ'.tsupport_subset (by simpa [φ, hBt] using hy))
  set w := TestFunction.postcompCLM (𝕜 := ℝ) (ContinuousLinearMap.toSpanSingleton ℝ v)
    (TestFunction.monoCLM ℝ φ' : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ))
  -- `Op(b) U` paired with `φ v` is `U` paired with `Op(a') (φ v) = eW ∘ Op(a) (φ eV⁻¹ v)`.
  rw [Distribution.restrictCLM_apply, Distribution.restrictCLM_apply, Distribution.mapCLM_apply,
    Distribution.mapCLM_apply, chartComponent_apply, coe_algebraMap,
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
  -- `ξ` is `⟪η, ·⟫ ∘ dc_x` for its reading `η` in the chart.
  have hξη : (innerSL ℝ ((toDual ℝ (CoordinateSpace n)).symm
      (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x)))).comp
        (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x) = ξ :=
    c.toDual_toDual_symm_comp_mfderiv_symm_comp_mfderiv (contMDiffOn_of_mem_maximalAtlas hc)
      (contMDiffOn_symm_of_mem_maximalAtlas hc) hxc ξ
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
chart at `x` over which `E` and `F` are trivial, and `ρ` a smooth function with compact support in
the chart source not vanishing at `x`. Identify the model fibres with Euclidean spaces `V'` and `W'`
by complex-linear isomorphisms `eV` and `eW`. There are a `W'`-valued distribution `U` on `ℝⁿ`, a
symbol `b` with values in `W' →L[ℂ] V'` whose quantization has kernel supported near the diagonal,
and an open neighbourhood `B` of `c x` in the chart target such that:

* for every covector `ξ` at `x` which is not characteristic for `P`, read in the chart as `η`, the
  point `(c x, η)` is not characteristic for `b`;
* over `B`, the real part `Re ⟪v, Op(b) U⟫` of every component of `Op(b) U` is the chart component
  of the transpose of `ρ T` along `eV⁻¹ v`;
* over the chart target, the real part `Re ⟪w, U⟫` of every component of `U` is the chart component
  of `ρ T` along `eW⁻¹ w`.

The functional `T` is only assumed to be real-linear. -/
theorem exists_chartComponent_eq_re_inner [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρc : IsCompact (tsupport ρ))
    (hρ : tsupport ρ ⊆ c.source) {x : M} (hρx : ρ x ≠ 0)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    ∃ (eV : V ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)))
      (eW : W ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))
      (R : ℝ) (b : Symbol n (EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))
        (EuclideanSpace ℂ (Fin (Module.finrank ℂ V))) m) (hb : b.HasNearDiagonalKernel R)
      (U : 𝓓'((⊤ : Opens (CoordinateSpace n)), EuclideanSpace ℂ (Fin (Module.finrank ℂ W))))
      (B : Opens (CoordinateSpace n)), B ≤ ⟨c.target, c.open_target⟩ ∧ c x ∈ B ∧
      (∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ,
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m P →
        (c x, (toDual ℝ (CoordinateSpace n)).symm
          (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) ∉
            b.characteristicSet) ∧
      (∀ v, (Distribution.restrictCLM (Distribution.mapCLM (ofRealCLM ∘L reCLM)
          (Distribution.mapCLM ((innerSL ℂ v).restrictScalars ℝ)
            (Symbol.quantizeDistribution hb U))) : 𝓓'(B, ℂ)) =
        Distribution.restrictCLM (tE.chartComponent c (contMDiffOn_of_mem_maximalAtlas hc) hcE
          (sectionPseudodifferentialDualCLM P hP (smulLeftDualCLM ρ T)) (eV.symm v))) ∧
      ∀ w, (Distribution.restrictCLM (Distribution.mapCLM (ofRealCLM ∘L reCLM)
          (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U)) :
            𝓓'(⟨c.target, c.open_target⟩, ℂ)) =
        tF.chartComponent c (contMDiffOn_of_mem_maximalAtlas hc) hcF (smulLeftDualCLM ρ T)
          (eW.symm w) := by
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
  refine ⟨eV, eW, R + 1, _, hb, U, B, hBt, hyB,
    fun _ hξ ↦ notMem_characteristicSet_properAdjoint_map hP hcF ha hxc hΘχ hΦ ha' hξ,
    restrictCLM_re_inner_quantizeDistribution_eq hP hcF ha hΘs hρ hΘ1 T hBt hB1 hΦ ha' hb hUg,
    fun w ↦ ?_⟩
  rw [hU, restrictCLM_cutoffCLM_chartComponent_smulLeftDualCLM hcd hcF Θ.contDiff hΘs hΘ1]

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
  obtain ⟨eV, eW, R, b, hb, U, B, hBt, hyB, hbc, hY, hU⟩ :=
    exists_chartComponent_eq_re_inner hP hc hcE hcF hρc hρ hρx T
  -- Microlocal elliptic regularity for the real parts of the components of `U` and of `Op(b) U`,
  -- which are the chart components of `ρ T` and, near `c x`, of its transpose.
  have hreg := Symbol.isMicrolocallySmoothAt_re_inner_of_quantizeDistribution hb U
    ((OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs hxc).not.2 hξ)
    (hbc ξ hPξ) (c.toDual_symm_neg_comp_mfderiv_symm ξ ▸ hbc (-ξ) hPξ') fun v ↦ by
      rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff (Ω' := B) le_top hyB, hY v,
        Distribution.isMicrolocallySmoothAt_restrictCLM_iff hBt hyB]
      exact (isMicrolocallySmoothAt_iff _ hcd hcs hcE hxc ξ).1 h _
  refine (isMicrolocallySmoothAt_iff _ hcd hcs hcF hxc ξ).2 fun w ↦ ?_
  rw [← eW.symm_apply_apply w, ← hU, Distribution.isMicrolocallySmoothAt_restrictCLM_iff le_top
    (c.map_source hxc)]
  exact hreg _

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
  obtain ⟨eV, eW, R, b, hb, U, B, hBt, hyB, hbc, hY, hU⟩ :=
    exists_chartComponent_eq_re_inner hP hc hcE hcF hρc hρ hρx T
  -- Microlocal Sobolev elliptic regularity for the real parts of the components of `U` and of
  -- `Op(b) U`, which are the chart components of `ρ T` and, near `c x`, of its transpose.
  have hreg := Symbol.isMicrolocallySobolevAt_re_inner_of_quantizeDistribution hb U
    ((OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs hxc).not.2 hξ)
    (hbc ξ hPξ) (c.toDual_symm_neg_comp_mfderiv_symm ξ ▸ hbc (-ξ) hPξ') (s := s)
    fun v ↦ by
      rw [← Distribution.isMicrolocallySobolevAt_restrictCLM_iff (Ω' := B) le_top hyB, hY v,
        Distribution.isMicrolocallySobolevAt_restrictCLM_iff hBt hyB]
      exact (isMicrolocallySobolevAt_iff _ hcd hcs hcE hxc ξ).1 h _
  refine (isMicrolocallySobolevAt_iff _ hcd hcs hcF hxc ξ).2 fun w ↦ ?_
  rw [← eW.symm_apply_apply w, ← hU, Distribution.isMicrolocallySobolevAt_restrictCLM_iff le_top
    (c.map_source hxc)]
  exact hreg _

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

Read `T` in a chart `c` and frame as the `W'`-valued distribution `U`. If `T` is smooth (or
microlocally `H^s`) at `±ξ`, then so is `U` on a region `U₀ × Γ` around the readings `±η₀` of `±ξ`.
A Euclidean test symbol `cE` of order `0`, the identity at `(c x, ±η₀)`, has
`WF(Op(cE) S) ⊆ U₀ × Γ` for every `S`
(`TauCeti.Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_subset`).
The test operator `Q` is the chart quantization of the adjoint symbol `cE*`, localized by cutoffs
`φ₁` and `ψ₁`. Its transpose acts on `T` in the chart through `Op(b)`, for the adjoint `b` of its
chart symbol, and `Op(b) U = ψ₁ Op(cE) (φ₁ U)`, whose (`H^s`) singularities would lie in `U₀ × Γ`
among those of `U`: so it is smooth (or `H^s`). The construction is shared by the two cases,
through an invariant notion of microlocal regularity
(`Distribution.IsInvariantMicrolocalRegularity`) read in the chart. -/

section TestOperator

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

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **The conjugate chart symbol quantizes the localized symbol.** Let `Q` be the chart
quantization, localized by `φ₁` and `ψ₁`, of the conjugate `Ψ c` of a symbol `c` on `W'` by an
equivalence `eW : W ≃ W'`, and let `a` be its chart symbol for cutoffs `Θ` and `χ` equal to `1` on
the supports of `φ₁` and `ψ₁`. Then the conjugate `Φ a` of `a` back to `W'` acts on test functions
by `Op(Φ a) g = φ₁ Op(c) (ψ₁ g)`. -/
private theorem quantizeTestFunctionCLM_map_eq_smulLeftCLM {W' : Type*} [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] [CompleteSpace W'] (eW : W ≃L[ℂ] W')
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {φ₁ ψ₁ Θ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hφ₁ : c.symm '' tsupport φ₁ ⊆ tF.baseSet)
    (hψ₁ : c.symm '' tsupport ψ₁ ⊆ tF.baseSet) {cW : ClassicalSymbol n W' W' m}
    {Ψ : (W' →L[ℂ] W') →L[ℝ] (W →L[ℂ] W)}
    (hΨ : ∀ A, Ψ A = (eW.symm : W' →L[ℂ] W) ∘L A ∘L (eW : W →L[ℂ] W'))
    {a : ClassicalSymbol n W W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, W)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        Θ y • tF.continuousLinearMapAt ℂ (c.symm y)
          (c.sectionChartQuantization hc tF tF φ₁ ψ₁ hφ₁ hψ₁ (cW.map Ψ)
            (tF.chartCutoffSection hc hcF χ u) (c.symm y)))
    (hΘ : ∀ y ∈ tsupport φ₁, Θ y = 1) (hχ : ∀ y ∈ tsupport ψ₁, χ y = 1)
    {Φ : (W →L[ℂ] W) →L[ℝ] (W' →L[ℂ] W')}
    (hΦ : ∀ A, Φ A = (eW : W →L[ℂ] W') ∘L A ∘L (eW.symm : W' →L[ℂ] W)) {R r : ℝ}
    (ha' : (a.map Φ).toSymbol.HasNearDiagonalKernel R)
    (hcW : cW.toSymbol.HasNearDiagonalKernel r) (g : 𝓓((⊤ : Opens (CoordinateSpace n)), W')) :
    Symbol.quantizeTestFunctionCLM ha' g = TestFunction.smulLeftCLM _ _ _ ⇑φ₁
      (Symbol.quantizeTestFunctionCLM hcW (TestFunction.smulLeftCLM _ _ _ ⇑ψ₁ g)) := by
  refine TestFunction.ext fun y ↦ ?_
  set g₁ := TestFunction.smulLeftCLM _ _ _ ⇑ψ₁ g
  -- Conjugating back and forth by `eW` reduces this to the chart symbol computation, with input
  -- `ψ₁ g` read in `W`.
  rw [Symbol.quantizeTestFunctionCLM_apply, TestFunction.smulLeftCLM_apply_apply φ₁.contDiff,
    Symbol.quantizeTestFunctionCLM_apply, ClassicalSymbol.toSymbol_map,
    Symbol.coefficient_map_eq_comp_comp _ _ hΦ, Symbol.quantizeSchwartzValue_comp_comp,
    quantizeSchwartzValue_eq_smul_of_sectionChartQuantization hc hcF hφ₁ hψ₁ ha hΘ hχ _
      ((g₁.hasCompactSupport.toSchwartzMap g₁.contDiff).postcompCLM (eW.symm : _ →L[ℂ] W))
      fun z ↦ by simp [g₁, ψ₁.contDiff],
    ContinuousLinearMap.map_smul_of_tower, ClassicalSymbol.toSymbol_map,
    Symbol.coefficient_map_eq_comp_comp _ _ hΨ, Symbol.quantizeSchwartzValue_comp_comp]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  congr 2
  refine SchwartzMap.ext fun z ↦ ?_
  simp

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
    -- The section of the bundle test `s` has the values of `s`: the `CoeFun` instance of
    -- `BundleTest` is defined as the values of the underlying section.
    have hval : ((ofCompactlySupported _ W F).symm s).val q = s q := rfl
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
    refine Symbol.coefficient_eq_of_quantizeSchwartzValue_eq_smul ha₀ (ψ := ψ₁) (hφ₁1 y hy)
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

/-- **The transpose of the test operator in the chart.** Let `a` be the chart symbol of the chart
quantization `Q` for an output cutoff `Θ`, equal to `1` over the support of `ρ`, and an input
cutoff `χ`, equal to `1` on an open set `B` containing the support of `ψ₁`, let `b` be the adjoint
of `a` read in `W'`, and `U` the reading of `ρ T` in the chart. Let `P` be an invariant notion of
microlocal regularity. If the real parts of the components of `Op(b) U` satisfy `P` at every
nonzero covector, then the transpose `(ρ T) ∘ Q` satisfies `P` at every nonzero covector over
`c⁻¹(supp ψ₁)`. -/
private theorem isMicrolocallyAt_sectionPseudodifferentialDualCLM_sectionChartQuantization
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
    {P : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → CoordinateSpace n → Prop}
    (hP : Distribution.IsInvariantMicrolocalRegularity P)
    (hS : ∀ (v : W') (y η : CoordinateSpace n), η ≠ 0 → P ⊤ (Distribution.mapCLM
      (ofRealCLM ∘L reCLM) (Distribution.mapCLM ((innerSL ℂ v).restrictScalars ℝ)
        (Symbol.quantizeDistribution hb U))) y η)
    {y : M} (hy : y ∈ c.symm '' tsupport ψ₁)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    IsMicrolocallyAt P (sectionPseudodifferentialDualCLM _ hQ (smulLeftDualCLM ρ T)) y ζ := by
  have hcd := contMDiffOn_of_mem_maximalAtlas hc
  have hcs := contMDiffOn_symm_of_mem_maximalAtlas hc
  -- Over the support of `ψ₁` the chart components of `(ρ T) ∘ Q` are real parts of the components
  -- of `Op(b) U`.
  obtain ⟨z, hz, rfl⟩ := hy
  have hzt : z ∈ c.target := ψ₁.tsupport_subset hz
  have hζ' := (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs
    (c.map_target hzt)).not.2 hζ
  refine (isMicrolocallyAt_iff hP _ hcd hcs hcF (c.map_target hzt) ζ).2 fun v₀ ↦ ?_
  rw [c.right_inv hzt] at hζ' ⊢
  rw [← hP.restrictCLM_iff hBt (hψB hz), ← eW.symm_apply_apply v₀,
    ← restrictCLM_re_inner_quantizeDistribution_eq hQ hcF ha hΘs hρs hΘ1 T hBt hB1 hΦ ha' hb hU
      (eW v₀), hP.restrictCLM_iff le_top (hψB hz)]
  exact hS _ _ _ hζ'

/-- **A conjugate-linear functional as a vector-valued distribution in a chart.** Let `T'` be a
conjugate-linear functional and `U` the reading in the chart of the real part of `ρ T'`, through a
cutoff `θ` equal to `1` over the support of `ρ`. If `T'` satisfies an invariant notion of microlocal
regularity `P` at a covector at `x`, then every component of `U`, and not only its real part,
satisfies `P` at the reading of this covector. -/
private theorem isMicrolocallyAt_inner_of_re_eq {W' : Type*} [NormedAddCommGroup W']
    [InnerProductSpace ℂ W'] (eW : W ≃L[ℂ] W') {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target)
    {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF] (hcF : c.source ⊆ tF.baseSet)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ c.target)
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hθ1 : ∀ p ∈ tsupport ρ, θ (c p) = 1)
    {T' : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℂ} (hT' : ∀ s, T' (I • s) = -(I * T' s))
    {U : 𝓓'((⊤ : Opens (CoordinateSpace n)), W')}
    (hU : ∀ w, Distribution.mapCLM (ofRealCLM ∘L reCLM)
        (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U) =
      Distribution.cutoffCLM hθ hθs (tF.chartComponent c hc hcF
        (smulLeftDualCLM ρ (reCLM.postcompCompactConvergenceCLM _ T')) (eW.symm w)))
    {P : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n → CoordinateSpace n → Prop}
    (hP : Distribution.IsInvariantMicrolocalRegularity P) {x : M} (hx : x ∈ c.source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (h : IsMicrolocallyAt P T' x ζ) (w : W') :
    P ⊤ (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U) (c x)
      ((toDual ℝ (CoordinateSpace n)).symm
        (ζ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) := by
  -- `ρ T'` is conjugate-linear, so its chart components are determined by those of its real part.
  have hρT (s) : smulLeftDualCLM ρ T' (I • s) = -(I * smulLeftDualCLM ρ T' s) := by
    rw [smulLeftDualCLM_apply, smulLeftDualCLM_apply, smulLeftCLM_smul_of_normedAlgebra, hT']
  have hre : smulLeftDualCLM ρ (reCLM.postcompCompactConvergenceCLM _ T') =
      reCLM.postcompCompactConvergenceCLM _ (smulLeftDualCLM ρ T') := by
    ext s
    simp only [smulLeftDualCLM_apply,
      ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply]
  have hU' := restrictCLM_inner_eq_of_re_eq (B := ⟨c.target, c.open_target⟩) (S := U)
    eW.symm.toLinearMap hc hcF hρT (fun w ↦ by
      rw [hU w, restrictCLM_cutoffCLM_chartComponent_smulLeftDualCLM hc hcF hθ hθs hθ1, hre]
      ext φ
      simp) w
  rw [← hP.restrictCLM_iff (Ω' := ⟨c.target, c.open_target⟩) le_top (c.map_source hx), hU',
    hP.restrictCLM_iff le_rfl (c.map_source hx)]
  exact (isMicrolocallyAt_iff hP _ hc hcs hcF hx ζ).1 (h.smulLeftDualCLM hP ρ) _

/-- **The test operator of a covector.** Let `T` be a real functional on the bundle tests of `F`
and `ξ` a nonzero covector at `x`. After identifying the model fibre of `F` with a Euclidean space
`W'`, a `W'`-valued distribution `U` on `ℝⁿ` reads `T` near `x` in a chart, which reads `x` as `y₀`
and `±ξ` as `±η₀`: whenever `T` satisfies an invariant notion of microlocal regularity `P` at `ξ`
(respectively `-ξ`), the real parts of the components of `U` satisfy `P` at `(y₀, η₀)`
(respectively `(y₀, -η₀)`). If `T` is the real part of a conjugate-linear functional `T'` which
satisfies `P` at `ξ`, then the components of `U` themselves satisfy `P` at `(y₀, η₀)`.

For every open neighbourhood `U₀` of `y₀`, every open cone `Γ` and every closed cone `C` whose
nonzero elements lie in `Γ`, there are a classical pseudodifferential operator `Q : Γ(F) → Γ(F)` of
order `0`, not characteristic at `ξ` if `η₀ ∈ C` and not characteristic at `-ξ` if `-η₀ ∈ C`, and a
`W'`-valued distribution `S` with `WF(S) ⊆ (U₀ × Γ) ∩ WF(U)` and `WF_s(S) ⊆ WF_s(U)` for every
`s`, which reads `T ∘ Q`: whenever the real parts of the components of `S` satisfy `P` at every
nonzero covector, so does `T ∘ Q`. -/
theorem exists_sectionPseudodifferentialDualCLM_forall_isMicrolocallyAt [SigmaCompactSpace M]
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    ∃ (y₀ η₀ : CoordinateSpace n)
      (U : 𝓓'((⊤ : Opens (CoordinateSpace n)), EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))),
      η₀ ≠ 0 ∧
      (∀ (P : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
          CoordinateSpace n → Prop), Distribution.IsInvariantMicrolocalRegularity P → ∀ w,
        (IsMicrolocallyAt P T x ξ → P ⊤ (Distribution.mapCLM (ofRealCLM ∘L reCLM)
          (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U)) y₀ η₀) ∧
        (IsMicrolocallyAt P T x (-ξ) → P ⊤ (Distribution.mapCLM (ofRealCLM ∘L reCLM)
          (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U)) y₀ (-η₀)) ∧
        ∀ T' : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℂ,
          (∀ s, T' (I • s) = -(I * T' s)) → reCLM.postcompCompactConvergenceCLM _ T' = T →
          IsMicrolocallyAt P T' x ξ →
            P ⊤ (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U) y₀ η₀) ∧
      ∀ U₀ Γ C : Set (CoordinateSpace n), IsOpen U₀ → y₀ ∈ U₀ → IsOpen Γ →
        (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) → IsClosed C →
        (∀ t : ℝ, 0 < t → ∀ η ∈ C, t • η ∈ C) → (∀ η ∈ C, η ≠ 0 → η ∈ Γ) →
        ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
          (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
          (η₀ ∈ C → TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q) ∧
          (-η₀ ∈ C → TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 Q) ∧
          ∃ S : 𝓓'((⊤ : Opens (CoordinateSpace n)), EuclideanSpace ℂ (Fin (Module.finrank ℂ W))),
            S.vectorWaveFrontSet ⊆ (U₀ ×ˢ Γ) ∩ U.vectorWaveFrontSet ∧
            (∀ s, S.vectorSobolevWaveFrontSet s ⊆ U.vectorSobolevWaveFrontSet s) ∧
            ∀ (P : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
                CoordinateSpace n → Prop), Distribution.IsInvariantMicrolocalRegularity P →
              (∀ v (y η : CoordinateSpace n), η ≠ 0 → P ⊤ (Distribution.mapCLM
                (ofRealCLM ∘L reCLM) (Distribution.mapCLM ((innerSL ℂ v).restrictScalars ℝ) S))
                  y η) →
              ∀ y (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
                IsMicrolocallyAt P (sectionPseudodifferentialDualCLM Q hQ T) y ζ := by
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
  -- Step 2. The reading `η₀` of `ξ` in the chart, and the regularity of `T` at a covector passes
  -- to the real parts of the components of `U` at its reading.
  set η₀ := (toDual ℝ (CoordinateSpace n)).symm
    (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))
  have hη₀ : η₀ ≠ 0 :=
    (OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c hcd hcs hxc).not.2 hξ
  have hUP (P : (Ω : Opens (CoordinateSpace n)) → 𝓓'(Ω, ℂ) → CoordinateSpace n →
      CoordinateSpace n → Prop) (hP : Distribution.IsInvariantMicrolocalRegularity P)
      {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hζ : IsMicrolocallyAt P T x ζ) (w) :
      P ⊤ (Distribution.mapCLM (ofRealCLM ∘L reCLM)
        (Distribution.mapCLM ((innerSL ℂ w).restrictScalars ℝ) U)) (c x)
          ((toDual ℝ (CoordinateSpace n)).symm
            (ζ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) := by
    rw [hU]
    exact IsMicrolocallyAt.cutoffCLM_chartComponent hP hcd hcs hcF Θ.contDiff hΘs _ hxc
      EventuallyEq.rfl (hζ.smulLeftDualCLM hP ρ)
  refine ⟨c x, η₀, U, hη₀, fun P hP w ↦ ⟨fun h ↦ hUP P hP h w, fun h ↦ ?_, fun T' hT' hre h ↦
    isMicrolocallyAt_inner_of_re_eq eW hcd hcs hcF Θ.contDiff hΘs hΘ1 hT' (hre ▸ hU) hP hxc h w⟩,
    fun U₀ Γ C hU₀ hxU₀ hΓ hΓc hC hCc hCΓ ↦ ?_⟩
  · convert hUP P hP h w using 2
    rw [← map_neg]
    congr 1
  -- Step 3. A radius `r` with the ball of radius `4 r` about `c x` in the chart target over `O`,
  -- and a properly supported test symbol `cE` of order `0`, the identity over `{c x} × C` and
  -- with `WF(Op(cE) S) ⊆ U₀ × Γ` for every `S`. Its adjoint read back in `W` is `a₀`, whose kernel
  -- is supported within distance `r` of the diagonal.
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' O) :=
    c.isOpen_inter_preimage_symm (_root_.isClosed_tsupport _).isOpen_compl
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO (c x) ⟨c.map_source hxc, by
    simpa [c.left_inv hxc, O] using hx1⟩
  obtain ⟨r, hr, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ 4 * r = δ := ⟨δ / 4, by positivity, by ring⟩
  obtain ⟨cE, hcE, hcE1, hcET⟩ :=
    Symbol.exists_principal_eq_id_and_vectorWaveFrontSet_quantizeDistribution_subset
      (V := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) isCompact_singleton hU₀
      (singleton_subset_iff.2 hxU₀) hC hCc hΓ hΓc hCΓ (half_pos hr)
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
  -- Step 4. A cutoff `φ₁` supported in the ball of radius `δ` about `c x` and equal to `1` near
  -- the closed ball of radius `r`, a cutoff `ψ₁ = 1` near the closed ball of radius `2 r`,
  -- and `χ = 1` on an open set `B` containing the support of `ψ₁`. The test operator `Q` is the
  -- chart quantization of `a₀` localized by `φ₁` and `ψ₁`. Its chart symbol `a` uses output
  -- cutoff `Θ` and input cutoff `χ`.
  obtain ⟨φ₁, -, hφ₁1, hφ₁δ⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) (isCompact_closedBall (c x) r)
    (Metric.isOpen_ball.mem_nhdsSet.2 (Metric.closedBall_subset_ball (by linarith : r < δ)))
    fun y hy ↦ (hδO (Metric.closedBall_subset_ball (by linarith) hy)).1
  obtain ⟨ψ₁, hψ₁1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) (isCompact_closedBall (c x) (2 * r))
    fun y hy ↦ (hδO (Metric.closedBall_subset_ball (by linarith) hy)).1
  obtain ⟨χ, -, hχ1, -⟩ := ψ₁.exists_cutoff_of_mem_nhdsSet_tsupport (n := ⊤) Filter.univ_mem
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
  -- Step 5. `Q` is not characteristic at the covectors at `x` reading in the chart as points of the
  -- cone `C`, where the principal symbol of `a₀`, the adjoint of that of `cE`, is the identity.
  have hΘφ₁ (y : CoordinateSpace n) (hy : y ∈ tsupport φ₁) : Θ y = 1 := by
    have h1 := hΘ1 (c.symm y) (subset_tsupport _ (show ρ (c.symm y) ≠ 0 by
      rw [hρO _ (hδO (hφ₁δ hy)).2]; exact one_ne_zero))
    rwa [c.right_inv (hδO (hφ₁δ hy)).1] at h1
  have hχψ₁ (y : CoordinateSpace n) (hy : y ∈ tsupport ψ₁) : χ y = 1 :=
    hB1 y ⟨hψB₀ hy, ψ₁.tsupport_subset hy⟩
  have hQη (η : CoordinateSpace n) (hη : η ∈ C) : TotalSpace.mk x ((innerSL ℝ η).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x)) ∉ sectionClassicalCharacteristicSet 0 Q := by
    refine mk_notMem_sectionClassicalCharacteristicSet_sectionChartQuantization hc hcF hφ₁F hψ₁F
      hQ ha hΘφ₁ hχψ₁ hr ha₀ hxc
      (fun y hy ↦ hφ₁1.self_of_nhdsSet y (Metric.ball_subset_closedBall hy))
      (fun y hy ↦ hψ₁1.self_of_nhdsSet y (Metric.ball_subset_closedBall hy)) fun hη0 ↦ ?_
    rw [ClassicalSymbol.principal_map, HomogeneousSymbol.coefficient_map, hΨ,
      ClassicalSymbol.principal_properAdjoint, HomogeneousSymbol.coefficient_adjoint,
      hcE1 (c x) rfl η hη hη0]
    simp
  -- Step 6. The reading `η₀` of `ξ` reads back as `ξ`, and `-η₀` as `-ξ`, so `Q` is not
  -- characteristic at those of `±ξ` whose reading lies in `C`.
  have hξη : (innerSL ℝ η₀).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c x) = ξ :=
    c.toDual_toDual_symm_comp_mfderiv_symm_comp_mfderiv hcd hcs hxc ξ
  have hQξ' (h : -η₀ ∈ C) : TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 Q := by
    have h := hQη (-η₀) h
    rwa [map_neg, ContinuousLinearMap.neg_comp, hξη] at h
  -- Step 7. The adjoint `b` of `a` read in `W'` quantizes `U` to `S = ψ₁ Op(cE) (φ₁ U)`, whose
  -- singularities lie in `U₀ × Γ` and among those of `U`.
  let Φ := (eW.arrowCongr eW).toContinuousLinearMap.restrictScalars ℝ
  have hΦ (A : W →L[ℂ] W) : Φ A = (eW : W →L[ℂ] _) ∘L A ∘L (eW.symm : _ →L[ℂ] W) := by
    ext; simp [Φ]
  have ha' : (a.map Φ).toSymbol.HasNearDiagonalKernel R :=
    (ClassicalSymbol.toSymbol_map Φ a).symm ▸ hR.map _ _ hΦ
  have hb : ((a.map Φ).properAdjoint ha').toSymbol.HasNearDiagonalKernel (R + 1) :=
    (ClassicalSymbol.toSymbol_properAdjoint _ ha').symm ▸ ha'.properAdjoint (lt_add_one R)
  have htest := quantizeTestFunctionCLM_map_eq_smulLeftCLM eW hc hcF hφ₁F hψ₁F hΨ ha hΘφ₁ hχψ₁
    hΦ ha' hcE'
  have hS : Symbol.quantizeDistribution hb U = Distribution.smulLeftCLM _ _ _ ⇑ψ₁
      (Symbol.quantizeDistribution hcE (Distribution.smulLeftCLM _ _ _ ⇑φ₁ U)) := by
    simp only [ClassicalSymbol.toSymbol_properAdjoint] at htest ⊢
    exact Symbol.quantizeDistribution_properAdjoint_eq_smulLeftCLM ha' (lt_add_one R) hcE
      (half_lt_self hr) φ₁.contDiff ψ₁.contDiff htest U
  refine ⟨Q, hQ, fun h ↦ hξη ▸ hQη η₀ h, hQξ',
    Symbol.quantizeDistribution hb U, fun p hp ↦ ?_, fun s p hp ↦ ?_, fun P hP hSP y ζ hζ ↦ ?_⟩
  · rw [hS] at hp
    have hp' := (Distribution.vectorWaveFrontSet_smulLeftCLM_subset _ ψ₁.contDiff hp).1
    exact ⟨hcET _ hp', (Distribution.vectorWaveFrontSet_smulLeftCLM_subset _ φ₁.contDiff
      (Symbol.vectorWaveFrontSet_quantizeDistribution_subset hcE _ hp')).1⟩
  · rw [hS] at hp
    have hp' := (Distribution.vectorSobolevWaveFrontSet_smulLeftCLM_subset s _ ψ₁.contDiff hp).1
    rw [← sub_zero s] at hp'
    exact (Distribution.vectorSobolevWaveFrontSet_smulLeftCLM_subset s _ φ₁.contDiff
      (Symbol.vectorSobolevWaveFrontSet_quantizeDistribution_subset hcE s _ hp')).1
  -- Step 8. `T ∘ Q = (ρ T) ∘ Q` lives over `c⁻¹(supp ψ₁)`, where it is read through `S`.
  by_cases hy : y ∈ dsupport (sectionPseudodifferentialDualCLM Q hQ T)
  · rw [sectionPseudodifferentialDualCLM_sectionChartQuantization_smulLeftDualCLM hc hφ₁F hψ₁F hQ
      (fun y hy ↦ hρO _ (hδO (hφ₁δ hy)).2) T] at hy ⊢
    exact isMicrolocallyAt_sectionPseudodifferentialDualCLM_sectionChartQuantization eW hc hcF
      hφ₁F hψ₁F hQ ha hΘs hρs hΘ1 T hBt hB1 (fun y hy ↦ ⟨hψB₀ hy, ψ₁.tsupport_subset hy⟩) hΦ ha' hb
      hUg hP hSP (not_not.1 fun h ↦
        notMem_dsupport_sectionPseudodifferentialDualCLM_sectionChartQuantization hc hφ₁F hψ₁F hQ
          _ h hy) hζ
  -- Step 9. Off its support, `T ∘ Q` satisfies `P`, as it vanishes near `y` in a chart.
  obtain ⟨c', hc', hcs', hct', hyc'⟩ :=
    exists_chart_source_subset_baseSet W 𝓘(ℝ, CoordinateSpace n) F (n := ∞) y
  refine (isMicrolocallyAt_iff hP _ hc' hcs' hct' hyc' ζ).2 fun v ↦
    hP.of_notMem_dsupport (c'.map_source hyc') (fun h ↦ hy ?_) _
  simpa [c'.left_inv hyc'] using
    (trivializationAt W F y).dsupport_chartComponent_inter_target_subset c' hc' hct' _ v
      ⟨h, c'.map_source hyc'⟩

end TestOperator

/-- **Elliptic test operators detect regular covectors of functionals on bundle tests.** Let `T` be
a real functional on the bundle tests of `F`, for instance a distributional section of a bundle,
and `ξ` a covector at `x` outside the wave front set of `T`. Some classical pseudodifferential
operator `Q : Γ(F) → Γ(F)` of order `0`, characteristic neither at `ξ` nor at `-ξ`, makes the
transpose `T ∘ Q` smooth. The covector `ξ` may be zero, as zero covectors are never
characteristic. -/
theorem exists_sectionPseudodifferentialDualCLM_of_notMem_waveFrontSet
    [SigmaCompactSpace M] {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hT : TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T) :
    ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q ∧
      TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 Q ∧
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  -- At the zero covector, which is never characteristic, the zero operator will do.
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine ⟨0, zero_mem _, fun h ↦ (mem_sectionClassicalCharacteristicSet_iff.1 h).1 rfl,
      fun h ↦ (mem_sectionClassicalCharacteristicSet_iff.1 h).1 neg_zero, ?_⟩
    convert waveFrontSet_zero (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) (V := F) (𝕜 := ℝ)
    ext
    simp [sectionPseudodifferentialDualCLM_apply]
  have hP := Distribution.isInvariantMicrolocalRegularity_isMicrolocallySmoothAt
    (E := CoordinateSpace n)
  obtain ⟨y₀, η₀, U, hη₀, hUP, hQ⟩ :=
    exists_sectionPseudodifferentialDualCLM_forall_isMicrolocallyAt T hξ
  -- `T` is smooth at `±ξ`, so `U` is smooth at `(y₀, ±η₀)`, and on a region `U₀ × Γ`.
  have hsm (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (hζ : TotalSpace.mk x ζ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T) (hζ0 : ζ ≠ 0) :
      IsMicrolocallySmoothAt T x ζ :=
    not_not.1 fun h ↦ hζ (mem_waveFrontSet_iff.2 ⟨hζ0, h⟩)
  obtain ⟨U₀, Γ, hU₀, hy₀, -, hΓ, hΓc, hηΓ, hU₀Γ⟩ :=
    Distribution.exists_isOpen_cone_forall_notMem_vectorWaveFrontSet_span trivial hη₀
      (Distribution.notMem_vectorWaveFrontSet_of_forall_re_inner fun w ↦
        (hUP _ hP w).1 (isMicrolocallySmoothAt_def.1 (hsm ξ hT hξ)))
      (Distribution.notMem_vectorWaveFrontSet_of_forall_re_inner fun w ↦
        (hUP _ hP w).2.1 (isMicrolocallySmoothAt_def.1
          (hsm (-ξ) (mk_neg_mem_waveFrontSet_iff.not.2 hT) (neg_ne_zero.2 hξ))))
  -- The test operator `Q`, read through `S`, which is smooth as its singularities would lie in
  -- `U₀ × Γ` among those of `U`.
  obtain ⟨Q, hQ, hQξ, hQξ', S, hSWF, -, hSP⟩ := hQ U₀ Γ (ℝ ∙ η₀ : Submodule ℝ _) hU₀ hy₀ hΓ hΓc
    (Submodule.isClosed_of_finiteDimensional _) (fun t _ η hη ↦ Submodule.smul_mem _ t hη) hηΓ
  replace hQξ := hQξ (Submodule.mem_span_singleton_self η₀)
  replace hQξ' := hQξ' (Submodule.neg_mem _ (Submodule.mem_span_singleton_self η₀))
  have hS : S.vectorWaveFrontSet = ∅ := eq_empty_iff_forall_notMem.2 fun p hp ↦
    hU₀Γ p.1 (hSWF hp).1.1 p.2 (hSWF hp).1.2 (hSWF hp).2
  refine ⟨Q, hQ, hQξ, hQξ', eq_empty_iff_forall_notMem.2 fun ⟨y, ζ⟩ hp ↦
    (mem_waveFrontSet_iff.1 hp).2 (isMicrolocallySmoothAt_def.2 (hSP _ hP (fun v z η hη ↦ ?_) y ζ
      (mem_waveFrontSet_iff.1 hp).1))⟩
  exact Distribution.isMicrolocallySmoothAt_re_inner_of_notMem_vectorWaveFrontSet trivial hη
    (hS ▸ notMem_empty _) (hS ▸ notMem_empty _) v

/-- **The wave front set of a functional on bundle tests by elliptic test operators.** A covector
`ξ` at `x` lies outside the wave front set of a real functional `T` on the bundle tests of
`F` exactly when some classical pseudodifferential operator `Q : Γ(F) → Γ(F)` of order `0`,
characteristic neither at `ξ` nor at `-ξ`, makes the transpose `T ∘ Q` smooth. This identifies the
Fourier-decay definition of the wave front set with the definition by elliptic test operators. -/
theorem notMem_waveFrontSet_iff_exists_sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} :
    TotalSpace.mk x ξ ∉ waveFrontSet 𝓘(ℝ, CoordinateSpace n) T ↔
      ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q ∧
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 Q ∧
        waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  refine ⟨exists_sectionPseudodifferentialDualCLM_of_notMem_waveFrontSet,
    fun ⟨Q, hQ, hQξ, hQξ', hWF⟩ hp ↦ (mem_waveFrontSet_iff.1 hp).2 ?_⟩
  have hξ : ξ ≠ 0 := (mem_waveFrontSet_iff.1 hp).1
  refine IsMicrolocallySmoothAt.of_sectionPseudodifferentialDualCLM_of_notMem hQ hξ hQξ hQξ'
    (not_not.1 fun h ↦ ?_)
  have hmem := mem_waveFrontSet_iff.2 ⟨hξ, h⟩
  rw [hWF] at hmem
  exact hmem

/-- The test operator of order `0` of an `H^s` regular covector, from which those of every order
are obtained by composing with an elliptic operator. -/
private theorem exists_sectionPseudodifferentialDualCLM_zero_of_notMem_sobolevWaveFrontSet
    [SigmaCompactSpace M] {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {s : ℝ}
    (hT : TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T) :
    ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 0),
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet 0 Q ∧
      TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet 0 Q ∧
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s (sectionPseudodifferentialDualCLM Q hQ T) =
        ∅ := by
  -- At the zero covector, which is never characteristic, the zero operator will do.
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine ⟨0, zero_mem _, fun h ↦ (mem_sectionClassicalCharacteristicSet_iff.1 h).1 rfl,
      fun h ↦ (mem_sectionClassicalCharacteristicSet_iff.1 h).1 neg_zero, ?_⟩
    convert sobolevWaveFrontSet_zero (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) (V := F) (𝕜 := ℝ) s
    ext
    simp [sectionPseudodifferentialDualCLM_apply]
  have hP := Distribution.isInvariantMicrolocalRegularity_isMicrolocallySobolevAt
    (E := CoordinateSpace n) s
  obtain ⟨y₀, η₀, U, hη₀, hUP, hQ⟩ :=
    exists_sectionPseudodifferentialDualCLM_forall_isMicrolocallyAt T hξ
  -- `T` is microlocally `H^s` at `±ξ`, so `U` is microlocally `H^s` at `(y₀, ±η₀)`, and on a region
  -- `U₀ × Γ`.
  have hsob (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (hζ : TotalSpace.mk x ζ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T) (hζ0 : ζ ≠ 0) :
      IsMicrolocallySobolevAt s T x ζ :=
    not_not.1 fun h ↦ hζ (mem_sobolevWaveFrontSet_iff.2 ⟨hζ0, h⟩)
  obtain ⟨U₀, Γ, hU₀, hy₀, -, hΓ, hΓc, hηΓ, hU₀Γ⟩ :=
    Distribution.exists_isOpen_cone_forall_notMem_vectorSobolevWaveFrontSet_span trivial hη₀
      (Distribution.notMem_vectorSobolevWaveFrontSet_of_forall_re_inner fun w ↦
        (hUP _ hP w).1 (isMicrolocallySobolevAt_def.1 (hsob ξ hT hξ)))
      (Distribution.notMem_vectorSobolevWaveFrontSet_of_forall_re_inner fun w ↦
        (hUP _ hP w).2.1 (isMicrolocallySobolevAt_def.1
          (hsob (-ξ) (mk_neg_mem_sobolevWaveFrontSet_iff.not.2 hT) (neg_ne_zero.2 hξ))))
  -- The test operator `Q`, read through `S`, which is microlocally `H^s` everywhere: its `H^s`
  -- singularities would be singularities in `U₀ × Γ` and `H^s` singularities of `U`.
  obtain ⟨Q, hQ, hQξ, hQξ', S, hSWF, hSWFs, hSP⟩ := hQ U₀ Γ (ℝ ∙ η₀ : Submodule ℝ _) hU₀ hy₀ hΓ
    hΓc (Submodule.isClosed_of_finiteDimensional _) (fun t _ η hη ↦ Submodule.smul_mem _ t hη) hηΓ
  replace hQξ := hQξ (Submodule.mem_span_singleton_self η₀)
  replace hQξ' := hQξ' (Submodule.neg_mem _ (Submodule.mem_span_singleton_self η₀))
  have hS : S.vectorSobolevWaveFrontSet s = ∅ := eq_empty_iff_forall_notMem.2 fun p hp ↦ by
    have hp' := (hSWF (Distribution.vectorSobolevWaveFrontSet_subset_vectorWaveFrontSet s S hp)).1
    exact hU₀Γ p.1 hp'.1 p.2 hp'.2 (hSWFs s hp)
  refine ⟨Q, hQ, hQξ, hQξ', eq_empty_iff_forall_notMem.2 fun ⟨y, ζ⟩ hp ↦
    (mem_sobolevWaveFrontSet_iff.1 hp).2 (isMicrolocallySobolevAt_def.2 (hSP _ hP
      (fun v z η hη ↦ ?_) y ζ (mem_sobolevWaveFrontSet_iff.1 hp).1))⟩
  exact Distribution.isMicrolocallySobolevAt_re_inner_of_notMem_vectorSobolevWaveFrontSet trivial
    hη (hS ▸ notMem_empty _) (hS ▸ notMem_empty _) v

/-- **Changing the order of a test operator.** If the transpose of `T` by an operator `Q₀` of order
`m₀` is microlocally `H^{s - m₀}` at every covector, then for every real `m` some operator `Q` of
order `m` with the characteristic set of `Q₀` has transpose `T ∘ Q` microlocally `H^{s - m}` at
every covector: `Q = Q₀ ∘ Λ` for an elliptic `Λ` of order `m - m₀`. -/
theorem exists_sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_eq_empty
    [SigmaCompactSpace M] {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ]
    [IsScalarTower ℝ 𝕜 ℂ] {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] 𝕜} {s m₀ : ℝ}
    {Q₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ₀ : Q₀ ∈ sectionClassicalPseudodifferentialOperators m₀)
    (hWF : sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m₀)
      (sectionPseudodifferentialDualCLM Q₀ hQ₀ T) = ∅) (m : ℝ) :
    ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
      sectionClassicalCharacteristicSet m Q = sectionClassicalCharacteristicSet m₀ Q₀ ∧
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = m₀ + k := ⟨m - m₀, by ring⟩
  obtain ⟨Λ, hΛ, hΛe⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_isSectionClassicalElliptic
      (n := n) (V := W) (E := F) k
  refine ⟨Q₀ ∘ₗ Λ, comp_mem_sectionClassicalPseudodifferentialOperators hQ₀ hΛ,
    sectionClassicalCharacteristicSet_comp_of_isSectionClassicalElliptic_right hQ₀ hΛ hΛe, ?_⟩
  -- The transpose by `Λ` costs `k` orders of microlocal regularity.
  rw [sectionPseudodifferentialDualCLM_comp hQ₀ hΛ, ContinuousLinearMap.comp_apply, ← sub_sub]
  exact subset_empty_iff.1
    (hWF ▸ sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_subset hΛ (s - m₀) _)

/-- **Elliptic test operators of order `m` detect `H^s` regular covectors of functionals on bundle
tests.** Let `T` be a real functional on the bundle tests of `F`, for instance a distributional
section of a bundle, and `ξ` a covector at `x` outside the `H^s` wave front set of `T`. For every
real `m`, some classical pseudodifferential operator `Q : Γ(F) → Γ(F)` of order `m`, characteristic
neither at `ξ` nor at `-ξ`, makes the transpose `T ∘ Q` microlocally `H^{s - m}` at every covector.
The covector `ξ` may be zero, as zero covectors are never characteristic. -/
theorem exists_sectionPseudodifferentialDualCLM_of_notMem_sobolevWaveFrontSet
    [SigmaCompactSpace M] {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {s : ℝ}
    (hT : TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T) (m : ℝ) :
    ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
      TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m Q ∧
      TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m Q ∧
      sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
        (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  obtain ⟨Q₀, hQ₀, hQ₀ξ, hQ₀ξ', hWF⟩ :=
    exists_sectionPseudodifferentialDualCLM_zero_of_notMem_sobolevWaveFrontSet hT
  obtain ⟨Q, hQ, hC, hQWF⟩ :=
    exists_sobolevWaveFrontSet_sectionPseudodifferentialDualCLM_eq_empty (s := s) hQ₀
      (by rwa [sub_zero]) m
  exact ⟨Q, hQ, hC ▸ hQ₀ξ, hC ▸ hQ₀ξ', hQWF⟩

/-- **The `H^s` wave front set of a functional on bundle tests by elliptic test operators.** For
every real `m`, a covector `ξ` at `x` lies outside the `H^s` wave front set of a real functional `T`
on the bundle tests of `F` exactly when some classical pseudodifferential operator
`Q : Γ(F) → Γ(F)` of order `m`, characteristic neither at `ξ` nor at `-ξ`, makes the transpose
`T ∘ Q` microlocally `H^{s - m}` at every covector. This identifies the Fourier-decay definition of
the `H^s` wave front set with the definition by elliptic test operators of any fixed order; for
`m = s` the transpose `T ∘ Q` is microlocally `L²` at every covector. -/
theorem notMem_sobolevWaveFrontSet_iff_exists_sectionPseudodifferentialDualCLM
    [SigmaCompactSpace M] {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {s : ℝ} (m : ℝ) :
    TotalSpace.mk x ξ ∉ sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) s T ↔
      ∃ (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
        (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m),
        TotalSpace.mk x ξ ∉ sectionClassicalCharacteristicSet m Q ∧
        TotalSpace.mk x (-ξ) ∉ sectionClassicalCharacteristicSet m Q ∧
        sobolevWaveFrontSet 𝓘(ℝ, CoordinateSpace n) (s - m)
          (sectionPseudodifferentialDualCLM Q hQ T) = ∅ := by
  refine ⟨(exists_sectionPseudodifferentialDualCLM_of_notMem_sobolevWaveFrontSet · m),
    fun ⟨Q, hQ, hQξ, hQξ', hWF⟩ hp ↦ (mem_sobolevWaveFrontSet_iff.1 hp).2 ?_⟩
  have hξ : ξ ≠ 0 := (mem_sobolevWaveFrontSet_iff.1 hp).1
  -- Microlocal Sobolev elliptic regularity for `Q`, of order `m`.
  rw [← sub_add_cancel s m]
  refine IsMicrolocallySobolevAt.of_sectionPseudodifferentialDualCLM_of_notMem hQ hξ hQξ hQξ'
    (not_not.1 fun h ↦ ?_)
  have hmem := (mem_sobolevWaveFrontSet_iff (p := TotalSpace.mk x ξ)).2 ⟨hξ, h⟩
  rw [hWF] at hmem
  exact hmem

end BundleTest

end TauCeti
