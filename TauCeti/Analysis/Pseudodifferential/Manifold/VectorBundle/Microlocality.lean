/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Distribution
public import TauCeti.Analysis.Pseudodifferential.ProperSupport.Microlocality
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Geometry.Manifold.IsManifold.MaximalAtlas
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Pseudodifferential operators between bundles do not enlarge wave front sets

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles
over `M` with finite-dimensional model fibres, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator (`TauCeti.sectionClassicalPseudodifferentialOperators`). Its transpose
`T ↦ T ∘ P` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) acts on the real functionals on
the bundle tests of `F`, for instance on distributional sections of a bundle. This file proves that
the transpose does not enlarge wave front sets (Hörmander III, §18.1):

* `TauCeti.BundleTest.IsMicrolocallySmoothAt.sectionPseudodifferentialDualCLM`: if `T` is
  microlocally smooth at a nonzero covector `ξ`, then so is `T ∘ P`;
* `TauCeti.BundleTest.waveFrontSet_sectionPseudodifferentialDualCLM_subset`: `WF(T ∘ P) ⊆ WF(T)`;
* `TauCeti.BundleTest.singularSupport_sectionPseudodifferentialDualCLM_subset`: the singular
  support of `T ∘ P` lies in that of `T`.

For differential operators, which are local, this is
`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_subset`. A pseudodifferential operator is not
local, and the argument has to control the part of `P` between distant points.

## The argument

Microlocal smoothness of `T ∘ P` at `ξ ∈ T*ₓM` is read on its components in a chart `c` at `x` and
a frame of `E` (`TauCeti.BundleTest.isMicrolocallySmoothAt_iff`). For a test function `φ` supported
near `c x`, `P` sends the extension of `φ • v` to a section supported in a fixed compact set `K'`,
which may reach far from `x`. A partition of unity on `K'` splits this section into pieces, each
supported in the source of a chart `e` of the maximal atlas whose inverse agrees with that of `c`
near `c x` (`IsCompact.exists_smoothPartition_mem_maximalAtlas_eqOn_symm`); for a piece far from
`x`, the chart `e` has two components with disjoint images. Each piece is also supported where `F`
is trivialized by a frame `t'`. In `e` and `t'`, the coordinates of the piece along a real basis
`(b j)` of the model fibre of `F` are the real parts of the matrix entries of `P`
(`TauCeti.sectionEntry`) along `v` and the complex-linear extensions of the `(b j)*`, read in `e`.
These are quantizations `Op(a j) φ` of classical symbols whose kernels are supported near the
diagonal (`TauCeti.exists_hasNearDiagonalKernel_of_eq_complexChartCompression`).

So near `c x` the component of `T ∘ P` along `v` is a sum of distributions
`φ ↦ S (Re (Op(a j) φ))`, where `S` is a component of `T` in `e` and `t'`, cut off and extended by
zero to `ℝⁿ`. By the Euclidean microlocality of the transpose
(`TauCeti.Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySmoothAt`),
each of them is microlocally smooth at `(c x, η)` when `S` is. For `η` the covector `ξ` read in `c`,
this holds since `T` is microlocally smooth at `ξ` and the inverses of `e` and `c` agree near `c x`;
for a piece far from `x`, the cut-off component vanishes near `c x`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (pseudodifferential operators on manifolds and between sections of vector bundles, and the wave
  front sets of their values).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  Proposition 7.3 and §8.
-/

public section

noncomputable section

open Bundle Set Filter Function TopologicalSpace ContMDiffSection Complex InnerProductSpace
open scoped ContDiff Manifold Distributions SchwartzMap CompactConvergenceCLM Topology

namespace TauCeti

variable {n : ℕ}

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]

/-- **The symbol of a chart compression has kernel near the diagonal.** The chart compression of an
operator on `M` by cutoffs `φ` and `ψ` only sees its input on the compact support of `ψ` and is
supported in the compact support of `φ`, so the kernel of its symbol is supported within a bounded
distance of the diagonal. -/
theorem exists_hasNearDiagonalKernel_of_eq_complexChartCompression {m : ℝ}
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {b : ClassicalSymbol n ℂ ℂ m}
    (hb : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) :
    ∃ R, b.toSymbol.HasNearDiagonalKernel R := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1
    (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact).isBounded
  refine ⟨C + 1, Symbol.hasNearDiagonalKernel_iff.2 fun u y hu ↦ ?_⟩
  rw [hb, OpenPartialHomeomorph.complexChartCompression_apply]
  by_cases hy : y ∈ tsupport φ
  · -- The input `u` vanishes on the support of `ψ`, which lies within distance `C` of `y`.
    have h0 : e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) = 0 := by
      refine ContMDiffMap.ext fun p ↦ ?_
      by_cases hp : p ∈ e.source
      · rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem he _ _ hp,
          ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_zero, Pi.zero_apply]
        by_cases hψ : e p ∈ tsupport ψ
        · have hd : dist (e p) y < C + 1 := by
            rw [dist_comm]
            exact (hC (Or.inl hy) (Or.inr hψ)).trans_lt (lt_add_one C)
          rw [hu _ (Metric.mem_ball.2 hd), smul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hψ, zero_smul]
      · rw [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hp,
          ContMDiffMap.coe_zero, Pi.zero_apply]
    rw [h0, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] in
/-- A cutoff on the target of a chart equal to `1` on the image of a compact subset of its
source. -/
private theorem exists_forall_mem_eq_one {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {K : Set M} (hK : IsCompact K) (hKe : K ⊆ e.source) :
    ∃ Φ : 𝓓(⟨e.target, e.open_target⟩, ℝ), ∀ p ∈ K, Φ (e p) = 1 := by
  obtain ⟨Φ, hΦ1, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) (hK.image_of_continuousOn (e.continuousOn.mono hKe))
    (image_subset_iff.2 fun p hp ↦ e.map_source (hKe hp))
  exact ⟨Φ, fun p hp ↦ hΦ1.self_of_nhdsSet _ (mem_image_of_mem _ hp)⟩

end Chart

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

omit [FiniteDimensional ℂ V] in
/-- **A chart test as a section with a complex coefficient.** Extending `φ • v` through a chart `c`
and a frame `tE` gives the section `f • ρ tE⁻¹ v`, where `f` is the complex pullback of `φ` through
any chart `e` with the same inverse as `c` on the support of a cutoff `χ` equal to `1` on the
support of `φ`, and `ρ` is a cutoff on `M` equal to `1` over the support of `χ`. -/
private theorem val_symm_chartTestCLM_eq_smul_cutoffFrameSection
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} {Ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hΨ : (Ψ : CoordinateSpace n → ℝ) = χ) (heq : EqOn e.symm c.symm (tsupport χ))
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ tE.baseSet)
    (hρχ : ∀ y ∈ tsupport χ, ρ (c.symm y) = 1) {φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)}
    (hχφ : ∀ y ∈ tsupport φ, χ y = 1) {u : 𝓢(CoordinateSpace n, ℂ)}
    (hu : ∀ z ∈ c.target, u z = φ z) (v : V) :
    ((ofCompactlySupported _ V E).symm (tE.chartTestCLM c (contMDiffOn_of_mem_maximalAtlas hc) hcE
      (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ))).val =
      e.complexCutoffPullback he Ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) •
        tE.cutoffFrameSection ρ hρ v := by
  -- Pull back through `c` instead of `e`.
  rw [OpenPartialHomeomorph.complexCutoffPullback_congr he hc hΨ (hΨ ▸ heq)]
  refine ContMDiffSection.ext fun p ↦ ?_
  rw [val_symm_chartTestCLM, ContMDiffSection.smul_apply_of_normedAlgebra,
    cutoffFrameSection_apply]
  by_cases hp : p ∈ c.source
  · rw [chartTestSection_apply_of_mem _ _ _ _ _ hp,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_mem hc _ _ hp]
    simp only [TestFunction.postcompCLM_apply, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContMDiffMap.coe_ofContDiff,
      hu _ (c.map_source hp)]
    by_cases hφ : φ (c p) = 0
    · simp [hφ]
    · have hcp : c p ∈ tsupport χ := subset_tsupport _ fun h ↦ by
        rw [hχφ _ (subset_tsupport _ hφ)] at h; exact one_ne_zero h
      rw [hχφ _ (subset_tsupport _ hφ), ← c.left_inv hp, hρχ _ hcp, c.left_inv hp,
        tE.symmL_apply (hcE hp)]
      rw [← tE.symmL_apply (R := ℝ) (hcE hp), ← tE.symmL_apply (R := ℝ) (hcE hp), map_smul,
        one_smul, one_smul]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  · rw [chartTestSection_apply_of_notMem _ _ _ _ _ hp,
      OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem hc _ _ hp, zero_smul]

/-- **One piece of `P` read in a frame.** Let `ρ'` be a smooth function supported in the source of
a chart `e'` over which `F` is trivialized by `t'`, where `e'` agrees with a chart `e`, and let `Φ`
and `θ` be cutoffs equal to `1` on the support of `ρ'` read through `e` and `e'`. If the section
`s₀` is `f • ρ tE⁻¹ v`, with `f` the pullback of `w` through `e` by the cutoff `Ψ`, then the bundle
test `ρ' · P s₀` is the extension through `e'` and `t'` of the test function whose coordinate along
the basis vector `b j` is the real part of the quantization of the symbol `a j` of the matrix entry
of `P` along `v` and the complex-linear extension of the coordinate functional `(b j)*`, applied to
`w`. -/
private theorem smulLeftCLM_eq_sum_chartTestCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE]
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ tE.baseSet) (v : V)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {Φ Ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t']
    {ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ' : tsupport ρ' ⊆ t'.baseSet)
    {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he't : e'.source ⊆ t'.baseSet) (he'e : e'.source ⊆ e.source) (hee' : EqOn e' e e'.source)
    (hρ'e' : tsupport ρ' ⊆ e'.source) (hΦ : ∀ p ∈ tsupport ρ', Φ (e p) = 1)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ e'.target)
    (hθ1 : ∀ p ∈ tsupport ρ', θ (e' p) = 1)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ W) {a : ι → ClassicalSymbol n ℂ ℂ m}
    {R : ι → ℝ} (hR : ∀ j, (a j).toSymbol.HasNearDiagonalKernel (R j))
    (ha : ∀ j (u : 𝓢(CoordinateSpace n, ℂ)) y,
      quantizeSchwartzValue (a j).toSymbol.coefficient u y =
      e.complexChartCompression he Φ Ψ (sectionEntry tE ρ hρ v t' ρ' hρ'
        (StrongDual.extendRCLike (𝕜 := ℂ) (b.coord j).toContinuousLinearMap) P)
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {s₀ : BundleTest 𝓘(ℝ, CoordinateSpace n) V E} {w : 𝓓((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hs : ((ofCompactlySupported _ V E).symm s₀).val =
      e.complexCutoffPullback he Ψ (ContMDiffMap.ofContDiff
        (w.hasCompactSupport.toSchwartzMap w.contDiff)
        ((w.hasCompactSupport.toSchwartzMap w.contDiff).smooth ⊤)) •
        tE.cutoffFrameSection ρ hρ v) :
    smulLeftCLM ρ' (sectionPseudodifferentialCLM P hP s₀) =
      ∑ j, t'.chartTestCLM e' (contMDiffOn_of_mem_maximalAtlas he') he't
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b j))
          (TestFunction.cutoffCLM hθ hθs (TestFunction.postcompCLM (𝕜 := ℝ) reCLM
            (Symbol.quantizeTestFunctionCLM (hR j) w)))) := by
  refine BundleTest.ext fun p ↦ ?_
  rw [smulLeftCLM_apply, sectionPseudodifferentialCLM_apply, sum_apply]
  by_cases hp : p ∈ e'.source
  · simp only [chartTestCLM_apply_of_mem _ _ _ _ _ hp, TestFunction.postcompCLM_apply,
      Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      TestFunction.cutoffCLM_apply, Symbol.quantizeTestFunctionCLM_apply, ha,
      OpenPartialHomeomorph.complexChartCompression_apply, ← map_sum]
    rw [hee' hp, e.left_inv (he'e hp)]
    by_cases hρ'p : ρ' p = 0
    · simp [hρ'p]
    have hpρ' : p ∈ tsupport ρ' := subset_tsupport _ hρ'p
    -- The coordinates of `ρ' p • P s p` in the frame `t'` are the real parts of the entries.
    have hcoord (j : ι) : θ (e p) • reCLM (Φ (e p) • sectionEntry tE ρ hρ v t' ρ' hρ'
        (StrongDual.extendRCLike (𝕜 := ℂ) (b.coord j).toContinuousLinearMap) P
        (e.complexCutoffPullback he Ψ (ContMDiffMap.ofContDiff
          (w.hasCompactSupport.toSchwartzMap w.contDiff)
          ((w.hasCompactSupport.toSchwartzMap w.contDiff).smooth ⊤))) p) =
        b.repr (t'.continuousLinearMapAt ℝ p (ρ' p • P (((ofCompactlySupported _ V E).symm
          s₀).val) p)) j := by
      rw [reCLM_apply, ← hee' hp, hθ1 p hpρ', hee' hp, hΦ p hpρ', sectionEntry_apply, ← hs,
        t'.continuousLinearMapAt_apply_of_mem ℂ (hρ' hpρ'),
        ← t'.continuousLinearMapAt_apply_of_mem ℝ (hρ' hpρ')]
      simp only [smul_eq_mul, map_smul, Finsupp.smul_apply]
      rw [one_smul, one_mul, Complex.smul_re, smul_eq_mul, ← RCLike.re_to_complex,
        StrongDual.re_extendRCLike_apply]
      simp
    simp_rw [hcoord, b.sum_repr, t'.symmL_continuousLinearMapAt (he't hp)]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hp (hρ'e' h), zero_smul]
    exact (Finset.sum_eq_zero fun j _ ↦ chartTestCLM_apply_of_notMem _ _ _ _ _ hp).symm

omit [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F] in
/-- **A cut-off chart component near a regular covector.** Let `e'` be a chart over which `F` is
trivialized by `t'`, whose inverse agrees with that of a chart `c` near `c x`, and `θ` a cutoff
supported in the target of `e'`. If `T` is microlocally smooth at the covector `ξ` at `x`, then the
component of `T` along `w` in `e'` and `t'`, cut off by `θ` and extended by zero to `ℝⁿ`, is
microlocally smooth at `c x` in the direction of `ξ` read in the chart `c`. If `c x` is not in the
target of `e'`, it is not in the support of the cut-off component. -/
private theorem isMicrolocallySmoothAt_cutoffCLM_chartComponent
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    {c e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] (he't : e'.source ⊆ t'.baseSet)
    {θ : CoordinateSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ e'.target) (w : W) {x : M}
    (hx : x ∈ c.source) (hsymm : e'.symm =ᶠ[𝓝 (c x)] c.symm)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (h : IsMicrolocallySmoothAt T x ξ) :
    (Distribution.cutoffCLM hθ hθs
      (t'.chartComponent e' (contMDiffOn_of_mem_maximalAtlas he') he't T w)).IsMicrolocallySmoothAt
        (c x) ((toDual ℝ (CoordinateSpace n)).symm
          (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) := by
  set S := t'.chartComponent e' (contMDiffOn_of_mem_maximalAtlas he') he't T w
  by_cases hy : c x ∈ e'.target
  · -- The point `x` lies in the source of `e'`, which reads it at `c x`.
    have hxe : e'.symm (c x) = x := hsymm.self_of_nhds.trans (c.left_inv hx)
    have hxs : x ∈ e'.source := hxe ▸ e'.map_target hy
    have hex : e' x = c x := by
      have := e'.right_inv hy
      rwa [hxe] at this
    have hT := (isMicrolocallySmoothAt_iff T (contMDiffOn_of_mem_maximalAtlas he')
      (contMDiffOn_symm_of_mem_maximalAtlas he') he't hxs ξ).1 h w
    have hd : mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) e'.symm (e' x) =
        mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x) := by
      rw [hex]
      exact hsymm.mfderiv_eq
    rw [hd, hex] at hT
    -- Over the target of `e'`, the cut-off component is `θ S`.
    have hres : (Distribution.restrictCLM (Distribution.cutoffCLM hθ hθs S) :
        𝓓'(⟨e'.target, e'.open_target⟩, ℂ)) = Distribution.smulLeftCLM hθ S := by
      ext φ
      rw [Distribution.restrictCLM_apply, Distribution.cutoffCLM_apply,
        Distribution.smulLeftCLM_apply]
      congr 1
      ext z
      simp [TestFunction.smulLeftCLM_apply]
    rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff
      (Ω' := ⟨e'.target, e'.open_target⟩) le_top hy, hres]
    exact hT.smulLeftCLM hθ
  · refine Distribution.isMicrolocallySmoothAt_of_notMem_dsupport trivial (fun hd ↦ hy ?_) _
    exact hθs ⟨(Distribution.dsupport_cutoffCLM_subset_inter hθ hθs S hd).1, trivial⟩

/-- **One piece of the transpose in a chart.** Let `c` be a chart over which `E` is trivialized by
`tE`, `χ` a cutoff on its target, `e` a chart whose inverse agrees with that of `c` on the support
of `χ`, and `ρ'` a compactly supported smooth function supported in the source of `e` and in the
base set of a trivialization `t'` of `F`. Then `φ ↦ T (ρ' · P (φ • v))`, on the test functions `φ`
on which `χ` is `1`, the extension being through `c` and `tE`, is given by a distribution `D` on
`ℝⁿ`. If `T` is microlocally smooth at a nonzero covector `ξ` at a point `x` of the chart source
near whose image the inverses of `e` and `c` agree, then `D` is microlocally smooth at `c x` in the
direction of `ξ` read in the chart `c`. -/
private theorem exists_forall_apply_smulLeftCLM_eq_and_isMicrolocallySmoothAt [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    (v : V) (χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hχe : tsupport χ ⊆ e.target) (heq : EqOn e.symm c.symm (tsupport χ))
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ'c : IsCompact (tsupport ρ'))
    (hρ'e : tsupport ρ' ⊆ e.source) (hρ't : tsupport ρ' ⊆ t'.baseSet)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    ∃ D : 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ),
      (∀ φ : 𝓓(⟨c.target, c.open_target⟩, ℝ), (∀ y ∈ tsupport φ, χ y = 1) →
        (T (smulLeftCLM ρ' (sectionPseudodifferentialCLM P hP (tE.chartTestCLM c
          (contMDiffOn_of_mem_maximalAtlas hc) hcE
          (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)))) : ℂ) =
          D (TestFunction.monoCLM ℝ φ)) ∧
      ∀ x ∈ c.source, e.symm =ᶠ[𝓝 (c x)] c.symm →
        ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
          IsMicrolocallySmoothAt T x ξ →
            D.IsMicrolocallySmoothAt (c x) ((toDual ℝ (CoordinateSpace n)).symm
              (ξ ∘L mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm (c x))) := by
  -- A cutoff `ρ` on `M` for the frame of `E`, equal to `1` over the support of `χ`.
  obtain ⟨ρ, hρs, hρ1⟩ := c.exists_tsupport_subset_source_and_eq_one hc χ χ
  have hρ : tsupport ρ ⊆ tE.baseSet := hρs.trans hcE
  -- The cutoff `χ` read on the target of `e`.
  let Ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχe⟩
  -- The chart `e` restricted to the base set of `t'`, and cutoffs equal to `1` over `ρ'`.
  set e' := e.restr t'.baseSet
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    restr_mem_maximalAtlas _ he t'.open_baseSet
  have he's : e'.source = e.source ∩ t'.baseSet := e.restr_source' _ t'.open_baseSet
  have he't : e'.source ⊆ t'.baseSet := he's ▸ inter_subset_right
  have hρ'e' : tsupport ρ' ⊆ e'.source := he's ▸ subset_inter hρ'e hρ't
  obtain ⟨Φ, hΦ1⟩ := exists_forall_mem_eq_one hρ'c hρ'e
  obtain ⟨θ, hθ1⟩ := exists_forall_mem_eq_one hρ'c hρ'e'
  have hθs : tsupport θ ∩ (⊤ : Opens (CoordinateSpace n)) ⊆ e'.target :=
    inter_subset_left.trans θ.tsupport_subset
  -- The entries of `P` along `v` and the complex-linear extensions of a real basis of `W`.
  let b := Module.finBasis ℝ W
  choose a ha using fun j ↦ (mem_classicalPseudodifferentialOperators_iff.1
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 tE ρ hρ v t' ρ' hρ't
      (StrongDual.extendRCLike (𝕜 := ℂ) (b.coord j).toContinuousLinearMap))).2 e he Φ Ψ
  choose R hR using fun j ↦ exists_hasNearDiagonalKernel_of_eq_complexChartCompression he (ha j)
  -- The components of `T` in `e'` and `t'`, cut off by `θ` and extended by zero to `ℝⁿ`.
  let S (j : Fin (Module.finrank ℝ W)) := Distribution.cutoffCLM θ.contDiff hθs
    (t'.chartComponent e' (contMDiffOn_of_mem_maximalAtlas he') he't T (b j))
  choose D hD hDm using fun j ↦
    Symbol.exists_forall_apply_eq_re_quantizeTestFunctionCLM_and_isMicrolocallySmoothAt (hR j) (S j)
  refine ⟨∑ j, D j, fun φ hφ ↦ ?_, fun x hx hsymm ξ hξ h ↦ ?_⟩
  · set w := TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM
      (TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens (CoordinateSpace n)), ℝ))
    have hs := val_symm_chartTestCLM_eq_smul_cutoffFrameSection hc hcE he (Ψ := Ψ) rfl heq hρ
      (fun y hy ↦ hρ1 y (Or.inl hy)) hφ (u := w.hasCompactSupport.toSchwartzMap w.contDiff)
      (fun z _ ↦ by simp [w]) v
    rw [smulLeftCLM_eq_sum_chartTestCLM hP hρ v he hρ't he' he't (he's ▸ inter_subset_left)
      (fun p _ ↦ by simp [e']) hρ'e' hΦ1 θ.contDiff hθs hθ1 b hR ha hs, map_sum, ofReal_sum,
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hD j]
    simp [S, chartComponent_apply, w]
  · -- Each cut-off component is microlocally smooth at `ξ` read in the chart `c`.
    have hsymm' : e'.symm =ᶠ[𝓝 (c x)] c.symm := by simpa [e'] using hsymm
    exact Distribution.IsMicrolocallySmoothAt.sum _ trivial fun j _ ↦
      hDm j _ _ ((OpenPartialHomeomorph.toDual_symm_comp_mfderiv_symm_eq_zero_iff c
        (contMDiffOn_of_mem_maximalAtlas hc) (contMDiffOn_symm_of_mem_maximalAtlas hc) hx).not.2 hξ)
        (isMicrolocallySmoothAt_cutoffCLM_chartComponent he' he't θ.contDiff hθs (b j) hx hsymm' h)

/-- **The transpose in a chart as a sum of pieces.** Let `c` be a chart over which `E` is
trivialized by `tE`, `χ` a cutoff on its target equal to `1` on an open set `B`, and `g k` finitely
many smooth functions adding up to `1` on a set `K'` containing the supports of the values of `P` on
the sections supported in `c⁻¹(supp χ)`. If each piece `φ ↦ T (g k · P (φ • v))`, the extension
being through `c` and `tE`, is given on the test functions on which `χ` is `1` by a distribution
`D k` on `ℝⁿ`, then over `B` the component of `T ∘ P` along `v` in `c` and `tE` is the sum of the
`D k`. -/
private theorem restrictCLM_chartComponent_sectionPseudodifferentialDualCLM_eq_sum
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE] (hcE : c.source ⊆ tE.baseSet)
    (v : V) {χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} {B : Opens (CoordinateSpace n)}
    (hBt : B ≤ ⟨c.target, c.open_target⟩) (hB1 : ∀ y ∈ B, χ y = 1) {K' : Set M}
    (hK' : ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, s.tsupport ⊆ c.symm '' tsupport χ →
      (P s).tsupport ⊆ K')
    {κ : Type*} [Fintype κ] {g : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hg : ∀ p ∈ K', ∑ k, g k p = 1) {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    {D : κ → 𝓓'((⊤ : Opens (CoordinateSpace n)), ℂ)}
    (hD : ∀ k (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)), (∀ y ∈ tsupport φ, χ y = 1) →
      (T (smulLeftCLM (g k) (sectionPseudodifferentialCLM P hP (tE.chartTestCLM c
        (contMDiffOn_of_mem_maximalAtlas hc) hcE
        (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)))) : ℂ) =
        D k (TestFunction.monoCLM ℝ φ)) :
    (Distribution.restrictCLM (tE.chartComponent c (contMDiffOn_of_mem_maximalAtlas hc) hcE
      (sectionPseudodifferentialDualCLM P hP T) v) : 𝓓'(B, ℂ)) =
      Distribution.restrictCLM (∑ k, D k) := by
  ext φ'
  rw [Distribution.restrictCLM_apply, Distribution.restrictCLM_apply, chartComponent_apply,
    sectionPseudodifferentialDualCLM_apply]
  set φ : 𝓓(⟨c.target, c.open_target⟩, ℝ) := TestFunction.monoCLM ℝ φ'
  have hφχ (y) (hy : y ∈ tsupport φ) : χ y = 1 :=
    hB1 y (φ'.tsupport_subset (by simpa [φ, hBt] using hy))
  set Φ₀ := sectionPseudodifferentialCLM P hP (tE.chartTestCLM c
    (contMDiffOn_of_mem_maximalAtlas hc) hcE
    (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ))
  -- `Φ₀` is supported in `K'`, where the pieces add up to `1`.
  have hΦ₀ : closure {p | Φ₀ p ≠ 0} ⊆ K' := by
    have hs : ((ofCompactlySupported _ V E).symm (tE.chartTestCLM c
        (contMDiffOn_of_mem_maximalAtlas hc) hcE (TestFunction.postcompCLM
          (ContinuousLinearMap.toSpanSingleton ℝ v) φ))).val.tsupport ⊆ c.symm '' tsupport χ := by
      rw [val_symm_chartTestCLM, tsupport_chartTestSection, show ⇑(TestFunction.postcompCLM
        (ContinuousLinearMap.toSpanSingleton ℝ v) φ) = ContinuousLinearMap.toSpanSingleton ℝ v ∘ φ
          from TestFunction.postcompCLM_apply _ _]
      refine image_mono ((tsupport_comp_subset (map_zero _) φ).trans fun y hy ↦ ?_)
      exact subset_tsupport _ (by rw [mem_support, hφχ y hy]; exact one_ne_zero)
    have hΦ₀p (p : M) : Φ₀ p = P ((ofCompactlySupported _ V E).symm (tE.chartTestCLM c
        (contMDiffOn_of_mem_maximalAtlas hc) hcE (TestFunction.postcompCLM
          (ContinuousLinearMap.toSpanSingleton ℝ v) φ))).val p :=
      sectionPseudodifferentialCLM_apply hP _ p
    simp_rw [hΦ₀p, ← ContMDiffSection.tsupport_def]
    exact hK' _ hs
  rw [← sum_smulLeftCLM_eq_self Finset.univ (s := Φ₀) (χ := g) fun p hp ↦ hg p (hΦ₀ hp), map_sum,
    ofReal_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hD k φ hφχ]
  congr 1
  ext z
  simp [φ, hBt]

/-- **Pseudodifferential operators do not enlarge wave front sets** (Hörmander III, §18.1). If a
functional `T` on the bundle tests of `F` is microlocally smooth at a nonzero covector `ξ`, then so
is its transpose `T ∘ P` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)`. -/
theorem IsMicrolocallySmoothAt.sectionPseudodifferentialDualCLM [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (sectionPseudodifferentialDualCLM P hP T) x ξ := by
  classical
  -- The model space is nontrivial, since it carries the nonzero covector `ξ`.
  have : Nontrivial (CoordinateSpace n) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine hξ (ContinuousLinearMap.ext fun u ↦ ?_)
    rw [_root_.zero_apply]
    convert ξ.map_zero
    exact @Subsingleton.elim (CoordinateSpace n) hn u 0
  -- A chart `c` at `x` over which `E` is trivial, and a cutoff `χ` equal to `1` near `c x`.
  obtain ⟨c, hc, hxc, hcE, -⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x
  refine (isMicrolocallySmoothAt_iff _ (contMDiffOn_of_mem_maximalAtlas hc)
    (contMDiffOn_symm_of_mem_maximalAtlas hc) hcE hxc ξ).2 fun v ↦ ?_
  obtain ⟨χ, B, hBt, hyB, hB1⟩ := TestFunction.exists_opens_le_forall_eq_one (n := ⊤)
    (Ω := ⟨c.target, c.open_target⟩) (c.map_source hxc)
  -- `P` sends the chart tests supported in the support of `χ` to sections supported in `K'`.
  have hK : IsCompact (c.symm '' tsupport χ) := χ.hasCompactSupport.isCompact.image_of_continuousOn
    (c.continuousOn_symm.mono χ.tsupport_subset)
  obtain ⟨K', hK'c, hK', -⟩ := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 _ hK
  -- Charts `e i` agreeing with `c` over the support of `χ`, with a partition of unity `ρ i` on
  -- `K'`, and a partition of unity `τ k` on `K'` subordinate to trivializations of `F`.
  obtain ⟨ι, _, ρ, e, hρ1, he⟩ := hK'c.exists_smoothPartition_mem_maximalAtlas_eqOn_symm hc
    χ.hasCompactSupport.isCompact χ.tsupport_subset
  choose he hρc hρe hχe heq using he
  obtain ⟨N, τ, p, hτ, hτ1⟩ := hK'c.exists_finite_smooth_sum_eq_one_subordinate
    𝓘(ℝ, CoordinateSpace n) (U := fun p ↦ (trivializationAt W F p).baseSet)
    (fun p ↦ (trivializationAt W F p).open_baseSet)
    fun q _ ↦ mem_iUnion.2 ⟨q, FiberBundle.mem_baseSet_trivializationAt' q⟩
  -- The pieces `T (ρ i τ k · P (φ • v))`.
  choose D hD hDm using fun q : ι × Fin N ↦
    exists_forall_apply_smulLeftCLM_eq_and_isMicrolocallySmoothAt hP hc hcE v χ (he q.1)
      (hχe q.1) (heq q.1) (trivializationAt W F (p q.2)) (ρ' := ρ q.1 * τ q.2)
      ((hρc q.1).of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
      (tsupport_mul_subset_left.trans (hρe q.1)) (tsupport_mul_subset_right.trans (hτ q.2)) T
  -- Near `c x`, the component of `T ∘ P` along `v` is the sum of the pieces.
  have hsum := restrictCLM_chartComponent_sectionPseudodifferentialDualCLM_eq_sum hP hc hcE v hBt
    hB1 hK' (g := fun q : ι × Fin N ↦ ρ q.1 * τ q.2) (fun p hp ↦ by
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, Fintype.sum_prod_type, ← Finset.mul_sum,
        hρ1 p hp, hτ1 p hp, mul_one]) (T := T) hD
  rw [← Distribution.isMicrolocallySmoothAt_restrictCLM_iff hBt hyB, hsum,
    Distribution.isMicrolocallySmoothAt_restrictCLM_iff le_top hyB]
  have hsymm (i : ι) : (e i).symm =ᶠ[𝓝 (c x)] c.symm :=
    Filter.eventually_of_mem (B.isOpen.mem_nhds hyB) fun y hy ↦ heq i (subset_tsupport _ (by
      rw [mem_support, hB1 y hy]
      exact one_ne_zero))
  exact Distribution.IsMicrolocallySmoothAt.sum _ trivial fun q _ ↦
    hDm q x hxc (hsymm q.1) ξ hξ h

/-- **Pseudodifferential operators do not enlarge wave front sets** (Hörmander III, §18.1). The
wave front set of the transpose `T ∘ P` of a functional `T` on the bundle tests of `F` by a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` lies in the wave front set of `T`. -/
theorem waveFrontSet_sectionPseudodifferentialDualCLM_subset [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    waveFrontSet 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) ⊆
      waveFrontSet 𝓘(ℝ, CoordinateSpace n) T :=
  fun _ hp ↦ mem_waveFrontSet_iff.2 ⟨(mem_waveFrontSet_iff.1 hp).1, fun h ↦
    (mem_waveFrontSet_iff.1 hp).2
      (h.sectionPseudodifferentialDualCLM hP (mem_waveFrontSet_iff.1 hp).1)⟩

/-- **Pseudolocality on bundles.** The singular support of the transpose `T ∘ P` of a functional
`T` on the bundle tests of `F` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` lies in
the singular support of `T`. -/
theorem singularSupport_sectionPseudodifferentialDualCLM_subset [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ) :
    singularSupport 𝓘(ℝ, CoordinateSpace n) (sectionPseudodifferentialDualCLM P hP T) ⊆
      singularSupport 𝓘(ℝ, CoordinateSpace n) T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet]
  exact image_mono (waveFrontSet_sectionPseudodifferentialDualCLM_subset hP T)

end BundleTest

end TauCeti
