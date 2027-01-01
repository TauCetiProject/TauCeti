/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Regularization
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.Analysis.LocallyConvex.WeakSpace.Montel
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SmoothKernel
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Montel
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.PointMass
import TauCeti.MeasureTheory.Integral.StrongDual

/-!
# The kernel formula for locally smoothing operators on distributional sections

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres, and let `A : Γ_c(E) → Γ(F)` be a locally
smoothing operator (`TauCeti.testSectionSmoothingPseudodifferentialOperators`). On tests `A` is an
integral operator with a smooth kernel,

`A s (x) = ∫ K(x, y) (s y) dμ(y)`,

and it sends a compactly supported distributional section `T` of `E` to a smooth section `A T` of
`F` (`TauCeti.testSectionSmoothingExtension`). Here `T` acts on dual-density tests, so the measure
`μ` must come from a smooth density `ρ`: we assume `∫ f dμ = ∫ f ρ` for every compactly supported
continuous function `f` (the hypothesis `hρ`). For a Riemannian metric on `M`, `ρ` is the
Riemannian density and `μ` is the Riemannian volume
(`TauCeti.integral_riemannianVolume_eq_integralDensity_riemannianDensitySection`). This file proves
that the same kernel computes `A T`:

`φ (A T x) = T (y ↦ g(y) φ(K(x, y) ·) ρ_y)`

for every real linear functional `φ` on `F_x`, where `g` is any compactly supported smooth function
equal to `1` near the support of `T`
(`TauCeti.apply_testSectionSmoothingExtension_eq_kernelDualDensity`). The smooth section
`y ↦ φ(K(x, y) ·) ρ_y` of the dual-density bundle of `E` is `TauCeti.kernelDualDensity`. It
represents `A` on tests (`TauCeti.apply_eq_integralDensity_kernelDualDensity`).

The formula does not depend on a choice of density. For every `x` and `φ` there is exactly one
smooth section `κ` of the dual-density bundle of `E` with `φ (A s x) = ∫ κ(s)` for every test `s`
(`TauCeti.existsUnique_forall_apply_eq_integralDensity`), and `φ (A T x) = T (g κ)`
(`TauCeti.apply_testSectionSmoothingExtension_eq_cutoff`).

## The argument

The smooth section `A T` is known through its pairings `∫ ψ (A T) = T (g Aᵗ ψ)` with dual-density
tests `ψ` of `F`. Take tests `ψⱼ` which converge to the point mass at `x` with functional `φ`
(`TauCeti.DualDensityTest.exists_forall_tendsto_integralDensity_apply`). For every distributional
section `S` of `E`, the values `S (g Aᵗ ψⱼ) = ∫ ψⱼ (A (g S))` converge to `φ (A (g S) x)`, because
`A (g S)` is smooth. So the tests `g Aᵗ ψⱼ` form a weakly Cauchy sequence, and since the bundle
tests are a Montel space they converge to a test `k`, with `φ (A (g S) x) = S k` for every `S`.
Taking for `S` the smooth sections identifies `k` with `g κ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (operators with smooth kernels) and §6.3 (densities).
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 34 (Montel spaces).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]

/-! ### The dual-density section of a smooth kernel -/

variable {K : ∀ x y : M, E y →L[ℂ] F x}

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [∀ x, IsScalarTower ℝ ℂ (F x)]

/-- **The dual-density section of a smooth kernel.** For a kernel `K(x, y) : E_y → F_x` smooth in
trivializations, a smooth density `ρ` on `M`, a point `x` and a real linear functional `φ` on `F_x`,
this is the smooth section `y ↦ (v ↦ φ (K(x, y) v) ρ_y)` of the dual-density bundle of `E`. -/
def kernelDualDensity
    (ρ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℝ, DensityBundle 𝓘(ℝ, CoordinateSpace n) M⟯)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (x : M) (φ : F x →L[ℝ] ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V →L[ℝ] ℝ,
      fun y ↦ E y →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M y⟯ where
  toFun y := (φ ∘L (K x y).restrictScalars ℝ).smulRight (ρ y)
  contMDiff_toFun := by
    have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
    refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦ ?_
    exact (contMDiff_apply_kernel_apply hK x φ ⟨s, hs⟩).smul_section ρ.contMDiff

@[simp]
theorem kernelDualDensity_apply_apply
    (ρ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℝ, DensityBundle 𝓘(ℝ, CoordinateSpace n) M⟯)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (x : M) (φ : F x →L[ℝ] ℝ) (y : M) (v : E y) :
    kernelDualDensity ρ hK x φ y v = φ (K x y v) • ρ y :=
  (rfl)

/-- **The dual-density section of a smooth kernel represents the operator on tests.** Let
`K(x, y) : E_y → F_x` be a smooth kernel and `μ` the measure of a smooth density `ρ`, and suppose
that `ψ (A s x) = ∫ ψ (K(x, y) (s y)) dμ(y)` for a test `s` of `E`, a point `x` and all complex
linear functionals `ψ` on `F_x`. Then `φ (A s x) = ∫ φ (K(x, y) (s y)) ρ_y` for every real linear
functional `φ` on `F_x`. -/
theorem apply_eq_integralDensity_kernelDualDensity
    {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {ρ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℝ, DensityBundle 𝓘(ℝ, CoordinateSpace n) M⟯}
    (hρ : ∀ f : M → ℝ, Continuous f → HasCompactSupport f →
      ∫ y, f y ∂μ = integralDensity fun y ↦ f y • ρ y)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    {x : M} {s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E}
    (hKA : ∀ ψ : F x →L[ℂ] ℂ, ψ (A s x) = ∫ y, ψ (K x y (s y)) ∂μ) (φ : F x →L[ℝ] ℝ) :
    φ (A s x) = integralDensity fun y ↦ kernelDualDensity ρ hK x φ y (s y) := by
  have := VectorBundle.continuousSMul ℂ W F x
  have hc : HasCompactSupport fun y ↦ K x y (s y) :=
    s.isCompact_tsupport.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun y hy hsy ↦ hy (by simp [hsy]))
  have hint (ψ : F x →L[ℂ] ℂ) : Integrable (fun y ↦ ψ (K x y (s y))) μ := by
    simpa only [BundleTest.toSection_apply] using
      integrable_kernel_apply (μ := μ) hK (BundleTest.toSection ℂ _ V E s) (x := x)
        (by simpa only [BundleTest.toSection_apply] using hc) ψ
  have hφ : Continuous fun y ↦ φ (K x y (s y)) := by
    simpa only [BundleTest.toSection_apply] using
      (contMDiff_apply_kernel_apply hK x φ (BundleTest.toSection ℝ _ V E s)).continuous
  rw [strongDual_real_apply_eq_integral (𝕜 := ℂ) hint hKA φ,
    hρ _ hφ (hc.comp_left (map_zero φ))]
  simp

/-! ### The kernel formula -/

variable [NeZero n] [SigmaCompactSpace M]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [FiniteDimensional ℂ W] [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- For a compactly supported smooth function `g`, a value of the smooth section `A (g S)`, read
through a linear functional on the fibre, is the pairing of the distributional section `S` with one
dual-density test `k`, which does not depend on `S`. -/
private theorem exists_forall_apply_testSectionSmoothingExtension_smulLeftDualCLM
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hg : HasCompactSupport g) (x : M)
    (φ : F x →L[ℝ] ℝ) :
    ∃ k : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E,
      ∀ S : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E,
        φ (testSectionSmoothingExtension A hA ⟨BundleTest.smulLeftDualCLM g S,
          BundleTest.mem_compactlySupportedDual.2
            (BundleTest.isCompact_dsupport_smulLeftDualCLM g S hg)⟩ x) = S k := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  obtain ⟨ψ, hψ⟩ := DualDensityTest.exists_forall_tendsto_integralDensity_apply
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) x φ
  obtain ⟨h, hh, hh1⟩ :=
    hg.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  -- `S (g Aᵗ ψⱼ) = ∫ ψⱼ (A (g S))`, which converges since `A (g S)` is a smooth section.
  have key (S : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E) :
      Tendsto (fun j ↦ S ((A.restrictScalars ℝ).cutoffTestDensityTranspose g hg (ψ j))) atTop
        (𝓝 (φ (testSectionSmoothingExtension A hA ⟨BundleTest.smulLeftDualCLM g S,
          BundleTest.mem_compactlySupportedDual.2
            (BundleTest.isCompact_dsupport_smulLeftDualCLM g S hg)⟩ x))) := by
    refine (hψ _ (testSectionSmoothingExtension A hA _).contMDiff.continuous).congr fun j ↦ ?_
    rw [integralDensity_testSectionSmoothingExtension hA _ hh (hh1.filter_mono (nhdsSet_mono
      ((BundleTest.dsupport_smulLeftDualCLM_subset g S).trans inter_subset_right))),
      BundleTest.smulLeftDualCLM_apply]
    congr 1
    refine BundleTest.ext fun y ↦ ?_
    simp only [BundleTest.smulLeftCLM_apply, LinearMap.cutoffTestDensityTranspose_apply]
    by_cases hy : y ∈ tsupport g
    · rw [hh1.self_of_nhdsSet y hy, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  -- So the tests `g Aᵗ ψⱼ` form a weakly Cauchy sequence in a Montel space, and they converge.
  obtain ⟨k, hk⟩ := MontelSpace.exists_tendsto_of_forall_tendsto (𝕜 := ℝ) fun f ↦
    ⟨_, key (ContinuousLinearMap.toUniformConvergenceCLM _ _ _ f)⟩
  exact ⟨k, fun S ↦ tendsto_nhds_unique (key S) ((S.continuous.tendsto k).comp hk)⟩

/-- For a compactly supported smooth function `g`, a point `x` and a linear functional `φ` on the
fibre at `x`, there is one dual-density test `k` with `φ (A (g S) x) = S k` for every distributional
section `S` and `φ (A (g t) x) = ∫ k(t)` for every test `t`. -/
private theorem exists_forall_apply_smulLeftCLM_eq_integralDensity
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hg : HasCompactSupport g) (x : M)
    (φ : F x →L[ℝ] ℝ) :
    ∃ k : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E,
      (∀ S : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E,
        φ (testSectionSmoothingExtension A hA ⟨BundleTest.smulLeftDualCLM g S,
          BundleTest.mem_compactlySupportedDual.2
            (BundleTest.isCompact_dsupport_smulLeftDualCLM g S hg)⟩ x) = S k) ∧
      ∀ t : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
        φ (A (BundleTest.smulLeftCLM g t) x) = integralDensity fun y ↦ k y (t y) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨k, hk⟩ := exists_forall_apply_testSectionSmoothingExtension_smulLeftDualCLM hA hg x φ
  refine ⟨k, hk, fun t ↦ ?_⟩
  have hint (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) :=
    s.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, CoordinateSpace n)
  rw [← BundleDistribution.ofSection_apply (hint t), ← hk,
    ← testSectionSmoothingExtension_ofSection hA]
  congr 3
  exact Subtype.ext ((congrArg (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V)
    (funext fun y ↦ BundleTest.smulLeftCLM_apply g t y)).trans
      (BundleDistribution.smulLeftDualCLM_ofSection_of_locallyIntegrableSection g (hint t)).symm)

/-- **Locally smoothing operators have density-valued kernels.** For a locally smoothing operator
`A : Γ_c(E) → Γ(F)`, a point `x` and a real linear functional `φ` on `F_x`, there is exactly one
smooth section `κ` of the dual-density bundle of `E` with `φ (A s x) = ∫ κ(s)` for every test
`s`. -/
theorem existsUnique_forall_apply_eq_integralDensity
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) (x : M) (φ : F x →L[ℝ] ℝ) :
    ∃! κ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V →L[ℝ] ℝ,
        fun y ↦ E y →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M y⟯,
      ∀ s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
        φ (A s x) = integralDensity fun y ↦ κ y (s y) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨κ, hκ⟩ := exists_forall_integralDensity_apply_eq (fun s ↦ φ (A s x)) fun L hL ↦ by
    obtain ⟨g, hg, hg1⟩ :=
      hL.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
    obtain ⟨k, -, hk⟩ := exists_forall_apply_smulLeftCLM_eq_integralDensity hA hg x φ
    refine ⟨BundleTest.toSection ℝ _ _ _ k, fun s hs ↦ ?_⟩
    simp only [BundleTest.toSection_apply]
    rw [← hk, BundleTest.smulLeftCLM_eq_self_of_forall_ne_zero fun y hy ↦
      hg1.self_of_nhdsSet y (hs (subset_closure hy))]
  exact ⟨κ, fun s ↦ (hκ s).symm, fun κ' hκ' ↦
    eq_of_forall_integralDensity_apply_eq fun s ↦ (hκ' s).symm.trans (hκ s).symm⟩

/-- **The kernel formula on distributional sections, for a density-valued kernel.** Let `A` be a
locally smoothing operator and `κ` a smooth section of the dual-density bundle of `E` with
`φ (A s x) = ∫ κ(s)` for every test `s` of `E`. Then `φ (A T x) = T (g κ)` for every compactly
supported distributional section `T` of `E`, where `g` is any compactly supported smooth function
equal to `1` near the support of `T`. -/
theorem apply_testSectionSmoothingExtension_eq_cutoff
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) {x : M} {φ : F x →L[ℝ] ℝ}
    {κ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V →L[ℝ] ℝ,
      fun y ↦ E y →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M y⟯}
    (hκ : ∀ s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E,
      φ (A s x) = integralDensity fun y ↦ κ y (s y))
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E)
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hg : HasCompactSupport g)
    (hg1 : ∀ᶠ y in 𝓝ˢ (BundleTest.dsupport T.val), g y = 1) :
    φ (testSectionSmoothingExtension A hA T x) = T.val (BundleTest.cutoff (V →L[ℝ] ℝ)
      (fun y ↦ E y →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M y) g hg κ) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  obtain ⟨k, hkS, hk⟩ := exists_forall_apply_smulLeftCLM_eq_integralDensity hA hg x φ
  have hkκ : k = BundleTest.cutoff (V →L[ℝ] ℝ)
      (fun y ↦ E y →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M y) g hg κ :=
    BundleTest.ext_integralDensity fun t ↦ by
      rw [← hk, hκ, BundleTest.integralDensity_cutoff_apply]
  rw [← hkκ, ← hkS]
  congr 3
  -- `g T = T`, since `g` is `1` near the support of `T`.
  refine Subtype.ext (DFunLike.ext _ _ fun χ ↦ ?_)
  rw [BundleTest.smulLeftDualCLM_apply]
  refine (BundleTest.map_eq_map_of_eventuallyEq T.val ?_).symm
  filter_upwards [hg1] with y hy
  simp [hy]

/-- **The kernel formula on distributional sections.** Let `K(x, y) : E_y → F_x` be a smooth kernel
and `μ` the measure of a smooth density `ρ`, and suppose that at the point `x` the locally smoothing
operator `A` is given on the tests `s` of `E` by `ψ (A s x) = ∫ ψ (K(x, y) (s y)) dμ(y)`, for the
complex linear functionals `ψ` on `F_x`. Then

`φ (A T x) = T (y ↦ g(y) φ(K(x, y) ·) ρ_y)`

for every compactly supported distributional section `T` of `E` and every real linear functional `φ`
on `F_x`, where `g` is any compactly supported smooth function equal to `1` near the support of
`T`. -/
theorem apply_testSectionSmoothingExtension_eq_kernelDualDensity
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {ρ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℝ, DensityBundle 𝓘(ℝ, CoordinateSpace n) M⟯}
    (hρ : ∀ f : M → ℝ, Continuous f → HasCompactSupport f →
      ∫ y, f y ∂μ = integralDensity fun y ↦ f y • ρ y)
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    {x : M} (hKA : ∀ s (ψ : F x →L[ℂ] ℂ), ψ (A s x) = ∫ y, ψ (K x y (s y)) ∂μ)
    (T : BundleDistribution.compactlySupported 𝓘(ℝ, CoordinateSpace n) M V E)
    {g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hg : HasCompactSupport g)
    (hg1 : ∀ᶠ y in 𝓝ˢ (BundleTest.dsupport T.val), g y = 1) (φ : F x →L[ℝ] ℝ) :
    φ (testSectionSmoothingExtension A hA T x) = T.val (BundleTest.cutoff (V →L[ℝ] ℝ)
      (fun y ↦ E y →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M y) g hg
        (kernelDualDensity ρ hK x φ)) :=
  apply_testSectionSmoothingExtension_eq_cutoff hA
    (fun s ↦ apply_eq_integralDensity_kernelDualDensity hρ hK (hKA s) φ) T hg hg1

end TauCeti
