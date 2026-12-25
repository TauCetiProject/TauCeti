/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.SmoothKernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complex
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.Atlas
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Kernel
import TauCeti.Geometry.Manifold.ContMDiffMap.FundamentalLemma
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Splitting
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Off-diagonal kernels and the topology of pseudodifferential operators

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, `n ≠ 0`, and `μ` a measure on `M` with a smooth
positive density (`TauCeti.HasSmoothPositiveDensity`). The classical pseudodifferential operators of
order `m` on `M` carry the coarsest topology for which the symbols of the compressions `φ P ψ` in
all charts of the maximal atlas are continuous
(`TauCeti.classicalPseudodifferentialOperators.instTopologicalSpace`). This file describes the same
topology by the symbols in the charts of one atlas and the smooth kernels of `P` off the diagonal.

If the smooth functions `f` and `g` have disjoint compact supports, then `f P g` has a unique smooth
kernel `K` on `M × M`, that is `f(x) P(g u)(x) = ∫ K(x, y) u(y) dμ(y)`
(`TauCeti.classicalPseudodifferentialOperators.offDiagonalKernel`). The space `C^∞(M × M)` of smooth
kernels has the weak Whitney topology, given by the seminorms of all derivatives on compact subsets
of charts, and we show:

* **the kernel `K` depends continuously on `P`.** Split `f P g = f (∑ᵢ φᵢ P ψᵢ) g` along cutoffs in
  common charts, the same for every `P`. The kernel is then a finite sum of kernels of
  `f Op(aᵢ) g`, where `aᵢ` is a chart compression symbol of `P`. The classical symbols `a` form a
  Fréchet space, so the kernel of `f Op(a) g` is continuous in `a` by the closed graph theorem
  (`ContMDiffMap.continuous_of_forall_continuous_integral_mul`);
* **the integral operator of a smooth kernel depends continuously on the kernel**, for kernels
  supported in a fixed compact set, with values in the operators of every order. This is the closed
  graph theorem in the other direction.

Now let `A` be a set of charts whose sources cover `M`. For cutoffs `φ`, `ψ` in any chart of the
maximal atlas, take functions `ρᵢ` with `∑ᵢ ρᵢ = 1` on the support of `φ`, each a cutoff in a chart
of `A`, cutoffs `χᵢ` in the same chart equal to `1` near the support of `ρᵢ`, and `θ` with compact
support equal to `1` on the support of `ψ`. Then

`φ P ψ = φ (∑ᵢ ρᵢ P χᵢ + ∑ᵢ ρᵢ P (1 - χᵢ) θ) ψ`,

where the terms of the first sum are chart quantizations in charts of `A`, and those of the second
are off-diagonal pieces. So the symbols in the charts of `A` and the off-diagonal kernels determine
the topology. As for the topology itself, this does not control the supports of the kernels of a
family of operators.

## Main definitions

* `TauCeti.classicalPseudodifferentialOperators.offDiagonalKernel`: the smooth kernel of `f P g`, as
  a linear function of `P`.
* `TauCeti.classicalPseudodifferentialOperators.smoothKernelOperatorCLM`: the operator with kernel
  `χ k`, for a fixed compactly supported `χ`, as a continuous linear function of the smooth
  kernel `k`.

## Main results

All in the namespace `TauCeti.classicalPseudodifferentialOperators`:

* `offDiagonalKernel_eq_iff`, `tsupport_offDiagonalKernel_subset`: the off-diagonal kernel is the
  only smooth kernel of `f P g`, and is supported in the product of the supports of `f` and `g`.
* `continuous_offDiagonalKernel`: the off-diagonal kernels are continuous in the operator, for the
  `C^∞` topology on kernels.
* `continuous_smoothKernelOperator`: a continuous family of smooth kernels with supports in a fixed
  compact set gives a continuous family of operators of every order.
* `continuous_iff_atlas_offDiagonalKernel`: a family of operators is continuous exactly when its
  symbols in the charts of `A` and its off-diagonal kernels are continuous families.
* `instTopologicalSpace_eq_atlas_inf_offDiagonalKernel`: the same statement as an equality of
  topologies.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 2.15 (the closed graph theorem).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Distributions SchwartzMap Topology TauCeti.ManifoldWeakWhitney

namespace TauCeti

namespace classicalPseudodifferentialOperators

variable {n : ℕ} {m : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M] in
/-- The product `y ↦ K(x, y) u(y)` of a smooth kernel and a smooth function, one of which has
compact support, is integrable. -/
private theorem integrable_kernel_mul
    {K : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯}
    {u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : HasCompactSupport K ∨ HasCompactSupport u) (x : M) :
    Integrable (fun y ↦ K (x, y) * u y) μ :=
  ((K.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).mul
    u.contMDiff.continuous).integrable_of_hasCompactSupport
      (h.elim (fun hK ↦ (hK.comp_prodMk_right x).mul_right) (·.mul_left))

/-! ### Smooth kernels of off-diagonal pieces -/

section Kernel

variable [NeZero n] {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
  (hg : HasCompactSupport g) (hfg : Disjoint (tsupport f) (tsupport g))

omit [SigmaCompactSpace M] in
include hμ hf hg hfg in
/-- Pseudolocality: `f P g` has a smooth kernel when `f` and `g` have disjoint compact supports. -/
private theorem exists_forall_mul_apply_mul_eq_integral
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
    ∃ K : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∀ (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
        f x * P.val (g * u) x = ∫ y, K (x, y) * u y ∂μ := by
  obtain ⟨K, hK, -, hKu⟩ :=
    ((mem_classicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral
    (fun e he ↦ (hasSmoothPositiveDensity_iff.1 hμ e he).imp fun _ h ↦
      ⟨h.1, fun y hy ↦ (h.2.1 y hy).ne', h.2.2⟩) subset_rfl
    fun x ↦ ⟨_, IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x⟩).1
      P.property).2.1 f g hf hg hfg
  exact ⟨⟨K, hK⟩, hKu⟩

omit [NeZero n] in
include hμ in
/-- The smooth kernels on `M × M` are determined by their pairings, for a measure with a smooth
positive density. -/
private theorem kernel_eq_of_forall_integral_mul_eq
    {K₁ K₂ : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      ∀ x, ∫ y, K₁ (x, y) * u y ∂μ = ∫ y, K₂ (x, y) * u y ∂μ) : K₁ = K₂ :=
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  ContMDiffMap.eq_of_forall_integral_mul_eq h

variable (m) in
/-- **The off-diagonal kernels of an operator.** Let `μ` be a measure with a smooth positive density
and `f`, `g` smooth functions with disjoint compact supports. For a classical pseudodifferential
operator `P` of order `m`, the operator `u ↦ f · P (g u)` has a unique smooth kernel `K` on `M × M`,
`f(x) P(g u)(x) = ∫ K(x, y) u(y) dμ(y)`; it depends linearly on `P`. If `P` has the distribution
kernel `k(x, y)`, then `K(x, y) = f(x) k(x, y) g(y)`. -/
def offDiagonalKernel :
    classicalPseudodifferentialOperators (n := n) (M := M) m →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun P := (exists_forall_mul_apply_mul_eq_integral hμ hf hg hfg P).choose
  map_add' P Q := kernel_eq_of_forall_integral_mul_eq hμ fun u hu x ↦ by
    have h (R : classicalPseudodifferentialOperators (n := n) (M := M) m) :=
      (exists_forall_mul_apply_mul_eq_integral hμ hf hg hfg R).choose_spec u x
    simp only [ContMDiffMap.coe_add, Pi.add_apply, add_mul]
    rw [integral_add (integrable_kernel_mul (.inr hu) x) (integrable_kernel_mul (.inr hu) x),
      ← h, ← h, ← h]
    simp [mul_add]
  map_smul' c P := kernel_eq_of_forall_integral_mul_eq hμ fun u _ x ↦ by
    have h (R : classicalPseudodifferentialOperators (n := n) (M := M) m) :=
      (exists_forall_mul_apply_mul_eq_integral hμ hf hg hfg R).choose_spec u x
    simp only [RingHom.id_apply, ContMDiffMap.complex_smul_apply, mul_assoc]
    rw [integral_const_mul, ← h, ← h]
    simp [ContMDiffMap.complex_smul_apply, mul_left_comm]

/-- The off-diagonal kernel represents `f P g`: `f(x) P(g u)(x) = ∫ K(x, y) u(y) dμ(y)`. -/
theorem mul_apply_mul_eq_integral_offDiagonalKernel
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    f x * P.val (g * u) x = ∫ y, offDiagonalKernel m hμ hf hg hfg P (x, y) * u y ∂μ :=
  (exists_forall_mul_apply_mul_eq_integral hμ hf hg hfg P).choose_spec u x

/-- The off-diagonal kernel of `P` is the only smooth function on `M × M` that represents `f P g`
on the compactly supported smooth functions. -/
theorem offDiagonalKernel_eq_iff {P : classicalPseudodifferentialOperators (n := n) (M := M) m}
    {K : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯} :
    offDiagonalKernel m hμ hf hg hfg P = K ↔
      ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
        ∀ x, f x * P.val (g * u) x = ∫ y, K (x, y) * u y ∂μ := by
  refine ⟨?_, fun h ↦ kernel_eq_of_forall_integral_mul_eq hμ fun u hu x ↦ ?_⟩
  · rintro rfl u - x
    exact mul_apply_mul_eq_integral_offDiagonalKernel hμ hf hg hfg P u x
  · rw [← h u hu x, mul_apply_mul_eq_integral_offDiagonalKernel hμ hf hg hfg P u x]

/-- The off-diagonal kernel of `f P g` is supported in the product of the supports of `f` and
`g`. -/
theorem tsupport_offDiagonalKernel_subset
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
    tsupport (offDiagonalKernel m hμ hf hg hfg P) ⊆ tsupport f ×ˢ tsupport g := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := ChartedSpace.locallyCompactSpace (CoordinateSpace n) M
  set K := offDiagonalKernel m hμ hf hg hfg P with hK
  have hKc (x : M) : Continuous fun y ↦ K (x, y) :=
    K.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  refine closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport f).prod (isClosed_tsupport g))
  by_contra hfgp
  refine hp ?_
  rcases not_and_or.1 hfgp with h | h
  · -- All the pairings of `K(x, ·)` vanish when `f(x) = 0`.
    refine apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero
      (I := 𝓘(ℝ, CoordinateSpace n)) (μ := μ) (hKc p.1).continuousOn isOpen_univ
      (fun u _ _ ↦ ?_) (mem_univ p.2)
    simp_rw [mul_comm (u _)]
    rw [hK, ← mul_apply_mul_eq_integral_offDiagonalKernel, image_eq_zero_of_notMem_tsupport h,
      zero_mul]
  · -- The pairing of `K(x, ·)` with `u` vanishes when `g u = 0`.
    refine apply_eq_zero_of_forall_integral_contMDiffMap_mul_eq_zero
      (I := 𝓘(ℝ, CoordinateSpace n)) (μ := μ) (hKc p.1).continuousOn
      (isClosed_tsupport g).isOpen_compl (fun u _ hu ↦ ?_) h
    have hgu : g * u = 0 := by
      ext y
      by_cases hy : y ∈ tsupport g
      · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hu h' hy]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    simp_rw [mul_comm (u _)]
    rw [hK, ← mul_apply_mul_eq_integral_offDiagonalKernel, hgu]
    simp

/-- The off-diagonal kernels have compact support. -/
theorem hasCompactSupport_offDiagonalKernel
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
    HasCompactSupport (offDiagonalKernel m hμ hf hg hfg P) :=
  (hf.isCompact.prod hg.isCompact).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_offDiagonalKernel_subset hμ hf hg hfg P)

/-- **The off-diagonal kernels depend continuously on the operator** in the `C^∞` topology: every
derivative of the kernel of `f P g` is controlled, uniformly on compact sets, by finitely many
coefficient and remainder seminorms of chart compression symbols of `P`. -/
theorem continuous_offDiagonalKernel :
    Continuous (offDiagonalKernel (M := M) m hμ hf hg hfg) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Split `f P g = f (∑ᵢ φᵢ P ψᵢ) g` along cutoffs in common charts. Each `φᵢ P ψᵢ` is a chart
  -- quantization of a chart compression symbol of `P`.
  obtain ⟨ι, _, e, he, φ, ψ, hsplit⟩ :=
    exists_forall_mulLeft_comp_comp_mulLeft_eq_of_hasCompactSupport hf hg
  choose φ₁ hφ₁ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (φ i).hasCompactSupport.isCompact (φ i).tsupport_subset
  choose ψ₁ hψ₁ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (ψ i).hasCompactSupport.isCompact (ψ i).tsupport_subset
  let Q (i : ι) := (e i).chartQuantizationCLM (m := m) (he i) (φ₁ i) (ψ₁ i)
  have h (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
      offDiagonalKernel m hμ hf hg hfg P = ∑ i, offDiagonalKernel m hμ hf hg hfg
        (Q i ((e i).chartCompressionSymbol (he i) (φ i) (ψ i) P)) := by
    rw [← map_sum]
    refine (offDiagonalKernel_eq_iff hμ hf hg hfg).2 fun u _ x ↦ ?_
    rw [← mul_apply_mul_eq_integral_offDiagonalKernel, Submodule.coe_sum]
    simp only [Q, OpenPartialHomeomorph.coe_chartQuantizationCLM_apply]
    simp only [(e _).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he _)
      ((e _).quantizeSchwartzValue_chartCompressionSymbol (he _) (φ _) (ψ _) P)
      (fun y hy ↦ (hφ₁ _).self_of_nhdsSet y hy) (fun y hy ↦ (hψ₁ _).self_of_nhdsSet y hy)]
    simpa [Finset.mul_sum, -mul_eq_mul_left_iff] using congrArg (fun T ↦ T u x) (hsplit P.val)
  refine Continuous.congr ?_ fun P ↦ (h P).symm
  -- The kernel of a chart quantization is continuous in the symbol, by automatic continuity.
  refine continuous_finsetSum _ fun i _ ↦ Continuous.comp
    (g := (offDiagonalKernel m hμ hf hg hfg).comp (Q i).toLinearMap) ?_
    (continuous_chartCompressionSymbol (he i) (φ i) (ψ i))
  refine ContMDiffMap.continuous_of_forall_continuous_integral_mul (μ := μ) _ fun u _ x ↦ ?_
  simp only [LinearMap.comp_apply, ← mul_apply_mul_eq_integral_offDiagonalKernel]
  have hgu : HasCompactSupport (g * u) := by
    rw [ContMDiffMap.coe_mul]
    exact hg.mul_right
  exact continuous_const.mul ((continuous_apply_of_hasCompactSupport hgu x).comp (Q i).continuous)

end Kernel

/-! ### Operators with smooth kernels -/

variable (m) in
/-- **Operators with smooth kernels, continuously in the kernel.** Let `μ` be a measure with a
smooth positive density and `χ` a smooth function on `M × M` with compact support. The integral
operators with the kernels `χ k` form a continuous linear map
`k ↦ (u ↦ ∫ χ(·, y) k(·, y) u(y) dμ(y))` from the smooth kernels `k`, with the `C^∞` topology, to
the classical pseudodifferential operators of every order `m`. -/
def smoothKernelOperatorCLM
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hχ : HasCompactSupport χ) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ]
      classicalPseudodifferentialOperators (n := n) (M := M) m :=
  have hc (k : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯) :
      HasCompactSupport ⇑(χ * k) := by
    rw [ContMDiffMap.coe_mul]
    exact hχ.mul_right
  let L : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      classicalPseudodifferentialOperators (n := n) (M := M) m :=
    { toFun k := ⟨smoothKernelOperator μ (χ * k).contMDiff (hc k),
        smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m
          (smoothKernelOperator_mem_smoothingPseudodifferentialOperators
            (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he) _ _)⟩
      map_add' k l := Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffMap.ext fun x ↦ by
        simp only [Submodule.coe_add, LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply,
          smoothKernelOperator_apply]
        rw [← integral_add (integrable_kernel_mul (.inl (hc k)) x)
          (integrable_kernel_mul (.inl (hc l)) x)]
        simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_add, Pi.mul_apply, Pi.add_apply, mul_add,
          add_mul]
      map_smul' c k := Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffMap.ext fun x ↦ by
        simp only [RingHom.id_apply, Submodule.coe_smul, LinearMap.smul_apply,
          ContMDiffMap.complex_smul_apply, smoothKernelOperator_apply]
        rw [← integral_const_mul]
        simp only [ContMDiffMap.coe_mul, ContMDiffMap.complex_smul_apply, Pi.mul_apply, mul_assoc,
          mul_left_comm c] }
  { L with
    cont := by
      -- Automatic continuity on the Fréchet space of smooth kernels.
      let _ : UniformSpace C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M;
        𝓘(ℝ, ℂ), ℂ⟯ := IsTopologicalAddGroup.rightUniformSpace _
      have : IsUniformAddGroup C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M;
        𝓘(ℝ, ℂ), ℂ⟯ := isUniformAddGroup_of_addCommGroup
      have : CompleteSpace C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M;
        𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.completeSpace_manifoldWeakWhitney
      have := ContMDiffMap.metrizableSpace_manifoldWeakWhitney_of_sigmaCompact (M := M × M)
        (I := 𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) (F := ℂ) (n := ∞)
      refine continuous_of_forall_continuous_apply L fun u x ↦ ?_
      refine (ContMDiffMap.continuous_integral_mul (μ := μ) (u := fun y ↦ χ (x, y) * u y)
        ((χ.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).mul
          u.contMDiff.continuous) (hχ.comp_prodMk_right x).mul_right x).congr fun k ↦ ?_
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, smoothKernelOperator_apply,
        ContMDiffMap.coe_mul, Pi.mul_apply, mul_left_comm (k _), mul_assoc] }

@[simp]
theorem smoothKernelOperatorCLM_apply
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hχ : HasCompactSupport χ)
    (k : C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (smoothKernelOperatorCLM m hμ hχ k).val u x = ∫ y, χ (x, y) * k (x, y) * u y ∂μ :=
  smoothKernelOperator_apply μ _ _ u x

/-- **Smooth kernel operators depend continuously on the kernel.** Let `K(y)` be a family of smooth
kernels on `M × M` with supports in a fixed compact set, continuous in the `C^∞` topology. Then the
integral operators of the kernels `K(y)` form a continuous family of classical pseudodifferential
operators of every order `m`. -/
theorem continuous_smoothKernelOperator {X : Type*} [TopologicalSpace X]
    {K : X → C^∞⟮𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n), M × M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hK : Continuous K) {C : Set (M × M)} (hC : IsCompact C) (hKC : ∀ y, tsupport (K y) ⊆ C) :
    Continuous fun y ↦ (⟨smoothKernelOperator μ (K y).contMDiff
      (.of_support_subset_isCompact hC ((subset_tsupport _).trans (hKC y))),
      smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m
        (smoothKernelOperator_mem_smoothingPseudodifferentialOperators
          (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he) _ _)⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) := by
  -- For a cutoff `χ = 1` on `C`, the kernels are `K(y) = χ K(y)`.
  obtain ⟨χ, hχc, hχ⟩ := hC.exists_contMDiffMap_one_nhds_hasCompactSupport
    (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
  refine ((smoothKernelOperatorCLM m hμ
    (ContMDiffMap.hasCompactSupport_ofReal.2 hχc)).continuous.comp hK).congr fun y ↦
      Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffMap.ext fun x ↦ ?_
  have hχK (p : M × M) : ContMDiffMap.ofReal χ p * K y p = K y p := by
    by_cases hp : p ∈ tsupport (K y)
    · simp [hχ.self_of_nhdsSet p (hKC y hp)]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  refine (smoothKernelOperatorCLM_apply hμ _ (K y) u x).trans
    (Eq.trans ?_ (smoothKernelOperator_apply μ _ _ u x).symm)
  simp only [hχK]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- If the chart compression symbols of `P(y)` by cutoffs `φ` and `ψ` are a continuous family, then
so are the operators `φ P(y) ψ`. -/
private theorem continuous_mulLeft_comp_comp_mulLeft_complexCutoffPullback {X : Type*}
    [TopologicalSpace X] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {P : X → classicalPseudodifferentialOperators (n := n) (M := M) m}
    (hP : Continuous fun y ↦ e.chartCompressionSymbol he φ ψ (P y)) :
    Continuous fun y ↦ (⟨_, mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators (P y).property
        (e.complexCutoffPullback he ψ 1)) (e.complexCutoffPullback he φ 1)⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) := by
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  exact ((e.chartQuantizationCLM he φ₁ ψ₁).continuous.comp hP).congr fun y ↦ Subtype.ext <|
    (e.coe_chartQuantizationCLM_apply he φ₁ ψ₁ _).trans <|
      e.chartQuantization_eq_mulLeft_comp_comp_mulLeft he
        (e.quantizeSchwartzValue_chartCompressionSymbol he φ ψ (P y))
        (fun z hz ↦ hφ₁.self_of_nhdsSet z hz) fun z hz ↦ hψ₁.self_of_nhdsSet z hz

/-- If the off-diagonal kernels of `f P(y) g` are a continuous family, then so are the operators
`f P(y) g`. -/
private theorem continuous_mulLeft_comp_comp_mulLeft_of_continuous_offDiagonalKernel [NeZero n]
    {X : Type*} [TopologicalSpace X] {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hfg : Disjoint (tsupport f) (tsupport g))
    {P : X → classicalPseudodifferentialOperators (n := n) (M := M) m}
    (hP : Continuous fun y ↦ offDiagonalKernel m hμ hf hg hfg (P y)) :
    Continuous fun y ↦ (⟨_, mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators (P y).property g) f⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  (continuous_smoothKernelOperator hμ hP (hf.isCompact.prod hg.isCompact) fun y ↦
    tsupport_offDiagonalKernel_subset hμ hf hg hfg (P y)).congr fun y ↦ Subtype.ext <|
      LinearMap.ext fun u ↦ ContMDiffMap.ext fun x ↦
        (smoothKernelOperator_apply μ _ _ u x).trans <|
          (mul_apply_mul_eq_integral_offDiagonalKernel hμ hf hg hfg (P y) u x).symm.trans (by simp)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- **Splitting near and off the diagonal.** Let `ρᵢ`, `χᵢ` and `θ` be smooth functions on `M` with
`∑ᵢ ρᵢ = 1` on the support of `φ` and `θ = 1` on that of `ψ`, both read on `M` through the chart
`e`. The operators `P` and `∑ᵢ (ρᵢ P χᵢ + ρᵢ P (1 - χᵢ) θ)` have the same compression by `φ` and
`ψ`. -/
private theorem chartCompressionSymbol_sum_mulLeft_comp_comp_mulLeft
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {ι : Type*} [Fintype ι]
    {ρ χ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hρ : ∀ x ∈ e.symm '' tsupport φ, ∑ i, ρ i x = 1) (hθ : ∀ x ∈ e.symm '' tsupport ψ, θ x = 1)
    (P Q : classicalPseudodifferentialOperators (n := n) (M := M) m)
    (hQ : Q.val = ∑ i, (LinearMap.mulLeft ℂ (ρ i) ∘ₗ P.val ∘ₗ LinearMap.mulLeft ℂ (χ i) +
      LinearMap.mulLeft ℂ (ρ i) ∘ₗ P.val ∘ₗ LinearMap.mulLeft ℂ ((1 - χ i) * θ))) :
    e.chartCompressionSymbol he φ ψ Q = e.chartCompressionSymbol he φ ψ P := by
  refine (e.chartCompressionSymbol_eq_iff he φ ψ).2 fun u x ↦ ?_
  rw [e.quantizeSchwartzValue_chartCompressionSymbol, e.complexChartCompression_apply,
    e.complexChartCompression_apply, hQ]
  by_cases hφx : φ x = 0
  · simp [hφx]
  set v := e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤))
  have hθv : θ * v = v := by
    ext z
    by_cases hz : z ∈ tsupport v
    · simp [hθ z (e.tsupport_complexCutoffPullback_subset he ψ _ hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  -- `ρᵢ P (χᵢ v) + ρᵢ P ((1 - χᵢ) θ v) = ρᵢ P v`, and the `ρᵢ` add up to `1` at `e⁻¹ x`.
  have hsplit (a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (z : M) :
      P.val (a * v) z + P.val ((1 - a) * v) z = P.val v z := by
    rw [← Pi.add_apply, ← ContMDiffMap.coe_add, ← map_add, ← add_mul, add_sub_cancel, one_mul]
  congr 1
  simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, ContMDiffMap.coe_sum, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    Finset.sum_apply, Pi.add_apply, Pi.mul_apply, mul_assoc, hθv, ← mul_add, hsplit]
  rw [← Finset.sum_mul, hρ _ (mem_image_of_mem _ (subset_tsupport _ hφx)), one_mul]

/-! ### The topology from the symbols of one atlas and the off-diagonal kernels -/

section Atlas

variable [NeZero n] {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
  (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

include hμ in
/-- **Continuous families, through one atlas and the off-diagonal kernels.** Let `A` be a set of
charts of the maximal atlas whose sources cover `M`, and `μ` a measure with a smooth positive
density. A family `P(y)` of classical pseudodifferential operators of order `m` is continuous
exactly when

* for every chart `e ∈ A` and all cutoffs `φ`, `ψ` in its target, the symbol of the compression of
  `P(y)` by `φ` and `ψ` is a continuous family of classical symbols;
* for all smooth `f`, `g` with disjoint compact supports, the kernel of `f P(y) g` is a continuous
  family in `C^∞(M × M)`. -/
theorem continuous_iff_atlas_offDiagonalKernel (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) {X : Type*}
    [TopologicalSpace X] {P : X → classicalPseudodifferentialOperators (n := n) (M := M) m} :
    Continuous P ↔
      (∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
        Continuous fun y ↦ e.chartCompressionSymbol (hA he) φ ψ (P y)) ∧
      ∀ (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (hf : HasCompactSupport f)
        (hg : HasCompactSupport g) (hfg : Disjoint (tsupport f) (tsupport g)),
        Continuous fun y ↦ offDiagonalKernel m hμ hf hg hfg (P y) := by
  refine ⟨fun h ↦ ⟨fun e he φ ψ ↦ (continuous_chartCompressionSymbol (hA he) φ ψ).comp h,
    fun f g hf hg hfg ↦ (continuous_offDiagonalKernel hμ hf hg hfg).comp h⟩,
    fun ⟨hsymb, hker⟩ ↦ continuous_iff.2 fun e he φ ψ ↦ ?_⟩
  -- Finitely many cutoffs `rᵢ` in charts `cᵢ ∈ A` whose pullbacks `ρᵢ` add up to `1` on the
  -- support of `φ` read on `M`, cutoffs `χᵢ = 1` near the supports of the `rᵢ`, and a compactly
  -- supported function `θ` on `M` equal to `1` on the support of `ψ`.
  choose c hcA hc using hAM
  obtain ⟨N, p, r, -, hr⟩ := (e.isCompact_symm_image_tsupport
    φ).exists_sum_cutoffPullback_eq_one_of_mem_source c (fun x ↦ hA (hcA x)) (fun x _ ↦ hc x)
      (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  obtain ⟨θ, hθc, hθ⟩ := (e.isCompact_symm_image_tsupport
    ψ).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  choose χ hχ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(c (p i)).target, (c (p i)).open_target⟩) (r i).hasCompactSupport.isCompact
      (r i).tsupport_subset
  have hcM (i : Fin N) : c (p i) ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := hA (hcA _)
  let ρ (i : Fin N) := (c (p i)).complexCutoffPullback (hcM i) (r i) 1
  let σ (i : Fin N) := (1 - (c (p i)).complexCutoffPullback (hcM i) (χ i) 1) *
    ContMDiffMap.ofReal θ
  -- The terms `ρᵢ P χᵢ` and `ρᵢ P (1 - χᵢ) θ` are continuous.
  have hdiag (i : Fin N) := continuous_mulLeft_comp_comp_mulLeft_complexCutoffPullback
    (hcM i) (r i) (χ i) (hsymb _ (hcA (p i)) (r i) (χ i))
  have hoff (i : Fin N) := continuous_mulLeft_comp_comp_mulLeft_of_continuous_offDiagonalKernel hμ
    (f := ρ i) (g := σ i) (OpenPartialHomeomorph.hasCompactSupport_complexCutoffPullback _ _ _)
    (by rw [ContMDiffMap.coe_mul]; exact (ContMDiffMap.hasCompactSupport_ofReal.2 hθc).mul_left)
    (((c (p i)).disjoint_tsupport_complexCutoffPullback_one_sub (hcM i) (hχ i)).mono_right
      (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_left)) (hker _ _ _ _ _)
  -- The compression of `P` by `φ` and `ψ` is that of `∑ᵢ (ρᵢ P χᵢ + ρᵢ P (1 - χᵢ) θ)`.
  refine ((continuous_chartCompressionSymbol he φ ψ).comp
    (continuous_finsetSum Finset.univ fun i _ ↦ (hdiag i).add (hoff i))).congr fun y ↦
      chartCompressionSymbol_sum_mulLeft_comp_comp_mulLeft he φ ψ (ρ := ρ)
        (χ := fun i ↦ (c (p i)).complexCutoffPullback (hcM i) (χ i) 1) (θ := .ofReal θ)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) (P y) _ (by simp only [Submodule.coe_sum,
          Pi.add_apply, Submodule.coe_add, ρ, σ])
  · simp only [ρ, OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_sum,
      hr x hx, Complex.ofReal_one]
  · simp [hθ.self_of_nhdsSet x hx]

/-- **The topology of pseudodifferential operators as symbol topology plus `C^∞` topology of
kernels.** Let `A` be a set of charts of the maximal atlas whose sources cover `M`, and `μ` a
measure with a smooth positive density. The topology of the classical pseudodifferential operators
of order `m` is the coarsest one for which the chart compression symbols in the charts of `A`, with
values in the classical symbols, and the off-diagonal kernels, with values in `C^∞(M × M)`, are
continuous. -/
theorem instTopologicalSpace_eq_atlas_inf_offDiagonalKernel (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) :
    instTopologicalSpace (n := n) (M := M) (m := m) =
      (⨅ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
        (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
        .induced (e.chartCompressionSymbol (hA he) φ ψ) inferInstance) ⊓
      ⨅ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
        (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (hf : HasCompactSupport f)
        (hg : HasCompactSupport g) (hfg : Disjoint (tsupport f) (tsupport g)),
        .induced (offDiagonalKernel m hμ hf hg hfg) inferInstance := by
  refine le_antisymm ?_ (continuous_id_iff_le.1 ?_)
  · simp only [le_inf_iff, le_iInf_iff, ← continuous_iff_le_induced]
    exact (continuous_iff_atlas_offDiagonalKernel hμ hA hAM).1 continuous_id
  · refine (@continuous_iff_atlas_offDiagonalKernel _ _ _ _ _ _ _ _ _ _ _ _ hμ _ _ hA hAM _
      (_) id).2 ⟨fun e he φ ψ ↦ ?_, fun f g hf hg hfg ↦ ?_⟩
    · exact continuous_iff_le_induced.2 (inf_le_left.trans <| iInf_le_of_le e <|
        iInf_le_of_le he <| iInf_le_of_le φ <| iInf_le _ ψ)
    · exact continuous_iff_le_induced.2 (inf_le_right.trans <| iInf_le_of_le f <|
        iInf_le_of_le g <| iInf_le_of_le hf <| iInf_le_of_le hg <| iInf_le _ hfg)

end Atlas

end classicalPseudodifferentialOperators

end TauCeti
