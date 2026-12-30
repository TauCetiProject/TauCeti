/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SmoothKernel
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Locally smoothing operators between bundles are the operators with smooth kernels

Let `E`, `F` be smooth complex vector bundles with finite-dimensional fibres over a σ-compact
manifold `M` of positive dimension, and let `μ` be a measure on `M` with a smooth nonvanishing
density in every chart. This file identifies the locally smoothing operators `A : Γ_c(E) → Γ(F)`
(`TauCeti.testSectionSmoothingPseudodifferentialOperators`), the remainders of the
pseudodifferential calculus without proper support, with the operators

`A s (x) = ∫ K(x, y) (s y) dμ(y)`

for a kernel `K(x, y) : E_y → F_x` that is smooth on `M × M`
(`mem_testSectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral`). As in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SmoothKernel`, smoothness is read in
trivializations and the integral through the continuous linear functionals on `F_x`. For properly
supported operators that module characterizes order `-∞` by one kernel for each pair of cutoffs;
here a single kernel represents `A`.

If `K` is smooth, then `f A g` has the smooth compactly supported kernel `f(x) K(x, y) g(y)`, so it
has order `-∞`. Conversely, let `gᵢ` be a smooth partition of unity with cutoffs `hᵢ`, `gᵢ hᵢ = gᵢ`,
supported in the compact sets of a locally finite family. The operator `gᵢ A gⱼ` has order `-∞`, so
it has a smooth kernel `kᵢⱼ`, and `K(x, y) = ∑ᵢⱼ hᵢ(x) hⱼ(y) kᵢⱼ(x, y)` is a locally finite sum. At
a fixed `x` and for a compactly supported section only finitely many terms contribute to the
integral.

Nothing forces the kernel to vanish away from the diagonal: on a noncompact manifold the constant
kernel `1` gives a locally smoothing operator which does not preserve compact supports, and so is
not properly supported
(`exists_mem_testSectionSmoothingPseudodifferentialOperators_not_isTestSectionProperlySupported`).

## Main results

* `TauCeti.mem_testSectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral`:
  integral operators with smooth kernels are locally smoothing.
* `exists_forall_apply_eq_integral_of_mem_testSectionSmoothingPseudodifferentialOperators`: locally
  smoothing operators have smooth kernels.
* `mem_testSectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral`: the
  resulting equivalence.
* `exists_mem_testSectionSmoothingPseudodifferentialOperators_not_isTestSectionProperlySupported`:
  the constant kernel.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]

section

variable {K : ∀ x y : M, E y →L[ℂ] F x}

variable [MeasurableSpace M] {μ : Measure M}

variable {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  [T2Space M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- **Integral operators with smooth kernels are locally smoothing.** Let `μ` be a measure on `M`
with a smooth density in every chart, and `K(x, y) : E_y → F_x` a kernel smooth in trivializations.
If `φ (A s x) = ∫ φ (K(x, y) (s y)) dμ(y)` for every compactly supported section `s` and every
continuous linear functional `φ` on `F_x`, then `A` is locally smoothing. -/
theorem mem_testSectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hK : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
          (t'.baseSet ×ˢ t.baseSet))
    (hA : ∀ s x (φ : F x →L[ℂ] ℂ), φ (A s x) = ∫ y, φ (K x y (s y)) ∂μ) :
    A ∈ testSectionSmoothingPseudodifferentialOperators := by
  have := VectorBundle.continuousSMul ℂ W F
  refine mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_smul_comp_cutoff_mem.2
    fun f g hf hg ↦ mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral hμ
      (K := fun x y ↦ (f x * g y) • K x y)
      (fun t _ t' _ v ↦ contMDiffOn_mul_smul_kernel t t' v (hK t t' v) f g)
      ⟨tsupport f ×ˢ tsupport g, hf.isCompact.prod hg.isCompact, fun x y hxy ↦ ?_⟩ fun s x φ ↦ ?_
  · rw [mem_prod, not_and_or] at hxy
    refine ContinuousLinearMap.ext fun e ↦ ?_
    rcases hxy with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]
  · rw [smul_comp_cutoff_apply, map_smul, hA, ← integral_smul]
    simp [mul_smul]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- The piece `g A g'` of a locally smoothing operator, for smooth functions `g` and `g'` with
cutoffs `h` and `h'` equal to `1` on their supports, has a smooth kernel supported in
`supp h × supp h'`. -/
private theorem exists_kernel_piece [NeZero n] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators)
    {g h g' h' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g)
    (hh : HasCompactSupport h) (hg' : HasCompactSupport g') (hh' : HasCompactSupport h')
    (hgh : ∀ x, g x * h x = g x) (hgh' : ∀ x, g' x * h' x = g' x) :
    ∃ K : ∀ x y : M, E y →L[ℂ] F x,
      (∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
          ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
            (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
            (t'.baseSet ×ˢ t.baseSet)) ∧
        (∀ x y, ¬ (x ∈ tsupport h ∧ y ∈ tsupport h') → K x y = 0) ∧
          ∀ (s : BundleTest 𝓘(ℝ, CoordinateSpace n) V E) x (φ : F x →L[ℂ] ℂ),
            ∫ y, φ (K x y (s y)) ∂μ =
              φ (g x • A (BundleTest.cutoff V E g' hg' (BundleTest.toSection ℂ _ V E s)) x) := by
  have := VectorBundle.continuousSMul ℂ W F
  obtain ⟨k, hk, -, hkA⟩ := exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport hμ
    (mem_testSectionSmoothingPseudodifferentialOperators_iff_forall_smul_comp_cutoff_mem.1 hA
      g g' hg hg') hh hh'
  refine ⟨fun x y ↦ (h x * h' y) • k x y, fun t _ t' _ v ↦
    contMDiffOn_mul_smul_kernel t t' v (hk t t' v) h h', fun x y hxy ↦ ?_, fun s x φ ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun e ↦ ?_
    rcases not_and_or.1 hxy with hx | hy
    · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · set u := BundleTest.toSection ℂ _ V E s
    have hu : BundleTest.cutoff V E g' hg' (h' • h' • u) = BundleTest.cutoff V E g' hg' u :=
      BundleTest.ext fun y ↦ by simp [smul_smul, ← mul_assoc, hgh']
    calc ∫ y, φ (((h x * h' y) • k x y) (s y)) ∂μ
        = ∫ y, h x * φ (k x y ((h' • u) y)) ∂μ := by simp [u, mul_assoc]
      _ = _ := by
        rw [integral_const_mul, ← hkA (h' • u) x φ, smul_comp_cutoff_apply, hu]
        simp only [map_smul, smul_eq_mul]
        -- The goal is `h x * (h x * (g x * a)) = g x * a`: use `g h = g` twice.
        have hhg (a : ℂ) : h x * (g x * a) = g x * a := by rw [← mul_assoc, mul_comm (h x), hgh x]
        rw [hhg, hhg]

/-- **Locally smoothing operators have smooth kernels.** Let `M` be a σ-compact manifold of positive
dimension and `μ` a measure on `M`, finite on compact sets, with a smooth nonvanishing density in
every chart. For every locally smoothing operator `A` from the compactly supported sections of `E`
to the sections of `F` there is a kernel `K(x, y) : E_y → F_x`, smooth in trivializations on all of
`M × M`, with `A s x = ∫ K(x, y) (s y) dμ(y)`, read through the continuous linear functionals `φ` on
`F_x`. -/
theorem exists_forall_apply_eq_integral_of_mem_testSectionSmoothingPseudodifferentialOperators
    [SigmaCompactSpace M] [NeZero n] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hA : A ∈ testSectionSmoothingPseudodifferentialOperators) :
    ∃ K : ∀ x y : M, E y →L[ℂ] F x,
      (∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
          ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
            (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
            (t'.baseSet ×ˢ t.baseSet)) ∧
        ∀ s x (φ : F x →L[ℂ] ℂ), φ (A s x) = ∫ y, φ (K x y (s y)) ∂μ := by
  have := VectorBundle.isTopologicalAddGroup ℂ W F
  obtain ⟨ι, g, h, S, hSc, hS, hgS, hhS, hgh, -, -, hg1⟩ :=
    exists_locallyFinite_finsum_complex_eq_one 𝓘(ℝ, CoordinateSpace n) (M := M)
  have hgc (i : ι) : HasCompactSupport (g i) :=
    (hSc i).of_isClosed_subset (isClosed_tsupport _) (hgS i)
  have hhc (i : ι) : HasCompactSupport (h i) :=
    (hSc i).of_isClosed_subset (isClosed_tsupport _) (hhS i)
  have hgh' (i : ι) (x : M) : g i x * h i x = g i x := by
    simpa using congrArg (fun f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ ↦ f x) (hgh i)
  -- The pieces `gᵢ A gⱼ` have smooth kernels supported in `Sᵢ × Sⱼ`; add them up.
  choose L hL hL0 hLA using fun p : ι × ι ↦ exists_kernel_piece hμ hA (hgc p.1) (hhc p.1)
    (hgc p.2) (hhc p.2) (hgh' p.1) (hgh' p.2)
  replace hL0 (p : ι × ι) (x y : M) (hxy : (x, y) ∉ S p.1 ×ˢ S p.2) : L p x y = 0 :=
    hL0 p x y fun hxy' ↦ hxy ⟨hhS _ hxy'.1, hhS _ hxy'.2⟩
  refine ⟨fun x y ↦ ∑ᶠ p, L p x y, fun t _ t' _ v ↦
    contMDiffOn_finsum_kernel (hS.prod hS) hL0 t t' v fun p ↦ hL p t t' v, fun s x φ ↦ ?_⟩
  have hsc := (BundleTest.mem_range_toSection (𝕜 := ℂ)).1 ⟨s, rfl⟩
  set I := (hS.point_finite x).toFinset
  set J := (hS.finite_nonempty_inter_compact hsc).toFinset
  -- The pairs `(i, j)` with `Sᵢ × Sⱼ` meeting `{x} × supp s` are those of `I × J`.
  have hint := integral_finsum_kernel_apply (μ := μ) (hS.prod hS) hL0 hL _ hsc φ (x := x)
  rw [show ((hS.prod hS).finite_nonempty_inter_compact (isCompact_singleton.prod hsc)).toFinset =
      I ×ˢ J by ext p; simp [I, J, prod_inter_prod, prod_nonempty_iff], Finset.sum_product] at hint
  simp only [BundleTest.toSection_apply] at hint
  rw [hint]
  have hI : ∑ i ∈ I, g i x = 1 := by
    rw [← hg1 x, finsum_eq_sum_of_support_subset (s := I) _ fun i hi ↦ by
      simpa [I] using hgS i (subset_tsupport _ hi)]
  have hJ : ∑ j ∈ J, BundleTest.cutoff V E (g j) (hgc j) (BundleTest.toSection ℂ _ V E s) = s := by
    refine BundleTest.ext fun y ↦ ?_
    by_cases hy : s y = 0
    · simp [hy]
    · have h1 : ∑ j ∈ J, g j y = 1 := by
        rw [← hg1 y, finsum_eq_sum_of_support_subset (s := J) _ fun j hj ↦ by
          simpa [J] using ⟨y, hgS j (subset_tsupport _ hj),
            ContMDiffSection.mem_tsupport_of_ne_zero _ (by simpa using hy)⟩]
      simp [← Finset.sum_smul, h1]
  have hAx : ∑ j ∈ J, A (BundleTest.cutoff V E (g j) (hgc j) (BundleTest.toSection ℂ _ V E s)) x =
      A s x := by
    conv_rhs => rw [← hJ, map_sum, ContMDiffSection.coe_sum, Finset.sum_apply]
  simp_rw [hLA, ← map_sum, ← Finset.smul_sum]
  refine congrArg φ ?_
  rw [← one_smul ℂ (A s x), ← hI, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (g i x • ·) hAx.symm

/-- **The locally smoothing operators are the integral operators with smooth kernels**, on a
σ-compact manifold of positive dimension with a measure that has a smooth nonvanishing density in
every chart. No support condition is imposed on the kernel. -/
theorem mem_testSectionSmoothingPseudodifferentialOperators_iff_exists_forall_apply_eq_integral
    [SigmaCompactSpace M] [NeZero n] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y)) :
    A ∈ testSectionSmoothingPseudodifferentialOperators ↔ ∃ K : ∀ x y : M, E y →L[ℂ] F x,
      (∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (v : V),
          ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
            (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1 (K p.1 p.2 (t.symmL ℂ p.2 v)))
            (t'.baseSet ×ˢ t.baseSet)) ∧
        ∀ s x (φ : F x →L[ℂ] ℂ), φ (A s x) = ∫ y, φ (K x y (s y)) ∂μ :=
  ⟨exists_forall_apply_eq_integral_of_mem_testSectionSmoothingPseudodifferentialOperators hμ,
    fun ⟨_, hK, hKA⟩ ↦
      mem_testSectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral
        (fun e he ↦ let ⟨ρ, hρ, _, hρμ⟩ := hμ e he; ⟨ρ, hρ, hρμ⟩) hK hKA⟩

end

/-! ### A locally smoothing operator which is not properly supported -/

section ConstantKernel

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M]
  [OpensMeasurableSpace M]

/-- **A locally smoothing operator need not be properly supported.** On a noncompact manifold, the
integral operator of the constant kernel `1` on compactly supported functions, `s ↦ ∫ s dμ`, is
locally smoothing. It sends a function with nonzero integral to a nonzero constant, which does not
have compact support: the operator does not preserve compact supports, so it is not properly
supported. -/
theorem
  exists_mem_testSectionSmoothingPseudodifferentialOperators_not_isTestSectionProperlySupported
    [NoncompactSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y)) :
    ∃ A : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Trivial M ℂ⟯,
      (∀ s x, A s x = ∫ y, (s y : ℂ) ∂μ) ∧ A ∈ testSectionSmoothingPseudodifferentialOperators ∧
        (∃ s, ¬ IsCompact (A s).tsupport) ∧ ¬ IsTestSectionProperlySupported A := by
  have hcont (s : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ)) :
      Continuous fun y ↦ (s y : ℂ) :=
    (Bundle.Trivial.contMDiff_mk_iff.1 s.contMDiff).2.continuous
  have hint (s : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ)) :
      Integrable (fun y ↦ (s y : ℂ)) μ :=
    (hcont s).integrable_of_hasCompactSupport s.isCompact_tsupport
  let A : BundleTest 𝓘(ℝ, CoordinateSpace n) ℂ (Trivial M ℂ) →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Trivial M ℂ⟯ :=
    { toFun s := ContMDiffSection.trivialConst _ M ∞ (∫ y, (s y : ℂ) ∂μ)
      map_add' s t := by
        rw [← map_add]
        exact congrArg _ ((integral_congr_ae (.of_forall fun y ↦ BundleTest.add_apply s t y)).trans
          (integral_add (hint s) (hint t)))
      map_smul' c s := ContMDiffSection.ext fun x ↦ by
        simpa using integral_const_mul c fun y ↦ (s y : ℂ) }
  have hA (s x) : A s x = ∫ y, (s y : ℂ) ∂μ := ContMDiffSection.trivialConst_apply _ x
  refine ⟨A, hA, ?_, ?_⟩
  · refine mem_testSectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral hμ
      (K := fun _ _ ↦ ContinuousLinearMap.id ℂ ℂ) (fun t _ t' _ v ↦
        contMDiffOn_continuousLinearMapAt_kernel_symmL (K := fun _ _ v ↦ v) (fun s ↦ ?_) t t' v)
          fun s x φ ↦ ?_
    · exact Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_fst,
        (Bundle.Trivial.contMDiff_mk_iff.1 s.contMDiff).2.comp contMDiff_snd⟩
    · rw [hA]
      exact (φ.integral_comp_comm (hint s)).symm
  · -- A nonnegative cutoff has positive integral, so `A` sends it to a nonzero constant.
    obtain ⟨x₀⟩ : Nonempty M := nonempty_iff_univ_nonempty.2 <| ne_empty_iff_nonempty.1 fun h ↦
      noncompact_univ M (h ▸ isCompact_empty)
    obtain ⟨χ, hχc, hχ₀, hχ0⟩ : ∃ χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯,
        HasCompactSupport χ ∧ χ x₀ ≠ 0 ∧ ∀ y, 0 ≤ χ y := by
      obtain ⟨χ, hχ, hχ1, hχc, -, hχ01⟩ :=
        (isCompact_singleton (x := x₀)).exists_contMDiff_one_nhds_tsupport_subset
          𝓘(ℝ, CoordinateSpace n) isOpen_univ (subset_univ _)
      exact ⟨⟨χ, hχ⟩, hχc, (hχ1.self_of_nhdsSet x₀ rfl).trans_ne one_ne_zero, fun y ↦ (hχ01 y).1⟩
    have hpos : 0 < ∫ y, χ y ∂μ :=
      χ.contMDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hχc hχ0 hχ₀
    set s := BundleTest.cutoff ℂ (Trivial M ℂ) (ContMDiffMap.ofReal χ)
      (ContMDiffMap.hasCompactSupport_ofReal.2 hχc) (ContMDiffSection.trivialConst _ M ∞ (1 : ℂ))
    have hs (y : M) : s y = (χ y : ℂ) := by simp [s]
    have hAs (x : M) : A s x ≠ 0 := by
      rw [hA, integral_congr_ae (.of_forall hs), integral_complex_ofReal]
      exact Complex.ofReal_ne_zero.2 hpos.ne'
    have hAs' : ¬ IsCompact (A s).tsupport := fun hc ↦ noncompact_univ M
      (hc.of_isClosed_subset isClosed_univ fun x _ ↦ (A s).mem_tsupport_of_ne_zero (hAs x))
    refine ⟨⟨s, hAs'⟩, fun h ↦ ?_⟩
    obtain ⟨K', hK', hsupp, -⟩ := isTestSectionProperlySupported_iff.1 h _ s.isCompact_tsupport
    exact hAs' (hK'.of_isClosed_subset (A s).isClosed_tsupport (hsupp s subset_rfl))

end ConstantKernel

end TauCeti
