/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.FlatTrace
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

/-!
# Smooth changes of finite-dimensional coordinates and boundary traces

A finite real matrix of smooth coefficients bounded together with their gradients on a domain
acts continuously and linearly on coordinate tuples in `W^{1,p}`. The trace of the result is the
same matrix applied to the traces, with entries evaluated on the boundary. On a half-disc this
gives the change of bundle coordinates on the flat segment, for every finite `p ≥ 1`.
-/

public noncomputable section

open Bornology Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal

namespace TauCeti

section Multiplication

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι κ : Type*} [Fintype κ]
  (A : ι → κ → E → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
  {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i j, ∀ x ∈ Ω, |A i j x| ≤ M)
  (hGrad : ∀ i j, ∀ x ∈ Ω, ‖∇ (A i j) x‖ ≤ M)

/-- A smooth matrix with bounded entries and gradients acts on `W^{1,p}` coordinate tuples.
Rows index output coordinates and columns index input coordinates. -/
def W1p.contDiffMatrixApplyL :
    (κ → W1p μ Ω p) →L[ℝ] (ι → W1p μ Ω p) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j,
    (W1p.contDiffSMulL (A i j) (hA i j) hM (hBound i j) (hGrad i j)).comp
      (ContinuousLinearMap.proj j)

/-- The output row is the sum of the scalar products in that row. -/
theorem W1p.contDiffMatrixApplyL_apply (u : κ → W1p μ Ω p) (i : ι) :
    W1p.contDiffMatrixApplyL A hA hM hBound hGrad u i =
      ∑ j, W1p.contDiffSMul (A i j) (hA i j) hM (hBound i j) (hGrad i j) (u j) := by
  simp only [W1p.contDiffMatrixApplyL, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, W1p.contDiffSMulL_apply]

/-- The value of a smooth matrix applied to a Sobolev tuple agrees almost everywhere with the
pointwise matrix product. -/
theorem W1p.value_contDiffMatrixApplyL_ae (u : κ → W1p μ Ω p) (i : ι) :
    W1p.value (W1p.contDiffMatrixApplyL A hA hM hBound hGrad u i) =ᵐ[μ.restrict Ω]
      fun x ↦ ∑ j, A i j x * W1p.value (u j) x := by
  rw [W1p.contDiffMatrixApplyL_apply, W1p.value_sum]
  have hj : ∀ᵐ x ∂μ.restrict Ω, ∀ j,
      W1p.value (W1p.contDiffSMul (A i j) (hA i j) hM (hBound i j) (hGrad i j) (u j)) x =
        A i j x * W1p.value (u j) x :=
    ae_all_iff.2 fun j ↦ W1p.value_contDiffSMul_ae (hA i j) hM (hBound i j) (hGrad i j) (u j)
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ fun j : κ ↦
    W1p.value (W1p.contDiffSMul (A i j) (hA i j) hM (hBound i j) (hGrad i j) (u j))
  filter_upwards [hsum, hj] with x hx h
  exact hx.trans (Finset.sum_congr rfl fun j _ ↦ h j)

end Multiplication

section Frontier

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ι κ : Type*} [Fintype κ]

/-- The frontier trace of a smooth matrix times a Sobolev tuple is the matrix of boundary
values applied to the tuple of frontier traces. -/
theorem W1p.frontierTrace_contDiffMatrixApplyL_ae (hp : p ≠ (∞ : ℝ≥0∞)) {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (A : ι → κ → WithLp 2 (ℝ × E) → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i j, ∀ x ∈ Ω, |A i j x| ≤ M)
    (hGrad : ∀ i j, ∀ x ∈ Ω, ‖∇ (A i j) x‖ ≤ M)
    (u : κ → W1p volume Ω p) (i : ι) :
    W1p.frontierTrace hp hΩ hb (W1p.contDiffMatrixApplyL A hA hM hBound hGrad u i) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set _))]
      fun x ↦ ∑ j, A i j x * W1p.frontierTrace hp hΩ hb (u j) x := by
  rw [W1p.contDiffMatrixApplyL_apply, map_sum]
  have hj := ae_all_iff.2 fun j ↦
    W1p.frontierTrace_contDiffSMul_ae hp hΩ hb (hA i j) hM (hBound i j) (hGrad i j) (u j)
  have hsum := Lp.coeFn_fun_finsetSum Finset.univ fun j : κ ↦
    W1p.frontierTrace hp hΩ hb (W1p.contDiffSMul (A i j) (hA i j) hM (hBound i j) (hGrad i j) (u j))
  filter_upwards [hsum, hj] with x hx h
  exact hx.trans (Finset.sum_congr rfl fun j _ ↦ h j)

end Frontier

section HalfDisc

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}
  {ι κ : Type*} [Fintype κ]

/-- On the flat segment of a half-disc, a smooth bounded change of bundle coordinates acts on
the traces by its boundary values. This includes `p = 1`. -/
theorem W1p.halfDiscFlatTrace_contDiffMatrixApplyL_ae (hp : p ≠ (∞ : ℝ≥0∞))
    (A : ι → κ → WithLp 2 (ℝ × ℝ) → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i j, ∀ x ∈ halfDisc r, |A i j x| ≤ M)
    (hGrad : ∀ i j, ∀ x ∈ halfDisc r, ‖∇ (A i j) x‖ ≤ M)
    (u : κ → W1p volume (halfDisc r) p) (i : ι) :
    W1p.halfDiscFlatTrace hp r (W1p.contDiffMatrixApplyL A hA hM hBound hGrad u i) =ᵐ[
      (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (halfDiscFlatSegment r)]
      fun x ↦ ∑ j, A i j x * W1p.halfDiscFlatTrace hp r (u j) x := by
  obtain ⟨L, hΩ⟩ := exists_isLipschitzDomainWith_halfDisc r
  let σ := (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (halfDiscFlatSegment r)
  let hb := isBounded_halfDisc r
  let v := W1p.contDiffMatrixApplyL A hA hM hBound hGrad u i
  have hmul : W1p.frontierTrace hp hΩ hb v =ᵐ[σ]
      fun x ↦ ∑ j, A i j x * W1p.frontierTrace hp hΩ hb (u j) x := by
    dsimp only [σ, Filter.EventuallyEq]
    rw [← congrArg ae (restrict_frontier_restrict_halfDiscFlatSegment r)]
    exact ae_restrict_of_ae
      (W1p.frontierTrace_contDiffMatrixApplyL_ae hp hΩ hb A hA hM hBound hGrad u i)
  refine (W1p.halfDiscFlatTrace_ae_eq hp hΩ v).trans (hmul.trans ?_)
  have hj : ∀ᵐ x ∂σ, ∀ j, W1p.halfDiscFlatTrace hp r (u j) x =
      W1p.frontierTrace hp hΩ hb (u j) x :=
    ae_all_iff.2 fun j ↦ W1p.halfDiscFlatTrace_ae_eq hp hΩ (u j)
  filter_upwards [hj] with x hx
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (A i j x * ·) (hx j).symm

variable [Finite ι] in
/-- A smooth finite matrix on the ambient plane has bounded entries and gradients on every
half-disc. Its action on Sobolev coordinates is bounded and commutes with the flat trace. -/
theorem W1p.exists_halfDisc_contDiffMatrixApplyL (hp : p ≠ (∞ : ℝ≥0∞)) (r : ℝ)
    (A : ι → κ → WithLp 2 (ℝ × ℝ) → ℝ) (hA : ∀ i j, ContDiff ℝ ∞ (A i j)) :
    ∃ T : (κ → W1p volume (halfDisc r) p) →L[ℝ] (ι → W1p volume (halfDisc r) p),
      (∀ u i, W1p.value (T u i) =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
        fun x ↦ ∑ j, A i j x * W1p.value (u j) x) ∧
      ∀ u i, W1p.halfDiscFlatTrace hp r (T u i) =ᵐ[
        (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (halfDiscFlatSegment r)]
        fun x ↦ ∑ j, A i j x * W1p.halfDiscFlatTrace hp r (u j) x := by
  have hCompact : IsCompact (closure (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))) :=
    (isBounded_halfDisc r).isCompact_closure
  have hx (i : ι) (j : κ) : ∃ B : ℝ,
      (∀ x ∈ halfDisc r, |A i j x| ≤ B) ∧ (∀ x ∈ halfDisc r, ‖∇ (A i j) x‖ ≤ B) := by
    obtain ⟨C, hC⟩ := (hCompact.image (hA i j).continuous.abs).bddAbove
    obtain ⟨D, hD⟩ := (hCompact.image ((hA i j).continuous_gradient (by simp)).norm).bddAbove
    exact ⟨max C D,
      fun _ hz ↦ (hC (mem_image_of_mem _ (subset_closure hz))).trans (le_max_left _ _),
      fun _ hz ↦ (hD (mem_image_of_mem _ (subset_closure hz))).trans (le_max_right _ _)⟩
  choose C hBound hGrad using hx
  obtain ⟨B, hB⟩ := (finite_range (Function.uncurry C)).bddAbove
  have hCB (i : ι) (j : κ) : C i j ≤ max B 0 :=
    (hB (mem_range_self (i, j))).trans (le_max_left _ _)
  have hM : 0 ≤ max B 0 := le_max_right _ _
  have hV (i : ι) (j : κ) (x : WithLp 2 (ℝ × ℝ)) (hz : x ∈ halfDisc r) :
      |A i j x| ≤ max B 0 := (hBound i j x hz).trans (hCB i j)
  have hG (i : ι) (j : κ) (x : WithLp 2 (ℝ × ℝ)) (hz : x ∈ halfDisc r) :
      ‖∇ (A i j) x‖ ≤ max B 0 := (hGrad i j x hz).trans (hCB i j)
  exact ⟨W1p.contDiffMatrixApplyL A hA hM hV hG,
    W1p.value_contDiffMatrixApplyL_ae A hA hM hV hG,
    W1p.halfDiscFlatTrace_contDiffMatrixApplyL_ae hp A hA hM hV hG⟩

variable [Finite ι] in
/-- The flat trace commutes with a smooth family of real continuous linear maps in any finite
source and target bases. The tuples of trace coordinates represent the actual fibre vectors. -/
theorem W1p.exists_halfDisc_contDiffFiberMapApplyL (hp : p ≠ (∞ : ℝ≥0∞)) (r : ℝ)
    {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (b : Basis κ ℝ V) (d : Basis ι ℝ G)
    (A : WithLp 2 (ℝ × ℝ) → V →L[ℝ] G) (hA : ContDiff ℝ ∞ A) :
    ∃ T : (κ → W1p volume (halfDisc r) p) →L[ℝ] (ι → W1p volume (halfDisc r) p),
      (∀ u i, W1p.value (T u i) =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
        fun x ↦ d.coord i (A x (∑ j, W1p.value (u j) x • b j))) ∧
      ∀ u i, W1p.halfDiscFlatTrace hp r (T u i) =ᵐ[
        (μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (halfDiscFlatSegment r)]
        fun x ↦ d.coord i (A x (∑ j, W1p.halfDiscFlatTrace hp r (u j) x • b j)) := by
  let a (i : ι) (j : κ) (x : WithLp 2 (ℝ × ℝ)) := d.coord i (A x (b j))
  have ha (i : ι) (j : κ) : ContDiff ℝ ∞ (a i j) :=
    (d.coord i).toContinuousLinearMap.contDiff.comp (hA.clm_apply contDiff_const)
  obtain ⟨T, hv, ht⟩ := W1p.exists_halfDisc_contDiffMatrixApplyL (p := p) hp r a ha
  have hsum (x : WithLp 2 (ℝ × ℝ)) (i : ι) (s : κ → ℝ) :
      (∑ j, a i j x * s j) = d.coord i (A x (∑ j, s j • b j)) := by
    simp only [a, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ _root_.mul_comm (d.coord i (A x (b j))) (s j)
  exact ⟨T, fun u i ↦ (hv u i).mono fun x hx ↦ hx.trans (hsum x i _),
    fun u i ↦ (ht u i).mono fun x hx ↦ hx.trans (hsum x i _)⟩

end HalfDisc

end TauCeti
