/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Unconditional decompositions by projections

A `TauCeti.ProjectionFamily` consists of pairwise annihilating continuous linear projections,
with no restriction on the dimensions of their ranges. Its finite sums satisfy the intersection
law. The family is unconditional when these sums converge to the identity at every vector.

`TauCeti.ProjectionFamily.unconditional_iff_dense_and_bounded` characterizes this property by
density of the finite sums of ranges and a uniform bound on the finite projections. This is the
operator form of the unconditional decomposition criterion, used to construct multipliers of
decompositions such as the Banach-valued Haar decomposition.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 273–275.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

/-- Pairwise annihilating continuous linear projections, of arbitrary rank. -/
@[ext]
structure ProjectionFamily (ι 𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- The individual projections. -/
  component : ι → E →L[𝕜] E
  /-- The projections are orthogonal idempotents in the endomorphism algebra. -/
  orthogonal : OrthogonalIdempotents component

namespace ProjectionFamily

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)

/-- The projection onto a finite set of components. -/
def partialSum (s : Finset ι) : E →L[𝕜] E := ∑ i ∈ s, D.component i

/-- A finite projection acts by summing its components. -/
@[simp]
theorem partialSum_apply (s : Finset ι) (x : E) :
    D.partialSum s x = ∑ i ∈ s, D.component i x := by simp [partialSum]

@[simp]
theorem partialSum_empty : D.partialSum ∅ = 0 := by simp [partialSum]

@[simp]
theorem partialSum_singleton (i : ι) : D.partialSum {i} = D.component i := by simp [partialSum]

/-- The diagonal composition fixes the component and the off-diagonal compositions vanish. -/
@[simp]
theorem component_component [DecidableEq ι] (i j : ι) (x : E) :
    D.component i (D.component j x) = if i = j then D.component i x else 0 := by
  rw [← mul_apply_eq_comp, D.orthogonal.mul_eq]
  split_ifs <;> rfl

/-- Applying a continuous linear map to a finite projection pairs each component with itself. -/
theorem apply_partialSum_eq_sum {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : E →L[𝕜] F) (s : Finset ι) (x : E) :
    f (D.partialSum s x) = ∑ i : s, (f.comp (D.component i)) (D.component i x) := by
  classical
  simp only [ContinuousLinearMap.comp_apply, D.component_component, ite_true, ← map_sum]
  rw [Finset.sum_coe_sort s (fun i ↦ D.component i x), partialSum_apply]

/-- A component of a finite projection is retained exactly when its index is present. -/
theorem component_partialSum [DecidableEq ι] (s : Finset ι) (i : ι) (x : E) :
    D.component i (D.partialSum s x) = if i ∈ s then D.component i x else 0 := by
  split_ifs with hi
  · exact congrArg (fun T : E →L[𝕜] E ↦ T x) (D.orthogonal.mul_sum_of_mem hi)
  · exact congrArg (fun T : E →L[𝕜] E ↦ T x) (D.orthogonal.mul_sum_of_notMem hi)

/-- Finite projections compose by intersecting their index sets. -/
theorem partialSum_comp [DecidableEq ι] (s t : Finset ι) :
    (D.partialSum s).comp (D.partialSum t) = D.partialSum (s ∩ t) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, partialSum_apply]
  simp only [D.component_partialSum]
  rw [partialSum_apply, Finset.sum_ite_mem]

/-- A finite projection fixes its own image. -/
theorem partialSum_partialSum (s : Finset ι) (x : E) :
    D.partialSum s (D.partialSum s x) = D.partialSum s x := by
  classical
  simpa only [ContinuousLinearMap.comp_apply, Finset.inter_self] using
    congrArg (fun T : E →L[𝕜] E ↦ T x) (D.partialSum_comp s s)

/-- A finite projection retains an individual component exactly when its index is present. -/
theorem partialSum_component [DecidableEq ι] (s : Finset ι) (i : ι) (x : E) :
    D.partialSum s (D.component i x) = if i ∈ s then D.component i x else 0 := by
  have h := congrArg (fun T : E →L[𝕜] E ↦ T x) (D.partialSum_comp s {i})
  by_cases hi : i ∈ s
  · simpa only [Finset.inter_singleton, ite_eq_left hi, partialSum_singleton,
      ContinuousLinearMap.comp_apply] using h
  · simpa only [Finset.inter_singleton, ite_eq_right hi, partialSum_singleton, partialSum_empty,
      ContinuousLinearMap.comp_apply, zero_apply] using h

/-- A component of a finite weighted component sum is its weighted component when present. -/
theorem component_sum_smul_component [DecidableEq ι] (s : Finset ι) (a : ι → 𝕜)
    (i : ι) (x : E) :
    D.component i (∑ j ∈ s, a j • D.component j x) =
      if i ∈ s then a i • D.component i x else 0 := by
  simp only [map_sum, map_smul, D.component_component, smul_ite, smul_zero]
  simp [Finset.sum_ite_eq]

/-- A finite projection fixes every scalar-weighted sum of its components. -/
theorem partialSum_sum_smul_component (s : Finset ι) (a : ι → 𝕜) (x : E) :
    D.partialSum s (∑ i ∈ s, a i • D.component i x) =
      ∑ i ∈ s, a i • D.component i x := by
  classical
  simp [map_sum, D.partialSum_component]

/-- Finite component transforms compose by multiplying their scalar coefficients. -/
theorem sum_smul_component_sum_smul_component (s : Finset ι) (a b : ι → 𝕜) (x : E) :
    ∑ i ∈ s, a i • D.component i (∑ j ∈ s, b j • D.component j x) =
      ∑ i ∈ s, (a i * b i) • D.component i x := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  rw [D.component_sum_smul_component, ite_eq_left hi, smul_smul]

/-- A finite weighted component sum is unchanged by first projecting onto those components. -/
theorem sum_smul_component_partialSum (s : Finset ι) (a : ι → 𝕜) (x : E) :
    ∑ i ∈ s, a i • D.component i (D.partialSum s x) =
      ∑ i ∈ s, a i • D.component i x := by
  simpa only [partialSum_apply, one_smul, mul_one] using
    D.sum_smul_component_sum_smul_component s a (fun _ ↦ 1) x

/-- The finite sums of ranges, represented as ranges of finite projections. -/
def finiteSumsOfRanges : Set E := {x | ∃ s : Finset ι, ∃ y : E, x = D.partialSum s y}

/-- Membership in the finite sums of ranges. -/
@[simp]
theorem mem_finiteSumsOfRanges_iff (x : E) :
    x ∈ D.finiteSumsOfRanges ↔ ∃ s : Finset ι, ∃ y : E, x = D.partialSum s y := Iff.rfl

/-- Every finite projection takes values in the finite sums of ranges. -/
theorem partialSum_mem_finiteSumsOfRanges (s : Finset ι) (x : E) :
    D.partialSum s x ∈ D.finiteSumsOfRanges := ⟨s, x, rfl⟩

/-- Every individual component belongs to the finite sums of ranges. -/
theorem component_mem_finiteSumsOfRanges (i : ι) (x : E) :
    D.component i x ∈ D.finiteSumsOfRanges := by
  simpa only [D.partialSum_singleton] using D.partialSum_mem_finiteSumsOfRanges {i} x

/-- Finite projections eventually fix every finite sum of components. -/
theorem eventually_partialSum_eq {x : E} (hx : x ∈ D.finiteSumsOfRanges) :
    ∀ᶠ s in atTop, D.partialSum s x = x := by
  classical
  obtain ⟨t, y, rfl⟩ := hx
  filter_upwards [eventually_ge_atTop t] with s hs
  have h := congrArg (fun T : E →L[𝕜] E ↦ T y) (D.partialSum_comp s t)
  simpa [Finset.inter_eq_right.mpr hs] using h

/-- The finite sums of component ranges are precisely the algebraic supremum of those ranges. -/
theorem finiteSumsOfRanges_eq_iSup_range :
    D.finiteSumsOfRanges = (⨆ i, LinearMap.range (D.component i).toLinearMap : Submodule 𝕜 E) := by
  classical
  ext x
  constructor
  · rintro ⟨s, y, rfl⟩
    rw [partialSum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨y, rfl⟩
  · intro hx
    refine Submodule.iSup_induction (fun i ↦ LinearMap.range (D.component i).toLinearMap)
      (motive := fun y ↦ y ∈ D.finiteSumsOfRanges) hx ?_ ?_ ?_
    · rintro i y ⟨z, rfl⟩
      exact D.component_mem_finiteSumsOfRanges i z
    · exact ⟨∅, 0, by simp⟩
    · intro x y hx hy
      obtain ⟨s, hsx, hsy⟩ := ((D.eventually_partialSum_eq hx).and
        (D.eventually_partialSum_eq hy)).exists
      exact ⟨s, x + y, by rw [map_add, hsx, hsy]⟩

section Blocks

open Function

variable {κ : Type*} {s : κ → Finset ι} (hs : Pairwise (Disjoint on s))

/-- The projections obtained by grouping the components over disjoint finite blocks. -/
def blocks (hs : Pairwise (Disjoint on s)) : ProjectionFamily κ 𝕜 E where
  component i := D.partialSum (s i)
  orthogonal := by
    classical
    refine OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ ?_
    apply ContinuousLinearMap.ext
    intro x
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.comp_apply, partialSum_comp]
    split_ifs with h
    · simp [h]
    · simp [Finset.disjoint_iff_inter_eq_empty.mp (hs h)]

/-- A block component is the finite projection on its index set. -/
@[simp]
theorem blocks_component (i : κ) : (D.blocks hs).component i = D.partialSum (s i) := (rfl)

/-- Grouping into finite blocks that cover the indices preserves the algebraic
space of finite sums of components. -/
theorem finiteSumsOfRanges_blocks (hc : ∀ i, ∃ j, i ∈ s j) :
    (D.blocks hs).finiteSumsOfRanges = D.finiteSumsOfRanges := by
  classical
  rw [finiteSumsOfRanges_eq_iSup_range, finiteSumsOfRanges_eq_iSup_range]
  congr 1
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, blocks_component, partialSum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨x, rfl⟩
  · refine iSup_le fun i ↦ ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := hc i
    exact Submodule.mem_iSup_of_mem j ⟨D.component i x, by simp [hj]⟩

end Blocks

/-- Every vector is the unconditional sum of its components. -/
def Unconditional : Prop := ∀ x, HasSum (fun i ↦ D.component i x) x

/-- The defining expansion property of an unconditional projection family. -/
theorem unconditional_iff : D.Unconditional ↔ ∀ x, HasSum (fun i ↦ D.component i x) x := Iff.rfl

namespace Unconditional

variable {D}

/-- The component series of an unconditional family converges to the given vector. -/
theorem hasSum (hD : D.Unconditional) (x : E) : HasSum (fun i ↦ D.component i x) x := hD x

/-- The finite sums of ranges of an unconditional family are dense. -/
theorem dense (hD : D.Unconditional) : Dense D.finiteSumsOfRanges := by
  intro x
  exact mem_closure_of_tendsto (hD x) (.of_forall fun s ↦ ⟨s, x, (D.partialSum_apply s x).symm⟩)

/-- A coarser projection family inherits unconditionality if each original range lies
in the range of its assigned component. The groups may be infinite. -/
theorem coarsen {κ : Type*} {P : ProjectionFamily κ 𝕜 E} (hD : D.Unconditional)
    (b : ι → κ) (h : ∀ i x, P.component (b i) (D.component i x) = D.component i x) :
    P.Unconditional := by
  classical
  intro x
  apply ((Equiv.sigmaFiberEquiv b).hasSum_iff.mpr (hD.hasSum x)).sigma
  intro j
  apply (hasSum_subtype_iff_indicator (s := b ⁻¹' {j}) (f := fun i ↦ D.component i x)).mpr
  refine ((hD.hasSum x).map (P.component j) (P.component j).continuous).congr_fun fun i ↦ ?_
  by_cases hij : b i = j
  · simpa [hij] using (h i x).symm
  · rw [Function.comp_apply, ← h i x, P.component_component]
    simp [hij, Ne.symm hij]

/-- The finite projections of an unconditional family in a complete seminormed space are
uniformly bounded. -/
theorem exists_norm_partialSum_le [CompleteSpace E] (hD : D.Unconditional) :
    ∃ C : ℝ, ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C :=
  ContinuousLinearMap.exists_norm_sum_le_of_forall_summable fun x ↦ (hD x).summable

end Unconditional

/-- A lower estimate on a convergent series of transformed components forces the original
projections to reconstruct every vector. Neither a density hypothesis nor an upper bound is
needed. The transformations only have to send zero to zero, as for multiplication by random
signs with values in a Bochner space. -/
theorem unconditional_of_hasSum_of_lower_bound {F : Type*} [SeminormedAddCommGroup F]
    (φ : ι → E → F) (hφ : ∀ i, φ i 0 = 0) {B : ℝ}
    (h : ∀ x : E, ∃ y : F, HasSum (fun i ↦ φ i (D.component i x)) y ∧ ‖x‖ ≤ B * ‖y‖) :
    D.Unconditional := by
  classical
  intro x
  obtain ⟨y, hy, -⟩ := h x
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul B
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) ht
  rw [← D.partialSum_apply, norm_sub_rev, norm_sub_rev _ y]
  obtain ⟨z, hz, hle⟩ := h (x - D.partialSum s x)
  -- Removing a finite projection deletes exactly those terms in the transformed series.
  have htail := (hasSum_subtype_iff_indicator (s := {i | i ∉ s})
    (f := fun i ↦ φ i (D.component i x))).mp ((s.hasSum_iff_compl).mp hy)
  have heq : (fun i ↦ φ i (D.component i (x - D.partialSum s x))) =
      {i | i ∉ s}.indicator (fun i ↦ φ i (D.component i x)) := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, hφ]
  rw [heq] at hz
  rwa [← tendsto_nhds_unique hz.norm htail.norm]

/-- Density of finite sums of ranges and a uniform bound on the finite projections imply
unconditional convergence to the identity. Completeness is not needed in this direction. -/
theorem unconditional_of_dense_of_bound (hd : Dense D.finiteSumsOfRanges) {C : ℝ}
    (hC : ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C) : D.Unconditional := by
  intro x
  have h := ContinuousLinearMap.tendsto_apply_of_dense hd
    (g := ContinuousLinearMap.id 𝕜 E) (.of_forall hC)
    (fun y hy ↦ tendsto_const_nhds.congr'
      ((D.eventually_partialSum_eq hy).mono fun _ hs ↦ hs.symm)) x
  simpa only [HasSum, SummationFilter.unconditional_filter, partialSum_apply,
    ContinuousLinearMap.id_apply] using h

/-- Density of finite component sums and two-sided bounds through a common real-valued
quantity imply unconditionality. Completeness is not needed. -/
theorem unconditional_of_dense_of_two_sided_bound
    (hd : Dense D.finiteSumsOfRanges) {m : Finset ι → E → ℝ} {A B : ℝ≥0}
    (hA : ∀ s x, m s x ≤ A * ‖x‖)
    (hB : ∀ s x, ‖D.partialSum s x‖ ≤ B * m s x) : D.Unconditional := by
  apply D.unconditional_of_dense_of_bound hd (C := B * A)
  intro s
  apply (D.partialSum s).opNorm_le_bound (by positivity)
  intro x
  exact (hB s x).trans
    ((mul_le_mul_of_nonneg_left (hA s x) B.coe_nonneg).trans_eq (by ring))

/-- If finite sums of components are dense, a finite coefficient bound controls the norms of
the finite projections. -/
theorem norm_partialSum_le_of_coefficient_bound (hd : Dense D.finiteSumsOfRanges) {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (a : ι → 𝕜), (∀ i, ‖a i‖ ≤ 1) →
      ‖∑ i ∈ s, a i • D.component i x‖ ≤ C * ‖D.partialSum s x‖) (s : Finset ι) :
    ‖D.partialSum s‖ ≤ C := by
  classical
  refine (D.partialSum s).opNorm_le_bound C.coe_nonneg fun x ↦ ?_
  apply closure_minimal (s := D.finiteSumsOfRanges) ?_
    (isClosed_le (D.partialSum s).continuous.norm (continuous_const.mul continuous_norm)) (hd x)
  intro y hy
  obtain ⟨t, z, rfl⟩ := (D.mem_finiteSumsOfRanges_iff y).1 hy
  have h := hC t z (fun i ↦ if i ∈ s then 1 else 0) (by intro i; split_ifs <;> simp)
  have heq : D.partialSum s (D.partialSum t z) =
      ∑ i ∈ t, (if i ∈ s then (1 : 𝕜) else 0) • D.component i z := by
    rw [← ContinuousLinearMap.comp_apply, D.partialSum_comp, partialSum_apply]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_comm]
  simpa only [Set.mem_ofPred_eq, Pi.mul_apply, heq] using h

/-- A projection family on a complete seminormed space is unconditional exactly when its finite
sums of ranges are dense and its finite projections are uniformly bounded. -/
theorem unconditional_iff_dense_and_bounded [CompleteSpace E] :
    D.Unconditional ↔ Dense D.finiteSumsOfRanges ∧
      ∃ C : ℝ, ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C := by
  exact ⟨fun h ↦ ⟨h.dense, h.exists_norm_partialSum_le⟩,
    fun ⟨hd, C, hC⟩ ↦ D.unconditional_of_dense_of_bound hd hC⟩

/-- Continuous operators agreeing on each component agree everywhere when the finite sums of
ranges are dense. No convergence assumption is needed. -/
theorem ext_of_dense (hd : Dense D.finiteSumsOfRanges)
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [T2Space F]
    {T S : E →L[𝕜] F} (h : ∀ i x, T (D.component i x) = S (D.component i x)) : T = S := by
  have heq : (T : E → F) = S := Continuous.ext_on hd T.continuous S.continuous (by
    rintro _ ⟨s, x, rfl⟩
    simp only [partialSum_apply, map_sum, h])
  ext x
  exact congrFun heq x

end ProjectionFamily

end TauCeti
