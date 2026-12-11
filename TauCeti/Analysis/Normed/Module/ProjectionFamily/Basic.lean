/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Analysis.Normed.Group.InfiniteSum
public import TauCeti.Analysis.Normed.Operator.Dense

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
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  /-- The individual projections. -/
  proj : ι → E →L[𝕜] E
  /-- The projections are orthogonal idempotents in the endomorphism algebra. -/
  orthogonal : OrthogonalIdempotents proj

namespace ProjectionFamily

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)

/-- The projection onto a finite set of components. -/
def partialSum (s : Finset ι) : E →L[𝕜] E := ∑ i ∈ s, D.proj i

/-- A finite projection acts by summing its components. -/
@[simp]
theorem partialSum_apply (s : Finset ι) (x : E) :
    D.partialSum s x = ∑ i ∈ s, D.proj i x := by simp [partialSum]

@[simp]
theorem partialSum_empty : D.partialSum ∅ = 0 := by simp [partialSum]

@[simp]
theorem partialSum_singleton (i : ι) : D.partialSum {i} = D.proj i := by simp [partialSum]

/-- The diagonal composition fixes the component and the off-diagonal compositions vanish. -/
@[simp]
theorem proj_proj [DecidableEq ι] (i j : ι) (x : E) :
    D.proj i (D.proj j x) = if i = j then D.proj i x else 0 := by
  rw [← mul_apply_eq_comp, D.orthogonal.mul_eq]
  split_ifs <;> rfl

/-- A component of a finite projection is retained exactly when its index is present. -/
theorem proj_partialSum [DecidableEq ι] (s : Finset ι) (i : ι) (x : E) :
    D.proj i (D.partialSum s x) = if i ∈ s then D.proj i x else 0 := by
  simp [partialSum_apply, D.proj_proj]

/-- A finite projection retains an individual component exactly when its index is present. -/
theorem partialSum_proj [DecidableEq ι] (s : Finset ι) (i : ι) (x : E) :
    D.partialSum s (D.proj i x) = if i ∈ s then D.proj i x else 0 := by
  simp [partialSum_apply, D.proj_proj, eq_comm]

/-- Finite projections compose by intersecting their index sets. -/
theorem partialSum_comp [DecidableEq ι] (s t : Finset ι) :
    (D.partialSum s).comp (D.partialSum t) = D.partialSum (s ∩ t) := by
  classical
  ext x
  simp [partialSum_apply, D.proj_proj, Finset.inter_comm]

/-- The finite sums of ranges, represented as ranges of finite projections. -/
def finiteSupport : Set E := {x | ∃ s : Finset ι, ∃ y : E, x = D.partialSum s y}

/-- Membership in the finite sums of ranges. -/
@[simp]
theorem mem_finiteSupport_iff (x : E) :
    x ∈ D.finiteSupport ↔ ∃ s : Finset ι, ∃ y : E, x = D.partialSum s y := Iff.rfl

/-- Every finite projection takes values in the finite sums of ranges. -/
theorem partialSum_mem_finiteSupport (s : Finset ι) (x : E) :
    D.partialSum s x ∈ D.finiteSupport := ⟨s, x, rfl⟩

/-- Every individual component belongs to the finite sums of ranges. -/
theorem proj_mem_finiteSupport (i : ι) (x : E) : D.proj i x ∈ D.finiteSupport := by
  simpa only [D.partialSum_singleton] using D.partialSum_mem_finiteSupport {i} x

/-- Finite projections eventually fix every finite sum of components. -/
theorem eventually_partialSum_eq {x : E} (hx : x ∈ D.finiteSupport) :
    ∀ᶠ s in atTop, D.partialSum s x = x := by
  classical
  obtain ⟨t, y, rfl⟩ := hx
  filter_upwards [eventually_ge_atTop t] with s hs
  have h := congrArg (fun T : E →L[𝕜] E ↦ T y) (D.partialSum_comp s t)
  simpa [Finset.inter_eq_right.mpr hs] using h

/-- Every vector is the unconditional sum of its components. -/
def Unconditional : Prop := ∀ x, HasSum (fun i ↦ D.proj i x) x

/-- The defining expansion property of an unconditional projection family. -/
theorem unconditional_iff : D.Unconditional ↔ ∀ x, HasSum (fun i ↦ D.proj i x) x := Iff.rfl

namespace Unconditional

variable {D}

/-- The component series of an unconditional family converges to the given vector. -/
theorem hasSum (hD : D.Unconditional) (x : E) : HasSum (fun i ↦ D.proj i x) x := hD x

/-- The finite sums of ranges of an unconditional family are dense. -/
theorem dense (hD : D.Unconditional) : Dense D.finiteSupport := by
  intro x
  exact mem_closure_of_tendsto (hD x) (.of_forall fun s ↦ ⟨s, x, (D.partialSum_apply s x).symm⟩)

/-- The finite projections of an unconditional family in a Banach space are uniformly bounded. -/
theorem exists_norm_partialSum_le [CompleteSpace E] (hD : D.Unconditional) :
    ∃ C : ℝ, ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C := by
  apply banach_steinhaus
  intro x
  simpa using (hD x).summable.exists_norm_sum_le

end Unconditional

/-- Density of finite sums of ranges and a uniform bound on the finite projections imply
unconditional convergence to the identity. Completeness is not needed in this direction. -/
theorem unconditional_of_dense_of_bound (hd : Dense D.finiteSupport) {C : ℝ}
    (hC : ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C) : D.Unconditional := by
  intro x
  have h := ContinuousLinearMap.tendsto_apply_of_dense hd
    (g := ContinuousLinearMap.id 𝕜 E) (.of_forall hC)
    (fun y hy ↦ tendsto_const_nhds.congr'
      ((D.eventually_partialSum_eq hy).mono fun _ hs ↦ hs.symm)) x
  simpa only [HasSum, SummationFilter.unconditional_filter, partialSum_apply,
    ContinuousLinearMap.id_apply] using h

/-- If finite sums of components are dense, a finite coefficient bound controls the norms of
the finite projections. -/
theorem norm_partialSum_le_of_coefficient_bound (hd : Dense D.finiteSupport) {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (a : ι → 𝕜), (∀ i, ‖a i‖ ≤ 1) →
      ‖∑ i ∈ s, a i • D.proj i x‖ ≤ C * ‖D.partialSum s x‖) (s : Finset ι) :
    ‖D.partialSum s‖ ≤ C := by
  classical
  refine (D.partialSum s).opNorm_le_bound C.coe_nonneg fun x ↦ ?_
  apply closure_minimal (s := D.finiteSupport) ?_
    (isClosed_le (D.partialSum s).continuous.norm (continuous_const.mul continuous_norm)) (hd x)
  intro y hy
  obtain ⟨t, z, rfl⟩ := (D.mem_finiteSupport_iff y).1 hy
  have h := hC t z (fun i ↦ if i ∈ s then 1 else 0) (by intro i; split_ifs <;> simp)
  have heq : D.partialSum s (D.partialSum t z) =
      ∑ i ∈ t, (if i ∈ s then (1 : 𝕜) else 0) • D.proj i z := by
    simp [partialSum_apply, D.proj_proj]
  simpa only [Set.mem_ofPred_eq, Pi.mul_apply, heq] using h

/-- A projection family on a Banach space is unconditional exactly when its finite sums of
ranges are dense and its finite projections are uniformly bounded. -/
theorem unconditional_iff_dense_and_bounded [CompleteSpace E] :
    D.Unconditional ↔ Dense D.finiteSupport ∧
      ∃ C : ℝ, ∀ s : Finset ι, ‖D.partialSum s‖ ≤ C := by
  exact ⟨fun h ↦ ⟨h.dense, h.exists_norm_partialSum_le⟩,
    fun ⟨hd, C, hC⟩ ↦ D.unconditional_of_dense_of_bound hd hC⟩

/-- Operators agreeing on every component agree everywhere for an unconditional family. -/
theorem Unconditional.ext {D : ProjectionFamily ι 𝕜 E} (hD : D.Unconditional)
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [T2Space F]
    {T S : E →L[𝕜] F} (h : ∀ i x, T (D.proj i x) = S (D.proj i x)) : T = S := by
  ext x
  exact ((hD x).map T T.continuous).unique
    (by simpa only [Function.comp_def, h] using (hD x).map S S.continuous)

end ProjectionFamily

end TauCeti
