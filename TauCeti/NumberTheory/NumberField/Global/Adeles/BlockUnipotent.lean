/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.Rational
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# The adelic points of a maximal parabolic's unipotent radical modulo its rational points

Let `K` be a number field with adeles `𝔸`. For a splitting of the coordinates of `GLₙ` into two
blocks, let `N` be the group of the matrices `[[1, X], [0, 1]]`, the unipotent radical of a maximal
parabolic subgroup. Here `N(𝔸)` is `TauCeti.unitriangularSubgroup` for the two blocks, and `N(K)`
is its intersection with the image of `GLₙ(K)`.

## Main results

* `TauCeti.GlobalNumberFields.blockUnipotentHomeomorph_mem_subgroupOf_range_map_iff`: the matrix
  `[[1, X], [0, 1]]` lies in `N(K)` if and only if `X` is rational.
* `TauCeti.GlobalNumberFields.compactSpace_quotient_unitriangularSubgroup`: the quotient of `N(𝔸)`
  by `N(K)` is compact.
* `TauCeti.GlobalNumberFields.discreteTopology_centerMulRange_subgroupOf_unitriangularSubgroup` and
  `TauCeti.GlobalNumberFields.compactSpace_quotient_centerMulRange_subgroupOf_unitriangularSubgroup`
  state that `Z(𝔸) GLₙ(K)`, for the centre `Z` of `GLₙ`, also meets `N(𝔸)` in a discrete and
  cocompact subgroup.
* `TauCeti.GlobalNumberFields.isFundamentalDomain_preimage_blockUnipotentHomeomorph_symm`: the
  matrices with `X` in the fundamental domain of the rational matrices are a fundamental domain for
  `N(K)` in `N(𝔸)`.
-/

public section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] {m : Type*} [Fintype m] [DecidableEq m]
  (p : m → Prop) [DecidablePred p]

/-- The matrix `[[1, X], [0, 1]]` over `𝔸` is the image of an element of `GLₙ(K)` if and only if `X`
is a rational matrix. -/
theorem blockUnipotentHomeomorph_mem_subgroupOf_range_map_iff
    {X : Matrix {i // p i} {i // ¬ p i} 𝔸[K]} :
    blockUnipotentHomeomorph 𝔸[K] p X ∈
        (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.subgroupOf
          (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K]) ↔
      X ∈ principalMatrixSubgroup K _ _ := by
  rw [Subgroup.mem_subgroupOf, coe_blockUnipotentHomeomorph, mem_principalMatrixSubgroup]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨.of fun i j ↦ γ i j, ?_⟩
    ext i j
    have h := congrArg (fun g : GL m 𝔸[K] ↦ g i j) hγ
    simpa [coe_reindexGL_sumCompl_upperBlockGL_apply, i.property, j.property] using h
  · rintro ⟨T, rfl⟩
    exact ⟨(Equiv.sumCompl p).reindexGL K (upperBlockGL T), by simp⟩

/-- **`N(K)` is cocompact in `N(𝔸)`**, for the group `N` of the matrices `[[1, X], [0, 1]]` for the
blocks `p` and `¬ p` of coordinates. -/
instance compactSpace_quotient_unitriangularSubgroup :
    CompactSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K] ⧸
      (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.subgroupOf
        (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])) := by
  refine QuotientGroup.compactSpace_of_isCompact_subgroup_mul_eq_univ
    ((isCompact_closure_matrix_adeleFundamentalDomain K).image
      (blockUnipotentHomeomorph 𝔸[K] p).continuous) (Set.eq_univ_of_forall fun u ↦ ?_)
  obtain ⟨X, rfl⟩ := (blockUnipotentHomeomorph 𝔸[K] p).surjective u
  obtain ⟨T, hT⟩ := (existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K X).exists
  refine Set.mem_mul.2 ⟨_, (blockUnipotentHomeomorph_mem_subgroupOf_range_map_iff K p).2
    ((mem_principalMatrixSubgroup K).2 ⟨T, rfl⟩), _, ⟨_, subset_closure hT, rfl⟩, ?_⟩
  rw [← blockUnipotentHomeomorph_add, add_sub_cancel]

/-- `Z(𝔸) GLₙ(K)` meets the block unitriangular group over `𝔸` in a discrete subgroup. -/
instance discreteTopology_centerMulRange_subgroupOf_unitriangularSubgroup {α : Type*}
    [LinearOrder α] (b : m → α) :
    DiscreteTopology ((GeneralLinearGroup.centerMulRange m K 𝔸[K]).subgroupOf
      (unitriangularSubgroup b 𝔸[K])) := by
  rw [GeneralLinearGroup.centerMulRange_subgroupOf_unitriangularSubgroup]
  infer_instance

/-- `Z(𝔸) GLₙ(K)` meets the unipotent radical of a maximal parabolic subgroup over `𝔸` in a
cocompact subgroup. -/
instance compactSpace_quotient_centerMulRange_subgroupOf_unitriangularSubgroup :
    CompactSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K] ⧸
      (GeneralLinearGroup.centerMulRange m K 𝔸[K]).subgroupOf
        (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])) := by
  rw [GeneralLinearGroup.centerMulRange_subgroupOf_unitriangularSubgroup]
  infer_instance

/-- **A fundamental domain for `N(K)` in `N(𝔸)`.** Let `N` be the group of the matrices
`[[1, X], [0, 1]]` for the blocks `p` and `¬ p` of coordinates. Those for which `X` has entries in
the fundamental domain `F × Ô` of `K` in `𝔸` form a fundamental domain for left multiplication by
`N(K)`, for every measure. -/
theorem isFundamentalDomain_preimage_blockUnipotentHomeomorph_symm
    [MeasurableSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])]
    [BorelSpace (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])]
    (ν : Measure (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K])) :
    IsFundamentalDomain ((GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.subgroupOf
        (unitriangularSubgroup (fun i ↦ decide (¬ p i)) 𝔸[K]))
      ((blockUnipotentHomeomorph 𝔸[K] p).symm ⁻¹'
        {X | ∀ i j, X i j ∈ adeleFundamentalDomain K}) ν := by
  refine .mk' ((isAddFundamentalDomain_matrix_adeleFundamentalDomain K
    (ν.map (blockUnipotentHomeomorph 𝔸[K] p).symm)).nullMeasurableSet.preimage
      ((blockUnipotentHomeomorph 𝔸[K] p).symm.measurable.quasiMeasurePreserving ν)) fun u ↦ ?_
  obtain ⟨X, rfl⟩ := (blockUnipotentHomeomorph 𝔸[K] p).surjective u
  have hsub (T : Matrix {i // p i} {i // ¬ p i} K) :
      (blockUnipotentHomeomorph 𝔸[K] p).symm
          (blockUnipotentHomeomorph 𝔸[K] p (T.map (algebraMap K 𝔸[K])) *
            blockUnipotentHomeomorph 𝔸[K] p X) = X - (-T).map (algebraMap K 𝔸[K]) := by
    rw [← blockUnipotentHomeomorph_add, Homeomorph.symm_apply_apply, Matrix.map_neg _ (map_neg _),
      sub_neg_eq_add, add_comm]
  obtain ⟨T, hT, hTu⟩ := existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K X
  refine ⟨⟨blockUnipotentHomeomorph 𝔸[K] p ((-T).map (algebraMap K 𝔸[K])),
    (blockUnipotentHomeomorph_mem_subgroupOf_range_map_iff K p).2
      ((mem_principalMatrixSubgroup K).2 ⟨-T, rfl⟩)⟩, ?_, ?_⟩
  · simpa only [Subgroup.smul_def, smul_eq_mul, Set.mem_preimage, Set.mem_ofPred_eq, hsub,
      neg_neg] using hT
  · rintro ⟨γ, hγ⟩ hγX
    obtain ⟨Y, rfl⟩ := (blockUnipotentHomeomorph 𝔸[K] p).surjective γ
    obtain ⟨S, rfl⟩ := (mem_principalMatrixSubgroup K).1
      ((blockUnipotentHomeomorph_mem_subgroupOf_range_map_iff K p).1 hγ)
    have hS : -S = T := hTu _ <| by
      simpa only [Subgroup.smul_def, smul_eq_mul, Set.mem_preimage, Set.mem_ofPred_eq, hsub]
        using hγX
    simp only [← hS, neg_neg]

end TauCeti.GlobalNumberFields
