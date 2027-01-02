/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
import TauCeti.MeasureTheory.Group.FundamentalDomain

/-!
# The adelic points of a maximal parabolic's unipotent radical modulo its rational points

Let `K` be a number field with adeles `𝔸`. For a splitting of the coordinates of `GLₙ` into two
blocks, let `N` be the group of the matrices `[[1, X], [0, 1]]`, the unipotent radical of a maximal
parabolic subgroup. Here `N(𝔸)` is `TauCeti.unitriangularSubgroup` for the two blocks, and `N(K)`
is its intersection with the image of `GLₙ(K)`.

## Main results

* `TauCeti.GlobalNumberFields.blockUnipotentHomeomorph_mem_subgroupOf_range_map_iff`: the matrix
  `[[1, X], [0, 1]]` lies in `N(K)` if and only if `X` is rational.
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
  refine .of_existsUnique_inv_mul
    (fun T : Matrix {i // p i} {i // ¬ p i} K ↦
      blockUnipotentHomeomorph 𝔸[K] p (T.map (algebraMap K 𝔸[K]))) (fun u ↦ ?_)
    ((isAddFundamentalDomain_matrix_adeleFundamentalDomain K
      (ν.map (blockUnipotentHomeomorph 𝔸[K] p).symm)).nullMeasurableSet.preimage
        ((blockUnipotentHomeomorph 𝔸[K] p).symm.measurable.quasiMeasurePreserving ν)) fun u ↦ ?_
  · obtain ⟨X, rfl⟩ := (blockUnipotentHomeomorph 𝔸[K] p).surjective u
    simp only [blockUnipotentHomeomorph_mem_subgroupOf_range_map_iff, mem_principalMatrixSubgroup,
      EmbeddingLike.apply_eq_iff_eq]
  · obtain ⟨X, rfl⟩ := (blockUnipotentHomeomorph 𝔸[K] p).surjective u
    simpa only [← blockUnipotentHomeomorph_neg, ← blockUnipotentHomeomorph_add, Set.mem_preimage,
      Set.mem_ofPred_eq, Homeomorph.symm_apply_apply, neg_add_eq_sub]
      using existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K X

end TauCeti.GlobalNumberFields
