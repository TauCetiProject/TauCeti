/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.WeightShift
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.HomogeneousCoordinates
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.Data.Fin.Rev
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.Logic.Equiv.Sum

/-!
# The unipotent group of the grades, the Bessel group and its projection to `U(X)`

Let `R` be a commutative ring with an involution and `J = TauCeti.gradedGram X s N` the graded
Gram matrix on `X ⊕ Fin s`, whose basis vectors carry the grades `TauCeti.gradedGrade X s`
(`0` on `X` and `s - 1 - 2a` on the string vector `e_a`). Write `G` for the unitary group
`Matrix.unitaryGroupOf J`, the invertible `g` with `gᴴ J g = J`. Inside `G` this file defines:

* the **unipotent group of the grades** `U = TauCeti.gradedUnipotent X s N`, the `g ∈ G` for which
  `g - 1` raises the grade by at least one, that is `g i j = δ i j` whenever
  `grade i ≤ grade j` (`TauCeti.mem_gradedUnipotent_iff`,
  `TauCeti.mem_gradedUnipotent_iff_raisesDegree`). Equivalently, `g` is block unitriangular in
  decreasing grade order (`TauCeti.mem_gradedUnipotent_iff_blockUnitriangular`);
* the **Bessel group** `TauCeti.gradedBesselGroup X s N`, the `g ∈ G` that agree with the
  identity at the entries `(i, e_b)` with `0 ≤ grade e_b` and `grade i ≤ grade e_b`; it contains
  `U` (`TauCeti.gradedUnipotent_le_gradedBesselGroup`) and the copy of the unitary group `U(X)`
  embedded as the `X`-block by `TauCeti.gradedInclusion X s N`;
* the **degree filtration** `TauCeti.gradedUnipotentFiltration X s N d` of `U`, the `g ∈ U` for
  which `g - 1` raises the grade by at least `d`. It is decreasing, equal to `U` for `d ≤ 1`, and
  its terms are subgroups preserved by conjugation by every isometry raising the grade by at least
  `0`, such as the image of `U(X)`. For a string of odd length all grades are even, so that
  `U^{≥2} = U` (`TauCeti.gradedUnipotentFiltration_two`). The group `U^{≥2}` is the domain of the
  unipotent character of a graded hermitian form.

The `X`-block of an element of the Bessel group is unitary, and taking it is a homomorphism
`TauCeti.gradedBesselProj X s N` onto `U(X)`, continuous for any topology on `R`, which is the
identity on `U(X)`. The main result is that, when `N` is not a zero divisor, its kernel is `U`
(`TauCeti.ker_gradedBesselProj`), so that the Bessel group is the semidirect product of `U` and
`U(X)`: every element of the Bessel group is `u * a` with `u ∈ U` and `a` in the image of `U(X)`,
and `U` meets that image only in `1`. For `s = 1`, `N = 0` and one-point `X`, the matrix with rows
`(1, 0)` and `(1, 1)` lies in the Bessel group, has `X`-block `1`, and is not in `U`.

The proofs rest on facts about the columns of an element `g` of the Bessel group, read off
`gᴴ J g = J` by induction along the string, since `J` pairs only opposite grades: the columns
indexed by `X` have no component on the string in negative grade
(`TauCeti.apply_inr_inl_eq_zero_of_mem_gradedBesselGroup`), their component along the middle vector
of an odd string is killed by its norm `-N`
(`TauCeti.star_apply_inr_inl_mul_gradedGram_eq_zero_of_mem_gradedBesselGroup`), and the columns of
negative grade agree with the identity in all grades up to their own, as the columns of grade
`≥ 0` do by definition (`TauCeti.apply_inr_inr_eq_one_apply_of_mem_gradedBesselGroup`).
Consequently the string columns agree with the identity in every row of grade at most their own
(`TauCeti.apply_inr_eq_one_apply_of_mem_gradedBesselGroup`), every element of the Bessel group
raises the grade by at least `0` (`TauCeti.raisesDegree_of_mem_gradedBesselGroup`), and in a
column indexed by `X`, `J g` vanishes along the string vectors of grade `≥ 0`
(`TauCeti.gradedGram_mul_apply_inr_inl_eq_zero_of_mem_gradedBesselGroup`).

For a string of odd length, `(TauCeti.splitGramGrading X ϱ N).unitaryGroupEquiv` reindexes the
split unitary group onto the graded unitary group along `TauCeti.gradedSplitEquiv`, identifying
the unipotent Bessel group `TauCeti.besselU` of the split form with `U`
(`TauCeti.mem_gradedUnipotent_iff_blockUnitriangular_reindex`,
`TauCeti.splitGramGrading_unitaryGroupEquiv_mem_gradedUnipotent_iff`). Except where noted, all
objects are defined over any commutative ring with involution, so that for a hermitian space over
a CM field `E` graded by `J` they give the subgroups of its points over any `E`-algebra with
involution, such as the adeles.

Reduction of matrix entries along a ring map preserves the factorization when the source
parameter `N` is left-regular. The two images still intersect trivially since the unipotent
image has identity `X`-block and the embedded unitary image is determined by that block.
No compatibility with the involution or regularity of the reduced parameter is needed.
The `Nat.card` of the reduced Bessel group is the product of the `Nat.card`s of the images
of the two factors (the group orders for finite images, with `Nat.card` zero for infinite groups).

## Main definitions

* `TauCeti.gradedUnipotent X s N`: the unipotent group `U` of the flag of the grades.
* `TauCeti.gradedUnipotentFiltration X s N d`: its degree filtration.
* `TauCeti.gradedBesselGroup X s N`: the Bessel group.
* `TauCeti.gradedInclusion X s N`: the embedding of `U(X)` as the `X`-block.
* `TauCeti.gradedBesselInclusion X s N`: the same embedding into the Bessel group.
* `TauCeti.gradedBesselProj X s N`: the projection of the Bessel group onto `U(X)`.

## Main results

* `TauCeti.toBlocks₁₁_mem_unitaryGroup_of_mem_gradedBesselGroup`: the `X`-block of an element of
  the Bessel group is unitary.
* `TauCeti.mem_gradedBesselGroup_iff_of_eq_submatrix`: membership in the Bessel group is invariant
  under relabelling the block `X`.
* `TauCeti.gradedBesselGroup_eq_top_of_eq_zero`: for an empty string (`s = 0`) the Bessel group is
  the whole unitary group.
* `TauCeti.gradedBesselProj_gradedBesselInclusion`: the projection is the identity on `U(X)`.
* `TauCeti.gradedBesselProj_surjective`: the projection is surjective.
* `TauCeti.ker_gradedBesselProj`: its kernel is `U`, when `N` is not a zero divisor.
* `TauCeti.exists_mem_gradedUnipotent_mul_gradedInclusion`: every element of the Bessel group is
  `u * a` with `u ∈ U` and `a ∈ U(X)`, when `N` is not a zero divisor; the decomposition is unique
  since `U` meets `U(X)` only in `1` (`TauCeti.gradedInclusion_mem_gradedUnipotent_iff`).
* `RingHom.bijOn_mul_map_gradedBesselGroup`, `RingHom.mem_map_gradedBesselGroup_iff`,
  `RingHom.card_map_gradedBesselGroup`: the corresponding factorization, membership and
  cardinality results after entrywise reduction.
* `TauCeti.continuous_gradedBesselProj`: the projection is continuous.
* `TauCeti.mul_apply_eq_add_of_mem_gradedUnipotent`: entries of a product of elements of `U` in
  adjacent grades add up.
* `TauCeti.raisesDegree_of_mem_gradedBesselGroup`: an element of the Bessel group raises the
  grade by at least `0`; `Matrix.Grading.raisesDegree_grade_of_mem_gradedBesselGroup` is the version
  for the isometries of a matrix with a grading.
* `TauCeti.mem_gradedUnipotent_iff_blockUnitriangular_reindex`,
  `TauCeti.splitGramGrading_unitaryGroupEquiv_mem_gradedUnipotent_iff`,
  `TauCeti.splitGramGrading_unitaryGroupEquiv_splitInclusion`: the comparison with
  `besselU` and `splitInclusion`.
* `TauCeti.besselUEquivGradedUnipotent`: `besselU` of the split form of `diag(1_X, -N)` is
  isomorphic to the unipotent group of the grades of the string of length `2ϱ + 1`.
* `TauCeti.gradedUnipotentFiltration_two`: for a string of odd length, `U^{≥2} = U`.
* `TauCeti.mul_mul_inv_mem_gradedUnipotentFiltration`,
  `TauCeti.gradedInclusion_mul_mul_inv_mem_gradedUnipotentFiltration`: conjugation by isometries
  raising the grade by at least `0`, and by `U(X)`, preserves the filtration.
* `TauCeti.exists_gradedUnipotent_fixing_frame_dual_eq`: for a left-regular `N`, an isotropic
  family `W` dual to the first `ϱ` frame columns of `z⁻¹` and orthogonal to its middle column is
  realized as the dual columns of `(q⁻¹ * z)⁻¹` for a unipotent element `q` fixing the frame.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/Weil/Periods/Grading.lean`
  (declarations `New.Grading.unipotent`, `New.Grading.besselGroup`, `New.Grading.inclX`,
  `New.Grading.besselProj`, `New.Grading.exists_besselGroup_proj`,
  `New.Grading.exists_unipotent_mul_inclX`, `New.Grading.hasDegreeGe_two_of_odd`,
  `New.Grading.mem_besselGroup_iff`, `New.Grading.hasDegreeGe_zero_of_mem_besselGroup`) and file
  `src/Lib/Weil/Periods/Equivariant.lean` (`New.Grading.hasDegreeGe_conj`); Apache 2.0, Copyright
  2026 Anthropic, PBC. The groups and the statements about the projection follow these
  declarations; the degree filtration as a family of subgroups is new here.
* The reduced product decomposition and count correspond to `New.Filling.mem_reducedImage_besselS`
  and `New.Filling.card_reducedImage_besselS` in `New/Spanning/Unfolding/ReducedGroups.lean`
  of [lsernau/grh-lean][short-proof].
* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), Section 12, for Bessel subgroups as semidirect products of a unipotent
  group and a smaller unitary group.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {X : Type*} [Fintype X] [DecidableEq X] {s : ℕ}
  {N : R}

/-! ### The unipotent group of the grades -/

variable (X s N) in
/-- The **unipotent group of the grades**: the isometries `g` of the graded Gram matrix for which
`g - 1` raises the grade by at least one, that is the block upper unitriangular matrices when the
grades are ordered decreasingly. -/
def gradedUnipotent : Subgroup (unitaryGroupOf (gradedGram X s N)) :=
  (unitriangularSubgroup (OrderDual.toDual ∘ gradedGrade X s) R).subgroupOf _

/-- An isometry of the graded Gram matrix belongs to the unipotent group of the grades exactly
when it is block unitriangular for the blocks in decreasing grade order. -/
theorem mem_gradedUnipotent_iff_blockUnitriangular {g : unitaryGroupOf (gradedGram X s N)} :
    g ∈ gradedUnipotent X s N ↔
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R).BlockUnitriangular
        (OrderDual.toDual ∘ gradedGrade X s) := by
  rw [gradedUnipotent, Subgroup.mem_subgroupOf, mem_unitriangularSubgroup]

/-- An isometry `g` of the graded Gram matrix lies in the unipotent group of the grades exactly
when its entry `g i j` is that of the identity whenever `grade i ≤ grade j`. -/
@[simp]
theorem mem_gradedUnipotent_iff {g : unitaryGroupOf (gradedGram X s N)} :
    g ∈ gradedUnipotent X s N ↔ ∀ i j, gradedGrade X s i ≤ gradedGrade X s j →
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i j =
        (1 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i j := by
  simp only [mem_gradedUnipotent_iff_blockUnitriangular, blockUnitriangular_iff, BlockTriangular,
    Function.comp_apply, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj]
  refine ⟨fun ⟨h₁, h₂⟩ i j hij ↦ hij.lt_or_eq.elim (fun h ↦ ?_) fun h ↦ h₂ h, fun h ↦
    ⟨fun i j hij ↦ ?_, fun i j hij ↦ h i j hij.le⟩⟩
  · rw [h₁ h, one_apply_ne (by rintro rfl; exact h.false)]
  · rw [h i j hij.le, one_apply_ne (by rintro rfl; exact hij.false)]

/-- An isometry `g` of the graded Gram matrix lies in the unipotent group of the grades exactly
when `g - 1` raises the grade by at least one. -/
theorem mem_gradedUnipotent_iff_raisesDegree {g : unitaryGroupOf (gradedGram X s N)} :
    g ∈ gradedUnipotent X s N ↔ RaisesDegree (gradedGrade X s) 1
      (((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) - 1) := by
  rw [mem_gradedUnipotent_iff, raisesDegree_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.sub_apply, sub_ne_zero, Int.add_one_le_iff, ← not_le, not_imp_not]

/-- **Entries of a product of unipotent elements in adjacent grades.** If `A` and `B` lie in the
unipotent group of the grades, then the entry of `A B` at `(i, j)`, with `i ≠ j` and
`grade i < grade j + 2`, is the sum of the entries of `A` and of `B` there. -/
theorem mul_apply_eq_add_of_mem_gradedUnipotent {A B : unitaryGroupOf (gradedGram X s N)}
    (hA : A ∈ gradedUnipotent X s N) (hB : B ∈ gradedUnipotent X s N) {i j : X ⊕ Fin s}
    (hij : i ≠ j) (h : gradedGrade X s i < gradedGrade X s j + 2) :
    (A * B).val.val i j = A.val.val i j + B.val.val i j := by
  -- `A B - 1 = (A - 1) (B - 1) + (A - 1) + (B - 1)`, and `(A - 1) (B - 1)` raises grades by `2`.
  have h₂ := (mem_gradedUnipotent_iff_raisesDegree.1 hA).mul
    (mem_gradedUnipotent_iff_raisesDegree.1 hB)
  have e : (A * B).val.val = (A.val.val - 1) * (B.val.val - 1) + A.val.val + B.val.val - 1 := by
    simp only [Subgroup.coe_mul, Units.val_mul]
    noncomm_ring
  rw [e, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, h₂.apply_eq_zero (by omega),
    one_apply_ne hij, zero_add, sub_zero]

/-- For a string of odd length `2ϱ + 1`, the unipotent group of the grades is the unipotent Bessel
group `TauCeti.besselU` of the split form, read through the reordering `gradedSplitEquiv X ϱ`
(which carries the graded Gram matrix to `splitGram ϱ (middleGram N)`, `reindex_gradedGram`): an
isometry lies in it exactly when its reordered matrix is block upper unitriangular for the
levels. -/
theorem mem_gradedUnipotent_iff_blockUnitriangular_reindex {ϱ : ℕ}
    {g : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N)} :
    g ∈ gradedUnipotent X (2 * ϱ + 1) N ↔
      (reindex (gradedSplitEquiv X ϱ) (gradedSplitEquiv X ϱ)
        ((g : GL (X ⊕ Fin (2 * ϱ + 1)) R) : Matrix _ _ R)).BlockUnitriangular splitLevel := by
  have hone (k l : X ⊕ Fin (2 * ϱ + 1)) :
      (1 : Matrix (SplitIndex ϱ (X ⊕ Unit)) (SplitIndex ϱ (X ⊕ Unit)) R)
        (gradedSplitEquiv X ϱ k) (gradedSplitEquiv X ϱ l) =
        (1 : Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) R) k l := by
    simp [Matrix.one_apply]
  rw [mem_gradedUnipotent_iff]
  refine ⟨fun h ↦ blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j hij ↦ ?_,
    fun h k l hkl ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (gradedSplitEquiv X ϱ).surjective i
    obtain ⟨l, rfl⟩ := (gradedSplitEquiv X ϱ).surjective j
    have := two_mul_splitLevel_gradedSplitEquiv ϱ k
    have := two_mul_splitLevel_gradedSplitEquiv ϱ l
    simpa only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hone] using
      h _ _ (by omega)
  · have := two_mul_splitLevel_gradedSplitEquiv ϱ k
    have := two_mul_splitLevel_gradedSplitEquiv ϱ l
    rcases (show splitLevel (gradedSplitEquiv X ϱ l) ≤ splitLevel (gradedSplitEquiv X ϱ k) by
      omega).lt_or_eq with hlt | heq
    · have h0 := h.blockTriangular hlt
      simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at h0
      rw [h0, one_apply_ne (by rintro rfl; exact hlt.false)]
    · have h1 := h.apply_of_eq heq.symm
      simpa only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hone] using h1

/-- Under `(splitGramGrading X ϱ N).unitaryGroupEquiv`, `besselU` corresponds to
`gradedUnipotent`. -/
theorem splitGramGrading_unitaryGroupEquiv_mem_gradedUnipotent_iff {ϱ : ℕ}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) N))} :
    (splitGramGrading X ϱ N).unitaryGroupEquiv u ∈ gradedUnipotent X (2 * ϱ + 1) N ↔
      u ∈ besselU ϱ (middleGram (κ := X) N) := by
  rw [mem_gradedUnipotent_iff_blockUnitriangular_reindex, mem_besselU]
  simp [Matrix.reindex_apply, Matrix.submatrix_submatrix]

/-- Under `(splitGramGrading X ϱ N).unitaryGroupEquiv.symm`, `gradedUnipotent` corresponds to
`besselU`. -/
theorem splitGramGrading_unitaryGroupEquiv_symm_mem_besselU_iff {ϱ : ℕ}
    {g : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N)} :
    (splitGramGrading X ϱ N).unitaryGroupEquiv.symm g ∈ besselU ϱ (middleGram (κ := X) N) ↔
      g ∈ gradedUnipotent X (2 * ϱ + 1) N := by
  rw [← splitGramGrading_unitaryGroupEquiv_mem_gradedUnipotent_iff, MulEquiv.apply_symm_apply]

/-- The unipotent Bessel group of the split form of `diag(1_X, -N)` is the unipotent group of the
grades of the string of length `2ϱ + 1`, through `(splitGramGrading X ϱ N).unitaryGroupEquiv`. -/
def besselUEquivGradedUnipotent (ϱ : ℕ) (N : R) :
    besselU ϱ (middleGram (κ := X) N) ≃* gradedUnipotent X (2 * ϱ + 1) N :=
  Subgroup.congrOfMapEq (splitGramGrading X ϱ N).unitaryGroupEquiv <| _root_.Subgroup.ext fun _ ↦
    _root_.Subgroup.mem_map_equiv.trans splitGramGrading_unitaryGroupEquiv_symm_mem_besselU_iff

@[simp]
theorem coe_besselUEquivGradedUnipotent_apply (ϱ : ℕ) (N : R)
    (u : besselU ϱ (middleGram (κ := X) N)) :
    (besselUEquivGradedUnipotent ϱ N u : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N)) =
      (splitGramGrading X ϱ N).unitaryGroupEquiv u :=
  Subgroup.coe_congrOfMapEq_apply _ _ _

@[simp]
theorem coe_besselUEquivGradedUnipotent_symm_apply (ϱ : ℕ) (N : R)
    (g : gradedUnipotent X (2 * ϱ + 1) N) :
    ((besselUEquivGradedUnipotent ϱ N).symm g : unitaryGroupOf (splitGram ϱ (middleGram N))) =
      (splitGramGrading X ϱ N).unitaryGroupEquiv.symm g :=
  Subgroup.coe_congrOfMapEq_symm_apply _ _ _

/-- Change coefficients in the graded unipotent group along an involution-preserving ring map. -/
def gradedUnipotent.map {S : Type*} [CommRing S] [StarRing S]
    (f : R →+* S) (hf : ∀ a, f (star a) = star (f a)) :
    gradedUnipotent X s N →* gradedUnipotent X s (f N) where
  toFun g := ⟨⟨GeneralLinearGroup.map f g.val.val, by
    simpa only [gradedGram_map] using map_mem_unitaryGroupOf hf g.val.property⟩,
    mem_gradedUnipotent_iff_blockUnitriangular.2 <| by
      rw [GeneralLinearGroup.val_map_apply]
      exact (mem_gradedUnipotent_iff_blockUnitriangular.1 g.property).map f⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

/-- On matrices, base change in the graded unipotent group acts entrywise. -/
@[simp]
theorem gradedUnipotent.val_map_apply {S : Type*} [CommRing S] [StarRing S]
    (f : R →+* S) (hf : ∀ a, f (star a) = star (f a)) (g : gradedUnipotent X s N) :
    ((gradedUnipotent.map f hf g).val.val : Matrix _ _ S) = g.val.val.val.map f :=
  GeneralLinearGroup.val_map_apply _ _

/-- The isomorphism `besselUEquivGradedUnipotent` commutes with change of coefficients. -/
theorem besselUEquivGradedUnipotent_map {S : Type*} [CommRing S] [StarRing S] {ϱ : ℕ}
    (f : R →+* S) (hf : ∀ a, f (star a) = star (f a)) (N : R)
    (u : besselU ϱ (middleGram (κ := X) N)) :
    besselUEquivGradedUnipotent ϱ (f N) (besselU.map f hf (map_middleGram f N) u) =
      gradedUnipotent.map f hf (besselUEquivGradedUnipotent ϱ N u) := by
  refine Subtype.ext (unitaryGroupOf.ext ?_)
  simp [Matrix.submatrix_map]

/-! ### The degree filtration of the unipotent group -/

variable (X s N) in
/-- The **`d`-th term of the degree filtration** of the unipotent group of the grades: the
isometries `g` of the graded Gram matrix for which `g - 1` raises the grade by at least `max d 1`.
It is the unipotent group of the grades for `d ≤ 1` and decreases with `d`. -/
def gradedUnipotentFiltration (d : ℤ) : Subgroup (unitaryGroupOf (gradedGram X s N)) :=
  (weightShiftSubgroup (gradedGrade X s) (Set.Ici (max d 1))
    ((IsUpperSet.Ici _).add_subset_of_subset_Ici (Set.Ici_subset_Ici.2 (by omega)))).comap
      (unitaryGroupOf (gradedGram X s N)).subtype

/-- The degree filtration is the preimage of the shift subgroup along the isometry inclusion. -/
theorem gradedUnipotentFiltration_eq_comap (d : ℤ) :
    gradedUnipotentFiltration X s N d =
    (weightShiftSubgroup (gradedGrade X s) (Set.Ici (max d 1))
      ((IsUpperSet.Ici _).add_subset_of_subset_Ici (Set.Ici_subset_Ici.2 (by omega)))).comap
        (unitaryGroupOf (gradedGram X s N)).subtype :=
  Subgroup.ext fun _ => Iff.rfl

/-- An isometry `g` of the graded Gram matrix lies in the `d`-th term of the degree filtration
exactly when `g - 1` raises the grade by at least `max d 1`. -/
theorem mem_gradedUnipotentFiltration_iff_raisesDegree {d : ℤ}
    {g : unitaryGroupOf (gradedGram X s N)} :
    g ∈ gradedUnipotentFiltration X s N d ↔ RaisesDegree (gradedGrade X s) (max d 1)
      (((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) - 1) := by
  rw [gradedUnipotentFiltration_eq_comap, Subgroup.mem_comap, Subgroup.subtype_apply,
    mem_weightShiftSubgroup_iff_of_zero_notMem (by simp),
    raisesDegree_iff_hasWeightShift]

/-- An isometry `g` of the graded Gram matrix lies in the `d`-th term of the degree filtration
exactly when it lies in the unipotent group of the grades and `g - 1` raises the grade by at
least `d`. -/
theorem mem_gradedUnipotentFiltration_iff {d : ℤ} {g : unitaryGroupOf (gradedGram X s N)} :
    g ∈ gradedUnipotentFiltration X s N d ↔ g ∈ gradedUnipotent X s N ∧
      RaisesDegree (gradedGrade X s) d
        (((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) - 1) := by
  rw [mem_gradedUnipotentFiltration_iff_raisesDegree, raisesDegree_max_iff,
    mem_gradedUnipotent_iff_raisesDegree, and_comm]

/-- Every term of the degree filtration lies in the unipotent group of the grades. -/
theorem gradedUnipotentFiltration_le_gradedUnipotent (d : ℤ) :
    gradedUnipotentFiltration X s N d ≤ gradedUnipotent X s N :=
  fun _ hg ↦ (mem_gradedUnipotentFiltration_iff.1 hg).1

/-- For `d ≤ 1` the `d`-th term of the degree filtration is the unipotent group of the grades. -/
theorem gradedUnipotentFiltration_eq_gradedUnipotent {d : ℤ} (hd : d ≤ 1) :
    gradedUnipotentFiltration X s N d = gradedUnipotent X s N := by
  ext g
  rw [mem_gradedUnipotentFiltration_iff, and_iff_left_iff_imp]
  exact fun hg ↦ (mem_gradedUnipotent_iff_raisesDegree.1 hg).mono hd

/-- The degree filtration is decreasing. -/
theorem gradedUnipotentFiltration_antitone :
    Antitone (gradedUnipotentFiltration (R := R) X s N) := fun _ _ hd _ hg ↦
  mem_gradedUnipotentFiltration_iff.2
    ⟨(mem_gradedUnipotentFiltration_iff.1 hg).1, (mem_gradedUnipotentFiltration_iff.1 hg).2.mono hd⟩

/-- For a string of odd length all grades are even, so the degree filtration only jumps at even
degrees: its terms of degree `2k - 1` and `2k` agree. -/
theorem gradedUnipotentFiltration_two_mul (hs : Odd s) (k : ℤ) :
    gradedUnipotentFiltration X s N (2 * k) = gradedUnipotentFiltration X s N (2 * k - 1) := by
  refine le_antisymm (gradedUnipotentFiltration_antitone (by omega)) fun g hg ↦ ?_
  rw [mem_gradedUnipotentFiltration_iff] at hg ⊢
  refine ⟨hg.1, raisesDegree_iff.2 fun i j hij ↦ ?_⟩
  obtain ⟨a, ha⟩ := even_gradedGrade hs i
  obtain ⟨b, hb⟩ := even_gradedGrade hs j
  have := raisesDegree_iff.1 hg.2 i j hij
  omega

/-- For a string of odd length the unipotent group of the grades is the second term of its degree
filtration: for every element `g`, the matrix `g - 1` raises the grade by at least two. -/
theorem gradedUnipotentFiltration_two (hs : Odd s) :
    gradedUnipotentFiltration X s N 2 = gradedUnipotent X s N := by
  simpa using (gradedUnipotentFiltration_two_mul (N := N) hs 1).trans
    (gradedUnipotentFiltration_eq_gradedUnipotent le_rfl)

/-- Conjugation by an isometry `r` raising the grade by at least `0` preserves each term of the
degree filtration. -/
theorem mul_mul_inv_mem_gradedUnipotentFiltration {d : ℤ}
    {r g : unitaryGroupOf (gradedGram X s N)}
    (hr : RaisesDegree (gradedGrade X s) 0
      (((r : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R)))
    (hg : g ∈ gradedUnipotentFiltration X s N d) :
    r * g * r⁻¹ ∈ gradedUnipotentFiltration X s N d := by
  have hr' : RaisesDegree (gradedGrade X s) 0
      (((r⁻¹ : unitaryGroupOf (gradedGram X s N)) : GL (X ⊕ Fin s) R) :
        Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) := by
    simpa [Matrix.coe_units_inv] using hr.inv
  have h : (((r * g * r⁻¹ : unitaryGroupOf (gradedGram X s N)) : GL (X ⊕ Fin s) R) :
      Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) - 1 =
      ((r : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) *
        (((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) - 1) *
        (((r⁻¹ : unitaryGroupOf (gradedGram X s N)) : GL (X ⊕ Fin s) R) :
          Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [mem_gradedUnipotentFiltration_iff_raisesDegree, h]
  simpa using (hr.mul (mem_gradedUnipotentFiltration_iff_raisesDegree.1 hg)).mul hr'

/-! ### The Bessel group -/

/-- The entries `(i, k)` at which elements of the Bessel group agree with the identity: `k` is on
the string, of grade `≥ 0`, and `grade i ≤ grade k`. -/
private def gradedBesselRel (X : Type*) (s : ℕ) (i k : X ⊕ Fin s) : Prop :=
  k.isRight ∧ 0 ≤ gradedGrade X s k ∧ gradedGrade X s i ≤ gradedGrade X s k

omit [Fintype X] [DecidableEq X] in
private theorem gradedBesselRel_split (i k j : X ⊕ Fin s) :
    gradedBesselRel X s i j → gradedBesselRel X s i k ∨ gradedBesselRel X s k j := by
  rintro ⟨hj, hj0, hij⟩
  rcases le_or_gt (gradedGrade X s k) (gradedGrade X s j) with hkj | hjk
  · exact .inr ⟨hj, hj0, hkj⟩
  · refine .inl ⟨?_, by omega, by omega⟩
    rcases k with x | b
    · rw [gradedGrade_inl] at hjk; omega
    · rfl

variable (X s N) in
/-- The **Bessel group** of the graded Gram matrix: the isometries `g` that agree with the
identity at every entry `(i, e_b)` with `e_b` on the string, `0 ≤ grade e_b` and
`grade i ≤ grade e_b`. -/
def gradedBesselGroup : Subgroup (unitaryGroupOf (gradedGram X s N)) :=
  (agreeWithOneOn (gradedBesselRel X s) R gradedBesselRel_split).subgroupOf _

/-- An isometry `g` of the graded Gram matrix lies in the Bessel group exactly when
`g i e_b = δ i e_b` whenever `0 ≤ grade e_b` and `grade i ≤ grade e_b`. -/
@[simp]
theorem mem_gradedBesselGroup_iff {g : unitaryGroupOf (gradedGram X s N)} :
    g ∈ gradedBesselGroup X s N ↔ ∀ i (b : Fin s), 0 ≤ gradedGrade X s (.inr b) →
      gradedGrade X s i ≤ gradedGrade X s (.inr b) →
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i (.inr b) =
        (1 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i (.inr b) := by
  simp only [gradedBesselGroup, Subgroup.mem_subgroupOf, mem_agreeWithOneOn, gradedBesselRel]
  refine ⟨fun h i b hb hib ↦ h i _ ⟨rfl, hb, hib⟩, fun h i k ⟨hk, hk0, hik⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Sum.isRight_iff.mp hk
  exact h i b hk0 hik

/-- **The Bessel group does not see a relabelling of the block `X`**: if the matrix of `g'` is that
of `g` relabelled along `e : X ≃ X'`, then `g'` lies in the Bessel group exactly when `g` does. The
defining condition concerns only the columns of the string vectors. -/
theorem mem_gradedBesselGroup_iff_of_eq_submatrix {X' : Type*} [Fintype X'] [DecidableEq X']
    {e : X ≃ X'} {g : unitaryGroupOf (gradedGram X s N)} {g' : unitaryGroupOf (gradedGram X' s N)}
    (h : g'.val.val = g.val.val.submatrix
      (e.sumCongr (Equiv.refl _)).symm (e.sumCongr (Equiv.refl _)).symm) :
    g' ∈ gradedBesselGroup X' s N ↔ g ∈ gradedBesselGroup X s N := by
  simp only [mem_gradedBesselGroup_iff, h, ← (e.sumCongr (Equiv.refl (Fin s))).forall_congr_right]
  refine forall₂_congr fun i b ↦ ?_
  rcases i with i | i <;> simp [Matrix.one_apply]

/-- For an empty string (`s = 0`) the Bessel group is the whole unitary group: its defining
condition concerns only the columns of the string vectors. -/
theorem gradedBesselGroup_eq_top_of_eq_zero (hs : s = 0) : gradedBesselGroup X s N = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun _ ↦
    mem_gradedBesselGroup_iff.mpr fun _ b ↦ (Fin.cast hs b).elim0

/-- The graded Bessel subgroup is closed: its prescribed matrix entries are closed conditions. -/
theorem isClosed_gradedBesselGroup [TopologicalSpace R] [T2Space R] :
    IsClosed (gradedBesselGroup X s N : Set (unitaryGroupOf (gradedGram X s N))) := by
  have hset : (gradedBesselGroup X s N : Set (unitaryGroupOf (gradedGram X s N))) =
    {g : unitaryGroupOf (gradedGram X s N) | ∀ i (b : Fin s),
      0 ≤ gradedGrade X s (.inr b) → gradedGrade X s i ≤ gradedGrade X s (.inr b) →
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i (.inr b) =
        (1 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i (.inr b)} :=
    Set.ext fun _ ↦ mem_gradedBesselGroup_iff
  rw [hset]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun b ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  have hval : Continuous (fun g : unitaryGroupOf (gradedGram X s N) ↦
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R)) :=
    Units.continuous_val.comp continuous_subtypeVal
  exact isClosed_eq ((continuous_apply (Sum.inr b : X ⊕ Fin s)).comp
    ((continuous_apply i).comp hval)) continuous_const

/-- The unipotent group of the grades is contained in the Bessel group. -/
theorem gradedUnipotent_le_gradedBesselGroup : gradedUnipotent X s N ≤ gradedBesselGroup X s N :=
  fun _ hg ↦ mem_gradedBesselGroup_iff.mpr fun i _ _ hib ↦ mem_gradedUnipotent_iff.mp hg i _ hib

/-! ### The columns of an element of the Bessel group -/

/-- The entries of `gᴴ J g = J` for an isometry `g` of the graded Gram matrix `J`. -/
private theorem sum_star_mul_gradedGram_mul {g : GL (X ⊕ Fin s) R}
    (hg : g ∈ unitaryGroupOf (gradedGram X s N)) (i j : X ⊕ Fin s) :
    ∑ k, star ((g : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) k i) *
      (gradedGram X s N * (g : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R)) k j = gradedGram X s N i j := by
  have h := congrFun (congrFun (mem_unitaryGroupOf_iff.mp hg) i) j
  rw [Matrix.mul_assoc, Matrix.mul_apply] at h
  simpa only [Matrix.star_apply] using h

/-- In a column indexed by `X` of an element `g` of the Bessel group, the component along a string
vector `e_b` of grade `≤ 0` is killed by the pairing `⟨e_b, e_{s-1-b}⟩`, which is `1`, or `-N` for
the middle vector of an odd string. -/
theorem star_apply_inr_inl_mul_gradedGram_eq_zero_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) (x : X)
    {b : Fin s} (hb : gradedGrade X s (.inr b) ≤ 0) :
    star (((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) (.inr b) (.inl x)) *
      gradedGram X s N (.inr b) (.inr b.rev) = 0 := by
  have hR := mem_gradedBesselGroup_iff.mp hg
  -- Induction along the string, from the lowest grade up: the entry `(e_x, e_{s-1-b})` of
  -- `gᴴ J g = J` is `star (g e_b e_x) * ⟨e_b, e_{s-1-b}⟩` plus terms of lower grade.
  induction b using WellFoundedGT.induction with
  | _ b ih =>
  have hb' : 0 ≤ gradedGrade X s (.inr b.rev) := by rw [gradedGrade_inr_rev]; omega
  have h := sum_star_mul_gradedGram_mul g.property (.inl x) (.inr b.rev)
  rw [Fintype.sum_eq_single (.inr b)] at h
  · simpa only [gradedGram_mul_apply_inr, hR _ _ hb' le_rfl, one_apply_eq, mul_one,
      gradedGram_inl_inr] using h
  · rintro (y | c) hc
    · rw [gradedGram_mul_apply_inl, hR _ _ hb' (by simpa using hb'), one_apply_ne (by simp),
        mul_zero]
    · rw [gradedGram_mul_apply_inr]
      rcases le_or_gt (gradedGrade X s (.inr c.rev)) (gradedGrade X s (.inr b.rev)) with h' | h'
      · rw [hR _ _ hb' h', one_apply_ne (by simpa using hc), mul_zero, mul_zero]
      · have h'' : gradedGrade X s (.inr c) < gradedGrade X s (.inr b) := by
          simpa only [Fin.rev_rev] using gradedGrade_inr_rev_lt_iff.mp h'
        have hcc : c ≠ c.rev := (gradedGrade_inr_ne_zero_iff (X := X)).mp (by omega)
        have := ih c (gradedGrade_inr_lt_iff.mp h'') (by omega)
        simp only [gradedGram_inr_inr_rev, hcc, ↓reduceIte, mul_one] at this
        rw [this, zero_mul]

/-- The columns indexed by `X` of an element `g` of the Bessel group have no component on the
string in negative grade. -/
theorem apply_inr_inl_eq_zero_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) (x : X)
    {b : Fin s} (hb : gradedGrade X s (.inr b) < 0) :
    ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) (.inr b) (.inl x) = 0 := by
  have h := star_apply_inr_inl_mul_gradedGram_eq_zero_of_mem_gradedBesselGroup hg x hb.le
  have hbb : b ≠ b.rev := gradedGrade_inr_ne_zero_iff.mp hb.ne
  simpa only [gradedGram_inr_inr_rev, hbb, ↓reduceIte, mul_one, star_eq_zero] using h

/-- The columns indexed by `X` of an element `g` of the Bessel group have no component on the
string in grade `≤ 0`, when `N` is not a zero divisor. -/
theorem apply_inr_inl_eq_zero_of_mem_gradedBesselGroup_of_isLeftRegular (hN : IsLeftRegular N)
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) (x : X)
    {b : Fin s} (hb : gradedGrade X s (.inr b) ≤ 0) :
    ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) (.inr b) (.inl x) = 0 := by
  have h := star_apply_inr_inl_mul_gradedGram_eq_zero_of_mem_gradedBesselGroup hg x hb
  rw [gradedGram_inr_inr_rev] at h
  rw [← star_eq_zero]
  split_ifs at h
  · exact hN (by simpa [mul_comm] using h)
  · simpa using h

/-- The string columns of an element `g` of the Bessel group agree with the identity in every
grade up to their own: for columns of grade `≥ 0` this is the definition, and for columns of
negative grade it follows from `gᴴ J g = J`. -/
theorem apply_inr_inr_eq_one_apply_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N)
    {b c : Fin s} (hbc : gradedGrade X s (.inr b) ≤ gradedGrade X s (.inr c)) :
    ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) (.inr b) (.inr c) =
      (1 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) (.inr b) (.inr c) := by
  have hR := mem_gradedBesselGroup_iff.mp hg
  rcases le_or_gt 0 (gradedGrade X s (.inr c)) with hc | hc
  · exact hR _ _ hc hbc
  -- Induction along the string, from the lowest grade up: the entry `(e_{s-1-b}, e_c)` of
  -- `gᴴ J g = J` is `g e_b e_c` plus terms of lower grade.
  induction b using WellFoundedGT.induction with
  | _ b ih =>
  have hb' : 0 < gradedGrade X s (.inr b.rev) := by rw [gradedGrade_inr_rev]; omega
  have hbb : b.rev ≠ b := by
    simpa only [Fin.rev_rev] using gradedGrade_inr_ne_zero_iff.mp hb'.ne'
  have h := sum_star_mul_gradedGram_mul g.property (.inr b.rev) (.inr c)
  rw [Fintype.sum_eq_single (.inr b.rev)] at h
  · rw [hR _ _ hb'.le le_rfl] at h
    simp only [one_apply_eq, star_one, one_mul, gradedGram_mul_apply_inr, Fin.rev_rev,
      gradedGram_inr_inr, hbb, ↓reduceIte] at h
    rw [h]
    by_cases hbc' : b = c
    · subst hbc'; simp [hbb]
    · simp [hbc', one_apply_ne]
  · rintro k hk
    rcases le_or_gt (gradedGrade X s k) (gradedGrade X s (.inr b.rev)) with h' | h'
    · rw [hR _ _ hb'.le h', one_apply_ne hk, star_zero, zero_mul]
    · obtain c' | c' := k
      · rw [gradedGrade_inl] at h'; omega
      have h'' : gradedGrade X s (.inr c'.rev) < gradedGrade X s (.inr b) := by
        exact gradedGrade_inr_rev_lt_iff.mp h'
      rw [gradedGram_mul_apply_inr, ih c'.rev (gradedGrade_inr_lt_iff.mp h'') (by omega),
        one_apply_ne (fun h ↦ by rw [Sum.inr.inj h] at h''; omega), mul_zero, mul_zero]

/-- The string columns of an element `g` of the Bessel group agree with the identity in every
row of grade at most their own. -/
theorem apply_inr_eq_one_apply_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N)
    {i : X ⊕ Fin s} {b : Fin s} (hib : gradedGrade X s i ≤ gradedGrade X s (.inr b)) :
    ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i (.inr b) =
      (1 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i (.inr b) := by
  rcases le_or_gt 0 (gradedGrade X s (.inr b)) with hb | hb
  · exact mem_gradedBesselGroup_iff.mp hg i b hb hib
  · obtain x | a := i
    · rw [gradedGrade_inl] at hib
      omega
    · exact apply_inr_inr_eq_one_apply_of_mem_gradedBesselGroup hg hib

/-- In a column indexed by `X` of an element `g` of the Bessel group, the component of `J g`
along a string vector of grade `≥ 0` vanishes, where `J` is the graded Gram matrix. -/
theorem gradedGram_mul_apply_inr_inl_eq_zero_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) (x : X)
    {b : Fin s} (hb : 0 ≤ gradedGrade X s (.inr b)) :
    (gradedGram X s N * ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R))
      (.inr b) (.inl x) = 0 := by
  -- The entry `(e_b, x)` of `gᴴ J g = J`: the column `e_b` of `g` agrees with the identity up to
  -- grade `grade e_b`, and above it `J g` reads the column `x` of `g` in negative grade.
  have h := congrFun (congrFun (mem_unitaryGroupOf_iff.mp g.property) (.inr b)) (.inl x)
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_eq_single (.inr b)] at h
  · simpa [apply_inr_eq_one_apply_of_mem_gradedBesselGroup hg le_rfl] using h
  intro k hk
  rcases le_or_gt (gradedGrade X s k) (gradedGrade X s (.inr b)) with hkb | hkb
  · rw [star_apply, apply_inr_eq_one_apply_of_mem_gradedBesselGroup hg hkb, one_apply_ne hk,
      star_zero, zero_mul]
  obtain y | c := k
  · rw [gradedGrade_inl] at hkb
    omega
  · rw [gradedGram_mul_apply_inr, apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hg x
      (by rw [gradedGrade_inr_rev]; omega), mul_zero, mul_zero]

/-! ### The projection onto `U(X)` -/

/-- The `X`-block of an element of the Bessel group is unitary. -/
theorem toBlocks₁₁_mem_unitaryGroup_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) :
    ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R).toBlocks₁₁ ∈ unitaryGroup X R := by
  rw [mem_unitaryGroup_iff']
  ext x y
  have h := sum_star_mul_gradedGram_mul g.property (.inl x) (.inl y)
  -- The string contributes nothing: a string vector of negative grade does not occur in the
  -- column of `x`, its partner, of positive grade, does not occur in the column of `y`, and the
  -- middle vector of an odd string is killed by its norm.
  have hz : ∑ c : Fin s, star (((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R)
      (.inr c) (.inl x)) * (gradedGram X s N * ((g : GL (X ⊕ Fin s) R) :
        Matrix (X ⊕ Fin s) (X ⊕ Fin s) R)) (.inr c) (.inl y) = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [gradedGram_mul_apply_inr]
    rcases lt_trichotomy (gradedGrade X s (.inr c)) 0 with hc | hc | hc
    · rw [apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hg x hc, star_zero, zero_mul]
    · rw [← mul_assoc,
        star_apply_inr_inl_mul_gradedGram_eq_zero_of_mem_gradedBesselGroup hg x hc.le, zero_mul]
    · rw [apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hg y
        (by rw [gradedGrade_inr_rev]; omega), mul_zero, mul_zero]
  rw [Fintype.sum_sum_type, hz, add_zero] at h
  simp only [gradedGram_mul_apply_inl, gradedGram_inl_inl] at h
  simpa [Matrix.mul_apply, Matrix.star_apply, toBlocks₁₁] using h

/-- Taking the `X`-block is multiplicative on the Bessel group. -/
theorem toBlocks₁₁_mul_of_mem_gradedBesselGroup
    {g h : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N)
    (hh : h ∈ gradedBesselGroup X s N) :
    (((g * h : unitaryGroupOf (gradedGram X s N)) : GL (X ⊕ Fin s) R) :
        Matrix (X ⊕ Fin s) (X ⊕ Fin s) R).toBlocks₁₁ =
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R).toBlocks₁₁ *
        ((h : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R).toBlocks₁₁ := by
  ext x y
  simp only [Subgroup.coe_mul, Units.val_mul, toBlocks₁₁, of_apply, Matrix.mul_apply,
    Fintype.sum_sum_type]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun c _ ↦ ?_)
  rcases lt_or_ge (gradedGrade X s (.inr c)) 0 with hc | hc
  · rw [apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hh y hc, mul_zero]
  · rw [mem_gradedBesselGroup_iff.mp hg _ _ hc (by simpa using hc), one_apply_ne (by simp),
      zero_mul]

/-- `diag(a, 1)` is an isometry of the graded Gram matrix for unitary `a`. -/
private theorem star_fromBlocks_mul_gradedGram_mul_fromBlocks (a : unitaryGroup X R) :
    star (fromBlocks (a : Matrix X X R) 0 0 1) * gradedGram X s N *
      fromBlocks (a : Matrix X X R) 0 0 1 = gradedGram X s N := by
  rw [gradedGram_eq_fromBlocks, star_eq_conjTranspose, fromBlocks_conjTranspose]
  simp [fromBlocks_multiply, ← star_eq_conjTranspose]

variable (X s N) in
/-- The embedding of the unitary group `U(X)` in the isometries of the graded Gram matrix as the
`X`-block: `a ↦ diag(a, 1)`. -/
def gradedInclusion : unitaryGroup X R →* unitaryGroupOf (gradedGram X s N) :=
  ((Unitary.toUnits.comp UnitaryGroup.sum).comp (MonoidHom.inl _ _)).codRestrict _ fun a ↦ by
    simpa [mem_unitaryGroupOf_iff] using star_fromBlocks_mul_gradedGram_mul_fromBlocks a

@[simp]
theorem coe_gradedInclusion (a : unitaryGroup X R) :
    ((gradedInclusion X s N a : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) =
      fromBlocks (a : Matrix X X R) 0 0 1 := by
  simp [gradedInclusion]

/-- Reindexing `splitInclusion ϱ N h` along `splitGramGrading X ϱ N` gives
`gradedInclusion X (2 * ϱ + 1) N h`. -/
@[simp]
theorem splitGramGrading_unitaryGroupEquiv_splitInclusion {ϱ : ℕ}
    (h : unitaryGroup X R) :
    (splitGramGrading X ϱ N).unitaryGroupEquiv (splitInclusion ϱ N h) =
      gradedInclusion X (2 * ϱ + 1) N h := by
  apply Subtype.ext; apply Units.ext
  rw [Matrix.Grading.coe_unitaryGroupEquiv, splitGramGrading_indexEquiv, Equiv.symm_symm,
    coe_splitInclusion, coe_gradedInclusion]
  let H : Matrix X X R := h
  let e₁ : SplitIndex ϱ (X ⊕ Unit) ≃ X ⊕ ((Unit ⊕ Fin ϱ) ⊕ Fin ϱ) :=
    (Equiv.sumComm (Fin ϱ) ((X ⊕ Unit) ⊕ Fin ϱ)).trans
      (((Equiv.sumAssoc X Unit (Fin ϱ)).sumCongr (Equiv.refl (Fin ϱ))).trans
        (Equiv.sumAssoc X (Unit ⊕ Fin ϱ) (Fin ϱ)))
  have he₁_symm : (e₁.symm : _ → _) =
      (Sum.swap ∘ Sum.map (Equiv.sumAssoc X Unit (Fin ϱ)).symm id) ∘
        (Equiv.sumAssoc X (Unit ⊕ Fin ϱ) (Fin ϱ)).symm := by
    ext (x | (u | a) | a) <;> simp [e₁]
  have hM : (fromBlocks (1 : Matrix (Fin ϱ) (Fin ϱ) R) 0 0
      (fromBlocks (fromBlocks H 0 0 (1 : Matrix Unit Unit R)) 0 0 1)).submatrix e₁.symm e₁.symm =
      fromBlocks H 0 0 1 := by
    rw [he₁_symm, ← Matrix.submatrix_submatrix, ← Matrix.submatrix_submatrix,
      Matrix.fromBlocks_submatrix_sum_swap_sum_swap, Matrix.fromBlocks_submatrix_sumMap,
      Matrix.submatrix_id_id]
    have hinner := Matrix.fromBlocks_fromBlocks_submatrix_sumAssoc_symm H 0 0
      (1 : Matrix Unit Unit R) 0 0 0 0 (1 : Matrix (Fin ϱ) (Fin ϱ) R)
    simp only [Matrix.fromRows_zero, Matrix.fromCols_zero, Matrix.fromBlocks_one] at hinner
    simpa only [hinner, Matrix.submatrix_zero, Pi.zero_apply, Matrix.fromRows_zero,
      Matrix.fromCols_zero, Matrix.fromBlocks_one] using
      Matrix.fromBlocks_fromBlocks_submatrix_sumAssoc_symm H 0 0
        (1 : Matrix (Unit ⊕ Fin ϱ) (Unit ⊕ Fin ϱ) R) 0 0 0 0 (1 : Matrix (Fin ϱ) (Fin ϱ) R)
  let e₂ : X ⊕ Fin (2 * ϱ + 1) ≃ X ⊕ ((Unit ⊕ Fin ϱ) ⊕ Fin ϱ) := (gradedSplitEquiv X ϱ).trans e₁
  have he₂_inl (x : X) : e₂ (.inl x) = .inl x := by simp [e₂, e₁, gradedSplitEquiv_inl]
  rw [show fromBlocks (1 : Matrix (Fin ϱ) (Fin ϱ) R) 0 0
      (fromBlocks (fromBlocks H 0 0 (1 : Matrix Unit Unit R)) 0 0 1) =
      (fromBlocks H 0 0 1).submatrix e₁ e₁ by
    rw [← hM, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id],
    Matrix.submatrix_submatrix,
    show e₁ ∘ gradedSplitEquiv X ϱ = Sum.map id (e₂.sumRestrictRight he₂_inl) from
      e₂.coe_eq_sumMap_sumRestrictRight he₂_inl,
    Matrix.fromBlocks_submatrix_sumMap]
  simp [H, Matrix.submatrix_one_equiv]

/-- The embedding of `U(X)` as the `X`-block is injective. -/
theorem gradedInclusion_injective : Function.Injective (gradedInclusion X s N) := fun a b h ↦
  Subtype.ext <| by
    simpa using congrArg (fun g : unitaryGroupOf (gradedGram X s N) ↦
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R).toBlocks₁₁) h

/-- The image of `U(X)` lies in the Bessel group. The high `simp` priority takes precedence over
the entrywise expansion `mem_gradedBesselGroup_iff`. -/
@[simp high]
theorem gradedInclusion_mem_gradedBesselGroup (a : unitaryGroup X R) :
    gradedInclusion X s N a ∈ gradedBesselGroup X s N :=
  mem_gradedBesselGroup_iff.mpr fun i b _ _ ↦ by rcases i with x | c <;> simp [Matrix.one_apply]

variable (X s N) in
/-- The embedding of `U(X)` into the Bessel group as the `X`-block. -/
def gradedBesselInclusion : unitaryGroup X R →* gradedBesselGroup X s N :=
  (gradedInclusion X s N).codRestrict _ gradedInclusion_mem_gradedBesselGroup

@[simp]
theorem coe_gradedBesselInclusion (a : unitaryGroup X R) :
    (gradedBesselInclusion X s N a : unitaryGroupOf (gradedGram X s N)) =
      gradedInclusion X s N a :=
  (rfl)

/-- The unipotent group of the grades meets the image of `U(X)` only in `1`. The high `simp`
priority takes precedence over the entrywise expansion `mem_gradedUnipotent_iff`. -/
@[simp high]
theorem gradedInclusion_mem_gradedUnipotent_iff {a : unitaryGroup X R} :
    gradedInclusion X s N a ∈ gradedUnipotent X s N ↔ a = 1 := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by rw [h, map_one]; exact one_mem _⟩
  ext x y
  simpa [Matrix.one_apply] using mem_gradedUnipotent_iff.mp h (.inl x) (.inl y) (by simp)

/-- An element of the Bessel group raises the grade by at least `0`: its entry `(i, k)` vanishes
whenever the grade of `i` is less than that of `k`. -/
theorem raisesDegree_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) :
    RaisesDegree (gradedGrade X s) 0
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) := by
  refine raisesDegree_iff.2 fun i k hik ↦ ?_
  by_contra hlt
  rw [add_zero, not_le] at hlt
  obtain y | b := k
  · obtain x | a := i
    · rw [gradedGrade_inl, gradedGrade_inl] at hlt
      omega
    · exact hik (apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hg y (by simpa using hlt))
  · rw [apply_inr_eq_one_apply_of_mem_gradedBesselGroup hg hlt.le,
      one_apply_ne (fun h ↦ by rw [h] at hlt; omega)] at hik
    exact hik rfl

/-- **Isometries in the Bessel group of a grading do not lower the grade**: if an isometry `γ` of
`J`, read in the coordinates of a grading of `J`, lies in the Bessel group, its entry `(i, k)`
vanishes whenever the grade of `i` is less than that of `k`. -/
theorem _root_.Matrix.Grading.raisesDegree_grade_of_mem_gradedBesselGroup {ι : Type*} [Fintype ι]
    [DecidableEq ι] {J : Matrix ι ι R} {c : R} (Y : J.Grading X s N c) {γ : unitaryGroupOf J}
    (hγ : Y.unitaryGroupEquiv γ ∈ gradedBesselGroup X s N) :
    RaisesDegree Y.grade 0 ((γ : GL ι R) : Matrix ι ι R) := by
  have h := (raisesDegree_of_mem_gradedBesselGroup hγ).submatrix Y.indexEquiv
  rwa [Grading.coe_unitaryGroupEquiv, submatrix_submatrix, Equiv.symm_comp_self,
    submatrix_id_id, ← Grading.grade_def] at h

/-- The image of `U(X)` raises the grade by at least `0`: it is block diagonal for the
grades. -/
theorem raisesDegree_coe_gradedInclusion (a : unitaryGroup X R) :
    RaisesDegree (gradedGrade X s) 0
      ((gradedInclusion X s N a : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) := by
  rw [coe_gradedInclusion, raisesDegree_iff]
  rintro (x | b) (y | c) h
  · simp
  · simp at h
  · simp at h
  · obtain rfl : b = c := by_contra fun hbc ↦ h (by simp [one_apply_ne hbc])
    simp

/-- Conjugation by the image of `U(X)` preserves each term of the degree filtration. -/
theorem gradedInclusion_mul_mul_inv_mem_gradedUnipotentFiltration {d : ℤ} (a : unitaryGroup X R)
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedUnipotentFiltration X s N d) :
    gradedInclusion X s N a * g * (gradedInclusion X s N a)⁻¹ ∈
      gradedUnipotentFiltration X s N d :=
  mul_mul_inv_mem_gradedUnipotentFiltration (raisesDegree_coe_gradedInclusion a) hg

variable (X s N) in
/-- The **projection of the Bessel group onto `U(X)`**, `g ↦` the `X`-block of `g`. -/
def gradedBesselProj : gradedBesselGroup X s N →* unitaryGroup X R where
  toFun g := ⟨_, toBlocks₁₁_mem_unitaryGroup_of_mem_gradedBesselGroup g.property⟩
  map_one' := Subtype.ext <| by ext; simp [toBlocks₁₁, Matrix.one_apply]
  map_mul' g h := Subtype.ext <| toBlocks₁₁_mul_of_mem_gradedBesselGroup g.property h.property

@[simp]
theorem coe_gradedBesselProj (g : gradedBesselGroup X s N) :
    (gradedBesselProj X s N g : Matrix X X R) =
      (((g : unitaryGroupOf (gradedGram X s N)) : GL (X ⊕ Fin s) R) :
        Matrix (X ⊕ Fin s) (X ⊕ Fin s) R).toBlocks₁₁ :=
  (rfl)

/-- The projection of the Bessel group onto `U(X)` is the identity on `U(X)`. -/
@[simp]
theorem gradedBesselProj_gradedBesselInclusion (a : unitaryGroup X R) :
    gradedBesselProj X s N (gradedBesselInclusion X s N a) = a :=
  Subtype.ext <| by simp

/-- The projection retracts the embedding of `U(X)` into the Bessel group. -/
@[simp]
theorem gradedBesselProj_comp_gradedBesselInclusion :
    (gradedBesselProj X s N).comp (gradedBesselInclusion X s N) = MonoidHom.id _ := by
  ext a : 1
  exact gradedBesselProj_gradedBesselInclusion a

/-- The projection of the Bessel group onto `U(X)` is surjective. -/
theorem gradedBesselProj_surjective : Function.Surjective (gradedBesselProj X s N) :=
  fun a ↦ ⟨gradedBesselInclusion X s N a, gradedBesselProj_gradedBesselInclusion a⟩

/-- The projection of the Bessel group onto `U(X)` is trivial on the unipotent group of the
grades. -/
theorem gradedBesselProj_eq_one_of_mem_gradedUnipotent {g : gradedBesselGroup X s N}
    (hg : (g : unitaryGroupOf (gradedGram X s N)) ∈ gradedUnipotent X s N) :
    gradedBesselProj X s N g = 1 := Subtype.ext <| by
  ext x y
  simpa [toBlocks₁₁, Matrix.one_apply] using mem_gradedUnipotent_iff.1 hg (.inl x) (.inl y)
    (by simp)

/-- The kernel of the projection of the Bessel group onto `U(X)` is the unipotent group of the
grades, when `N` is not a zero divisor. -/
theorem ker_gradedBesselProj (hN : IsLeftRegular N) :
    (gradedBesselProj X s N).ker =
      (gradedUnipotent X s N).subgroupOf (gradedBesselGroup X s N) := by
  ext ⟨g, hg⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  refine ⟨fun h ↦ mem_gradedUnipotent_iff.2 ?_, gradedBesselProj_eq_one_of_mem_gradedUnipotent⟩
  · have h' := congrArg (fun a : unitaryGroup X R ↦ (a : Matrix X X R)) h
    simp only [coe_gradedBesselProj, OneMemClass.coe_one] at h'
    rintro i (y | c) hij
    · rcases i with x | b
      · simpa [toBlocks₁₁, Matrix.one_apply] using congrFun (congrFun h' x) y
      · rw [apply_inr_inl_eq_zero_of_mem_gradedBesselGroup_of_isLeftRegular hN hg y
          (by simpa using hij), one_apply_ne (by simp)]
    · rcases i with x | b
      · exact mem_gradedBesselGroup_iff.mp hg _ _ (by simpa using hij) hij
      · exact apply_inr_inr_eq_one_apply_of_mem_gradedBesselGroup hg hij

/-- An element `g` of the Bessel group times the inverse of the image of its projection onto
`U(X)` lies in the unipotent group of the grades. -/
theorem mul_inv_gradedInclusion_mem_gradedUnipotent (hN : IsLeftRegular N)
    (g : gradedBesselGroup X s N) :
    (g : unitaryGroupOf (gradedGram X s N)) *
      (gradedInclusion X s N (gradedBesselProj X s N g))⁻¹ ∈ gradedUnipotent X s N := by
  set a := gradedBesselInclusion X s N (gradedBesselProj X s N g)
  have hker : g * a⁻¹ ∈ (gradedBesselProj X s N).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, gradedBesselProj_gradedBesselInclusion,
      mul_inv_cancel]
  rw [ker_gradedBesselProj hN, Subgroup.mem_subgroupOf] at hker
  simpa [a] using hker

/-- Every element of the Bessel group is `u * a` with `u` in the unipotent group of the grades and
`a` in the image of `U(X)`, when `N` is not a zero divisor. -/
theorem exists_mem_gradedUnipotent_mul_gradedInclusion (hN : IsLeftRegular N)
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) :
    ∃ u ∈ gradedUnipotent X s N, ∃ a, g = u * gradedInclusion X s N a :=
  ⟨_, mul_inv_gradedInclusion_mem_gradedUnipotent hN ⟨g, hg⟩, gradedBesselProj X s N ⟨g, hg⟩,
    (inv_mul_cancel_right _ _).symm⟩

/-- The projection of the Bessel group onto `U(X)` is continuous, for any topology on `R`. -/
theorem continuous_gradedBesselProj [TopologicalSpace R] :
    Continuous (gradedBesselProj X s N) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun g : gradedBesselGroup X s N ↦
      (((g : unitaryGroupOf (gradedGram X s N)) : GL (X ⊕ Fin s) R) :
        Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :=
    Units.continuous_val.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  exact h.matrix_submatrix Sum.inl Sum.inl

/-- An element of the Bessel group changes the column of the `i`-th frame index only in the rows
of earlier frame indices: every other entry of `g - 1` in that column vanishes. A row of grade at
most that of the column is fixed by the definition of the group, and a string row of larger grade
is an earlier frame index. -/
theorem gradedBesselGroup.sub_one_apply_gradedBesselFrameIndex_eq_zero
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N)
    {i : Fin ((s + 1) / 2)} {a : X ⊕ Fin s}
    (ha : a ∉ (Finset.Iio i).map (gradedBesselFrameIndex X s)) :
    (((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) - 1) a
      (gradedBesselFrameIndex X s i) = 0 := by
  rw [Matrix.sub_apply, sub_eq_zero, gradedBesselFrameIndex_apply]
  have hi : 0 ≤ gradedGrade X s (.inr (i.castLE (by omega))) := by
    rw [← gradedBesselFrameIndex_apply, gradedGrade_gradedBesselFrameIndex]
    have := i.isLt
    omega
  refine mem_gradedBesselGroup_iff.mp hg _ _ hi ?_
  rcases a with a | b
  · simpa only [gradedGrade_inl] using hi
  · by_contra! hlt
    have hbi : b.val < i.val := by
      simp only [gradedGrade_inr, Fin.val_castLE] at hlt
      omega
    exact ha (Finset.mem_map.mpr ⟨⟨b, hbi.trans i.isLt⟩, Finset.mem_Iio.mpr hbi, by simp⟩)

end TauCeti

/-! ### Reduction of the Bessel group -/

namespace RingHom

open TauCeti

variable {R S X : Type*} [CommRing R] [StarRing R] [CommRing S]
  [Fintype X] [DecidableEq X] {s : ℕ} {N : R}

/-- The reduced unipotent group has identity `X`-block, so its intersection with the
reduced image of the embedded unitary group on `X` is trivial. -/
private theorem disjoint_map_gradedUnipotent_range_gradedInclusion (f : R →+* S) :
    let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
    Disjoint ((gradedUnipotent X s N).map red) (red.comp (gradedInclusion X s N)).range := by
  dsimp only
  refine Subgroup.disjoint_def.mpr ?_
  intro g hg hg'
  obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.mp hg
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hg'
  have hblock (i j : X) : f ((a : Matrix X X R) i j) = (1 : Matrix X X S) i j := by
    have he := congrArg (fun g : GL (X ⊕ Fin s) S ↦
      (g : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S) (.inl i) (.inl j)) hue
    have huij := mem_gradedUnipotent_iff.mp hu (.inl i) (.inl j) (by simp)
    simpa [GeneralLinearGroup.val_map_apply, huij, Matrix.one_apply] using he.symm
  apply GeneralLinearGroup.ext
  rintro (i | i) (j | j) <;>
    simp [Matrix.one_apply, hblock]


/-- Multiplication gives a bijection from the unipotent and smaller-unitary images to
the image of the graded Bessel group. This is a bijection of sets, not a direct product
of groups. The source parameter `N` must be left-regular, but `f N` need not be. -/
theorem bijOn_mul_map_gradedBesselGroup (f : R →+* S) (hN : IsLeftRegular N) :
    let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
    Set.BijOn (fun gh : GL (X ⊕ Fin s) S × GL (X ⊕ Fin s) S ↦ gh.1 * gh.2)
      (((gradedUnipotent X s N).map red : Set _) ×ˢ (red.comp (gradedInclusion X s N)).range)
      ((gradedBesselGroup X s N).map red) := by
  let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
  let U := (gradedUnipotent X s N).map red
  let H := (red.comp (gradedInclusion X s N)).range
  let B := (gradedBesselGroup X s N).map red
  have hU : U ≤ B := Subgroup.map_mono gradedUnipotent_le_gradedBesselGroup
  have hH : H ≤ B := by
    intro g hg
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hg
    exact Subgroup.mem_map.mpr ⟨_, gradedInclusion_mem_gradedBesselGroup a, rfl⟩
  refine ⟨fun _ hg ↦ B.mul_mem (hU hg.1) (hH hg.2), ?_, ?_⟩
  · have hdis : Disjoint U H := disjoint_map_gradedUnipotent_range_gradedInclusion f
    apply Set.injOn_iff_injective.mpr
    let e := Equiv.Set.prod (U : Set (GL (X ⊕ Fin s) S)) (H : Set (GL (X ⊕ Fin s) S))
    exact (Subgroup.mul_injective_of_disjoint hdis).comp e.injective
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨u, hu, a, rfl⟩ := exists_mem_gradedUnipotent_mul_gradedInclusion hN hr
    exact ⟨(red u, red (gradedInclusion X s N a)),
      ⟨Subgroup.mem_map.mpr ⟨u, hu, rfl⟩, MonoidHom.mem_range.mpr ⟨a, rfl⟩⟩,
      (map_mul red _ _).symm⟩

/-- A matrix belongs to the image of the graded Bessel group exactly when it is a product of a
reduced unipotent matrix and a reduced embedded unitary matrix, provided `N` is left-regular. -/
theorem mem_map_gradedBesselGroup_iff (f : R →+* S) (hN : IsLeftRegular N)
    {g : GL (X ⊕ Fin s) S} :
    let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
    g ∈ (gradedBesselGroup X s N).map red ↔
      ∃ u ∈ (gradedUnipotent X s N).map red,
        ∃ a ∈ (red.comp (gradedInclusion X s N)).range, u * a = g := by
  dsimp only
  have hbij := f.bijOn_mul_map_gradedBesselGroup (X := X) (s := s) hN
  constructor
  · intro hg
    obtain ⟨⟨u, a⟩, ⟨hu, ha⟩, h⟩ := hbij.surjOn hg
    exact ⟨u, hu, a, ha, h⟩
  · rintro ⟨u, hu, a, ha, rfl⟩
    exact hbij.mapsTo (x := (u, a)) ⟨hu, ha⟩

/-- The `Nat.card` of the reduced Bessel group is the product of the `Nat.card`s of the reduced
unipotent group and the reduced image of the smaller unitary group. For finite images this is
an order formula; `Nat.card` is zero for an infinite group. -/
theorem card_map_gradedBesselGroup (f : R →+* S) (hN : IsLeftRegular N) :
    let red := (GeneralLinearGroup.map f).comp (unitaryGroupOf (gradedGram X s N)).subtype
    Nat.card ((gradedBesselGroup X s N).map red) =
      Nat.card ((gradedUnipotent X s N).map red) *
        Nat.card (red.comp (gradedInclusion X s N)).range := by
  dsimp only
  rw [← Nat.card_prod]
  exact Nat.card_congr ((Equiv.Set.prod _ _).symm.trans
    (bijOn_mul_map_gradedBesselGroup (X := X) (s := s) f hN).equiv).symm

end RingHom

namespace TauCeti

section DualRealization

section Ring

variable {R X : Type*} [Ring R] [StarRing R] [Fintype X] [DecidableEq X]

private theorem dualCols_eq_besselDualCols {ϱ : ℕ} {N : R} (hN : IsLeftRegular N)
    (z : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N))
    {W : Matrix (X ⊕ Fin (2 * ϱ + 1)) (Fin ϱ) R}
    (hVJW : ((z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val.submatrix id
        (fun a : Fin ϱ ↦ .inr ⟨a, by omega⟩))ᴴ * gradedGram X (2 * ϱ + 1) N * W = 1)
    (hZJW : ((z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val.submatrix id
        (fun _ : Unit ↦ .inr ⟨ϱ, by omega⟩))ᴴ * gradedGram X (2 * ϱ + 1) N * W = 0) :
    let C := ((z : GL (X ⊕ Fin (2 * ϱ + 1)) R).val * W).submatrix
      (gradedSplitEquiv X ϱ).symm id
    C = Matrix.besselDualCols (Matrix.of fun a b ↦ C (.inl a) b)
      (Matrix.of fun x b ↦ C (.inr (.inl (.inl x))) b) := by
  intro C
  let J := gradedGram X (2 * ϱ + 1) N
  let A := (z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val
  have hJzW : J * ((z : GL (X ⊕ Fin (2 * ϱ + 1)) R).val * W) = Aᴴ * J * W := by
    have hzA : J * (z : GL (X ⊕ Fin (2 * ϱ + 1)) R).val = Aᴴ * J := by
      simpa only [A, J, Matrix.star_eq_conjTranspose, Subgroup.coe_inv, inv_inv] using
        Matrix.mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf (inv_mem z.property)
    rw [← Matrix.mul_assoc, hzA]
  ext (a | (x | ⟨⟩) | a) b
  · simp [Matrix.besselDualCols_def]
  · simp [Matrix.besselDualCols_def]
  · have h1 := congrFun (congrFun hJzW (.inr ⟨ϱ, by omega⟩)) b
    rw [gradedGram_mul_apply_inr, gradedGram_inr_inr, Fin.rev_mid] at h1
    simp only [↓reduceIte] at h1
    have hrhs : (Aᴴ * J * W) (.inr ⟨ϱ, by omega⟩) b = 0 := by
      rw [Matrix.conjTranspose_submatrix_id_mul_mul] at hZJW
      exact (Matrix.submatrix_apply ..).symm.trans (congrFun (congrFun hZJW ()) b)
    rw [hrhs, neg_mul, neg_eq_zero] at h1
    have h0 := hN (h1.trans (mul_zero N).symm)
    simpa [C, Matrix.besselDualCols_def, gradedSplitEquiv_symm_inr_inl_inr] using h0
  · have h1 := congrFun (congrFun hJzW (.inr ⟨a, by omega⟩)) b
    have hrev : (⟨a, by omega⟩ : Fin (2 * ϱ + 1)).rev = ⟨2 * ϱ - a, by omega⟩ := by
      ext; simp [Fin.val_rev]
    have hne : (⟨a, by omega⟩ : Fin (2 * ϱ + 1)) ≠ ⟨2 * ϱ - a, by omega⟩ := by
      simp only [ne_eq, Fin.ext_iff]; omega
    rw [gradedGram_mul_apply_inr, gradedGram_inr_inr, hrev] at h1
    simp only [↓reduceIte, hne, one_mul] at h1
    have hrhs : (Aᴴ * J * W) (.inr ⟨a, by omega⟩) b = (1 : Matrix (Fin ϱ) (Fin ϱ) R) a b := by
      rw [Matrix.conjTranspose_submatrix_id_mul_mul] at hVJW
      exact (Matrix.submatrix_apply ..).symm.trans (congrFun (congrFun hVJW a) b)
    simpa [C, Matrix.besselDualCols_def, gradedSplitEquiv_symm_inr_inr] using h1.trans hrhs

private theorem dualCols_eichler_cond {ϱ : ℕ} {N : R}
    (z : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N))
    {W : Matrix (X ⊕ Fin (2 * ϱ + 1)) (Fin ϱ) R}
    {α : Matrix (Fin ϱ) (Fin ϱ) R} {β : Matrix X (Fin ϱ) R}
    (hC_eq : ((z : GL (X ⊕ Fin (2 * ϱ + 1)) R).val * W).submatrix
      (gradedSplitEquiv X ϱ).symm id = Matrix.besselDualCols α β)
    (hWJW : Wᴴ * gradedGram X (2 * ϱ + 1) N * W = 0) :
    (-α) + (-α)ᴴ = (-β)ᴴ * (-β) := by
  let Z := (z : GL (X ⊕ Fin (2 * ϱ + 1)) R).val
  have hC_iso : (Matrix.besselDualCols α β)ᴴ * splitGram ϱ (middleGram (κ := X) N) *
      Matrix.besselDualCols α β = 0 := by
    have hS := (reindex_gradedGram (X := X) ϱ N).symm
    rw [← hC_eq, hS, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
      Matrix.conjTranspose_mul]
    have hzJ : Zᴴ * gradedGram X (2 * ϱ + 1) N * Z = gradedGram X (2 * ϱ + 1) N := by
      simpa [Z, Matrix.star_eq_conjTranspose] using mem_unitaryGroupOf_iff.mp z.property
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, ← Matrix.mul_assoc _ Z,
      hzJ, ← Matrix.mul_assoc, hWJW]
  rw [Matrix.conjTranspose_besselDualCols_mul_splitGram_mul_besselDualCols] at hC_iso
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, ← neg_add, eq_neg_of_add_eq_zero_left hC_iso, neg_neg]

end Ring

variable {R X : Type*} [CommRing R] [StarRing R] [Fintype X] [DecidableEq X]

/-- Reindexing `besselEichlerU0` along `splitGramGrading X ϱ N` yields `besselEichler`
reindexed by `gradedSplitEquiv X ϱ`. -/
theorem coe_splitGramGrading_unitaryGroupEquiv_besselEichlerU0 {ϱ : ℕ} {N : R}
    {ω : Matrix X (Fin ϱ) R} {μ : Matrix (Fin ϱ) (Fin ϱ) R} (h : μ + μᴴ = ωᴴ * ω) :
    (((splitGramGrading X ϱ N).unitaryGroupEquiv (besselEichlerU0 N h) :
      GL (X ⊕ Fin (2 * ϱ + 1)) R) : Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) R) =
      Matrix.reindex (gradedSplitEquiv X ϱ).symm (gradedSplitEquiv X ϱ).symm
        (Matrix.besselEichler ω μ) := by
  rw [Matrix.Grading.coe_unitaryGroupEquiv, splitGramGrading_indexEquiv, coe_besselEichlerU0,
    Matrix.reindex_apply]

/-- For a left-regular `N`, an isotropic `ϱ`-tuple of columns `W` that is `gradedGram`-dual to the
first `ϱ` frame columns of `z⁻¹` and orthogonal to its middle column is realized as the dual
columns of `(q⁻¹ * z)⁻¹` for a unipotent element `q ∈ gradedUnipotent X (2 * ϱ + 1) N` fixing the
frame columns of `z⁻¹`. -/
theorem exists_gradedUnipotent_fixing_frame_dual_eq {ϱ : ℕ} {N : R} (hN : IsLeftRegular N)
    (z : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N))
    {W : Matrix (X ⊕ Fin (2 * ϱ + 1)) (Fin ϱ) R}
    (hVJW : ((z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val.submatrix id
        (fun a : Fin ϱ ↦ .inr ⟨a, by omega⟩))ᴴ * gradedGram X (2 * ϱ + 1) N * W = 1)
    (hZJW : ((z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val.submatrix id
        (fun _ : Unit ↦ .inr ⟨ϱ, by omega⟩))ᴴ * gradedGram X (2 * ϱ + 1) N * W = 0)
    (hWJW : Wᴴ * gradedGram X (2 * ϱ + 1) N * W = 0) :
    ∃ q : gradedUnipotent X (2 * ϱ + 1) N,
      (∀ a : Fin (2 * ϱ + 1), (a : ℕ) ≤ ϱ →
        ((q.val⁻¹ * z)⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val.col (.inr a) =
          (z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val.col (.inr a)) ∧
      (∀ b : Fin ϱ,
        ((q.val⁻¹ * z)⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val.col
          (.inr ⟨2 * ϱ - b, by omega⟩) = W.col b) := by
  let e := gradedSplitEquiv X ϱ
  let Z := (z : GL (X ⊕ Fin (2 * ϱ + 1)) R).val
  let Zinv := (z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val
  let C := (Z * W).submatrix e.symm id
  let α : Matrix (Fin ϱ) (Fin ϱ) R := Matrix.of fun a b ↦ C (.inl a) b
  let β : Matrix X (Fin ϱ) R := Matrix.of fun x b ↦ C (.inr (.inl (.inl x))) b
  have hC_eq : C = Matrix.besselDualCols α β := dualCols_eq_besselDualCols hN z hVJW hZJW
  let q₀ := besselEichlerU0 N (dualCols_eichler_cond z hC_eq hWJW)
  let q : gradedUnipotent X (2 * ϱ + 1) N :=
    ⟨(splitGramGrading X ϱ N).unitaryGroupEquiv q₀.val,
      splitGramGrading_unitaryGroupEquiv_mem_gradedUnipotent_iff.mpr
        ((mem_besselU0 ϱ _).mp q₀.property).1⟩
  let Q := (q.val : GL (X ⊕ Fin (2 * ϱ + 1)) R).val
  have hinv_eq : ((q.val⁻¹ * z)⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) R).val = Zinv * Q := by
    have : (q.val⁻¹ * z)⁻¹ = z⁻¹ * q.val := by group
    simpa only [Q, Zinv, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul] using
      congrArg (fun g : unitaryGroupOf (gradedGram X (2 * ϱ + 1) N) ↦
        (g : GL (X ⊕ Fin (2 * ϱ + 1)) R).val) this
  have hq_entry (k l : X ⊕ Fin (2 * ϱ + 1)) :
      Q k l = Matrix.besselEichler (-β) (-α) (e k) (e l) := by
    have hQ : Q = Matrix.reindex e.symm e.symm (Matrix.besselEichler (-β) (-α)) :=
      coe_splitGramGrading_unitaryGroupEquiv_besselEichlerU0 _
    rw [hQ, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  refine ⟨q, fun a ha ↦ ?_, fun b ↦ ?_⟩
  · have hq_col (k : X ⊕ Fin (2 * ϱ + 1)) :
        Q k (.inr a) = (1 : Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) R) k (.inr a) := by
      have hfr : e (.inr a) = besselFrame ⟨a, by omega⟩ :=
        gradedSplitEquiv_inr_eq_besselFrame ha
      rw [hq_entry, hfr, Matrix.besselEichler_apply_besselFrame, ← hfr]
      simp only [Matrix.one_apply, e.injective.eq_iff]
    rw [hinv_eq]; ext k
    rw [Matrix.col_apply, Matrix.col_apply, Matrix.mul_apply]
    simp_rw [hq_col]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  · have hqC (l : X ⊕ Fin (2 * ϱ + 1)) : Q l (.inr ⟨2 * ϱ - b, by omega⟩) = (Z * W) l b := by
      rw [hq_entry, ← gradedSplitEquiv_symm_inr_inr (X := X) ϱ b, Equiv.apply_symm_apply,
        Matrix.besselEichler_apply_eStar, neg_neg, neg_neg, ← hC_eq]
      simp [C, e]
    rw [hinv_eq]; ext k
    have hZinvZ : Zinv * Z = 1 := Units.inv_mul (z : GL (X ⊕ Fin (2 * ϱ + 1)) R)
    rw [Matrix.col_apply, Matrix.col_apply, Matrix.mul_apply]
    simp_rw [hqC]
    rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hZinvZ, Matrix.one_mul]

end DualRealization

end TauCeti
