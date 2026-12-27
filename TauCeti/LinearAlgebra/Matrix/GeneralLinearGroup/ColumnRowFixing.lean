/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Affine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Opposite
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.Data.Matrix.Mul
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# Van der Kallen's subgroups: general linear groups fixing standard columns and rows

For sets `P` and `Q` of indices, the subgroup `columnRowFixingSubgroup R P Q` is van der Kallen's
group `G^(P,Q)` of the invertible matrices `g` in `GL ι R` that fix the standard basis columns
`e_j`, `j ∈ P`, and the standard basis rows `e_i*`, `i ∈ Q`: `g e_j = e_j` and `e_i* g = e_i*`.
Equivalently, the `j`-th column of `g` is that of the identity matrix for `j ∈ P`, and the `i`-th
row of `g` is that of the identity matrix for `i ∈ Q`. These are the groups through which van der
Kallen proves homology stability for the general linear groups: each `G^(P,Q)` acts on a complex of
unimodular frames, the stabiliser of a standard frame is again a group of the same family, and the
spectral sequences of these actions carry an induction over the whole family.

`G^(∅,∅)` is all of `GL ι R`. Fixing additional coordinates gives smaller subgroups; in particular,
fixing the same set `P ∪ Q` on both sides gives the square subgroup obtained by imposing the fewest
additional row and column conditions, and the square group `G^(T,T)` is the general linear group of
the coordinates outside `T`. This file proves:

* membership in `G^(P,Q)` entrywise and in terms of the standard basis vectors;
* conjugation by a matrix with no entries in the rows outside `P` and the columns in `P`, such as
  `diag(g, 1)` with `g` on `P`, preserves `G^(P,∅)`;
* the stabiliser in `GL ι R` of the standard frame `(e_(f a))_a`, an `ι × k` matrix acted on by
  left multiplication, is `G^(range f, ∅)`, and its stabiliser inside `G^(P,Q)` is
  `G^(P ∪ range f, Q)`: adding the columns `e_(f a)` to `P` intersects `G^(P,Q)` with the
  stabiliser in `GL ι R`;
* more generally, for a group acting on columns through `φ : G →* GL ι R`, the elements fixing the
  columns of an arbitrary matrix `u` form a subgroup, over a commutative ring the preimage of the
  stabiliser of `u`; for `φ = id` and a standard frame `u = (e_(f a))_a` it is `G^(range f, ∅)`;
* the inverse transpose `g ↦ (g⁻¹)ᵀ` exchanges `G^(P,Q)` and `G^(Q,P)`, which exchanges the
  frames of columns with the frames of rows;
* the stabilization `g ↦ diag(g, 1)` from `GL_m` to `GL_k` pulls `G_k^(P,Q)` back to the group of
  the same indices in `GL_m`, and so restricts to injective homomorphisms between them;
* for a splitting `ι ≃ a ⊕ b`, the group fixing the rows and columns of `b` is isomorphic to
  `GL a R`; in particular `G^(T,T) ≃* GL Tᶜ R`, through the block diagonal matrices `diag(1, g)`.

## Main definitions

* `TauCeti.columnRowFixingSubgroup`: the group `G^(P,Q)`.
* `TauCeti.columnsFixingSubgroup φ u`: the elements of a group, acting on columns through `φ`, which
  fix the columns of `u`.
* `TauCeti.columnRowFixingSubgroupSquareEquiv`: for `e : ι ≃ a ⊕ b`, the isomorphism of `GL a R`
  with the group fixing the rows and columns of `b`.
* `TauCeti.columnRowFixingSubgroupEquiv`: the isomorphism `G^(T,T) ≃* GL Tᶜ R`.
* `TauCeti.columnRowFixingBlock`: the block of the coordinates outside `P ∪ Q`, a homomorphism
  `G^(P,Q) →* GL (P ∪ Q)ᶜ R` which is an isomorphism on `G^(P ∪ Q,P ∪ Q)`.
* `Function.Embedding.extendGLEquivColumnRowFixingSubgroup`: extension by the identity along an
  embedding with range `Tᶜ`, as an isomorphism with `G^(T,T)`.
* `TauCeti.columnRowFixingSubgroupMulOppositeEquiv`: the inverse transpose, as an isomorphism
  between `G^(P,Q)` over `R` and `G^(Q,P)` over `Rᵐᵒᵖ`.
* `TauCeti.stabilizeVanDerKallen`: the upper inclusion `G_m^(P,Q) →* G_k^(P,Q)` along
  `TauCeti.stabilizeGL`, for `m ≤ k`, where the indices of `G_m` are those of `G_k` below `m`.
* `TauCeti.columnRowFixingStabilization`: the upper inclusion `G_m^(P,Q) →* G_k^(P,Q)` for
  `P, Q` sets of indices of `G_m`, with their images as the indices of `G_k`.

## Main results

* `TauCeti.coe_mul_apply_of_mem_columnRowFixingSubgroup`,
  `TauCeti.mul_coe_apply_of_mem_columnRowFixingSubgroup`: multiplication by an element of `G^(P,Q)`
  on the left leaves the rows in `Q`, and on the right the columns in `P`, unchanged.
* `TauCeti.mem_columnRowFixingSubgroup_iff`, `TauCeti.mem_columnRowFixingSubgroup_iff_mulVec`:
  membership in terms of the entries and of the standard basis vectors.
* `TauCeti.exists_isUnit_apply_of_mem_columnRowFixingSubgroup`: over a local ring, the
  columns of an element of `G^(P,Q)` outside `P` have unit entries in rows outside `P`.
* `TauCeti.inv_mul_mul_mem_columnRowFixingSubgroup`: conjugation by a matrix whose entries in the
  rows outside `P` and the columns in `P` vanish, such as `diag(g, 1)` with `g` on `P`, preserves
  `G^(P,∅)`.
* `TauCeti.stabilizer_standardColumns`: the stabiliser in `G^(P,Q)` of a standard frame.
* `TauCeti.stabilizer_submatrix_one`: the stabiliser in `GL ι R` of a standard frame.
* `TauCeti.columnsFixingSubgroup_submatrix_one`: the matrices fixing the columns of a standard frame
  `(e_(f a))_a` form `G^(range f, ∅)`.
* `TauCeti.columnsFixingSubgroup_eq_comap_stabilizer`: over a commutative ring, the elements fixing
  the columns of `u` are the preimage of the stabiliser of `u`.
* `TauCeti.columnRowFixingSubgroup_union_range`: `G^(P ∪ range f, Q)` is the intersection of
  `G^(P,Q)` with the stabiliser in `GL ι R` of the standard frame `(e_(f a))_a`.
* `TauCeti.stabilizer_single_one`: the stabiliser in `GL ι R` of a standard basis vector `e_k` is
  `G^({k},∅)`.
* `TauCeti.index_columnRowFixingSubgroup_singleton_empty`,
  `TauCeti.index_columnRowFixingSubgroup_empty_singleton`: over a division ring with `q` elements
  the group fixing one standard column, and over a field the group fixing one standard row, have
  index `q ^ n - 1`.
* `TauCeti.oneSubVecMulVecGL_mem_columnRowFixingSubgroup`: the rank-one perturbations `1 - u v` of
  the identity which lie in `G^(P,Q)`.
* `TauCeti.abelianizationMap_columnRowFixingSubgroup_insert_surjective`: with two free coordinates,
  `G^(P ∪ {a},Q) → G^(P,Q)` for `a ∈ Q` is onto on abelianizations.
* `TauCeti.map_inverseTranspose_columnRowFixingSubgroup`: the inverse transpose maps `G^(P,Q)`
  onto `G^(Q,P)`.
* `TauCeti.comap_stabilizeGL_columnRowFixingSubgroup`: the preimage of `G_k^(P,Q)` under the
  stabilization from `GL_m`.
* `TauCeti.range_blockComplGL`: the block diagonal matrices `diag(1, g)` form `G^(T,T)`, and
  `Function.Embedding.range_extendGL`: so do the extensions by the identity along an embedding with
  range `Tᶜ`.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980),
  269–295, §3.2 (the groups `G_n(P,Q)`) and Examples 3.5 (their actions on frames and the
  stabilisers of standard frames).

## Attribution

The conjugation lemma `TauCeti.inv_mul_mul_mem_columnRowFixingSubgroup` is adapted from
`New.firstBlockHom_conj_mem_descentResidueLevel` in `src/New/UpperBound/Objects/AuxiliaryPair.lean`
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
`TauCeti.index_columnRowFixingSubgroup_empty_singleton` follows the index of
`New.Data.reducedRowStabilizer` in `New.Data.relIndex_latticeStabilizer`, in
`grh/src/New/Spanning/Unfolding/FillingAdmissible.lean` of https://github.com/lsernau/grh-lean.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable (R : Type*) [Semiring R]

/-- The group `G^(P,Q)` of invertible matrices fixing the standard columns indexed by `P`
and the standard rows indexed by `Q`. -/
def columnRowFixingSubgroup (P Q : Set ι) : Subgroup (GL ι R) where
  carrier := {g | (g : Matrix ι ι R) * (1 : Matrix ι ι R).submatrix id (Subtype.val : P → ι) =
      (1 : Matrix ι ι R).submatrix id Subtype.val ∧
    (1 : Matrix ι ι R).submatrix (Subtype.val : Q → ι) id * (g : Matrix ι ι R) =
      (1 : Matrix ι ι R).submatrix Subtype.val id}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at hg hh ⊢
    exact ⟨by rw [Matrix.mul_assoc, hh.1, hg.1], by rw [← Matrix.mul_assoc, hg.2, hh.2]⟩
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    exact ⟨by simpa [← Matrix.mul_assoc] using
      congrArg (((g⁻¹ : GL ι R) : Matrix ι ι R) * ·) hg.1.symm,
      by simpa [Matrix.mul_assoc] using
        congrArg (· * ((g⁻¹ : GL ι R) : Matrix ι ι R)) hg.2.symm⟩

variable {R} {P Q P' Q' : Set ι} {g : GL ι R}

/-- On the specified columns and rows, membership requires exactly the entries of the identity
matrix. -/
theorem mem_columnRowFixingSubgroup_iff : g ∈ columnRowFixingSubgroup R P Q ↔
    (∀ j ∈ P, ∀ i, (g : Matrix ι ι R) i j = (1 : Matrix ι ι R) i j) ∧
    (∀ i ∈ Q, ∀ j, (g : Matrix ι ι R) i j = (1 : Matrix ι ι R) i j) := by
  simp only [columnRowFixingSubgroup, Subgroup.mem_mk, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_ofPred_eq]
  simp only [← @Equiv.coe_refl ι, mul_submatrix_one, one_submatrix_mul, Equiv.refl_symm]
  simp only [Equiv.coe_refl, Function.id_comp, ← Matrix.ext_iff, Matrix.submatrix_apply, id_eq]
  rw [forall_comm (α := ι) (β := P)]
  simp only [Subtype.forall]
  rfl

/-- Left multiplication by an element of `G^(P,Q)` does not change the rows indexed by `Q`. -/
theorem coe_mul_apply_of_mem_columnRowFixingSubgroup
    (hg : g ∈ columnRowFixingSubgroup R P Q) {l : Type*} (A : Matrix ι l R) {i : ι} (hi : i ∈ Q)
    (j : l) : ((g : Matrix ι ι R) * A) i j = A i j := by
  simp [Matrix.mul_apply, (mem_columnRowFixingSubgroup_iff.1 hg).2 i hi, Matrix.one_apply]

/-- Right multiplication by an element of `G^(P,Q)` does not change the columns indexed by `P`. -/
theorem mul_coe_apply_of_mem_columnRowFixingSubgroup
    (hg : g ∈ columnRowFixingSubgroup R P Q) {l : Type*} (B : Matrix l ι R) (i : l) {j : ι}
    (hj : j ∈ P) : (B * (g : Matrix ι ι R)) i j = B i j := by
  simp [Matrix.mul_apply, (mem_columnRowFixingSubgroup_iff.1 hg).1 j hj, Matrix.one_apply]

/-- Membership in `G^(P,Q)` in terms of the standard basis vectors: `g e_j = e_j` for `j ∈ P`
and `e_i* g = e_i*` for `i ∈ Q`. -/
theorem mem_columnRowFixingSubgroup_iff_mulVec :
    g ∈ columnRowFixingSubgroup R P Q ↔
      (∀ j ∈ P, (g : Matrix ι ι R) *ᵥ Pi.single j 1 = Pi.single j 1) ∧
        ∀ i ∈ Q, Pi.single i 1 ᵥ* (g : Matrix ι ι R) = Pi.single i 1 := by
  simp only [mem_columnRowFixingSubgroup_iff, mulVec_single_one, single_one_vecMul, funext_iff,
    col_apply, row_apply, Pi.single_apply, Matrix.one_apply]
  exact and_congr Iff.rfl <| forall₂_congr fun i _ ↦ forall_congr' fun j ↦ by
    simp only [@eq_comm _ j i]

/-- The stabilizer in `GL ι R` of the standard basis vector `e_k`, acting by left multiplication,
is the group `G^({k},∅)` of the invertible matrices whose column `k` is that of the identity. -/
theorem stabilizer_single_one (k : ι) :
    MulAction.stabilizer (GL ι R) (Pi.single k 1 : ι → R) = columnRowFixingSubgroup R {k} ∅ := by
  ext g
  simp [mem_columnRowFixingSubgroup_iff_mulVec, MulAction.mem_stabilizer_iff, Units.smul_def]

/-- If an invertible matrix fixes the standard columns in `P`, the entries outside
`P` of any remaining column have no common nonunit divisor. -/
theorem dvd_one_of_dvd_column {S : Type*} [CommSemiring S] {M : GL ι S}
    (hM : M ∈ columnRowFixingSubgroup S P Q) {p : ι} (hp : p ∉ P)
    {a : S} (hd : ∀ i ∉ P, a ∣ (M : Matrix ι ι S) i p) : a ∣ 1 := by
  have he : (↑(M⁻¹) : Matrix ι ι S) * (M : Matrix ι ι S) = 1 := M.inv_val
  have h := congrFun (congrFun he p) p
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i ∈ P
  · have hpi : p ≠ i := fun e ↦ hp (e.symm ▸ hi)
    have hz := (mem_columnRowFixingSubgroup_iff.mp
      ((columnRowFixingSubgroup S P Q).inv_mem hM)).1 i hi p
    rw [hz, Matrix.one_apply_ne hpi, zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right (hd i hi) _

/-- If an invertible matrix over a commutative local semiring fixes the standard columns in `P`,
then every remaining column has a unit entry outside `P`. -/
theorem exists_isUnit_apply_of_mem_columnRowFixingSubgroup {S : Type*} [CommSemiring S]
    [IsLocalRing S] {M : GL ι S} (hM : M ∈ columnRowFixingSubgroup S P Q) {p : ι} (hp : p ∉ P) :
    ∃ i ∉ P, IsUnit ((M : Matrix ι ι S) i p) := by
  obtain ⟨i, hinv, hi⟩ := M.exists_isUnit_inv_apply_and_apply p
  refine ⟨i, fun hiP ↦ ?_, hi⟩
  rw [(mem_columnRowFixingSubgroup_iff.mp ((columnRowFixingSubgroup S P Q).inv_mem hM)).1 i hiP p,
    Matrix.one_apply_ne (fun e : p = i ↦ hp (e.symm ▸ hiP))] at hinv
  exact not_isUnit_zero hinv

/-- Conjugation by a matrix whose entries in the rows outside `P` and the columns in `P` vanish
preserves the group fixing the standard columns indexed by `P`: such a matrix maps the vectors
supported on `P` to vectors supported on `P`. -/
theorem inv_mul_mul_mem_columnRowFixingSubgroup {d x : GL ι R}
    (hd : ∀ i ∉ P, ∀ j ∈ P, (d : Matrix ι ι R) i j = 0)
    (hx : x ∈ columnRowFixingSubgroup R P ∅) : d⁻¹ * x * d ∈ columnRowFixingSubgroup R P ∅ := by
  rw [mem_columnRowFixingSubgroup_iff_mulVec]
  refine ⟨fun j hj ↦ ?_, by simp⟩
  have hv : ∀ k ∉ P, ((d : Matrix ι ι R) *ᵥ Pi.single j 1) k = 0 := fun k hk ↦ by
    rw [mulVec_single_one, col_apply, hd k hk j hj]
  -- `x` fixes `d e_j`, which is supported on `P`, since its columns indexed by `P` are standard.
  have hfix : (x : Matrix ι ι R) *ᵥ ((d : Matrix ι ι R) *ᵥ Pi.single j 1) =
      (d : Matrix ι ι R) *ᵥ Pi.single j 1 :=
    Matrix.mulVec_eq_self_of_forall fun k hk ↦
      (mem_columnRowFixingSubgroup_iff.mp hx).1 k (by_contra fun h ↦ hk (hv k h))
  -- Move `x` next to `d e_j`, replace `x (d e_j)` by `d e_j`, and cancel `d⁻¹ d`.
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hfix, mulVec_mulVec,
    ← Units.val_mul]
  simp only [inv_mul_cancel, Units.val_one, one_mulVec]

/-- Adding fixed columns and rows gives a smaller subgroup. -/
@[gcongr]
theorem columnRowFixingSubgroup_le (hP : P ⊆ P') (hQ : Q ⊆ Q') :
    columnRowFixingSubgroup R P' Q' ≤ columnRowFixingSubgroup R P Q := by
  intro g hg
  obtain ⟨hc, hr⟩ := mem_columnRowFixingSubgroup_iff.mp hg
  exact mem_columnRowFixingSubgroup_iff.mpr
    ⟨fun j hj ↦ hc j (hP hj), fun i hi ↦ hr i (hQ hi)⟩

/-- With neither rows nor columns prescribed, the group is all of `GL`. -/
@[simp]
theorem columnRowFixingSubgroup_empty_empty :
    columnRowFixingSubgroup R (∅ : Set ι) ∅ = ⊤ := by
  ext g
  simp [mem_columnRowFixingSubgroup_iff]

/-- Fixing more columns and rows intersects the corresponding subgroups. -/
theorem columnRowFixingSubgroup_union (P Q P' Q' : Set ι) :
    columnRowFixingSubgroup R (P ∪ P') (Q ∪ Q') =
      columnRowFixingSubgroup R P Q ⊓ columnRowFixingSubgroup R P' Q' := by
  ext g
  simp only [Subgroup.mem_inf, mem_columnRowFixingSubgroup_iff, Set.mem_union,
    or_imp, forall_and]
  tauto

/-- Fixing every column forces the matrix to be the identity. -/
@[simp]
theorem columnRowFixingSubgroup_univ_left (Q : Set ι) :
    columnRowFixingSubgroup R Set.univ Q = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (Units.ext (Matrix.ext fun i j ↦ ?_))
  exact (mem_columnRowFixingSubgroup_iff.mp hg).1 j (Set.mem_univ _) i

/-- Fixing every row forces the matrix to be the identity. -/
@[simp]
theorem columnRowFixingSubgroup_univ_right (P : Set ι) :
    columnRowFixingSubgroup R P Set.univ = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (Units.ext (Matrix.ext fun i j ↦ ?_))
  exact (mem_columnRowFixingSubgroup_iff.mp hg).2 i (Set.mem_univ _) j

/-- Fixing `P ∪ Q` on both sides gives the square subgroup of `G^(P,Q)`. -/
theorem columnRowFixingSubgroup_square_le :
    columnRowFixingSubgroup R (P ∪ Q) (P ∪ Q) ≤ columnRowFixingSubgroup R P Q :=
  columnRowFixingSubgroup_le Set.subset_union_left Set.subset_union_right

/-- For a group `G` acting on columns through `φ : G →* GL ι R`, the subgroup of the elements fixing
every column of a matrix `u`. When `G` is `GL ι R` itself and the columns of `u` are standard basis
vectors, this is one of the groups `G^(P,∅)` (`TauCeti.columnsFixingSubgroup_submatrix_one`). -/
def columnsFixingSubgroup {G l : Type*} [Group G] (φ : G →* GL ι R) (u : Matrix ι l R) :
    Subgroup G :=
  (fixingSubgroup (GL ι R) (Set.range u.col)).comap φ

@[simp]
theorem mem_columnsFixingSubgroup_iff {G l : Type*} [Group G] {φ : G →* GL ι R}
    {u : Matrix ι l R} {g : G} :
    g ∈ columnsFixingSubgroup φ u ↔ (φ g : Matrix ι ι R) * u = u := by
  rw [columnsFixingSubgroup, Subgroup.mem_comap, mem_fixingSubgroup_iff, Set.forall_mem_range,
    ← col_inj, funext_iff]
  simp only [Units.smul_def, col_mul_eq_mulVec_col, smul_eq_mulVec]

/-- The invertible matrices fixing the columns of the standard frame `(e_(f a))_a` form the group
`G^(range f, ∅)`. -/
theorem columnsFixingSubgroup_submatrix_one {l : Type*} (f : l → ι) :
    columnsFixingSubgroup (MonoidHom.id (GL ι R)) ((1 : Matrix ι ι R).submatrix id f) =
      columnRowFixingSubgroup R (Set.range f) ∅ := by
  ext g
  have h (j : ι) : (1 : Matrix ι ι R).col j = Pi.single j 1 := by
    rw [← mulVec_single_one, one_mulVec]
  rw [mem_columnsFixingSubgroup_iff, mem_columnRowFixingSubgroup_iff_mulVec, ← col_inj, funext_iff]
  simp [col_mul_eq_mulVec_col, col_submatrix_eq_comp, h]

end Semiring

section Square

variable {A : Type*} [Ring A] {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- In block coordinates, prescribing the standard columns of the second summand gives the
lower block triangular affine group. -/
theorem columnRowFixingSubgroup_range_inr_empty :
    columnRowFixingSubgroup A (Set.range (Sum.inr : b → a ⊕ b)) ∅ = affineGroup A a b := by
  ext g
  simp only [mem_columnRowFixingSubgroup_iff, Set.notMem_empty, false_implies, implies_true,
    and_true, Set.forall_mem_range, mem_affineGroup_iff]
  constructor
  · intro h
    exact ⟨Matrix.ext fun i j ↦ by simpa [Matrix.toBlocks₁₂] using h j (Sum.inl i),
      Matrix.ext fun i j ↦ by simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using h j (Sum.inr i)⟩
  · rintro ⟨h₁₂, h₂₂⟩ j (i | i)
    · simpa [Matrix.toBlocks₁₂] using Matrix.ext_iff.mpr h₁₂ i j
    · simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using Matrix.ext_iff.mpr h₂₂ i j

private theorem reindexGL_eq_affineInclusion_of_mem_square (e : ι ≃ a ⊕ b) {g : GL ι A}
    (hg : g ∈ columnRowFixingSubgroup A (Set.range (e.symm ∘ Sum.inr))
      (Set.range (e.symm ∘ Sum.inr))) :
    ∃ u : GL a A, e.reindexGL A g = (affineInclusion A a b u : GL (a ⊕ b) A) := by
  obtain ⟨hc, hr⟩ := mem_columnRowFixingSubgroup_iff.mp hg
  have hcol : e.reindexGL A g ∈ affineGroup A a b := by
    rw [← columnRowFixingSubgroup_range_inr_empty, mem_columnRowFixingSubgroup_iff]
    refine ⟨?_, by simp⟩
    rintro _ ⟨j, rfl⟩ i
    simpa [Matrix.one_apply, e.symm.injective.eq_iff] using
      hc (e.symm (Sum.inr j)) (Set.mem_range_self (f := e.symm ∘ Sum.inr) j) (e.symm i)
  let M : affineGroup A a b := ⟨e.reindexGL A g, hcol⟩
  refine ⟨affineProjection A a b M, Units.ext ?_⟩
  rw [coe_affineInclusion, coe_affineProjection]
  have hzero : (e.reindexGL A g : Matrix (a ⊕ b) (a ⊕ b) A).toBlocks₂₁ = 0 := by
    ext i j
    simpa [Matrix.toBlocks₂₁, Matrix.one_apply, e.symm.injective.eq_iff] using
      hr (e.symm (Sum.inr i)) (Set.mem_range_self (f := e.symm ∘ Sum.inr) i) (e.symm (Sum.inl j))
  conv_lhs => rw [coe_eq_fromBlocks_of_mem_affineGroup hcol, hzero]

/-- For a coordinate splitting `ι ≃ a ⊕ b`, the subgroup fixing all rows and columns of the
second summand is isomorphic to `GL a A`. Taking the splitting by a set and its complement
identifies the square subgroup with the general linear group on the unfixed coordinates. -/
noncomputable def columnRowFixingSubgroupSquareEquiv (e : ι ≃ a ⊕ b) : GL a A ≃*
    columnRowFixingSubgroup A (Set.range (e.symm ∘ Sum.inr)) (Set.range (e.symm ∘ Sum.inr)) :=
  MulEquiv.ofBijective
    (((e.symm.reindexGL A).toMonoidHom.comp
      ((affineGroup A a b).subtype.comp (affineInclusion A a b))).codRestrict _ (by
        intro u
        rw [mem_columnRowFixingSubgroup_iff]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨j, rfl⟩ i
          obtain ⟨i, rfl⟩ := e.symm.surjective i
          cases i <;> simp [Function.comp_def, Matrix.one_apply, e.symm.injective.eq_iff]
        · rintro _ ⟨i, rfl⟩ j
          obtain ⟨j, rfl⟩ := e.symm.surjective j
          cases j <;> simp [Function.comp_def, Matrix.one_apply, e.symm.injective.eq_iff]))
    ⟨fun _ _ h ↦ affineInclusion_injective A a b (Subtype.ext
        ((e.symm.reindexGL A).injective (congrArg Subtype.val h))),
      fun g ↦ by
        obtain ⟨u, hu⟩ := reindexGL_eq_affineInclusion_of_mem_square e g.property
        exact ⟨u, Subtype.ext (by simp [← hu])⟩⟩

/-- The square-group isomorphism inserts the identity on the fixed summand. -/
@[simp]
theorem coe_columnRowFixingSubgroupSquareEquiv (e : ι ≃ a ⊕ b) (u : GL a A) :
    (columnRowFixingSubgroupSquareEquiv e u : GL ι A) =
      e.symm.reindexGL A (fromBlocksGL (u, 1)) := by
  simp [columnRowFixingSubgroupSquareEquiv, MulEquiv.ofBijective_apply,
    affineInclusion_eq_fromBlocksGL]

/-- The inverse of the square-group isomorphism takes the block on the unfixed coordinates. -/
@[simp]
theorem coe_columnRowFixingSubgroupSquareEquiv_symm (e : ι ≃ a ⊕ b)
    (g : columnRowFixingSubgroup A (Set.range (e.symm ∘ Sum.inr)) (Set.range (e.symm ∘ Sum.inr))) :
    ((columnRowFixingSubgroupSquareEquiv e).symm g : Matrix a a A) =
      ((g : GL ι A) : Matrix ι ι A).submatrix (e.symm ∘ Sum.inl) (e.symm ∘ Sum.inl) := by
  obtain ⟨u, rfl⟩ := (columnRowFixingSubgroupSquareEquiv (A := A) e).surjective g
  rw [MulEquiv.symm_apply_apply, coe_columnRowFixingSubgroupSquareEquiv]
  ext i j
  simp [Function.comp_def]

end Square

section SquareCompl

variable (R : Type*) [Ring R] (T : Set ι) [DecidablePred (· ∈ T)]

/-- The square group `G^(T,T)`, the invertible matrices fixing the standard basis columns and
rows indexed by `T`, is the general linear group of the coordinates outside `T`: its elements
are the block diagonal matrices `diag(1, g)`. This is the inverse of
`columnRowFixingSubgroupSquareEquiv` for the splitting `ι ≃ Tᶜ ⊕ T`. -/
noncomputable def columnRowFixingSubgroupEquiv :
    columnRowFixingSubgroup R T T ≃* GL (Tᶜ : Set ι) R :=
  ((columnRowFixingSubgroupSquareEquiv
    ((Equiv.Set.sumCompl T).symm.trans (Equiv.sumComm _ _))).trans
      (MulEquiv.subgroupCongr (by simp [Function.comp_def]))).symm

variable {R T}

/-- The inverse of `columnRowFixingSubgroupEquiv` is the block diagonal embedding
`g ↦ diag(1, g)`. -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.coe_columnRowFixingSubgroupEquiv_symm
    (g : GL (Tᶜ : Set ι) R) :
    ((columnRowFixingSubgroupEquiv R T).symm g : GL ι R) = blockComplGL R T g := by
  rw [columnRowFixingSubgroupEquiv, MulEquiv.symm_symm, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, coe_columnRowFixingSubgroupSquareEquiv]
  apply ((Equiv.Set.sumCompl T).symm.reindexGL R).injective
  rw [reindexGL_symm_blockComplGL]
  ext (i | i) (j | j) <;> simp

/-- `columnRowFixingSubgroupEquiv` sends a matrix of `G^(T,T)` to its block of the coordinates
outside `T`. -/
@[simp]
theorem coe_columnRowFixingSubgroupEquiv_apply (g : columnRowFixingSubgroup R T T) :
    (columnRowFixingSubgroupEquiv R T g : Matrix (Tᶜ : Set ι) (Tᶜ : Set ι) R) =
      ((g : GL ι R) : Matrix ι ι R).submatrix Subtype.val Subtype.val := by
  rw [columnRowFixingSubgroupEquiv, MulEquiv.symm_trans_apply,
    coe_columnRowFixingSubgroupSquareEquiv_symm, MulEquiv.subgroupCongr_symm_apply]
  rfl

variable (R T) in
/-- The block diagonal matrices `diag(1, g)` are exactly the square group `G^(T,T)`. -/
theorem range_blockComplGL : (blockComplGL R T).range = columnRowFixingSubgroup R T T := by
  ext g
  refine ⟨?_, fun hg ↦ ⟨columnRowFixingSubgroupEquiv R T ⟨g, hg⟩, ?_⟩⟩
  · rintro ⟨g', rfl⟩
    rw [← GeneralLinearGroup.coe_columnRowFixingSubgroupEquiv_symm]
    exact Subtype.property _
  · rw [← GeneralLinearGroup.coe_columnRowFixingSubgroupEquiv_symm, MulEquiv.symm_apply_apply]

end SquareCompl

section Block

variable {R : Type*}

/-- **The block of the free coordinates** is multiplicative on `G^(P,Q)`: the homomorphism
`G^(P,Q) →* GL (P ∪ Q)ᶜ R` sending `g` to its block with rows and columns outside `P ∪ Q`. It
retracts `G^(P,Q)` onto the square group `G^(P ∪ Q,P ∪ Q)`
(`TauCeti.columnRowFixingBlock_comp_inclusion`). -/
def columnRowFixingBlock [Semiring R] (P Q : Set ι) [DecidablePred (· ∈ P ∪ Q)] :
    columnRowFixingSubgroup R P Q →* GL ↥(P ∪ Q)ᶜ R :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ ((g : GL ι R) : Matrix ι ι R).submatrix Subtype.val Subtype.val
      map_one' := by simp [submatrix_one _ Subtype.val_injective]
      map_mul' := fun g h ↦ by
        ext i j
        have hg := mem_columnRowFixingSubgroup_iff.1 g.property
        have hh := mem_columnRowFixingSubgroup_iff.1 h.property
        have hP {l} (hl : l ∈ P) (i : ↥(P ∪ Q)ᶜ) : (i : ι) ≠ l := fun h ↦ i.property (.inl (h ▸ hl))
        have hQ {l} (hl : l ∈ Q) (i : ↥(P ∪ Q)ᶜ) : l ≠ i := fun h ↦ i.property (.inr (h ▸ hl))
        rw [submatrix_apply, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
          ← Fintype.sum_subtype_add_sum_subtype (· ∈ (P ∪ Q)ᶜ)]
        -- a coordinate `l ∈ P ∪ Q` contributes nothing, as `g i l = 0` or `h l j = 0`
        refine (congrArg (_ + ·) (Finset.sum_eq_zero fun l _ ↦ ?_)).trans (add_zero _)
        rcases not_not.1 l.property with hl | hl
        · rw [hg.1 l hl, Matrix.one_apply_ne (hP hl i), zero_mul]
        · rw [hh.2 l hl, Matrix.one_apply_ne (hQ hl j), mul_zero] }

@[simp]
theorem coe_columnRowFixingBlock [Semiring R] (P Q : Set ι) [DecidablePred (· ∈ P ∪ Q)]
    (g : columnRowFixingSubgroup R P Q) :
    (columnRowFixingBlock P Q g : Matrix ↥(P ∪ Q)ᶜ ↥(P ∪ Q)ᶜ R) =
      ((g : GL ι R) : Matrix ι ι R).submatrix Subtype.val Subtype.val :=
  (rfl)

/-- On the square group `G^(P ∪ Q,P ∪ Q)` the block of the free coordinates is the isomorphism with
`GL (P ∪ Q)ᶜ R`. -/
theorem columnRowFixingBlock_comp_inclusion [Ring R] (P Q : Set ι) [DecidablePred (· ∈ P ∪ Q)] :
    (columnRowFixingBlock P Q).comp (Subgroup.inclusion columnRowFixingSubgroup_square_le) =
      (columnRowFixingSubgroupEquiv R (P ∪ Q)).toMonoidHom :=
  MonoidHom.ext fun g ↦ Units.ext (by simp)

variable {n : Type*} [Fintype n] [DecidableEq n] [Ring R]

variable (R) in
/-- Extension by the identity along `f : n ↪ ι` identifies `GL n R` with the group fixing the
columns and rows outside the range of `f`. -/
theorem _root_.Function.Embedding.range_extendGL (f : n ↪ ι) :
    (f.extendGL R).range = columnRowFixingSubgroup R (Set.range f)ᶜ (Set.range f)ᶜ := by
  classical
  let e : n ≃ ↥(Set.range f)ᶜᶜ :=
    (Equiv.ofInjective f f.injective).trans (Equiv.subtypeEquivRight fun x ↦ by simp)
  have he : f = e.toEmbedding.trans (Function.Embedding.subtype (· ∈ (Set.range f)ᶜᶜ)) := by
    ext x
    simp [e]
  have hr : (e.toEmbedding.extendGL R).range = ⊤ := by
    rw [Function.Embedding.extendGL_toEmbedding]
    exact MonoidHom.range_eq_top.2 (e.reindexGL R).surjective
  conv_lhs => rw [he, Function.Embedding.extendGL_trans, MonoidHom.range_comp, hr,
    ← MonoidHom.range_eq_map, ← blockComplGL_eq_extendGL, range_blockComplGL]

/-- Extension by the identity along an embedding `f : n ↪ ι` whose range is the complement of `T`,
as an isomorphism `GL n R ≃* G^(T,T)`. -/
noncomputable def _root_.Function.Embedding.extendGLEquivColumnRowFixingSubgroup (f : n ↪ ι)
    {T : Set ι} (hf : Set.range f = Tᶜ) : GL n R ≃* columnRowFixingSubgroup R T T :=
  (MonoidHom.ofInjective (f.extendGL_injective R)).trans
    (MulEquiv.subgroupCongr (by rw [f.range_extendGL R, hf, compl_compl]))

@[simp]
theorem _root_.Function.Embedding.coe_extendGLEquivColumnRowFixingSubgroup (f : n ↪ ι) {T : Set ι}
    (hf : Set.range f = Tᶜ) (g : GL n R) :
    (f.extendGLEquivColumnRowFixingSubgroup hf g : GL ι R) = f.extendGL R g :=
  (rfl)

/-- The inverse of `Function.Embedding.extendGLEquivColumnRowFixingSubgroup` takes the block on the
range of `f`. -/
@[simp]
theorem _root_.Function.Embedding.coe_extendGLEquivColumnRowFixingSubgroup_symm (f : n ↪ ι)
    {T : Set ι} (hf : Set.range f = Tᶜ) (g : columnRowFixingSubgroup R T T) :
    ((f.extendGLEquivColumnRowFixingSubgroup hf).symm g : Matrix n n R) =
      ((g : GL ι R) : Matrix ι ι R).submatrix f f := by
  obtain ⟨u, rfl⟩ := (f.extendGLEquivColumnRowFixingSubgroup (R := R) hf).surjective g
  ext i j
  simp

end Block

section RankOne

variable {R : Type*} [Ring R] {P Q : Set ι}

/-- The rank-one perturbation `1 - u v` of the identity, for a column `u` and a row `v`, lies in
`G^(P,Q)` when `u` vanishes on `Q` and `v` vanishes on `P`. -/
theorem oneSubVecMulVecGL_mem_columnRowFixingSubgroup {t : Rˣ} {u v : ι → R}
    (h : v ⬝ᵥ u = (t : R) + 1) (hu : ∀ i ∈ Q, u i = 0) (hv : ∀ j ∈ P, v j = 0) :
    oneSubVecMulVecGL t u v h ∈ columnRowFixingSubgroup R P Q :=
  mem_columnRowFixingSubgroup_iff.2 ⟨fun j hj i ↦ by simp [vecMulVec_apply, hv j hj],
    fun i hi j ↦ by simp [vecMulVec_apply, hu i hi]⟩

/-- The matrix `1 + x e_j*`, for a column `x` vanishing on `Q` and `j ∉ P`, as an element of
`G^(P,Q)`. -/
private def addColumn {j : ι} (hj : j ∉ P) (x : ι → R) (hx : ∀ i ∈ Q, x i = 0) (hxj : x j = 0) :
    columnRowFixingSubgroup R P Q :=
  ⟨oneSubVecMulVecGL (-1) x (-Pi.single j 1) (by simp [hxj]),
    oneSubVecMulVecGL_mem_columnRowFixingSubgroup _ hx fun l hl ↦ by
      simp [ne_of_mem_of_not_mem hl hj]⟩

/-- The matrix underlying `addColumn`. -/
private theorem coe_addColumn {j : ι} (hj : j ∉ P) (x : ι → R) (hx : ∀ i ∈ Q, x i = 0)
    (hxj : x j = 0) : ((addColumn hj x hx hxj : GL ι R) : Matrix ι ι R) =
      1 + vecMulVec x (Pi.single j 1) := by
  simp [addColumn, sub_eq_add_neg]

/-- The matrices `1 + x e_j*` multiply by adding the columns `x`. -/
private theorem addColumn_mul_addColumn {j : ι} (hj : j ∉ P) {x y z : ι → R}
    (hx : ∀ i ∈ Q, x i = 0) (hy : ∀ i ∈ Q, y i = 0) (hz : ∀ i ∈ Q, z i = 0) (hxj : x j = 0)
    (hyj : y j = 0) (hzj : z j = 0) (h : x + y = z) :
    addColumn hj x hx hxj * addColumn hj y hy hyj = addColumn hj z hz hzj := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coe_addColumn, ← h, add_vecMulVec]
  simp [mul_add, add_mul, vecMulVec_mul_vecMulVec, hyj, add_assoc, add_comm]

/-- If the column `x` also vanishes at a free coordinate `l`, then `1 + x e_a*` is the commutator of
`1 + x e_l*` and `1 + e_l e_a*`. -/
private theorem abelianization_of_addColumn_eq_one {a l : ι} (ha : a ∈ Q \ P)
    (hl : l ∈ Pᶜ ∩ Qᶜ) (x : ι → R) (hx : ∀ i ∈ Q, x i = 0) (hxl : x l = 0) :
    Group.Abelianization.of (addColumn ha.2 x hx (hx a ha.1)) = 1 := by
  have hla : a ≠ l := ne_of_mem_of_not_mem ha.1 hl.2
  have hlQ : ∀ i ∈ Q, (Pi.single l 1 : ι → R) i = 0 := fun i hi ↦
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hl.2) _
  have h : addColumn ha.2 x hx (hx a ha.1) *
      (addColumn ha.2 _ hlQ (hlQ a ha.1) * addColumn hl.1 x hx hxl) =
        addColumn hl.1 x hx hxl * addColumn ha.2 _ hlQ (hlQ a ha.1) := by
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, coe_addColumn]
    simp [mul_add, add_mul, vecMulVec_mul_vecMulVec, hla, hx a ha.1]
    abel
  have := congrArg Group.Abelianization.of h
  rwa [map_mul, map_mul, map_mul, mul_comm (Group.Abelianization.of (addColumn hl.1 x hx hxl)),
    mul_eq_right] at this

/-- With two free coordinates, fixing one more column `a ∈ Q` induces a surjection
`G^(P ∪ {a},Q)ᵃᵇ → G^(P,Q)ᵃᵇ` on abelianizations, over any ring. -/
theorem abelianizationMap_columnRowFixingSubgroup_insert_surjective {a : ι} (ha : a ∈ Q)
    (h : 2 ≤ (P ∪ Q)ᶜ.ncard) :
    Function.Surjective (Group.Abelianization.map (Subgroup.inclusion
      (columnRowFixingSubgroup_le (R := R) (Set.subset_insert a P) (subset_rfl (a := Q))))) := by
  by_cases haP : a ∈ P
  · exact Group.Abelianization.map_surjective fun g ↦
      ⟨⟨g, by rw [Set.insert_eq_of_mem haP]; exact g.property⟩,
        Subtype.ext (Subgroup.coe_inclusion _ _)⟩
  replace ha : a ∈ Q \ P := ⟨ha, haP⟩
  -- For `g ∈ G^(P,Q)` and `x = e_a - g e_a`, the product `(1 + x e_a*) g` fixes `e_a`, and
  -- `1 + x e_a*` is a product of two commutators, as `x` is the sum of two columns each vanishing
  -- at a free coordinate.
  intro y
  obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of _ y
  obtain ⟨f, hf, f', hf', hff'⟩ := Set.one_lt_ncard_iff_nontrivial.1 h
  rw [Set.compl_union] at hf hf'
  have hg := mem_columnRowFixingSubgroup_iff.1 g.property
  let x : ι → R := fun i ↦ (1 : Matrix ι ι R) i a - ((g : GL ι R) : Matrix ι ι R) i a
  have hx (i) (hi : i ∈ Q) : x i = 0 := by simp [x, hg.2 i hi]
  have hfQ : ∀ i ∈ Q, (Pi.single f (x f) : ι → R) i = 0 := fun i hi ↦
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hf.2) _
  have hxQ : ∀ i ∈ Q, (x - Pi.single f (x f) : ι → R) i = 0 := fun i hi ↦ by
    simp [hx i hi, hfQ i hi]
  have ht : addColumn ha.2 _ hfQ (hfQ a ha.1) * addColumn ha.2 _ hxQ (hxQ a ha.1) =
      addColumn ha.2 x hx (hx a ha.1) :=
    addColumn_mul_addColumn _ _ _ _ _ _ _ (add_sub_cancel _ _)
  have h1 : Group.Abelianization.of (addColumn ha.2 x hx (hx a ha.1)) = 1 := by
    rw [← ht, map_mul, abelianization_of_addColumn_eq_one ha hf' _ hfQ
      (Pi.single_eq_of_ne hff'.symm _), abelianization_of_addColumn_eq_one ha hf _ hxQ (by simp),
      mul_one]
  -- the product `(1 + x e_a*) g` fixes `e_a`
  have hgt : ((addColumn ha.2 x hx (hx a ha.1) * g : columnRowFixingSubgroup R P Q) : GL ι R) ∈
      columnRowFixingSubgroup R (insert a P) Q := by
    have h2 := mem_columnRowFixingSubgroup_iff.1 (addColumn ha.2 x hx (hx a ha.1) * g).property
    refine mem_columnRowFixingSubgroup_iff.2 ⟨?_, h2.2⟩
    rintro l (rfl | hl) i
    · have hga : ((g : GL ι R) : Matrix ι ι R) l l = 1 := by simp [hg.2 l ha.1 l]
      rw [Subgroup.coe_mul, Units.val_mul, coe_addColumn]
      simp [add_mul, vecMulVec_mul, vecMulVec_apply, hga, x]
    · exact h2.1 l hl i
  refine ⟨Group.Abelianization.of ⟨_, hgt⟩, ?_⟩
  have hinc : Subgroup.inclusion (columnRowFixingSubgroup_le (R := R) (Set.subset_insert a P)
      (subset_rfl (a := Q))) ⟨_, hgt⟩ = addColumn ha.2 x hx (hx a ha.1) * g :=
    Subtype.ext (Subgroup.coe_inclusion _ _)
  rw [Group.Abelianization.map_of, hinc, map_mul, h1, one_mul]

end RankOne

section MulOpposite

variable {R : Type*} [Semiring R]

/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` into the opposite ring exchanges `G^(P,Q)` and `G^(Q,P)`. -/
theorem unop_transposeOpEquiv_inv_mem_columnRowFixingSubgroup_iff {P Q : Set ι} {g : GL ι R} :
    (GeneralLinearGroup.transposeOpEquiv g⁻¹).unop ∈ columnRowFixingSubgroup Rᵐᵒᵖ Q P ↔
      g ∈ columnRowFixingSubgroup R P Q := by
  have h (i j : ι) : (1 : Matrix ι ι Rᵐᵒᵖ) i j = MulOpposite.op ((1 : Matrix ι ι R) j i) := by
    simp [Matrix.one_apply, eq_comm, apply_ite MulOpposite.op]
  rw [← inv_mem_iff (x := g), mem_columnRowFixingSubgroup_iff, mem_columnRowFixingSubgroup_iff,
    and_comm]
  simp only [GeneralLinearGroup.coe_unop_transposeOpEquiv, h, map_apply, transpose_apply,
    MulOpposite.op_inj]

variable (R) in
/-- **Duality.** The inverse transpose into the opposite ring, as an isomorphism between `G^(P,Q)`
over `R` and `G^(Q,P)` over `Rᵐᵒᵖ`. It turns statements on columns into statements on rows. Over a
commutative ring, `TauCeti.map_inverseTranspose_columnRowFixingSubgroup` is the corresponding
statement for the inverse transpose within `GL ι R`. -/
def columnRowFixingSubgroupMulOppositeEquiv (P Q : Set ι) :
    columnRowFixingSubgroup R P Q ≃* columnRowFixingSubgroup Rᵐᵒᵖ Q P where
  toFun g := ⟨(GeneralLinearGroup.transposeOpEquiv (g : GL ι R)⁻¹).unop,
    unop_transposeOpEquiv_inv_mem_columnRowFixingSubgroup_iff.2 g.property⟩
  invFun g := ⟨(GeneralLinearGroup.transposeOpEquiv.symm (.op (g : GL ι Rᵐᵒᵖ)))⁻¹,
    unop_transposeOpEquiv_inv_mem_columnRowFixingSubgroup_iff.1 (by simp)⟩
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := by simp

@[simp]
theorem coe_columnRowFixingSubgroupMulOppositeEquiv {P Q : Set ι}
    (g : columnRowFixingSubgroup R P Q) :
    (columnRowFixingSubgroupMulOppositeEquiv R P Q g : GL ι Rᵐᵒᵖ) =
      (GeneralLinearGroup.transposeOpEquiv (g : GL ι R)⁻¹).unop :=
  (rfl)

/-- The inverse of `TauCeti.columnRowFixingSubgroupMulOppositeEquiv` is the inverse transpose out of
the opposite ring. -/
@[simp]
theorem coe_columnRowFixingSubgroupMulOppositeEquiv_symm {P Q : Set ι}
    (g : columnRowFixingSubgroup Rᵐᵒᵖ Q P) :
    ((columnRowFixingSubgroupMulOppositeEquiv R P Q).symm g : GL ι R) =
      (GeneralLinearGroup.transposeOpEquiv.symm (.op (g : GL ι Rᵐᵒᵖ)))⁻¹ :=
  (rfl)

end MulOpposite

section Stabilize

variable (R : Type*) [Ring R]

/-- The stabilization `g ↦ diag(g, 1)` from `GL_m` to `GL_k` pulls `G_k^(P,Q)` back to the group
`G_m` of the same indices: a matrix `g` fixes the columns and rows of `diag(g, 1)` indexed by `P`
and `Q` exactly when it fixes those of its own indexed by the indices in `P` and `Q` below `m`,
the remaining columns and rows of `diag(g, 1)` being those of the identity anyway. -/
theorem comap_stabilizeGL_columnRowFixingSubgroup {m k : ℕ} (h : m ≤ k) (P Q : Set (Fin k)) :
    (columnRowFixingSubgroup R P Q).comap (stabilizeGL R h) =
      columnRowFixingSubgroup R (Fin.castLE h ⁻¹' P) (Fin.castLE h ⁻¹' Q) := by
  ext g
  simp only [Subgroup.mem_comap, mem_columnRowFixingSubgroup_iff, coe_stabilizeGL_apply,
    Set.mem_preimage]
  constructor
  · rintro ⟨hP, hQ⟩
    refine ⟨fun j hj i ↦ ?_, fun i hi j ↦ ?_⟩
    · simpa [Matrix.one_apply, Fin.ext_iff] using hP _ hj (Fin.castLE h i)
    · simpa [Matrix.one_apply, Fin.ext_iff] using hQ _ hi (Fin.castLE h j)
  · rintro ⟨hP, hQ⟩
    refine ⟨fun j hj i ↦ ?_, fun i hi j ↦ ?_⟩ <;> split_ifs with hij
    · simpa [Matrix.one_apply, Fin.ext_iff] using hP ⟨j, hij.2⟩ hj ⟨i, hij.1⟩
    · rfl
    · simpa [Matrix.one_apply, Fin.ext_iff] using hQ ⟨i, hij.1⟩ hi ⟨j, hij.2⟩
    · rfl

/-- The **upper inclusion** `G_m^(P,Q) →* G_k^(P,Q)`, the restriction of the stabilization
`g ↦ diag(g, 1)`, where the indices of `G_m` are those of `G_k` below `m`. -/
noncomputable def stabilizeVanDerKallen {m k : ℕ} (h : m ≤ k) (P Q : Set (Fin k)) :
    columnRowFixingSubgroup R (Fin.castLE h ⁻¹' P) (Fin.castLE h ⁻¹' Q) →*
      columnRowFixingSubgroup R P Q :=
  ((stabilizeGL R h).subgroupComap _).comp
    (MulEquiv.subgroupCongr (comap_stabilizeGL_columnRowFixingSubgroup R h P Q).symm).toMonoidHom

variable {R}

/-- The upper inclusion is the stabilization `g ↦ diag(g, 1)` on underlying matrices. -/
@[simp]
theorem coe_stabilizeVanDerKallen_apply {m k : ℕ} (h : m ≤ k) (P Q : Set (Fin k))
    (g : columnRowFixingSubgroup R (Fin.castLE h ⁻¹' P) (Fin.castLE h ⁻¹' Q)) :
    (stabilizeVanDerKallen R h P Q g : GL (Fin k) R) = stabilizeGL R h g :=
  (rfl)

/-- The upper inclusion is injective. -/
theorem stabilizeVanDerKallen_injective {m k : ℕ} (h : m ≤ k) (P Q : Set (Fin k)) :
    Function.Injective (stabilizeVanDerKallen R h P Q) :=
  (MonoidHom.subgroupComap_injective _ _ (stabilizeGL_injective h)).comp (MulEquiv.injective _)

end Stabilize

section Stabilization

variable {A : Type*} [Ring A] {m n : ℕ} (h : m ≤ n) {P Q : Set (Fin m)}

/-- Stabilization preserves and reflects the fixed-column and fixed-row conditions, using the
initial-coordinate embedding of `Fin m` into `Fin n`. -/
@[simp]
theorem stabilizeGL_mem_columnRowFixingSubgroup_iff {g : GL (Fin m) A} :
    stabilizeGL A h g ∈ columnRowFixingSubgroup A (Fin.castLE h '' P) (Fin.castLE h '' Q) ↔
      g ∈ columnRowFixingSubgroup A P Q := by
  rw [← Subgroup.mem_comap, comap_stabilizeGL_columnRowFixingSubgroup,
    (Fin.castLE_injective h).preimage_image, (Fin.castLE_injective h).preimage_image]

/-- The upper inclusion of the van der Kallen subgroups, extending a matrix by the identity on
new coordinates: `stabilizeVanDerKallen` for the images of `P` and `Q`. -/
noncomputable def columnRowFixingStabilization : columnRowFixingSubgroup A P Q →*
    columnRowFixingSubgroup A (Fin.castLE h '' P) (Fin.castLE h '' Q) :=
  (stabilizeVanDerKallen A h _ _).comp (MulEquiv.subgroupCongr (by
    simp only [(Fin.castLE_injective h).preimage_image])).toMonoidHom

/-- The restricted stabilization acts by the ambient block-diagonal inclusion. -/
@[simp]
theorem coe_columnRowFixingStabilization (g : columnRowFixingSubgroup A P Q) :
    (columnRowFixingStabilization h g : GL (Fin n) A) = stabilizeGL A h g :=
  (rfl)

/-- The upper inclusion is injective. -/
theorem columnRowFixingStabilization_injective :
    Function.Injective (columnRowFixingStabilization h (A := A) (P := P) (Q := Q)) :=
  (stabilizeVanDerKallen_injective h _ _).comp (MulEquiv.injective _)

end Stabilization

section Stabilizer

variable {A : Type*} [CommRing A] {P Q : Set ι} {κ : Type*} (e : κ → ι)

/-- The stabilizer of standard columns with indices in the image of `e` inside `G^(P,Q)` fixes
precisely the additional columns indexed by `Set.range e`. -/
theorem stabilizer_standardColumns :
    MulAction.stabilizer (columnRowFixingSubgroup A P Q) ((1 : Matrix ι ι A).submatrix id e) =
      (columnRowFixingSubgroup A (P ∪ Set.range e) Q).comap
        (columnRowFixingSubgroup A P Q).subtype := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, GeneralLinearGroup.smul_def,
    Subgroup.mem_comap, Subgroup.subtype_apply, mem_columnRowFixingSubgroup_iff]
  obtain ⟨hc, hr⟩ := mem_columnRowFixingSubgroup_iff.mp g.property
  simp only [← @Equiv.coe_refl ι, mul_submatrix_one, Equiv.refl_symm]
  simp only [Equiv.coe_refl, Function.id_comp, ← Matrix.ext_iff, submatrix_apply, id_eq]
  exact ⟨fun hg ↦ ⟨fun j hj i ↦ hj.elim (fun hj ↦ hc j hj i)
    (fun ⟨k, hk⟩ ↦ hk ▸ hg i k), hr⟩, fun hg i k ↦ hg.1 (e k) (Or.inr ⟨k, rfl⟩) i⟩

/-- On the transposed standard rows, use the contragredient action `g ↦ (g⁻¹)ᵀ`.
Their stabilizer inside `G^(P,Q)` fixes the additional standard rows indexed by `Set.range e`. -/
theorem stabilizer_standardRows :
    (MulAction.stabilizer (GL ι A) ((1 : Matrix ι ι A).submatrix id e)).comap
        (GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
          (columnRowFixingSubgroup A P Q).subtype) =
      (columnRowFixingSubgroup A P (Q ∪ Set.range e)).comap
        (columnRowFixingSubgroup A P Q).subtype := by
  ext g
  rw [Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAction.mem_stabilizer_iff, Subgroup.mem_comap, Subgroup.subtype_apply,
    mem_columnRowFixingSubgroup_iff]
  let E := (1 : Matrix ι ι A).submatrix id e
  have hinv : GeneralLinearGroup.inverseTranspose (g : GL ι A) • E = E ↔
      GeneralLinearGroup.inverseTranspose ((g : GL ι A)⁻¹) • E = E := by
    rw [map_inv, inv_smul_eq_iff, eq_comm (a := E)]
  rw [hinv, GeneralLinearGroup.smul_def, GeneralLinearGroup.coe_inverseTranspose, inv_inv]
  simp only [E, ← @Equiv.coe_refl ι, mul_submatrix_one, Equiv.refl_symm]
  simp only [Equiv.coe_refl, Function.id_comp, ← Matrix.ext_iff, submatrix_apply, id_eq,
    Matrix.transpose_apply]
  obtain ⟨hc, hr⟩ := mem_columnRowFixingSubgroup_iff.mp g.property
  constructor
  · intro hg
    refine ⟨hc, fun i hi j ↦ hi.elim (fun h ↦ hr i h j) ?_⟩
    rintro ⟨k, rfl⟩
    simpa [Matrix.one_apply, eq_comm] using hg j k
  · intro hg j k
    simpa [Matrix.one_apply, eq_comm] using hg.2 (e k) (Or.inr (Set.mem_range_self k)) j

end Stabilizer

section CommRing

variable (R : Type*) [CommRing R]

variable {R} in
/-- Over a commutative ring, where `GL ι R` acts on the matrices with rows indexed by `ι` by left
multiplication, the elements fixing the columns of `u` are the preimage of the stabiliser of
`u`. -/
theorem columnsFixingSubgroup_eq_comap_stabilizer {G l : Type*} [Group G] (φ : G →* GL ι R)
    (u : Matrix ι l R) :
    columnsFixingSubgroup φ u = (MulAction.stabilizer (GL ι R) u).comap φ := by
  ext g
  simp [MulAction.mem_stabilizer_iff]

/-- The stabiliser in `GL ι R` of the standard frame `(e_(f a))_a`, the `ι × k` matrix whose
`a`-th column is the standard basis column `e_(f a)`, is the group `G^(range f, ∅)` fixing these
columns. This is `stabilizer_standardColumns` for `P = Q = ∅`. -/
theorem stabilizer_submatrix_one {k : Type*} (f : k → ι) :
    MulAction.stabilizer (GL ι R) ((1 : Matrix ι ι R).submatrix id f) =
      columnRowFixingSubgroup R (Set.range f) ∅ := by
  rw [← columnsFixingSubgroup_submatrix_one, columnsFixingSubgroup_eq_comap_stabilizer,
    Subgroup.comap_id]

/-- Adding the columns `e_(f a)` to `P` intersects `G^(P,Q)` with the stabiliser in `GL ι R` of
the standard frame `(e_(f a))_a`: `G^(P ∪ range f, Q) = G^(P,Q) ∩ Stab(e_(f a))_a`. -/
theorem columnRowFixingSubgroup_union_range {k : Type*} (P Q : Set ι) (f : k → ι) :
    columnRowFixingSubgroup R (P ∪ Set.range f) Q =
      columnRowFixingSubgroup R P Q ⊓
        MulAction.stabilizer (GL ι R) ((1 : Matrix ι ι R).submatrix id f) := by
  rw [stabilizer_submatrix_one, ← columnRowFixingSubgroup_union, Set.union_empty]

end CommRing

section CommSemiring

variable (R : Type*) [CommSemiring R]

open GeneralLinearGroup in
/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` carries `G^(P,Q)` into `G^(Q,P)`: the columns fixed by
`g` become rows fixed by `(g⁻¹)ᵀ`, and the rows fixed by `g` become columns. -/
@[simp]
theorem inverseTranspose_mem_columnRowFixingSubgroup_iff {P Q : Set ι} {g : GL ι R} :
    inverseTranspose g ∈ columnRowFixingSubgroup R Q P ↔ g ∈ columnRowFixingSubgroup R P Q := by
  rw [← inv_mem_iff (x := g)]
  simp only [mem_columnRowFixingSubgroup_iff_mulVec, coe_inverseTranspose, mulVec_transpose,
    vecMul_transpose]
  exact and_comm

open GeneralLinearGroup in
/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` maps `G^(P,Q)` onto `G^(Q,P)`. -/
@[simp]
theorem map_inverseTranspose_columnRowFixingSubgroup (P Q : Set ι) :
    (columnRowFixingSubgroup R P Q).map ((inverseTranspose : GL ι R ≃* GL ι R) : GL ι R →* GL ι R) =
      columnRowFixingSubgroup R Q P := by
  ext g
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, inverseTranspose_symm,
    ← inverseTranspose_mem_columnRowFixingSubgroup_iff, inverseTranspose_inverseTranspose]

end CommSemiring

section DivisionRing

/-- Over a division ring `D`, the group `G^({k₀},∅)` of invertible matrices whose column `k₀` is
that of the identity has index `Nat.card D ^ Fintype.card ι - 1` in `GL ι D`. -/
theorem index_columnRowFixingSubgroup_singleton_empty {D : Type*} [DivisionRing D] (k₀ : ι) :
    (columnRowFixingSubgroup D {k₀} ∅).index = Nat.card D ^ Fintype.card ι - 1 := by
  rw [← stabilizer_single_one,
    index_stabilizer_vector_eq_card_pow_sub_one (Pi.single_ne_zero_iff.mpr one_ne_zero)]

end DivisionRing

section Field

/-- Over a field `K`, the group `G^(∅,{k₀})` of invertible matrices whose row `k₀` is that of the
identity has index `Nat.card K ^ Fintype.card ι - 1` in `GL ι K`. -/
theorem index_columnRowFixingSubgroup_empty_singleton {K : Type*} [Field K] (k₀ : ι) :
    (columnRowFixingSubgroup K ∅ {k₀}).index = Nat.card K ^ Fintype.card ι - 1 := by
  rw [← map_inverseTranspose_columnRowFixingSubgroup K {k₀} ∅, Subgroup.index_map_equiv,
    index_columnRowFixingSubgroup_singleton_empty]

end Field

end TauCeti
