/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing

/-!
# Van der Kallen's subgroups of the general linear group

For sets `P` and `Q` of indices, `TauCeti.columnRowFixingSubgroup R P Q` (defined in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing`) is the subgroup
`G^(P,Q)` of `GL n R` of the invertible matrices `g` that fix the standard basis columns `e_j`,
`j ∈ P`, and the standard basis rows `e_i*`, `i ∈ Q`:
`g e_j = e_j` and `e_i* g = e_i*`. Equivalently, the `j`-th column of `g` is that of the
identity matrix for `j ∈ P`, and the `i`-th row of `g` is that of the identity matrix for
`i ∈ Q`. These are the groups through which van der Kallen proves homology stability for the
general linear groups: each `G^(P,Q)` acts on a complex of unimodular frames, the stabiliser of a
standard frame is again a group of the same family, and the spectral sequences of these actions
carry an induction over the whole family. `G^(∅,∅)` is all of `GL n R`, and when `P = Q = T`
the group `G^(T,T)` is the general linear group of the coordinates outside `T`.

This file adds to the basic facts of `ColumnRowFixing` the ones van der Kallen's frame complexes
use:

* membership in `G^(P,Q)` in terms of the standard basis vectors;
* the stabiliser of the standard frame `(e_(f a))_a`, an `n × k` matrix acted on by left
  multiplication, is `G^(range f, ∅)`, so that adding the columns `e_(f a)` to `P` cuts `G^(P,Q)`
  down to that stabiliser;
* the inverse transpose `g ↦ (g⁻¹)ᵀ` exchanges `G^(P,Q)` and `G^(Q,P)`, which exchanges the
  frames of columns with the frames of rows;
* the stabilization `g ↦ diag(g, 1)` from `GL_m` to `GL_k` pulls `G_k^(P,Q)` back to the group of
  the same indices in `GL_m`, and so restricts to an injective homomorphism between them;
* `G^(T,T) ≃* GL Tᶜ R`, through the block diagonal matrices `diag(1, g)`.

## Main definitions

* `TauCeti.stabilizeVanDerKallen`: the upper inclusion `G_m^(P,Q) →* G_k^(P,Q)` along
  `TauCeti.stabilizeGL`, for `m ≤ k`.
* `TauCeti.columnRowFixingSubgroupEquiv`: the isomorphism `G^(T,T) ≃* GL Tᶜ R`.

## Main results

* `TauCeti.mem_columnRowFixingSubgroup_iff_mulVec`: membership in terms of the standard basis
  vectors.
* `TauCeti.stabilizer_submatrix_one`: the stabiliser in `GL n R` of a standard frame.
* `TauCeti.columnRowFixingSubgroup_union_range`: `G^(P ∪ range f, Q)` is the stabiliser of the
  standard frame `(e_(f a))_a` in `G^(P,Q)`.
* `TauCeti.map_inverseTranspose_columnRowFixingSubgroup`: the inverse transpose maps `G^(P,Q)`
  onto `G^(Q,P)`.
* `TauCeti.comap_stabilizeGL_columnRowFixingSubgroup`: the preimage of `G_k^(P,Q)` under the
  stabilization from `GL_m`.
* `TauCeti.range_blockComplGL`: the block diagonal matrices `diag(1, g)` form `G^(T,T)`.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  §3.2 (the groups `G_n(P,Q)`) and Examples 3.5 (their actions on frames and the stabilisers of
  standard frames).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable (R : Type*) {n : Type*} [Fintype n] [DecidableEq n]

section Semiring

variable {R} [Semiring R]

/-- Membership in `G^(P,Q)` in terms of the standard basis vectors: `g e_j = e_j` for `j ∈ P`
and `e_i* g = e_i*` for `i ∈ Q`. -/
theorem mem_columnRowFixingSubgroup_iff_mulVec {P Q : Set n} {g : GL n R} :
    g ∈ columnRowFixingSubgroup R P Q ↔
      (∀ j ∈ P, (g : Matrix n n R) *ᵥ Pi.single j 1 = Pi.single j 1) ∧
        ∀ i ∈ Q, Pi.single i 1 ᵥ* (g : Matrix n n R) = Pi.single i 1 := by
  simp only [mem_columnRowFixingSubgroup_iff, mulVec_single_one, single_one_vecMul, funext_iff,
    col_apply, row_apply, Pi.single_apply, Matrix.one_apply]
  exact and_congr Iff.rfl <| forall₂_congr fun i _ ↦ forall_congr' fun j ↦ by
    simp only [@eq_comm _ j i]

end Semiring

/-! ## Stabilisers of standard frames -/

section CommRing

variable [CommRing R]

/-- The stabiliser in `GL n R` of the standard frame `(e_(f a))_a`, the `n × k` matrix whose
`a`-th column is the standard basis column `e_(f a)`, is the group `G^(range f, ∅)` fixing these
columns. -/
theorem stabilizer_submatrix_one {k : Type*} (f : k → n) :
    MulAction.stabilizer (GL n R) ((1 : Matrix n n R).submatrix id f) =
      columnRowFixingSubgroup R (Set.range f) ∅ := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def,
    mem_columnRowFixingSubgroup_iff, Set.forall_mem_range, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, and_true, ← Matrix.ext_iff]
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact forall_comm

/-- Adding the columns `e_(f a)` to `P` cuts `G^(P,Q)` down to the stabiliser of the standard
frame `(e_(f a))_a`: `G^(P ∪ range f, Q) = G^(P,Q) ∩ Stab(e_(f a))_a`. -/
theorem columnRowFixingSubgroup_union_range {k : Type*} (P Q : Set n) (f : k → n) :
    columnRowFixingSubgroup R (P ∪ Set.range f) Q =
      columnRowFixingSubgroup R P Q ⊓
        MulAction.stabilizer (GL n R) ((1 : Matrix n n R).submatrix id f) := by
  rw [stabilizer_submatrix_one, ← columnRowFixingSubgroup_union, Set.union_empty]

end CommRing

/-! ## The inverse transpose: columns and rows -/

section CommSemiring

variable [CommSemiring R]

open GeneralLinearGroup in
/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` carries `G^(P,Q)` into `G^(Q,P)`: the columns fixed by
`g` become rows fixed by `(g⁻¹)ᵀ`, and the rows fixed by `g` become columns. -/
theorem inverseTranspose_mem_columnRowFixingSubgroup_iff {P Q : Set n} {g : GL n R} :
    inverseTranspose g ∈ columnRowFixingSubgroup R Q P ↔ g ∈ columnRowFixingSubgroup R P Q := by
  rw [← inv_mem_iff (x := g)]
  simp only [mem_columnRowFixingSubgroup_iff_mulVec, coe_inverseTranspose, mulVec_transpose,
    vecMul_transpose]
  exact and_comm

open GeneralLinearGroup in
/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` maps `G^(P,Q)` onto `G^(Q,P)`. -/
theorem map_inverseTranspose_columnRowFixingSubgroup (P Q : Set n) :
    (columnRowFixingSubgroup R P Q).map (inverseTranspose : GL n R ≃* GL n R).toMonoidHom =
      columnRowFixingSubgroup R Q P := by
  ext g
  rw [Subgroup.mem_map_equiv, inverseTranspose_symm,
    ← inverseTranspose_mem_columnRowFixingSubgroup_iff, inverseTranspose_inverseTranspose]

end CommSemiring

/-! ## The upper inclusion along the stabilization -/

section Stabilize

variable [Ring R]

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
def stabilizeVanDerKallen {m k : ℕ} (h : m ≤ k) (P Q : Set (Fin k)) :
    columnRowFixingSubgroup R (Fin.castLE h ⁻¹' P) (Fin.castLE h ⁻¹' Q) →*
      columnRowFixingSubgroup R P Q :=
  ((stabilizeGL R h).comp (Subgroup.subtype _)).codRestrict _ fun g ↦
    Subgroup.mem_comap.1 <| (comap_stabilizeGL_columnRowFixingSubgroup R h P Q).ge g.property

variable {R}

/-- The upper inclusion is the stabilization `g ↦ diag(g, 1)` on underlying matrices. -/
@[simp]
theorem coe_stabilizeVanDerKallen_apply {m k : ℕ} (h : m ≤ k) (P Q : Set (Fin k))
    (g : columnRowFixingSubgroup R (Fin.castLE h ⁻¹' P) (Fin.castLE h ⁻¹' Q)) :
    (stabilizeVanDerKallen R h P Q g : GL (Fin k) R) = stabilizeGL R h g :=
  (rfl)

/-- The upper inclusion is injective. -/
theorem stabilizeVanDerKallen_injective {m k : ℕ} (h : m ≤ k) (P Q : Set (Fin k)) :
    Function.Injective (stabilizeVanDerKallen R h P Q) := fun g g' hgg' ↦
  Subtype.ext <| stabilizeGL_injective h <| by
    simpa using congrArg Subtype.val hgg'

end Stabilize

/-! ## The square groups -/

section Square

variable [Ring R] (T : Set n) [DecidablePred (· ∈ T)]

/-- A matrix of the square group `G^(T,T)`, decomposed into blocks along `T` and its complement,
has the identity matrix as its three blocks touching `T`. -/
private theorem exists_reindexGL_eq_fromBlocks_of_mem {g : GL n R}
    (hg : g ∈ columnRowFixingSubgroup R T T) :
    ∃ D : Matrix (Tᶜ : Set n) (Tᶜ : Set n) R,
      ↑((Equiv.Set.sumCompl T).symm.reindexGL R g) = fromBlocks (1 : Matrix T T R) 0 0 D := by
  set g' : Matrix (T ⊕ (Tᶜ : Set n)) (T ⊕ (Tᶜ : Set n)) R :=
    ↑((Equiv.Set.sumCompl T).symm.reindexGL R g)
  obtain ⟨hP, hQ⟩ := mem_columnRowFixingSubgroup_iff.1 hg
  refine ⟨g'.toBlocks₂₂, ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks g']
  congr 1 <;> ext i j
  · simpa [g', toBlocks₁₁, Matrix.one_apply, Subtype.ext_iff] using hQ i i.property j
  · simpa [g', toBlocks₁₂, Matrix.one_apply, ne_of_mem_of_not_mem i.property j.property] using
      hQ i i.property j
  · simpa [g', toBlocks₂₁, Matrix.one_apply, (ne_of_mem_of_not_mem j.property i.property).symm]
      using hP j j.property i

/-- The block diagonal matrices `diag(1, g)` are exactly the square group `G^(T,T)`. -/
theorem range_blockComplGL : (blockComplGL R T).range = columnRowFixingSubgroup R T T := by
  ext g
  constructor
  · rintro ⟨g', rfl⟩
    exact mem_columnRowFixingSubgroup_iff.2
      ⟨fun j hj i ↦ by simp [coe_blockComplGL_apply, hj],
        fun i hi j ↦ by simp [coe_blockComplGL_apply, hi]⟩
  · intro hg
    obtain ⟨D, hD⟩ := exists_reindexGL_eq_fromBlocks_of_mem (R := R) (T := T) hg
    obtain ⟨u, -, hu⟩ := exists_fromBlocksGL_one_eq hD
    refine ⟨u, ((Equiv.Set.sumCompl T).symm.reindexGL R).injective ?_⟩
    rw [reindexGL_symm_blockComplGL, hu]

/-- The square group `G^(T,T)`, the invertible matrices fixing the standard basis columns and
rows indexed by `T`, is the general linear group of the coordinates outside `T`: its elements
are the block diagonal matrices `diag(1, g)`. -/
def columnRowFixingSubgroupEquiv : columnRowFixingSubgroup R T T ≃* GL (Tᶜ : Set n) R :=
  ((MonoidHom.ofInjective (blockComplGL_injective R T)).trans
    (MulEquiv.subgroupCongr (range_blockComplGL R T))).symm

variable {R T}

/-- The inverse of `columnRowFixingSubgroupEquiv` is the block diagonal embedding
`g ↦ diag(1, g)`. -/
@[simp]
theorem coe_columnRowFixingSubgroupEquiv_symm (g : GL (Tᶜ : Set n) R) :
    ((columnRowFixingSubgroupEquiv R T).symm g : GL n R) = blockComplGL R T g := by
  simp [columnRowFixingSubgroupEquiv, MonoidHom.ofInjective_apply]

/-- The inverse of `columnRowFixingSubgroupEquiv` places `g` in the block of the coordinates
outside `T` and fills the rest with the identity matrix. -/
theorem coe_columnRowFixingSubgroupEquiv_symm_apply (g : GL (Tᶜ : Set n) R) (i j : n) :
    (((columnRowFixingSubgroupEquiv R T).symm g : GL n R) : Matrix n n R) i j =
      if hij : i ∉ T ∧ j ∉ T then (g : Matrix (Tᶜ : Set n) (Tᶜ : Set n) R) ⟨i, hij.1⟩ ⟨j, hij.2⟩
      else (1 : Matrix n n R) i j := by
  rw [coe_columnRowFixingSubgroupEquiv_symm, coe_blockComplGL_apply]

/-- `columnRowFixingSubgroupEquiv` sends a matrix of `G^(T,T)` to its block of the coordinates
outside `T`. -/
@[simp]
theorem coe_columnRowFixingSubgroupEquiv_apply (g : columnRowFixingSubgroup R T T) :
    (columnRowFixingSubgroupEquiv R T g : Matrix (Tᶜ : Set n) (Tᶜ : Set n) R) =
      ((g : GL n R) : Matrix n n R).submatrix Subtype.val Subtype.val := by
  ext i j
  have h := coe_columnRowFixingSubgroupEquiv_symm_apply (columnRowFixingSubgroupEquiv R T g) i j
  simp only [MulEquiv.symm_apply_apply, Set.notMem_of_mem_compl i.property,
    Set.notMem_of_mem_compl j.property, not_false_eq_true, and_self, dite_true] at h
  exact h.symm

end Square

end TauCeti
