/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.GroupTheory.SemidirectProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- Non-public: the counting argument passes through the quotient by the kernel.
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Groups of invertible block triangular matrices and their orders

For a ranking `b : m → α` of the indices of a square matrix by a linear order, the invertible
matrices that are block upper triangular for `b` (`Matrix.BlockTriangular`) form the subgroup
`TauCeti.blockTriangularGroup R b` of `GL m R`, the standard parabolic subgroup with the blocks
`{i | b i = a}`. Reading off the diagonal blocks is a surjective homomorphism onto the Levi
factor `∏ₐ GL {i // b i = a} R`, whose kernel, the unipotent radical, is in bijection with the
entries strictly above the diagonal blocks. Over any commutative ring `R` this gives

`#P = ∏ₐ #GL {i // b i = a} R · #R ^ #{(i, j) | b i < b j}`

(`TauCeti.natCard_blockTriangularGroup`). It is stated with `Nat.card`, so that it needs no
finiteness assumption on `R`.

The case of one block indexed by `N` followed by `j` blocks indexed by `T`
(`TauCeti.natCard_blockTriangularGroup_sum`) is the order
`#GL N R · #GL T R ^ j · #R ^ e`, where `e = #N · j · #T + (j.choose 2) · #T²`.
These are the block sizes of the level groups of a chain of theta lifts.

When a group `G` acts on `R` by ring automorphisms, `TauCeti.glMapMulAut` preserves
`blockTriangularGroup R b`, giving the semidirect parabolic subgroup
`TauCeti.semidirectBlockTriangularGroup` inside `GL n R ⋊ G` and its diagonal-block projections
`TauCeti.semidirectDiagBlock`, used for parabolic induction in Shintani descent.

## Main declarations

* `TauCeti.BlockTriangularGroup.diagBlocks`: the homomorphism to the product of the general
  linear groups of the diagonal blocks, with `TauCeti.BlockTriangularGroup.diagBlocks_surjective`
  and `TauCeti.BlockTriangularGroup.mem_ker_diagBlocks_iff`.
* `TauCeti.BlockTriangularGroup.blockDiagonalHom`: the block diagonal embedding of this product, a
  section of `diagBlocks`. Its values lie in the Levi subgroup
  (`TauCeti.BlockTriangularGroup.blockDiagonalHom_mem_leviSubgroup`), and it is compatible with
  ring homomorphisms (`TauCeti.BlockTriangularGroup.map_blockDiagonalHom`).
* `TauCeti.BlockTriangularGroup.reindex`: the isomorphism of block triangular groups given by a
  relabelling of the indices.
* `TauCeti.BlockTriangularGroup.det_diagBlock_inclusion`: for a monotone ranking, the determinants
  of the diagonal blocks of an invertible upper triangular matrix are products of diagonal entries.
* `TauCeti.BlockTriangularGroup.reindexDiagBlock`: the diagonal block `a`, numbered by an
  embedding `e` onto `{i | b i = a}`, with `TauCeti.BlockTriangularGroup.reindexDiagBlock_apply`.
* `TauCeti.BlockTriangularGroup.kerDiagBlocksEquiv`: its kernel is in bijection with the families
  of entries `(i, j)` with `b i < b j`, through the unit diagonal matrices
  `TauCeti.BlockTriangularGroup.blockUnipotentGL`.
* `TauCeti.sumIsRightLeviEquiv`: for the two blocks of `m ⊕ n` ranked by `Sum.isRight`, the Levi
  factor is `GL m R × GL n R`.
* `TauCeti.BlockTriangularGroup.val_det_diagBlock_isLeft_true`: for the two blocks of `ι ⊕ κ`
  ranked by `Sum.isLeft`, the diagonal block at `true` has the determinant of the upper-left block.
* `TauCeti.blockUpperGL`: the invertible two-block upper-triangular matrix `fromBlocks a M 0 b` in
  `GL (m ⊕ n) S`.
* `TauCeti.natCard_blockTriangularGroup`: the order of the group.
* `TauCeti.BlockTriangularGroup.ker_diagBlocks`: the kernel is the block upper unitriangular
  subgroup viewed inside the block triangular group.
* `TauCeti.natCard_unitriangularSubgroup`: the order of the block upper unitriangular subgroup.
* `TauCeti.natCard_blockTriangularGroup_sum`: the order for the blocks `N, T, …, T`.
* `TauCeti.semidirectBlockTriangularGroup` and `TauCeti.semidirectDiagBlock`: the parabolic
  subgroup `blockTriangularGroup R b ⋊ G` of `GL n R ⋊ G` and its Levi projection to each
  diagonal block, used for induction in Shintani descent.

## References

* The case of the blocks `N, T, …, T` is adapted from grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic, PBC), `src/New/Determinant/Chain/TriangleNorms.lean`,
  `New.exists_card_parabolic_blockNumber_eq`, which proves it by induction on `j`.
-/

public section

open Matrix

namespace TauCeti

universe u

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] {R : Type*} [CommRing R]
  {b : m → α}

namespace BlockTriangularGroup

variable (b) in
/-- The diagonal block `a` of an invertible block triangular matrix, as an invertible matrix:
a homomorphism `P →* GL {i // b i = a} R`. -/
def diagBlock (a : α) : blockTriangularGroup R b →* GL {i // b i = a} R where
  toFun g :=
    { val := ((g : GL m R) : Matrix m m R).toSquareBlock b a
      inv := (((g : GL m R)⁻¹ : GL m R) : Matrix m m R).toSquareBlock b a
      val_inv := by
        rw [← BlockTriangular.toSquareBlock_mul (mem_blockTriangularGroup_iff.mp g.property)
          (mem_blockTriangularGroup_iff.mp (inv_mem g.property)), ← Units.val_mul,
          mul_inv_cancel, Units.val_one, toSquareBlock_one]
      inv_val := by
        rw [← BlockTriangular.toSquareBlock_mul
          (mem_blockTriangularGroup_iff.mp (inv_mem g.property))
          (mem_blockTriangularGroup_iff.mp g.property), ← Units.val_mul,
          inv_mul_cancel, Units.val_one, toSquareBlock_one] }
  map_one' := Units.ext (toSquareBlock_one b a)
  map_mul' g h := Units.ext <| BlockTriangular.toSquareBlock_mul
    (mem_blockTriangularGroup_iff.mp g.property) (mem_blockTriangularGroup_iff.mp h.property) a

/-- The matrix of `diagBlock b a g` is the diagonal block `a` of `g`. -/
@[simp]
theorem coe_diagBlock (a : α) (g : blockTriangularGroup R b) :
    (diagBlock b a g : Matrix {i // b i = a} {i // b i = a} R) =
      ((g : GL m R) : Matrix m m R).toSquareBlock b a := by
  simp [diagBlock]

/-- For a monotone ranking, the diagonal block `a` of an invertible upper triangular matrix has as
determinant the product of the diagonal entries with label `a`. -/
theorem det_diagBlock_inclusion {m : Type*} [Fintype m] [LinearOrder m] {b : m → α}
    (hb : Monotone b) (a : α) (p : upperTriangularGroup m R) :
    GeneralLinearGroup.det (diagBlock b a
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup hb) p)) =
      ∏ i : {i // b i = a}, UpperTriangularGroup.diag p i.val := by
  have htri : ((p : GL m R).val.toSquareBlock b a).IsUpperTriangular :=
    (UpperTriangularGroup.mem_iff.mp p.property).submatrix
  ext
  simp [det_of_isUpperTriangular htri, UpperTriangularGroup.diag_apply_val]

/-- For the identity ranking, the diagonal blocks of an invertible upper triangular matrix are its
diagonal entries. -/
@[simp]
theorem det_diagBlock_id {m : Type*} [Fintype m] [LinearOrder m] (i : m)
    (p : upperTriangularGroup m R) :
    GeneralLinearGroup.det (diagBlock id i
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p)) =
      UpperTriangularGroup.diag p i :=
  Units.ext <| by
    rw [GeneralLinearGroup.val_det_apply, coe_diagBlock, det_toSquareBlock_id,
      UpperTriangularGroup.diag_apply_val, Subgroup.coe_inclusion]

/-- The invertible diagonal block of a Levi matrix at the label `a`. -/
def leviDiagBlock {C : GL m R} (hC : C ∈ leviSubgroup b R) (a : α) : GL {i // b i = a} R :=
  diagBlock b a ⟨C, leviSubgroup_le_blockTriangularGroup hC⟩

/-- The matrix of a Levi diagonal block is the corresponding square submatrix. -/
@[simp]
theorem coe_leviDiagBlock {C : GL m R} (hC : C ∈ leviSubgroup b R) (a : α) :
    (leviDiagBlock hC a).val = C.val.toSquareBlock b a := by
  rw [leviDiagBlock, coe_diagBlock]

/-- Entries of a Levi diagonal block are the corresponding entries of the original matrix. -/
@[simp↓]
theorem leviDiagBlock_val_apply {C : GL m R} (hC : C ∈ leviSubgroup b R) (a : α)
    (i j : {i // b i = a}) : (leviDiagBlock hC a).val i j = C.val i.val j.val := by
  rw [coe_leviDiagBlock, Matrix.toSquareBlock_def, Matrix.toBlock_apply]

/-- The diagonal block `a` of an invertible block triangular matrix, with its indices numbered
by `e`. -/
def reindexDiagBlock {r : Type*} [Fintype r] [DecidableEq r] {e : r ↪ m} {a : α}
    (he : ∀ i, b i = a ↔ i ∈ Set.range e) : blockTriangularGroup R b →* GL r R :=
  (((Equiv.subtypeEquivRight he).trans e.toEquivRange.symm).reindexGL R).toMonoidHom.comp
    (diagBlock b a)

/-- The diagonal block `a`, numbered by `e`, is the submatrix along `e`. -/
@[simp]
theorem coe_reindexDiagBlock {r : Type*} [Fintype r] [DecidableEq r] {e : r ↪ m} {a : α}
    (he : ∀ i, b i = a ↔ i ∈ Set.range e) (g : blockTriangularGroup R b) :
    (reindexDiagBlock he g : Matrix r r R) = ((g : GL m R) : Matrix m m R).submatrix e e := by
  ext i j
  simp [reindexDiagBlock, toSquareBlock_def]

/-- The diagonal block `a`, numbered by `e`, is the diagonal block `a` reindexed along `e`. -/
theorem reindexDiagBlock_apply {r : Type*} [Fintype r] [DecidableEq r] {e : r ↪ m} {a : α}
    (he : ∀ i, b i = a ↔ i ∈ Set.range e) (g : blockTriangularGroup R b) :
    reindexDiagBlock he g =
      ((Equiv.subtypeEquivRight he).trans e.toEquivRange.symm).reindexGL R (diagBlock b a g) := by
  ext i j
  simp [Equiv.coe_reindexGL, toSquareBlock_def]

/-- For the two blocks of `ι ⊕ κ` ranked by `Sum.isLeft`, the diagonal block at `true` has the
determinant of the upper-left block. -/
theorem val_det_diagBlock_isLeft_true {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (g : blockTriangularGroup R (Sum.isLeft : ι ⊕ κ → Bool)) :
    (GeneralLinearGroup.det (diagBlock Sum.isLeft true g) : R) =
      ((g : GL (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R).toBlocks₁₁.det := by
  rw [GeneralLinearGroup.val_det_apply, coe_diagBlock, det_toSquareBlock_isLeft_true]

variable (R b) in
/-- The diagonal blocks of an invertible block triangular matrix: the projection
`P →* ∏ₐ GL {i // b i = a} R` of the parabolic subgroup onto its Levi factor. -/
def diagBlocks : blockTriangularGroup R b →* ((a : α) → GL {i // b i = a} R) :=
  MonoidHom.pi (diagBlock b)

/-- The component `a` of `diagBlocks R b g` is `diagBlock b a g`. -/
@[simp]
theorem diagBlocks_apply (g : blockTriangularGroup R b) (a : α) :
    diagBlocks R b g a = diagBlock b a g := by
  simp [diagBlocks]

section Section

variable [Fintype α]

variable (R b) in
/-- The block diagonal embedding of the Levi factor `∏ₐ GL {i // b i = a} R` in the parabolic
subgroup, a section of `diagBlocks`: `blockDiagonal'` reindexed along `Equiv.sigmaFiberEquiv b`. -/
noncomputable def blockDiagonalHom : ((a : α) → GL {i // b i = a} R) →* blockTriangularGroup R b :=
  ((Units.map ((reindexRingEquiv R (Equiv.sigmaFiberEquiv b)).toMonoidHom.comp
      (blockDiagonal'RingHom (fun a => {i // b i = a}) R).toMonoidHom)).comp
    MulEquiv.piUnits.symm.toMonoidHom).codRestrict _ fun g =>
      mem_blockTriangularGroup_iff.mpr <| blockTriangular_reindex_blockDiagonal' fun a => (g a).val

/-- The matrix of `blockDiagonalHom R b g` is the block diagonal matrix with the diagonal blocks
`g a`, reindexed along `Equiv.sigmaFiberEquiv b`. -/
@[simp]
theorem coe_blockDiagonalHom (g : (a : α) → GL {i // b i = a} R) :
    ((blockDiagonalHom R b g : GL m R) : Matrix m m R) =
      reindex (Equiv.sigmaFiberEquiv b) (Equiv.sigmaFiberEquiv b)
        (blockDiagonal' fun a => (g a : Matrix {i // b i = a} {i // b i = a} R)) := by
  rfl

/-- The entry `(i, j)` of `blockDiagonalHom R b g` is the corresponding entry of the block of `i` if
`i` and `j` lie in the same block, and zero otherwise. -/
theorem coe_blockDiagonalHom_apply (g : (a : α) → GL {i // b i = a} R) (i j : m) :
    (blockDiagonalHom R b g : GL m R) i j =
      if h : b j = b i then g (b i) ⟨i, rfl⟩ ⟨j, h⟩ else 0 := by
  rw [coe_blockDiagonalHom]
  split_ifs with h
  · simpa [toSquareBlock_def] using congr_fun₂
      (toSquareBlock_reindex_blockDiagonal' (fun a ↦ (g a).val) (b i)) ⟨i, rfl⟩ ⟨j, h⟩
  · have hsymm (i : m) : (Equiv.sigmaFiberEquiv b).symm i = ⟨b i, i, rfl⟩ :=
      (Equiv.sigmaFiberEquiv b).symm_apply_eq.2 (by simp)
    rw [reindex_apply, submatrix_apply, hsymm, hsymm]
    exact blockDiagonal'_apply_ne _ _ _ (Ne.symm h)

/-- The block diagonal matrix of a family of invertible blocks lies in the Levi subgroup. -/
theorem blockDiagonalHom_mem_leviSubgroup (g : (a : α) → GL {i // b i = a} R) :
    (blockDiagonalHom R b g : GL m R) ∈ leviSubgroup b R :=
  (mem_leviSubgroup b).2 fun i j hij ↦ by rw [coe_blockDiagonalHom_apply, dite_eq_right hij.symm]

/-- The block diagonal embedding commutes with the entrywise map of a ring homomorphism. -/
@[simp]
theorem map_blockDiagonalHom {S : Type*} [CommRing S] (f : R →+* S)
    (g : (a : α) → GL {i // b i = a} R) :
    GeneralLinearGroup.map f (blockDiagonalHom R b g : GL m R) =
      (blockDiagonalHom S b fun a ↦ GeneralLinearGroup.map f (g a) : GL m S) := by
  ext i j
  simp only [GeneralLinearGroup.map_apply, coe_blockDiagonalHom_apply, apply_dite f, map_zero]

/-- The block diagonal matrix whose blocks are the restrictions of an invertible diagonal matrix is
that diagonal matrix. -/
@[simp]
theorem blockDiagonalHom_diagonal (d : m → Rˣ) :
    (blockDiagonalHom R b fun _ ↦ GeneralLinearGroup.diagonal fun i ↦ d i : GL m R) =
      GeneralLinearGroup.diagonal d := by
  ext i j
  rw [coe_blockDiagonalHom_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- The block diagonal embedding is a section of the diagonal blocks. -/
@[simp]
theorem diagBlocks_blockDiagonalHom (g : (a : α) → GL {i // b i = a} R) :
    diagBlocks R b (blockDiagonalHom R b g) = g := by
  funext a
  ext : 1
  rw [diagBlocks_apply, coe_diagBlock, coe_blockDiagonalHom]
  exact toSquareBlock_reindex_blockDiagonal' (fun a => (g a).val) a

end Section

/-- The diagonal blocks of the invertible block triangular matrices are arbitrary. -/
theorem diagBlocks_surjective [Finite α] : Function.Surjective (diagBlocks R b) := by
  have := Fintype.ofFinite α
  exact fun g => ⟨blockDiagonalHom R b g, diagBlocks_blockDiagonalHom g⟩

/-- An invertible block triangular matrix lies in the kernel of `diagBlocks`, the unipotent
radical, exactly when its diagonal blocks are identity matrices. -/
theorem mem_ker_diagBlocks_iff {g : blockTriangularGroup R b} :
    g ∈ (diagBlocks R b).ker ↔
      ∀ i j, b i = b j → ((g : GL m R) : Matrix m m R) i j = (1 : Matrix m m R) i j := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg i j hij
    refine apply_eq_of_toSquareBlock_eq (fun a => ?_) hij
    rw [← coe_diagBlock, ← diagBlocks_apply, hg]
    simp
  · intro hg
    funext a
    ext : 1
    rw [diagBlocks_apply, coe_diagBlock, Pi.one_apply, Units.val_one, ← toSquareBlock_one b a]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    exact hg i j (hi.trans hj.symm)

section Reindex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Reindexing `GL` along `e : m ≃ n` carries `blockTriangularGroup R b` onto
`blockTriangularGroup R (b ∘ e.symm)`. -/
@[simp]
theorem map_reindex (e : m ≃ n) (b : m → α) :
    (blockTriangularGroup R b).map (GeneralLinearGroup.reindex R e : _ →* _) =
      blockTriangularGroup R (b ∘ e.symm) := by
  ext g
  rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, mem_blockTriangularGroup_iff,
    mem_blockTriangularGroup_iff, ← blockTriangular_reindex_iff]
  simp

/-- A relabelling `e : m ≃ n` of the indices identifies the block upper triangular group of the
ranking `b` of `m` with that of the ranking `b ∘ e.symm` of `n`. -/
def reindex (e : m ≃ n) (b : m → α) :
    blockTriangularGroup R b ≃* blockTriangularGroup R (b ∘ e.symm) :=
  ((GeneralLinearGroup.reindex R e).subgroupMap _).trans <|
    MulEquiv.subgroupCongr (map_reindex e b)

/-- The relabelling isomorphism relabels the rows and columns. -/
@[simp]
theorem coe_reindex (e : m ≃ n) (p : blockTriangularGroup R b) :
    (reindex e b p : GL n R) = GeneralLinearGroup.reindex R e p :=
  (rfl)

/-- The inverse of the relabelling isomorphism relabels the rows and columns by the inverse. -/
@[simp]
theorem coe_reindex_symm (e : m ≃ n) (p : blockTriangularGroup R (b ∘ e.symm)) :
    ((reindex e b).symm p : GL m R) = GeneralLinearGroup.reindex R e.symm p := by
  obtain ⟨q, rfl⟩ := (reindex e b).surjective p
  rw [MulEquiv.symm_apply_apply, coe_reindex, ← GeneralLinearGroup.symm_reindex,
    MulEquiv.symm_apply_apply]

/-- Relabelling the indices preserves the unipotent radicals. -/
theorem reindex_mem_ker_diagBlocks_iff (e : m ≃ n) (p : blockTriangularGroup R b) :
    reindex e b p ∈ (diagBlocks R (b ∘ e.symm)).ker ↔ p ∈ (diagBlocks R b).ker := by
  rw [mem_ker_diagBlocks_iff, mem_ker_diagBlocks_iff]
  simp [e.forall_congr_left, Matrix.one_apply]

/-- Reindexing the indices along `e : m ≃ n` preserves the index of `blockTriangularGroup`. -/
@[simp]
theorem index_comp_symm (e : m ≃ n) (b : m → α) :
    (blockTriangularGroup R (b ∘ e.symm)).index = (blockTriangularGroup R b).index := by
  rw [← map_reindex e b, Subgroup.index_map_equiv]

/-- Reindexing along an equivalence of indices that preserves strict order of rankings preserves
the index of `blockTriangularGroup`. -/
theorem index_eq_of_lt_iff {β : Type*} [LinearOrder β] (e : m ≃ n) {b : m → α} {c : n → β}
    (h : ∀ i j, c (e i) < c (e j) ↔ b i < b j) :
    (blockTriangularGroup R b).index = (blockTriangularGroup R c).index := by
  have heq : blockTriangularGroup R (b ∘ e.symm) = blockTriangularGroup R c :=
    le_antisymm
      (blockTriangularGroup_le_of_lt_imp_lt fun i j hij ↦
        (h (e.symm i) (e.symm j)).mp (by simpa only [Equiv.apply_symm_apply] using hij))
      (blockTriangularGroup_le_of_lt_imp_lt fun i j hij ↦ by
        simpa only [Equiv.apply_symm_apply] using (h (e.symm i) (e.symm j)).mpr hij)
  rw [← index_comp_symm e b, heq]

end Reindex

/-- The unit diagonal matrix with the entries `N` above the diagonal blocks, as an element of
`GL m R`. -/
noncomputable def blockUnipotentGL (N : {p : m × m // b p.1 < b p.2} → R) : GL m R :=
  ((isUnit_iff_isUnit_det _).mpr
      (blockUnitriangular_unitDiagonalMatrixOfEntries (fun _ h => h) N).isUnit_det :
    IsUnit (unitDiagonalMatrixOfEntries (fun p : m × m => b p.1 < b p.2) N)).unit

/-- The matrix of `blockUnipotentGL N` is the unit diagonal matrix with the entries `N`. -/
@[simp]
theorem coe_blockUnipotentGL (N : {p : m × m // b p.1 < b p.2} → R) :
    (blockUnipotentGL N : Matrix m m R) =
      unitDiagonalMatrixOfEntries (fun p : m × m => b p.1 < b p.2) N := by
  simp [blockUnipotentGL]

variable (R b) in
/-- The unipotent radical, the kernel of `diagBlocks`, is in bijection with the families of
entries at the positions `(i, j)` with `b i < b j`. -/
noncomputable def kerDiagBlocksEquiv :
    (diagBlocks R b).ker ≃ ({p : m × m // b p.1 < b p.2} → R) where
  toFun g p := (((g : blockTriangularGroup R b) : GL m R) : Matrix m m R) p.val.1 p.val.2
  invFun N :=
    ⟨⟨blockUnipotentGL N, by
        simpa using
          (blockUnitriangular_unitDiagonalMatrixOfEntries (fun _ h => h) N).blockTriangular⟩,
      mem_ker_diagBlocks_iff.mpr fun _ _ hij => by
        rw [coe_blockUnipotentGL]
        exact (blockUnitriangular_unitDiagonalMatrixOfEntries (fun _ h => h) N).apply_of_eq hij⟩
  left_inv g := by
    refine Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
    rw [coe_blockUnipotentGL]
    by_cases h_eq : i = j
    · subst h_eq
      rw [unitDiagonalMatrixOfEntries_apply_self,
        mem_ker_diagBlocks_iff.mp g.property i i rfl, one_apply_eq]
    by_cases h_lt : b i < b j
    · exact unitDiagonalMatrixOfEntries_apply_of_mem _ _ h_eq h_lt
    rw [unitDiagonalMatrixOfEntries_apply_of_notMem _ _ h_eq h_lt]
    rcases (not_lt.mp h_lt).eq_or_lt with h | h
    · rw [mem_ker_diagBlocks_iff.mp g.property i j h.symm, one_apply_ne h_eq]
    · rw [mem_blockTriangularGroup_iff.mp g.val.property h]
  right_inv N := by
    funext p
    exact unitDiagonalMatrixOfEntries_apply_of_mem _ N (ne_of_apply_ne b p.property.ne)
      p.property

/-- `kerDiagBlocksEquiv R b g` is the family of the entries of `g` above the diagonal blocks. -/
@[simp]
theorem kerDiagBlocksEquiv_apply (g : (diagBlocks R b).ker) (p : {p : m × m // b p.1 < b p.2}) :
    kerDiagBlocksEquiv R b g p =
      (((g : blockTriangularGroup R b) : GL m R) : Matrix m m R) p.val.1 p.val.2 := by
  rfl

/-- The element of the unipotent radical with the entries `N` above the diagonal blocks is
`blockUnipotentGL N`. -/
@[simp]
theorem coe_kerDiagBlocksEquiv_symm_apply (N : {p : m × m // b p.1 < b p.2} → R) :
    ((((kerDiagBlocksEquiv R b).symm N : (diagBlocks R b).ker) : blockTriangularGroup R b) :
      GL m R) = blockUnipotentGL N := by
  rfl

end BlockTriangularGroup

section SumIsRight

variable {m n S : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing S]

variable (m n S) in
/-- The Levi factor of the ranking `Sum.isRight` of `m ⊕ n` is `GL_m × GL_n`: the diagonal block of
`false` is indexed by the left summand and that of `true` by the right summand. -/
def sumIsRightLeviEquiv :
    ((a : Bool) → GL {i : m ⊕ n // i.isRight = a} S) ≃* GL m S × GL n S where
  toFun h :=
    (GeneralLinearGroup.reindex S
        ((Equiv.subtypeEquivRight fun _ ↦ Sum.isRight_eq_false).trans Equiv.sumIsLeft) (h false),
      GeneralLinearGroup.reindex S Equiv.sumIsRight (h true))
  invFun p
    | false => (GeneralLinearGroup.reindex S
        ((Equiv.subtypeEquivRight fun _ ↦ Sum.isRight_eq_false).trans Equiv.sumIsLeft)).symm p.1
    | true => (GeneralLinearGroup.reindex S Equiv.sumIsRight).symm p.2
  left_inv _ := funext fun
    | false => MulEquiv.symm_apply_apply _ _
    | true => MulEquiv.symm_apply_apply _ _
  right_inv _ := Prod.ext (MulEquiv.apply_symm_apply _ _) (MulEquiv.apply_symm_apply _ _)
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-- The first component of `sumIsRightLeviEquiv` reindexes the `false` block along `Sum.inl`. -/
theorem sumIsRightLeviEquiv_apply_fst (h : (a : Bool) → GL {i : m ⊕ n // i.isRight = a} S) :
    (sumIsRightLeviEquiv m n S h).1 =
      GeneralLinearGroup.reindex S
        ((Equiv.subtypeEquivRight fun _ ↦ Sum.isRight_eq_false).trans Equiv.sumIsLeft) (h false) :=
  (rfl)

/-- The second component of `sumIsRightLeviEquiv` reindexes the `true` block along `Sum.inr`. -/
theorem sumIsRightLeviEquiv_apply_snd (h : (a : Bool) → GL {i : m ⊕ n // i.isRight = a} S) :
    (sumIsRightLeviEquiv m n S h).2 = GeneralLinearGroup.reindex S Equiv.sumIsRight (h true) :=
  (rfl)

/-- The first component of `sumIsRightLeviEquiv` is the block of `false`, indexed by `m`. -/
@[simp]
theorem coe_sumIsRightLeviEquiv_apply_fst (h : (a : Bool) → GL {i : m ⊕ n // i.isRight = a} S)
    (i j : m) :
    ((sumIsRightLeviEquiv m n S h).1 : Matrix m m S) i j =
      ((h false : GL {i : m ⊕ n // i.isRight = false} S) :
        Matrix {i : m ⊕ n // i.isRight = false} {i : m ⊕ n // i.isRight = false} S)
        ⟨Sum.inl i, rfl⟩ ⟨Sum.inl j, rfl⟩ :=
  (rfl)

/-- The second component of `sumIsRightLeviEquiv` is the block of `true`, indexed by `n`. -/
@[simp]
theorem coe_sumIsRightLeviEquiv_apply_snd (h : (a : Bool) → GL {i : m ⊕ n // i.isRight = a} S)
    (i j : n) :
    ((sumIsRightLeviEquiv m n S h).2 : Matrix n n S) i j =
      ((h true : GL {i : m ⊕ n // i.isRight = true} S) :
        Matrix {i : m ⊕ n // i.isRight = true} {i : m ⊕ n // i.isRight = true} S)
        ⟨Sum.inr i, rfl⟩ ⟨Sum.inr j, rfl⟩ :=
  (rfl)

/-- The inverse of `sumIsRightLeviEquiv` puts the first component in the block of `false`. -/
@[simp]
theorem coe_sumIsRightLeviEquiv_symm_apply_false (p : GL m S × GL n S) (i j : m) :
    (((sumIsRightLeviEquiv m n S).symm p false : GL {i : m ⊕ n // i.isRight = false} S) :
        Matrix {i : m ⊕ n // i.isRight = false} {i : m ⊕ n // i.isRight = false} S)
        ⟨Sum.inl i, rfl⟩ ⟨Sum.inl j, rfl⟩ =
      (p.1 : Matrix m m S) i j :=
  (rfl)

/-- The inverse of `sumIsRightLeviEquiv` puts the second component in the block of `true`. -/
@[simp]
theorem coe_sumIsRightLeviEquiv_symm_apply_true (p : GL m S × GL n S) (i j : n) :
    (((sumIsRightLeviEquiv m n S).symm p true : GL {i : m ⊕ n // i.isRight = true} S) :
        Matrix {i : m ⊕ n // i.isRight = true} {i : m ⊕ n // i.isRight = true} S)
        ⟨Sum.inr i, rfl⟩ ⟨Sum.inr j, rfl⟩ =
      (p.2 : Matrix n n S) i j :=
  (rfl)

/-- The invertible block upper-triangular matrix `fromBlocks a M 0 b` as an element of
`GL (m ⊕ n) S`. -/
noncomputable def blockUpperGL (a : GL m S) (M : Matrix m n S) (b : GL n S) : GL (m ⊕ n) S :=
  (isUnit_fromBlocks_zero₂₁ (A := (a : Matrix m m S)) (B := M)
    (D := (b : Matrix n n S)).mpr ⟨a.isUnit, b.isUnit⟩).unit

/-- The underlying matrix of `blockUpperGL a M b` is `fromBlocks a M 0 b`. -/
@[simp]
theorem coe_blockUpperGL (a : GL m S) (M : Matrix m n S) (b : GL n S) :
    (blockUpperGL a M b : Matrix (m ⊕ n) (m ⊕ n) S) =
      fromBlocks (a : Matrix m m S) M 0 (b : Matrix n n S) :=
  IsUnit.unit_spec _

end SumIsRight

open BlockTriangularGroup

/-- **The order of a block triangular group.** The invertible matrices that are block upper
triangular for a ranking `b : m → α` by a finite linear order form a group of order
`∏ₐ #GL {i // b i = a} R · #R ^ #{(i, j) | b i < b j}`. -/
theorem natCard_blockTriangularGroup [Fintype α] (b : m → α) :
    Nat.card (blockTriangularGroup R b) =
      (∏ a, Nat.card (GL {i // b i = a} R)) *
        Nat.card R ^ Nat.card {p : m × m // b p.1 < b p.2} := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (diagBlocks R b).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ diagBlocks_surjective).toEquiv,
    Nat.card_pi, Nat.card_congr (kerDiagBlocksEquiv R b), Nat.card_fun]

/-- The kernel of the diagonal-block map is the block upper unitriangular subgroup,
viewed as a subgroup of the block triangular group. -/
theorem BlockTriangularGroup.ker_diagBlocks (b : m → α) :
    (diagBlocks R b).ker = (unitriangularSubgroup b R).subgroupOf (blockTriangularGroup R b) := by
  ext g
  simp only [mem_ker_diagBlocks_iff, Subgroup.mem_subgroupOf, mem_unitriangularSubgroup,
    blockUnitriangular_iff, mem_blockTriangularGroup_iff.mp g.property, true_and]

/-- The order of the block upper unitriangular subgroup: each entry strictly above the
block diagonal is free. This count does not need the type of block labels to be finite.
For an infinite ring, `Nat.card` is zero unless there are no free entries.

This is the analogue of `New.card_unitriangular` in
[grh-lean, `ReducedGroups.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/ReducedGroups.lean). -/
theorem natCard_unitriangularSubgroup (b : m → α) :
    Nat.card (unitriangularSubgroup b R) = Nat.card R ^ Nat.card {p : m × m // b p.1 < b p.2} := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (unitriangularSubgroup_le_blockTriangularGroup b (R := R))).toEquiv, ← ker_diagBlocks,
    Nat.card_congr (kerDiagBlocksEquiv R b), Nat.card_fun]

section Sum

variable {N T : Type*} {j : ℕ}

/-- The block `0` of `N ⊕ Fin j × T`, ranked by `Sum.elim 0 (·.1.succ)`, is `N`. -/
private def sumBlockZeroEquiv :
    {i : N ⊕ Fin j × T // Sum.elim (fun _ => 0) (fun p => p.1.succ) i = (0 : Fin (j + 1))} ≃ N where
  toFun i := match i with
    | ⟨.inl x, _⟩ => x
    | ⟨.inr p, h⟩ => absurd h (Fin.succ_ne_zero _)
  invFun x := ⟨.inl x, rfl⟩
  left_inv := by
    rintro ⟨x | p, h⟩
    · rfl
    · exact absurd h (Fin.succ_ne_zero _)

/-- The block `k + 1` of `N ⊕ Fin j × T`, ranked by `Sum.elim 0 (·.1.succ)`, is the `k`-th copy
of `T`. -/
private def sumBlockSuccEquiv (k : Fin j) :
    {i : N ⊕ Fin j × T // Sum.elim (fun _ => 0) (fun p => p.1.succ) i = k.succ} ≃ T where
  toFun i := match i with
    | ⟨.inl _, h⟩ => absurd h.symm (Fin.succ_ne_zero _)
    | ⟨.inr p, _⟩ => p.2
  invFun t := ⟨.inr (k, t), rfl⟩
  left_inv := by
    rintro ⟨x | ⟨l, t⟩, h⟩
    · exact absurd h.symm (Fin.succ_ne_zero _)
    · obtain rfl : l = k := Fin.succ_injective _ h
      rfl

/-- Entries strictly above the diagonal blocks come either from the first block to a later
block, or from a strictly increasing pair of later blocks. -/
private def sumBlockUpperEquiv :
    {p : (N ⊕ Fin j × T) × (N ⊕ Fin j × T) //
      Sum.elim (fun _ ↦ 0) (·.1.succ) p.1 < Sum.elim (fun _ ↦ 0) (·.1.succ) p.2} ≃
      (N × (Fin j × T)) ⊕ ({p : Fin j × Fin j // p.1 < p.2} × T × T) := by
  refine
    { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨⟨a | ⟨i, x⟩, c | ⟨k, y⟩⟩, h⟩
    · exact (lt_irrefl _ h).elim
    · exact .inl (a, k, y)
    · exact (Fin.not_lt_zero _ h).elim
    · exact .inr (⟨(i, k), Fin.succ_lt_succ_iff.mp h⟩, x, y)
  · rintro (⟨a, k, y⟩ | ⟨⟨⟨i, k⟩, h⟩, x, y⟩)
    · exact ⟨(.inl a, .inr (k, y)), Fin.succ_pos k⟩
    · exact ⟨(.inr (i, x), .inr (k, y)), Fin.succ_lt_succ_iff.mpr h⟩
  · rintro ⟨⟨a | ⟨i, x⟩, c | ⟨k, y⟩⟩, h⟩
    · exact (lt_irrefl _ h).elim
    · rfl
    · exact (Fin.not_lt_zero _ h).elim
    · rfl
  · rintro (⟨a, k, y⟩ | ⟨⟨⟨i, k⟩, h⟩, x, y⟩) <;> rfl

end Sum

/-- **The order of the block triangular group with blocks `N, T, …, T`.** Rank the indices
`N ⊕ Fin j × T` by sending `N` to block `0` and the `k`-th copy of `T` to block `k + 1`.
The unipotent exponent is `#N · j · #T + (j.choose 2) · #T²`. -/
theorem natCard_blockTriangularGroup_sum (N T : Type*) [Fintype N] [DecidableEq N]
    [Fintype T] [DecidableEq T] (j : ℕ) (R : Type u) [CommRing R] :
    Nat.card (blockTriangularGroup R
        (Sum.elim (fun _ ↦ 0) (·.1.succ) : N ⊕ Fin j × T → Fin (j + 1))) =
      Nat.card (GL N R) * Nat.card (GL T R) ^ j *
        Nat.card R ^ (Nat.card N * j * Nat.card T + j.choose 2 * Nat.card T ^ 2) := by
  rw [natCard_blockTriangularGroup, Fin.prod_univ_succ,
    Nat.card_congr (GeneralLinearGroup.reindex (R := R) sumBlockZeroEquiv).toEquiv,
    Fintype.prod_congr _ (fun _ ↦ Nat.card (GL T R)) fun k ↦
      Nat.card_congr (GeneralLinearGroup.reindex (R := R) (sumBlockSuccEquiv k)).toEquiv,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc,
    Nat.card_congr (sumBlockUpperEquiv (N := N) (T := T) (j := j))]
  simp [pow_two, mul_assoc]

section Semidirect

open SemidirectProduct

variable {n R G α : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Group G]
  [MulSemiringAction G R] [LinearOrder α]

/-- The entrywise action `glMapMulAut n R G g` preserves `blockTriangularGroup R b`. -/
theorem glMapMulAut_mem_blockTriangularGroup (b : n → α) (g : G) {x : GL n R}
    (hx : x ∈ blockTriangularGroup R b) :
    glMapMulAut n R G g x ∈ blockTriangularGroup R b :=
  mem_blockTriangularGroup_iff.mpr fun _ _ hij ↦ by
    rw [coe_glMapMulAut_apply, mem_blockTriangularGroup_iff.mp hx hij, smul_zero]

/-- The parabolic subgroup `blockTriangularGroup R b ⋊ G` of `GL n R ⋊[glMapMulAut n R G] G`. -/
def semidirectBlockTriangularGroup (b : n → α) :
    Subgroup (GL n R ⋊[glMapMulAut n R G] G) :=
  SemidirectProduct.leftSubgroup (glMapMulAut n R G) (blockTriangularGroup R b)
    fun g _ hx ↦ glMapMulAut_mem_blockTriangularGroup b g hx

/-- Membership criterion for `semidirectBlockTriangularGroup`. -/
@[simp]
theorem mem_semidirectBlockTriangularGroup_iff (b : n → α)
    (s : GL n R ⋊[glMapMulAut n R G] G) :
    s ∈ semidirectBlockTriangularGroup b ↔ s.left ∈ blockTriangularGroup R b :=
  SemidirectProduct.mem_leftSubgroup _ _ _ s

/-- Projection from `semidirectBlockTriangularGroup b` to the `a`-th diagonal block semidirect
product `GL {i // b i = a} R ⋊ G`. -/
def semidirectDiagBlock (b : n → α) (a : α) :
    semidirectBlockTriangularGroup (R := R) (G := G) b →*
      GL {i // b i = a} R ⋊[glMapMulAut {i // b i = a} R G] G :=
  MonoidHom.mk'
    (fun s ↦ ⟨BlockTriangularGroup.diagBlock b a
      ⟨s.val.left, (mem_semidirectBlockTriangularGroup_iff b _).mp s.property⟩, s.val.right⟩)
    fun x y ↦ SemidirectProduct.ext (by
      have hx := (mem_semidirectBlockTriangularGroup_iff b _).mp x.property
      have hy := (mem_semidirectBlockTriangularGroup_iff b _).mp y.property
      have hy' := glMapMulAut_mem_blockTriangularGroup b x.val.right hy
      have hblock :
          (glMapMulAut n R G x.val.right y.val.left : Matrix n n R).toSquareBlock b a =
          (glMapMulAut {i // b i = a} R G x.val.right
            (BlockTriangularGroup.diagBlock b a ⟨y.val.left, hy⟩) :
            Matrix {i // b i = a} {i // b i = a} R) := by
        ext i j; simp [BlockTriangularGroup.coe_diagBlock]
      have hmul := Matrix.BlockTriangular.toSquareBlock_mul
        (mem_blockTriangularGroup_iff.mp hx) (mem_blockTriangularGroup_iff.mp hy') a
      ext i j
      simpa [BlockTriangularGroup.coe_diagBlock, hblock] using congrFun (congrFun hmul i) j) rfl

/-- The matrix component of `semidirectDiagBlock b a s`. -/
@[simp]
theorem semidirectDiagBlock_apply_left (b : n → α) (a : α)
    (s : semidirectBlockTriangularGroup (R := R) (G := G) b) :
    (semidirectDiagBlock b a s).left =
      BlockTriangularGroup.diagBlock b a
        ⟨s.val.left, (mem_semidirectBlockTriangularGroup_iff b s.val).mp s.property⟩ := by
  rfl

/-- The group component of `semidirectDiagBlock b a s`. -/
@[simp]
theorem semidirectDiagBlock_apply_right (b : n → α) (a : α)
    (s : semidirectBlockTriangularGroup (R := R) (G := G) b) :
    (semidirectDiagBlock b a s).right = s.val.right := by
  rfl

/-- Powers in `semidirectBlockTriangularGroup b` that land in `inl (γ.map f)` project to the
corresponding diagonal block of `γ` under `semidirectDiagBlock b a`. -/
theorem semidirectDiagBlock_pow_eq_inl {R₀ : Type*} [CommRing R₀] (f : R₀ →+* R) (b : n → α)
    (a : α) {g : semidirectBlockTriangularGroup (R := R) (G := G) b}
    {γ : blockTriangularGroup R₀ b} {d : ℕ}
    (hgpow : (g : GL n R ⋊[glMapMulAut n R G] G) ^ d = inl ((γ : GL n R₀).map f)) :
    semidirectDiagBlock b a g ^ d = inl ((BlockTriangularGroup.diagBlock b a γ).map f) := by
  rw [← map_pow]
  refine SemidirectProduct.ext ?_ (by
    simpa [-map_pow, Subgroup.coe_pow] using congrArg SemidirectProduct.right hgpow)
  ext i j
  have h1 := congrArg (fun x : GL n R ⋊[glMapMulAut n R G] G ↦ (x.left : Matrix n n R) i.val j.val)
    hgpow
  simpa [-map_pow, BlockTriangularGroup.coe_diagBlock, Subgroup.coe_pow] using h1

end Semidirect

end TauCeti
