/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular

/-!
# The block-scalar torus of a parabolic subgroup of `GL_n`

Let `b : m → α` be a ranking of the indices of square matrices, and let `P` be the parabolic
subgroup of `GL m R` of the block upper triangular matrices for `b`, with Levi factor the block
diagonal matrices. A family `u : α → Rˣ` defines the block-scalar matrix with the entry `u (b i)` in
row `i`. These matrices form the split central torus of the Levi factor. This file defines the
homomorphism from families of units to `P` and computes the determinant of the adjoint action of a
block-scalar matrix on the Lie algebra `𝔫` of the unipotent radical:

`det(Ad(u) | 𝔫) = ∏_{b i < b j} u (b i) / u (b j)`.

## Main definitions

* `TauCeti.BlockTriangularGroup.blockScalar b`: the homomorphism `(α → Rˣ) →* P`.
* `TauCeti.BlockTriangularGroup.reindex e b`: the isomorphism of parabolic subgroups given by a
  relabelling `e` of the indices.

## Main results

* `TauCeti.BlockTriangularGroup.blockScalar_eq_blockScalar_iff`: a block-scalar matrix determines
  the values of the family at the ranks which occur.
* `TauCeti.BlockTriangularGroup.coe_blockScalar_const`: a constant family gives a scalar matrix.
* `TauCeti.BlockTriangularGroup.commute_blockScalar`: block-scalar matrices commute with the Levi
  subgroup.
* `TauCeti.blockRadicalAdDet_blockScalar`: the displayed formula.
-/

public section

open Matrix

namespace TauCeti

variable {m n α R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [LinearOrder α]
  [CommRing R] (b : m → α)

namespace BlockTriangularGroup

/-- **The block-scalar matrices** of a ranking `b`: the homomorphism sending a family of units
`u : α → Rˣ` to the diagonal matrix with entry `u (b i)` in row `i`, as an element of the block
upper triangular group. -/
def blockScalar : (α → Rˣ) →* blockTriangularGroup R b :=
  ((GeneralLinearGroup.diagonal (R := R) (n := m)).comp
    (MonoidHom.pi fun i ↦ Pi.evalMonoidHom (fun _ ↦ Rˣ) (b i))).codRestrict _ fun _ ↦
      leviSubgroup_le_blockTriangularGroup (diagGL_mem_leviSubgroup b _)

variable {b}

/-- The matrix underlying a block-scalar matrix is diagonal. -/
@[simp]
theorem coe_blockScalar (u : α → Rˣ) :
    (blockScalar b u : GL m R) = GeneralLinearGroup.diagonal fun i ↦ u (b i) :=
  (rfl)

/-- A constant family gives a scalar matrix. -/
theorem coe_blockScalar_const (c : Rˣ) :
    (blockScalar b (fun _ ↦ c) : GL m R) = GeneralLinearGroup.scalar m c := by
  rw [coe_blockScalar, diagGL_const]

/-- Two families of units define the same block-scalar matrix exactly when they agree at the ranks
which occur. -/
theorem blockScalar_eq_blockScalar_iff {u v : α → Rˣ} :
    blockScalar b u = blockScalar b v ↔ ∀ i, u (b i) = v (b i) := by
  rw [Subtype.ext_iff, coe_blockScalar, coe_blockScalar, GeneralLinearGroup.diagonal_inj,
    funext_iff]

/-- The block-central cocharacters are the block-scalar matrices of powers of one unit. -/
theorem coe_blockScalar_zpow (ϖ : Rˣ) (a : α → ℤ) :
    (blockScalar b (fun x ↦ ϖ ^ a x) : GL m R) = blockCocharacter b ϖ a := by
  rw [coe_blockScalar, blockCocharacter_def]

/-- Block-scalar matrices commute with the Levi subgroup. -/
theorem commute_blockScalar (u : α → Rˣ) {C : GL m R} (hC : C ∈ leviSubgroup b R) :
    Commute (blockScalar b u : GL m R) C := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_blockScalar, GeneralLinearGroup.coe_diagonal_apply]
  exact commute_diagonal_of_mem_leviSubgroup hC fun x ↦ (u x : R)

/-- The diagonal blocks of a block-scalar matrix are scalar. -/
theorem diagBlock_blockScalar (u : α → Rˣ) (x : α) :
    diagBlock b x (blockScalar b u) = GeneralLinearGroup.scalar _ (u x) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  simp [diagonal_apply, Subtype.ext_iff, i.property]

section Reindex

/-- A relabelling `e : m ≃ n` of the indices identifies the block upper triangular group of the
ranking `b` of `m` with that of the ranking `b ∘ e.symm` of `n`. -/
def reindex (e : m ≃ n) (b : m → α) :
    blockTriangularGroup R b ≃* blockTriangularGroup R (b ∘ e.symm) :=
  ((e.reindexGL R).subgroupMap _).trans <| MulEquiv.subgroupCongr <| by
    ext g
    rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, mem_blockTriangularGroup_iff,
      mem_blockTriangularGroup_iff]
    simp [BlockTriangular, e.forall_congr_left]

/-- The relabelling isomorphism relabels the rows and columns. -/
@[simp]
theorem coe_reindex (e : m ≃ n) (p : blockTriangularGroup R b) :
    (reindex e b p : GL n R) = e.reindexGL R p :=
  (rfl)

/-- Relabelling the indices preserves the unipotent radicals. -/
theorem reindex_mem_ker_diagBlocks_iff (e : m ≃ n) (p : blockTriangularGroup R b) :
    reindex e b p ∈ (diagBlocks R (b ∘ e.symm)).ker ↔ p ∈ (diagBlocks R b).ker := by
  simp only [mem_ker_diagBlocks_iff, coe_reindex, Equiv.coe_reindexGL, submatrix_apply,
    e.forall_congr_left, Function.comp_apply, Matrix.one_apply, e.symm.injective.eq_iff]

/-- Relabelling the indices carries block-scalar matrices to block-scalar matrices. -/
theorem reindex_blockScalar (e : m ≃ n) (u : α → Rˣ) :
    reindex e b (blockScalar b u) = blockScalar (b ∘ e.symm) u := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  simp [diagonal_apply]

end Reindex

end BlockTriangularGroup

open BlockTriangularGroup in
/-- **The adjoint determinant of a block-scalar matrix** on the Lie algebra of the unipotent
radical is the product of the ratios `u (b i) / u (b j)` over the entries `(i, j)` above the
diagonal blocks. -/
theorem blockRadicalAdDet_blockScalar (u : α → Rˣ) :
    blockRadicalAdDet R b (blockScalar b u) =
      ∏ p : m × m with b p.1 < b p.2, u (b p.1) / u (b p.2) := by
  rw [blockRadicalAdDet_eq_prod, ← Finset.prod_fiberwise_of_maps_to
    (g := fun p : m × m ↦ (b p.1, b p.2))
    (t := (Finset.univ.image b ×ˢ Finset.univ.image b).filter fun x ↦ x.1 < x.2)
    fun p hp ↦ by simpa using hp]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hlt : x.1 < x.2 := (Finset.mem_filter.1 hx).2
  -- The entries of the block `(x.1, x.2)` are the pairs of a row and a column of these ranks.
  have hfib : {p ∈ ({p | b p.1 < b p.2} : Finset (m × m)) | (b p.1, b p.2) = x} =
      ({i | b i = x.1} : Finset m) ×ˢ ({j | b j = x.2} : Finset m) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.ext_iff]
    exact ⟨And.right, fun h ↦ ⟨by rwa [h.1, h.2], h⟩⟩
  rw [Finset.prod_congr rfl (g := fun _ ↦ u x.1 / u x.2), Finset.prod_const, hfib,
    Finset.card_product, ← Fintype.card_subtype, ← Fintype.card_subtype, diagBlock_blockScalar,
    diagBlock_blockScalar, GeneralLinearGroup.det_scalar, GeneralLinearGroup.det_scalar, ← pow_mul,
    ← pow_mul, mul_comm (Fintype.card {j // b j = x.2}), div_pow, div_eq_mul_inv]
  intro p hp
  rw [← (Finset.mem_filter.1 hp).2]

end TauCeti
