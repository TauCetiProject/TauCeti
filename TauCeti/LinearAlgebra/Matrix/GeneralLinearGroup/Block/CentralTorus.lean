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

## Main results

* `TauCeti.BlockTriangularGroup.blockScalar_eq_blockScalar_iff`: a block-scalar matrix determines
  the values of the family at the ranks which occur.
* `TauCeti.BlockTriangularGroup.coe_blockScalar_const`: a constant family gives a scalar matrix.
* `TauCeti.BlockTriangularGroup.commute_blockScalar`: block-scalar matrices commute with the Levi
  subgroup.
* `TauCeti.BlockTriangularGroup.reindex_blockScalar`: relabelling the indices carries block-scalar
  matrices to block-scalar matrices.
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
@[simp]
theorem diagBlock_blockScalar (u : α → Rˣ) (x : α) :
    diagBlock b x (blockScalar b u) = GeneralLinearGroup.scalar _ (u x) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  simp [diagonal_apply, Subtype.ext_iff, i.property]

/-- Relabelling the indices carries block-scalar matrices to block-scalar matrices. -/
@[simp]
theorem reindex_blockScalar (e : m ≃ n) (u : α → Rˣ) :
    reindex e b (blockScalar b u) = blockScalar (b ∘ e.symm) u := by
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  simp [diagonal_apply]

end BlockTriangularGroup

open BlockTriangularGroup in
/-- **The adjoint determinant of a block-scalar matrix** on the Lie algebra of the unipotent
radical is the product of the ratios `u (b i) / u (b j)` over the entries `(i, j)` above the
diagonal blocks. -/
theorem blockRadicalAdDet_blockScalar (u : α → Rˣ) :
    blockRadicalAdDet R b (blockScalar b u) =
      ∏ p : m × m with b p.1 < b p.2, u (b p.1) / u (b p.2) := by
  rw [blockRadicalAdDet_eq_prod, ← Finset.prod_fiberwise_of_maps_to'
    (g := fun p : m × m ↦ (b p.1, b p.2))
    (t := (Finset.univ.image b ×ˢ Finset.univ.image b).filter fun x ↦ x.1 < x.2)
    (fun p hp ↦ by simpa using hp) fun x ↦ u x.1 / u x.2]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hlt : x.1 < x.2 := (Finset.mem_filter.1 hx).2
  -- The entries of the block `(x.1, x.2)` are the pairs of a row and a column of these ranks.
  have hfib : {p ∈ ({p | b p.1 < b p.2} : Finset (m × m)) | (b p.1, b p.2) = x} =
      ({i | b i = x.1} : Finset m) ×ˢ ({j | b j = x.2} : Finset m) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.ext_iff]
    exact ⟨And.right, fun h ↦ ⟨by rwa [h.1, h.2], h⟩⟩
  rw [Finset.prod_const, hfib]
  simp [GeneralLinearGroup.det_scalar, Fintype.card_subtype,
    div_eq_mul_inv, mul_pow, ← pow_mul, mul_comm]

open BlockTriangularGroup in
/-- Relabelling the indices does not change the adjoint determinant of a block-scalar matrix. -/
@[simp]
theorem blockRadicalAdDet_blockScalar_comp_symm (e : m ≃ n) (u : α → Rˣ) :
    blockRadicalAdDet R (b ∘ e.symm) (blockScalar (b ∘ e.symm) u) =
      blockRadicalAdDet R b (blockScalar b u) := by
  simp only [blockRadicalAdDet_blockScalar, Finset.prod_filter]
  exact Fintype.prod_equiv (e.prodCongr e).symm _ _ fun p ↦ by simp

end TauCeti
