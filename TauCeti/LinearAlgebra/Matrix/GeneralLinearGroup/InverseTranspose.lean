/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Algebra.Group.Equiv.Opposite
import TauCeti.GroupTheory.Index.Pointwise
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Inverse transpose on the general linear group

Over a commutative semiring, inverse transpose is an involutive automorphism of the general
linear group. It inverts diagonal entries and fixes permutation matrices. Over a commutative
ring it exchanges the indices of an elementary transvection and negates its parameter.

These formulas describe the contragredient action on matrices and provide the inverse-transpose
part of the pinned type-`A` graph automorphism.

## Main definitions

* `Matrix.GeneralLinearGroup.inverseTranspose`: the automorphism `g ↦ (g⁻¹)ᵀ`.

## Main results

* `Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose` and
  `Matrix.GeneralLinearGroup.inverseTranspose_symm`: inverse transpose is involutive.
* `Matrix.GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv`: transpose is
  inverse transpose of the inverse.
* `Matrix.GeneralLinearGroup.coe_inv_inverseTranspose`: the inverse of `(g⁻¹)ᵀ` is `gᵀ`.
* `Matrix.GeneralLinearGroup.inverseTranspose_smul`: inverse transpose of `u • g` is
  `u⁻¹ • (g⁻¹)ᵀ` for a unit `u`.
* `Matrix.GeneralLinearGroup.inverseTranspose_inv_eq_iff_isSymm`: an invertible matrix is
  symmetric exactly when it equals the inverse transpose of its inverse.
* `RingHom.map_inverseTranspose` and `Matrix.GeneralLinearGroup.map_inverseTranspose`:
  naturality under semiring and ring homomorphisms.
* `Matrix.GeneralLinearGroup.det_inverseTranspose`: the determinant of `(g⁻¹)ᵀ` is
  `(det g)⁻¹`.
* `Matrix.GeneralLinearGroup.inverseTranspose_mem_range_map_subtype_iff`: inverse transpose
  preserves the invertible matrices that come from a subring.
* `Matrix.GeneralLinearGroup.bijective_coe_inv_of_isSymm`: the inverses of symmetric
  representatives of the left cosets of `GLₙ(s)` again visit each left coset exactly once.
* `Matrix.GeneralLinearGroup.inverseTranspose_fromBlocksGL` and
  `Matrix.GeneralLinearGroup.inverseTranspose_reindexGL`: inverse transpose acts blockwise on
  block-diagonal matrices and commutes with reindexing.
* `Subgroup.map_inverseTranspose_eq_self`: a subgroup stable under inverse transpose is its own
  image.
* `Subgroup.inverseTranspose_mem_of_star_mem`: when `star` is trivial on the coefficients, a
  subgroup stable under `star` is stable under inverse transpose.
* `TauCeti.inverseTranspose_diagGL`: action on diagonal matrices, and
  `TauCeti.relIndex_conjAct_inv_diagonal_map_inverseTranspose`: for a diagonal matrix `d`, it
  carries the index `[K : K ∩ d H d⁻¹]` to the one for `d⁻¹` and the images of `H` and `K`.
* `TauCeti.inverseTranspose_permutationGL`: permutation matrices are fixed.
* `TauCeti.inverseTranspose_transvectionUnit`: action on elementary transvections, and
  `TauCeti.unop_transposeMulEquiv_transvectionUnit`: the transpose of `e_{i,j}(c)` is `e_{j,i}(c)`.
* `TauCeti.mem_unitarySubgroup_GL_iff_inverseTranspose_eq`: over a commutative star ring, an
  invertible matrix is unitary exactly when its inverse transpose is its entrywise star, so
  (`TauCeti.inverseTranspose_map_comp_star_of_mem_unitarySubgroup`) the inverse transpose of the
  image of its entrywise star under a ring homomorphism is its image.
* `TauCeti.mem_unitarySubgroup_GL_iff_inverseTranspose_eq_self`: over a commutative ring with
  trivial star, the unitary group is the fixed group of inverse transpose.
* `Matrix.GeneralLinearGroup.star_inverseTranspose_mul_transpose_mul_eq`: if `x* B x = D`,
  `B K = 1` and `D D′ = 1`, then `y = (x⁻¹)ᵀ` satisfies `y* Kᵀ y = D′ᵀ`.
* `Matrix.inverseTranspose_mem_unitaryGroupOf`: for `S * K = 1`, `g ∈ unitaryGroupOf S` implies
  `inverseTranspose g ∈ unitaryGroupOf Kᵀ`.

## Formalization source

The transpose-and-units composition is Mathlib's
`Matrix.GeneralLinearGroup.transposeMulEquiv`. Here it is composed with inversion and generalized
from Mathlib's commutative-ring coefficients to commutative semirings.

`bijective_coe_inv_of_isSymm` is adapted from TauCetiProject/TauCeti#50470 by sqrt-of-2. Its
argument, that inverse transpose permutes the left cosets and inverts symmetric representatives,
follows `New.exists_isCommonCosetRep` in
[grh-lean, `New/Determinant/Exchange/MatchingPartners.lean`][grh-source].

[grh-source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/MatchingPartners.lean
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Type*} [CommSemiring A]

/-- **Inverse transpose on the general linear group.** This is the group automorphism
`g ↦ (g⁻¹)ᵀ`, induced by `Matrix.transposeRingEquiv` and inversion into the opposite group. -/
def inverseTranspose : GL n A ≃* GL n A :=
  ((Units.mapEquiv (Matrix.transposeRingEquiv n A).toMulEquiv).trans Units.opEquiv).trans
    (MulEquiv.inv' (GL n A)).symm

/-- The matrix underlying inverse transpose is `(g⁻¹)ᵀ`. -/
@[simp]
theorem coe_inverseTranspose (g : GL n A) :
    (inverseTranspose g : Matrix n n A) = ((g⁻¹ : GL n A) : Matrix n n A).transpose := by
  simp [inverseTranspose, MulEquiv.inv', Units.mapEquiv, Units.opEquiv,
    Matrix.transposeRingEquiv]

/-- **Frame equations under inverse transpose.** If `x* B x = D` with `B K = 1` and `D D′ = 1`,
then the inverse transpose `y = (x⁻¹)ᵀ` of `x` satisfies `y* Kᵀ y = D′ᵀ`. -/
theorem star_inverseTranspose_mul_transpose_mul_eq [StarRing A] (x : GL n A)
    {B K D D' : Matrix n n A} (hBK : B * K = 1) (hDD' : D * D' = 1)
    (h : star (x : Matrix n n A) * B * x = D) :
    star (inverseTranspose x : Matrix n n A) * Kᵀ * (inverseTranspose x : Matrix n n A) = D'ᵀ := by
  have hX : D * ((x⁻¹ : GL n A) * K * star ((x⁻¹ : GL n A) : Matrix n n A)) = 1 := by
    simp only [← h, Matrix.mul_assoc, Units.mul_inv_cancel_left, ← Matrix.mul_assoc B K, hBK,
      Matrix.one_mul, ← star_mul, Units.inv_mul, star_one]
  rw [← (left_inv_eq_right_inv (mul_eq_one_comm.mp hDD') hX).symm]
  simp [Matrix.transpose_mul, Matrix.mul_assoc, star_eq_conjTranspose,
    conjTranspose_transpose_eq_transpose_conjTranspose]

/-- Inverse transpose is an involution. -/
@[simp]
theorem inverseTranspose_inverseTranspose (g : GL n A) :
    inverseTranspose (inverseTranspose g) = g := by
  apply Units.ext
  simp only [← map_inv, coe_inverseTranspose, inv_inv, Matrix.transpose_transpose]

/-- Inverse transpose is its own inverse automorphism. -/
@[simp]
theorem inverseTranspose_symm :
    (inverseTranspose : GL n A ≃* GL n A).symm = inverseTranspose :=
  MulEquiv.ext fun g ↦ by rw [MulEquiv.symm_apply_eq, inverseTranspose_inverseTranspose]

/-- Over a commutative ring, the transpose of an invertible matrix is the inverse transpose of its
inverse. -/
theorem unop_transposeMulEquiv_eq_inverseTranspose_inv {R : Type*} [CommRing R] (g : GL n R) :
    (transposeMulEquiv n g).unop = inverseTranspose g⁻¹ :=
  Units.ext <| by rw [coe_unop_transposeMulEquiv, coe_inverseTranspose, inv_inv]

/-- The inverse of the inverse transpose of `g` is the transpose of `g`. -/
theorem coe_inv_inverseTranspose (g : GL n A) :
    (((inverseTranspose g)⁻¹ : GL n A) : Matrix n n A) = (g : Matrix n n A)ᵀ := by
  rw [← map_inv, coe_inverseTranspose, inv_inv]

/-- Inverse transpose sends a unit multiple `u • g` to `u⁻¹ • inverseTranspose g`. -/
@[simp]
theorem inverseTranspose_smul (u : Aˣ) (g : GL n A) :
    inverseTranspose (u • g) = u⁻¹ • inverseTranspose g := by
  apply Units.ext
  rw [coe_inverseTranspose, Units.smul_inv, Units.val_smul, Units.val_smul, coe_inverseTranspose,
    transpose_smul]

/-- An invertible matrix is symmetric exactly when the inverse transpose of its inverse, which is
its transpose, is the matrix itself. -/
theorem inverseTranspose_inv_eq_iff_isSymm {g : GL n A} :
    inverseTranspose g⁻¹ = g ↔ (g : Matrix n n A).IsSymm := by
  rw [Units.ext_iff, coe_inverseTranspose, inv_inv]
  -- `Matrix.IsSymm g` is by definition `gᵀ = g`
  rfl

variable {B : Type*} [CommSemiring B]

/-- Inverse transpose commutes with entrywise application of a semiring homomorphism. -/
@[simp]
theorem _root_.RingHom.map_inverseTranspose (f : A →+* B) (g : GL n A) :
    Units.map (MonoidHom.ofClass (f.mapMatrix (m := n))) (inverseTranspose g) =
      inverseTranspose (Units.map (MonoidHom.ofClass (f.mapMatrix (m := n))) g) := by
  apply Units.ext
  simp [coe_inverseTranspose, ← map_inv, Matrix.transpose_map]

/-- The entrywise general linear group map commutes with inverse transpose. -/
@[simp] theorem map_inverseTranspose {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (P : GL n R) :
    map f (inverseTranspose P) = inverseTranspose (map f P) := by
  simp only [map_eq_unitsMap, RingHom.map_inverseTranspose]

/-- The determinant of the inverse transpose of `g` is the inverse of the determinant of `g`. -/
@[simp] theorem det_inverseTranspose {R : Type*} [CommRing R] (g : GL n R) :
    det (inverseTranspose g) = (det g)⁻¹ := by
  rw [← map_inv]
  ext
  simp only [val_det_apply, coe_inverseTranspose, det_transpose]

/-- An invertible matrix over a commutative ring `S` comes from a subring `s` exactly when its
inverse transpose does: both conditions ask that the entries of `g` and of `g⁻¹` lie in `s`. -/
theorem inverseTranspose_mem_range_map_subtype_iff {S : Type*} [CommRing S] (s : Subring S)
    {g : GL n S} :
    inverseTranspose g ∈ (map (n := n) s.subtype).range ↔ g ∈ (map (n := n) s.subtype).range := by
  simp only [mem_range_map_subtype_iff, ← map_inv, coe_inverseTranspose, inv_inv,
    transpose_apply]
  exact ⟨fun h ↦ ⟨fun i j ↦ h.2 j i, fun i j ↦ h.1 j i⟩,
    fun h ↦ ⟨fun i j ↦ h.2 j i, fun i j ↦ h.1 j i⟩⟩

/-- If every chosen representative of a left coset of `GLₙ(s)` in `GLₙ(S)` is symmetric, then the
inverses of the representatives visit each left coset exactly once. -/
theorem bijective_coe_inv_of_isSymm {S : Type*} [CommRing S] {s : Subring S}
    {r : GL n S ⧸ (map (n := n) s.subtype).range → GL n S} (hr : ∀ q, (r q : _ ⧸ _) = q)
    (hs : ∀ q, (r q : Matrix n n S).IsSymm) :
    Function.Bijective fun q ↦ (((r q)⁻¹ : GL n S) : GL n S ⧸ (map (n := n) s.subtype).range) := by
  -- inverse transpose permutes the left cosets of `GLₙ(s)`
  have heq (g h : GL n S) : (inverseTranspose g : GL n S ⧸ (map (n := n) s.subtype).range) =
      inverseTranspose h ↔ (g : GL n S ⧸ (map (n := n) s.subtype).range) = h := by
    simp only [QuotientGroup.eq, ← map_inv, ← map_mul, inverseTranspose_mem_range_map_subtype_iff]
  have hinv (q) : inverseTranspose (r q) = (r q)⁻¹ :=
    inv_eq_iff_eq_inv.mp (by rw [← map_inv, inverseTranspose_inv_eq_iff_isSymm.mpr (hs q)])
  refine ⟨fun p q hpq ↦ ?_, fun q ↦ ⟨inverseTranspose q.out, ?_⟩⟩
  · rw [← hr p, ← hr q, ← heq, hinv, hinv]
    exact hpq
  · have h := (heq (r _) (inverseTranspose q.out)).mpr (hr _)
    rwa [inverseTranspose_inverseTranspose, QuotientGroup.out_eq', hinv] at h

section Block

open TauCeti

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- The inverse transpose of a block-diagonal invertible matrix is the block-diagonal matrix of
the inverse transposes of the blocks. -/
@[simp]
theorem inverseTranspose_fromBlocksGL (u : GL m A × GL k A) :
    inverseTranspose (fromBlocksGL u) =
      fromBlocksGL (inverseTranspose u.1, inverseTranspose u.2) := by
  refine Units.ext ?_
  simp [coe_inverseTranspose, ← map_inv, coe_fromBlocksGL, fromBlocks_transpose]

/-- The inverse transpose commutes with reindexing. -/
@[simp]
theorem inverseTranspose_reindexGL (e : m ≃ n) (u : GL m A) :
    inverseTranspose (e.reindexGL A u) = e.reindexGL A (inverseTranspose u) := by
  refine Units.ext ?_
  simp [coe_inverseTranspose, ← map_inv, Equiv.coe_reindexGL, transpose_submatrix]

end Block

end Matrix.GeneralLinearGroup

namespace Subgroup

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*} [CommSemiring A]

open Matrix.GeneralLinearGroup in
/-- A subgroup of `GL n A` stable under inverse transpose is its own image under it, since inverse
transpose is an involution. -/
theorem map_inverseTranspose_eq_self {G : Subgroup (GL n A)}
    (hG : ∀ g ∈ G, inverseTranspose g ∈ G) : G.map inverseTranspose.toMonoidHom = G := by
  ext g
  rw [mem_map_equiv, inverseTranspose_symm]
  exact ⟨fun h ↦ inverseTranspose_inverseTranspose g ▸ hG _ h, hG g⟩

open Matrix.GeneralLinearGroup in
/-- Over a commutative semiring with trivial star, where `star` is transposition, a subgroup of
`GL n A` stable under `star` is stable under inverse transpose. -/
theorem inverseTranspose_mem_of_star_mem [StarRing A] [TrivialStar A] {G : Subgroup (GL n A)}
    (hG : ∀ g ∈ G, star g ∈ G) {g : GL n A} (hg : g ∈ G) : inverseTranspose g ∈ G := by
  have h : inverseTranspose g = star g⁻¹ := Units.ext <| by
    rw [coe_inverseTranspose, Units.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  exact h ▸ hG _ (G.inv_mem hg)

end Subgroup

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*}

/-- Inverse transpose inverts the entries of an invertible diagonal matrix. -/
@[simp]
theorem inverseTranspose_diagGL [CommSemiring A] (d : n → Aˣ) :
    Matrix.GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.diagonal d) =
        GeneralLinearGroup.diagonal (fun i => (d i)⁻¹) := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv,
      GeneralLinearGroup.coe_diagonal_apply]

open scoped Pointwise in
/-- Inverse transpose carries `[K : K ∩ d H d⁻¹]`, for an invertible diagonal matrix `d`, to
`[K' : K' ∩ d⁻¹ H' d]` for the images `H'` and `K'` of the subgroups `H` and `K`. -/
theorem relIndex_conjAct_inv_diagonal_map_inverseTranspose [CommSemiring A] (d : n → Aˣ)
    (H K : Subgroup (GL n A)) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal d)⁻¹ •
        H.map (GeneralLinearGroup.inverseTranspose : GL n A ≃* GL n A).toMonoidHom).relIndex
          (K.map (GeneralLinearGroup.inverseTranspose : GL n A ≃* GL n A).toMonoidHom) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal d) • H).relIndex K := by
  have hd : (GeneralLinearGroup.inverseTranspose : GL n A ≃* GL n A).toMonoidHom
      (GeneralLinearGroup.diagonal d) = (GeneralLinearGroup.diagonal d)⁻¹ :=
    (inverseTranspose_diagGL d).trans (map_inv GeneralLinearGroup.diagonal d)
  rw [← hd]
  exact Subgroup.relIndex_conjAct_smul_map_of_injective
    GeneralLinearGroup.inverseTranspose.injective _ H K

/-- Inverse transpose fixes every permutation matrix. -/
@[simp]
theorem inverseTranspose_permutationGL [CommSemiring A] (σ : Equiv.Perm n) :
    Matrix.GeneralLinearGroup.inverseTranspose (permutationGL (k := A) σ) =
      permutationGL (k := A) σ := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv, permutationGL_coe,
    Matrix.transpose_permMatrix]

/-- Inverse transpose swaps the indices of a transvection and negates its parameter. -/
@[simp]
theorem inverseTranspose_transvectionUnit [CommRing A] {i j : n} (hij : i ≠ j) (c : A) :
    Matrix.GeneralLinearGroup.inverseTranspose (transvectionUnit hij c) =
      transvectionUnit hij.symm (-c) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, transvectionUnit_inv,
    coe_transvectionUnit, coe_transvectionUnit]
  simp [Matrix.transvection, Matrix.transpose_add, Matrix.transpose_single]

/-- The transpose of the elementary transvection `e_{i,j}(c)` is `e_{j,i}(c)`. -/
@[simp]
theorem unop_transposeMulEquiv_transvectionUnit [CommRing A] {i j : n} (hij : i ≠ j) (c : A) :
    (Matrix.GeneralLinearGroup.transposeMulEquiv n (transvectionUnit hij c)).unop =
      transvectionUnit hij.symm c := by
  rw [Matrix.GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    transvectionUnit_inv, inverseTranspose_transvectionUnit, neg_neg]

/-- Over a commutative star ring, an invertible matrix is unitary exactly when its inverse
transpose is its entrywise star. -/
theorem mem_unitarySubgroup_GL_iff_inverseTranspose_eq [CommRing A] [StarRing A] (g : GL n A) :
    g ∈ unitarySubgroup (GL n A) ↔
      Matrix.GeneralLinearGroup.inverseTranspose g =
        Matrix.GeneralLinearGroup.map (starRingEnd A) g := by
  have hstar : (Matrix.GeneralLinearGroup.map (starRingEnd A) g : Matrix n n A)ᵀ =
      star (g : Matrix n n A) := by
    ext i j
    simp [Matrix.star_apply, starRingEnd_apply]
  rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff, Units.ext_iff,
    Matrix.GeneralLinearGroup.coe_inverseTranspose, ← Matrix.transpose_inj (A := _ᵀ),
    Matrix.transpose_transpose, hstar]
  exact ⟨Units.inv_eq_of_mul_eq_one_right, fun h ↦ h ▸ Units.mul_inv g⟩

/-- Over a commutative ring with trivial star, the unitary group is the fixed group of the
involution `θ g = (gᵀ)⁻¹`. -/
theorem mem_unitarySubgroup_GL_iff_inverseTranspose_eq_self [CommRing A] [StarRing A]
    [TrivialStar A] (g : GL n A) :
    g ∈ unitarySubgroup (GL n A) ↔ Matrix.GeneralLinearGroup.inverseTranspose g = g := by
  have h : Matrix.GeneralLinearGroup.map (starRingEnd A) g = g := by ext; simp
  rw [mem_unitarySubgroup_GL_iff_inverseTranspose_eq, h]

/-- For a unitary `g` over a commutative star ring and a ring homomorphism `π`, the inverse
transpose of the image of the entrywise star of `g` under `π` is the image of `g`. -/
theorem inverseTranspose_map_comp_star_of_mem_unitarySubgroup [CommRing A] [StarRing A]
    {F : Type*} [CommRing F] (π : A →+* F) {g : GL n A} (hg : g ∈ unitarySubgroup (GL n A)) :
    Matrix.GeneralLinearGroup.inverseTranspose
        (Matrix.GeneralLinearGroup.map (π.comp (starRingEnd A)) g) =
      Matrix.GeneralLinearGroup.map π g := by
  rw [Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply,
    ← Matrix.GeneralLinearGroup.map_inverseTranspose,
    ← (mem_unitarySubgroup_GL_iff_inverseTranspose_eq g).1 hg,
    Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]

end TauCeti

namespace Matrix

variable {R n : Type*} [CommSemiring R] [StarRing R] [Fintype n] [DecidableEq n]

/-- If `S * K = 1` over a commutative star semiring, then the inverse-transpose automorphism maps
`unitaryGroupOf S` into `unitaryGroupOf Kᵀ`. -/
theorem inverseTranspose_mem_unitaryGroupOf {S K : Matrix n n R} (hSK : S * K = 1)
    {g : GL n R} (hg : g ∈ unitaryGroupOf S) :
    GeneralLinearGroup.inverseTranspose g ∈ unitaryGroupOf Kᵀ :=
  mem_unitaryGroupOf_iff.mpr
    (GeneralLinearGroup.star_inverseTranspose_mul_transpose_mul_eq g hSK hSK
      (mem_unitaryGroupOf_iff.mp hg))

end Matrix
