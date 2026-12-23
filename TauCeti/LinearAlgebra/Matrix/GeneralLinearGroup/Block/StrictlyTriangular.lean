/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The adjoint action of a parabolic subgroup of `GL_n` on the Lie algebra of its unipotent radical

Let `b : m → α` rank the indices of the matrices over a commutative ring `R` in blocks. The
standard parabolic subgroup `P` of the block upper triangular matrices in `GL m R` has as unipotent
radical `N` the block upper unitriangular matrices. The Lie algebra `𝔫` of `N` consists of the
strictly block upper triangular matrices, and `P` acts on it by `X ↦ p X p⁻¹`. The determinant of
this action is a character of `P`, trivial on `N`. If `P` has the diagonal blocks `p_a`, of size
`n_a`, then

`det(Ad(p) | 𝔫) = ∏_{a < a'} det(p_a) ^ n_{a'} * det(p_{a'}) ^ (-n_a)`.

For the upper triangular subgroup this is `∏_{i < j} p_i / p_j`, the character
`TauCeti.borelModulusChar` for the identity of `Rˣ`. Over a nonarchimedean local field the absolute
value of this determinant is the modulus character of `P`.

## Main definitions

* `Matrix.strictBlockTriangularSubmodule R b`: the strictly block upper triangular matrices `𝔫`.
* `Matrix.strictBlockTriangularEquiv R b`: the coordinates on `𝔫`, the entries above the diagonal
  blocks.
* `Matrix.BlockTriangular.strictMulMul`: the endomorphism `X ↦ g X h` of `𝔫` for block upper
  triangular `g` and `h`.
* `TauCeti.blockRadicalAd R b`: the representation `Ad(p) X = p X p⁻¹` of the block triangular group
  on `𝔫`.
* `TauCeti.blockRadicalAdDet R b`: its determinant, with values in `Rˣ`.

## Main results

* `Matrix.BlockTriangular.det_strictMulMul`: the determinant of `X ↦ g X h`.
* `TauCeti.blockRadicalAdDet_eq_prod`: the formula above.
* `TauCeti.blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup`: the determinant is trivial on
  `N`.
* `TauCeti.blockRadicalAdDet_id`: the case of the upper triangular subgroup.
-/

public section

open Matrix
open scoped Kronecker

namespace Matrix

variable {m α R : Type*} [LinearOrder α]

section Submodule

variable [CommRing R] (b : m → α)

variable (R) in
/-- The strictly block upper triangular matrices for the ranking `b`: the Lie algebra of the
unipotent radical of the parabolic subgroup of block upper triangular matrices. -/
def strictBlockTriangularSubmodule : Submodule R (Matrix m m R) where
  carrier := {M | M.StrictBlockTriangular b}
  zero_mem' := .zero
  add_mem' h h' := h.add h'
  smul_mem' _ _ h := h.smul _

variable {b} in
/-- Membership means that the entries on and below the diagonal blocks vanish. -/
@[simp]
theorem mem_strictBlockTriangularSubmodule {M : Matrix m m R} :
    M ∈ strictBlockTriangularSubmodule R b ↔ M.StrictBlockTriangular b :=
  Iff.rfl

variable (R) in
/-- The coordinates of a strictly block upper triangular matrix: its entries above the diagonal
blocks. -/
def strictBlockTriangularEquiv :
    strictBlockTriangularSubmodule R b ≃ₗ[R] ({p : m × m // b p.1 < b p.2} → R) where
  toFun X p := (X : Matrix m m R) p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j ↦ if h : b i < b j then f ⟨(i, j), h⟩ else 0, fun i j h ↦ by
    simp [h.not_gt]⟩
  left_inv X := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases h : b i < b j
    · simp [h]
    · simp [h, X.property (not_lt.1 h)]
  right_inv f := funext fun p ↦ by simp [p.property]

@[simp]
theorem strictBlockTriangularEquiv_apply (X : strictBlockTriangularSubmodule R b)
    (p : {p : m × m // b p.1 < b p.2}) :
    strictBlockTriangularEquiv R b X p = (X : Matrix m m R) p.val.1 p.val.2 :=
  (rfl)

@[simp]
theorem coe_strictBlockTriangularEquiv_symm_apply (f : {p : m × m // b p.1 < b p.2} → R) (i j : m) :
    ((strictBlockTriangularEquiv R b).symm f : Matrix m m R) i j =
      if h : b i < b j then f ⟨(i, j), h⟩ else 0 :=
  (rfl)

end Submodule

section MulMul

variable [Fintype m] [CommRing R] {b : m → α} {g h : Matrix m m R}

/-- For block upper triangular `g` and `h`, the endomorphism `X ↦ g X h` of the strictly block upper
triangular matrices. -/
def BlockTriangular.strictMulMul (hg : g.BlockTriangular b) (hh : h.BlockTriangular b) :
    Module.End R (strictBlockTriangularSubmodule R b) :=
  ((LinearMap.mulRight R h).comp (LinearMap.mulLeft R g)).restrict fun _ hX ↦
    (hg.mul_strictBlockTriangular hX).mul_blockTriangular hh

@[simp]
theorem BlockTriangular.coe_strictMulMul_apply (hg : g.BlockTriangular b)
    (hh : h.BlockTriangular b) (X : strictBlockTriangularSubmodule R b) :
    (hg.strictMulMul hh X : Matrix m m R) = g * X * h :=
  (rfl)

variable [DecidableEq m]

/-- The matrix of `X ↦ g X h` in the coordinates of `strictBlockTriangularEquiv`. -/
private theorem toMatrix_strictMulMul (hg : g.BlockTriangular b) (hh : h.BlockTriangular b)
    (p q : {p : m × m // b p.1 < b p.2}) :
    LinearMap.toMatrix (.ofEquivFun (strictBlockTriangularEquiv R b))
      (.ofEquivFun (strictBlockTriangularEquiv R b)) (hg.strictMulMul hh) p q =
      g p.val.1 q.val.1 * h q.val.2 p.val.2 := by
  have he : ((strictBlockTriangularEquiv R b).symm (Pi.single q 1) : Matrix m m R) =
      single q.val.1 q.val.2 1 := by
    ext i j
    rw [coe_strictBlockTriangularEquiv_symm_apply, single_apply]
    by_cases hij : b i < b j
    · simp [hij, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]
    · have : ¬(q.val.1 = i ∧ q.val.2 = j) := fun h ↦ hij (h.1 ▸ h.2 ▸ q.property)
      simp [hij, this]
  rw [LinearMap.toMatrix_apply, Module.Basis.coe_ofEquivFun, Module.Basis.ofEquivFun_repr_apply,
    strictBlockTriangularEquiv_apply, BlockTriangular.coe_strictMulMul_apply,
    he]
  simp [Matrix.mul_apply, single_apply, ite_and]

/-- Ranking the coordinates `(i, j)` of a strictly block upper triangular matrix by `b i`, and then
by `b j` in the reversed order. -/
private def pairRank (b : m → α) (p : {p : m × m // b p.1 < b p.2}) : α ×ₗ αᵒᵈ :=
  toLex (b p.val.1, OrderDual.toDual (b p.val.2))

/-- The matrix of `X ↦ g X h` is block triangular. -/
private theorem blockTriangular_toMatrix_strictMulMul (hg : g.BlockTriangular b)
    (hh : h.BlockTriangular b) :
    (LinearMap.toMatrix (.ofEquivFun (strictBlockTriangularEquiv R b))
      (.ofEquivFun (strictBlockTriangularEquiv R b)) (hg.strictMulMul hh)).BlockTriangular
        (pairRank b) := fun p q hpq ↦ by
  rw [toMatrix_strictMulMul]
  rcases Prod.Lex.toLex_lt_toLex.1 hpq with h₁ | ⟨-, h₂⟩
  · rw [hg h₁, zero_mul]
  · rw [hh (OrderDual.toDual_lt_toDual.1 h₂), mul_zero]

/-- The diagonal blocks of the matrix of `X ↦ g X h` are Kronecker products. -/
private theorem det_toSquareBlock_toMatrix_strictMulMul (hg : g.BlockTriangular b)
    (hh : h.BlockTriangular b) {a a' : α} (haa' : a < a') :
    ((LinearMap.toMatrix (.ofEquivFun (strictBlockTriangularEquiv R b))
      (.ofEquivFun (strictBlockTriangularEquiv R b)) (hg.strictMulMul hh)).toSquareBlock
        (pairRank b) (toLex (a, OrderDual.toDual a'))).det =
      (g.toSquareBlock b a).det ^ Fintype.card {j // b j = a'} *
        (h.toSquareBlock b a').det ^ Fintype.card {i // b i = a} := by
  let f : {i // b i = a} × {j // b j = a'} ≃
      {q // pairRank b q = toLex (a, OrderDual.toDual a')} :=
    { toFun x := ⟨⟨(x.1, x.2), by simpa [x.1.property, x.2.property] using haa'⟩,
        by simp [pairRank, x.1.property, x.2.property]⟩
      invFun q := (⟨q.val.val.1, congrArg (fun x ↦ (ofLex x).1) q.property⟩,
        ⟨q.val.val.2, congrArg (fun x ↦ OrderDual.ofDual (ofLex x).2) q.property⟩)
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← det_submatrix_equiv_self f, ← det_transpose (h.toSquareBlock b a'), ← det_kronecker]
  congr 1
  ext x y
  exact toMatrix_strictMulMul hg hh (f x).val (f y).val

/-- **The determinant of `X ↦ g X h`** on the strictly block upper triangular matrices, for block
upper triangular `g` and `h` with diagonal blocks `g_a` and `h_a` of size `n_a`: it is
`∏_{a < a'} det(g_a) ^ n_{a'} * det(h_{a'}) ^ n_a`. -/
theorem BlockTriangular.det_strictMulMul (hg : g.BlockTriangular b) (hh : h.BlockTriangular b) :
    LinearMap.det (hg.strictMulMul hh) =
      ∏ p ∈ (Finset.univ.image b ×ˢ Finset.univ.image b) with p.1 < p.2,
        (g.toSquareBlock b p.1).det ^ Fintype.card {j // b j = p.2} *
          (h.toSquareBlock b p.2).det ^ Fintype.card {i // b i = p.1} := by
  rw [← LinearMap.det_toMatrix (.ofEquivFun (strictBlockTriangularEquiv R b)),
    (blockTriangular_toMatrix_strictMulMul hg hh).det]
  refine Finset.prod_nbij' (fun c ↦ ((ofLex c).1, OrderDual.ofDual (ofLex c).2))
    (fun p ↦ toLex (p.1, OrderDual.toDual p.2)) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_
  · intro c hc
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, p.property⟩
  · rintro ⟨a, a'⟩ hp
    obtain ⟨hp, hlt⟩ := Finset.mem_filter.1 hp
    obtain ⟨⟨i, -, rfl⟩, ⟨j, -, rfl⟩⟩ :=
      (Finset.mem_product.1 hp).imp Finset.mem_image.1 Finset.mem_image.1
    exact Finset.mem_image.2 ⟨⟨(i, j), hlt⟩, Finset.mem_univ _, rfl⟩
  · intro c hc
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hc
    exact det_toSquareBlock_toMatrix_strictMulMul hg hh p.property

/-- The determinant of `X ↦ u X v` is `1` for block upper unitriangular `u` and `v`. -/
theorem BlockUnitriangular.det_strictMulMul (hg : g.BlockUnitriangular b)
    (hh : h.BlockUnitriangular b) :
    LinearMap.det (hg.blockTriangular.strictMulMul hh.blockTriangular) = 1 := by
  simp [BlockTriangular.det_strictMulMul, hg.toSquareBlock_eq_one, hh.toSquareBlock_eq_one]

end MulMul

end Matrix

namespace TauCeti

section Radical

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (R : Type*) [CommRing R]
  (b : m → α)

/-- **The adjoint action of a parabolic subgroup of `GL_n` on the Lie algebra of its unipotent
radical**: a block upper triangular `p` sends a strictly block upper triangular `X` to
`p X p⁻¹`. -/
def blockRadicalAd :
    Representation R (blockTriangularGroup R b) (strictBlockTriangularSubmodule R b) where
  toFun p := (mem_blockTriangularGroup_iff.1 p.property).strictMulMul
    (mem_blockTriangularGroup_iff.1 (inv_mem p.property))
  map_one' := LinearMap.ext fun X ↦ Subtype.ext (by simp)
  map_mul' p q := LinearMap.ext fun X ↦ Subtype.ext (by simp [Matrix.mul_assoc])

variable {R b}

/-- `blockRadicalAd R b p` sends `X` to `p X p⁻¹`. -/
@[simp]
theorem coe_blockRadicalAd_apply (p : blockTriangularGroup R b)
    (X : strictBlockTriangularSubmodule R b) :
    (blockRadicalAd R b p X : Matrix m m R) = (p : GL m R).val * X * (p : GL m R)⁻¹.val :=
  (rfl)

variable (R b) in
/-- The determinant of the adjoint action of a parabolic subgroup of `GL_n` on the Lie algebra of
its unipotent radical, as a character with values in `Rˣ`. -/
noncomputable def blockRadicalAdDet : blockTriangularGroup R b →* Rˣ :=
  (Units.map LinearMap.det).comp (blockRadicalAd R b).toHomUnits

@[simp]
theorem val_blockRadicalAdDet_apply (p : blockTriangularGroup R b) :
    (blockRadicalAdDet R b p : R) = LinearMap.det (blockRadicalAd R b p) :=
  (rfl)

open BlockTriangularGroup in
/-- **The determinant of the adjoint action on the Lie algebra of the unipotent radical** in terms
of the diagonal blocks `p_a`, of size `n_a`:
`det(Ad(p) | 𝔫) = ∏_{a < a'} det(p_a) ^ n_{a'} * det(p_{a'}) ^ (-n_a)`. -/
theorem blockRadicalAdDet_eq_prod (p : blockTriangularGroup R b) :
    blockRadicalAdDet R b p =
      ∏ x ∈ (Finset.univ.image b ×ˢ Finset.univ.image b) with x.1 < x.2,
        GeneralLinearGroup.det (diagBlock b x.1 p) ^ Fintype.card {j // b j = x.2} *
          (GeneralLinearGroup.det (diagBlock b x.2 p) ^ Fintype.card {i // b i = x.1})⁻¹ := by
  refine Units.ext ?_
  rw [val_blockRadicalAdDet_apply]
  refine (BlockTriangular.det_strictMulMul (mem_blockTriangularGroup_iff.1 p.property)
    (mem_blockTriangularGroup_iff.1 (inv_mem p.property))).trans ?_
  simp only [Units.coe_prod, Units.val_mul, Units.val_pow_eq_pow_val, ← inv_pow, ← map_inv,
    GeneralLinearGroup.val_det_apply, coe_diagBlock, InvMemClass.coe_inv]

/-- The determinant of the adjoint action is trivial on the unipotent radical. -/
theorem blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup (p : blockTriangularGroup R b)
    (hp : (p : GL m R) ∈ unitriangularSubgroup b R) : blockRadicalAdDet R b p = 1 :=
  Units.ext <| BlockUnitriangular.det_strictMulMul ((mem_unitriangularSubgroup b).1 hp)
    ((mem_unitriangularSubgroup b).1 (inv_mem hp))

end Radical

section Borel

variable {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R]

/-- **For the upper triangular subgroup** the determinant of the adjoint action on the strictly
upper triangular matrices is `∏_{i < j} p_i / p_j`, in terms of the diagonal entries `p_i`. -/
theorem blockRadicalAdDet_id (p : upperTriangularGroup m R) :
    blockRadicalAdDet R (id : m → m)
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p) =
      borelModulusChar (MonoidHom.id Rˣ) (UpperTriangularGroup.diag p) := by
  have hdet (i : m) : GeneralLinearGroup.det (BlockTriangularGroup.diagBlock id i
      (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p)) =
      UpperTriangularGroup.diag p i := by
    have : Unique {j : m // id j = i} := Unique.subtypeEq i
    refine Units.ext ?_
    rw [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock, det_unique,
      UpperTriangularGroup.diag_apply_val, toSquareBlock_def]
    have : ((default : {j : m // id j = i}) : m) = i := (default : {j : m // id j = i}).property
    simp [this]
  simp [blockRadicalAdDet_eq_prod, borelModulusChar_apply, hdet]

end Borel

end TauCeti
