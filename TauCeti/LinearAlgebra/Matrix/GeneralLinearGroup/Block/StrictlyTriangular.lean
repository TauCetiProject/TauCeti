/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.Block.StrictlyTriangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar
public import TauCeti.RepresentationTheory.Charpoly
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.RepresentationTheory.OfGL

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
value of this determinant is the modulus character of `P`. The module `𝔫` is
`TauCeti.strictBlockTriangularSubmodule R b`, and the determinant is computed from that of
`X ↦ g X h` (`Matrix.BlockTriangular.det_strictMulLeftRight`).

## Main definitions

* `TauCeti.blockRadicalAd R b`: the representation `Ad(p) X = p X p⁻¹` of the block triangular group
  on `𝔫`.
* `TauCeti.blockRadicalAdDet R b`: its determinant, with values in `Rˣ`.
* `TauCeti.blockTriangularAd R b`: the representation `Ad(p) X = p X p⁻¹` of the block triangular
  group on its own Lie algebra, the block triangular matrices.

## Main results

* `TauCeti.blockRadicalAdDet_eq_prod`: the formula above.
* `TauCeti.blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup`: the determinant is trivial on
  `N`.
* `TauCeti.blockRadicalAdDet_id`: the case of the upper triangular subgroup.
* `TauCeti.detChar_blockTriangularAd_id`: for the upper triangular subgroup, the determinant of the
  adjoint action on the whole Lie algebra is the same character.
-/

public section

open Matrix

namespace TauCeti

section Radical

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (R : Type*) [CommRing R]
  (b : m → α)

/-- **The adjoint action of a parabolic subgroup of `GL_n` on the Lie algebra of its unipotent
radical**: a block upper triangular `p` sends a strictly block upper triangular `X` to
`p X p⁻¹`. -/
noncomputable def blockRadicalAd :
    Representation R (blockTriangularGroup R b) (strictBlockTriangularSubmodule R b) :=
  (adRepresentation (blockTriangularGroup R b).subtype).subrepresentation _ fun p X hX ↦ by
    simpa using ((mem_blockTriangularGroup_iff.1 p.property).mul_strictBlockTriangular
      (mem_strictBlockTriangularSubmodule.1 hX)).mul_blockTriangular
        (mem_blockTriangularGroup_iff.1 (inv_mem p.property))

variable {R b}

/-- `blockRadicalAd R b p` sends `X` to `p X p⁻¹`. -/
@[simp]
theorem coe_blockRadicalAd_apply (p : blockTriangularGroup R b)
    (X : strictBlockTriangularSubmodule R b) :
    (blockRadicalAd R b p X : Matrix m m R) = (p : GL m R).val * X * (p : GL m R)⁻¹.val := by
  simp [blockRadicalAd]

/-- `blockRadicalAd R b p` is the endomorphism `X ↦ g X h` for `g = p` and `h = p⁻¹`. -/
theorem blockRadicalAd_apply_eq_strictMulLeftRight (p : blockTriangularGroup R b) :
    blockRadicalAd R b p = (mem_blockTriangularGroup_iff.1 p.property).strictMulLeftRight
      (mem_blockTriangularGroup_iff.1 (inv_mem p.property)) :=
  LinearMap.ext fun X ↦ Subtype.ext <| by simp

variable (R b) in
/-- The determinant of the adjoint action of a parabolic subgroup of `GL_n` on the Lie algebra of
its unipotent radical, as a character with values in `Rˣ`. -/
noncomputable def blockRadicalAdDet : blockTriangularGroup R b →* Rˣ :=
  (blockRadicalAd R b).detChar

@[simp]
theorem val_blockRadicalAdDet_apply (p : blockTriangularGroup R b) :
    (blockRadicalAdDet R b p : R) = LinearMap.det (blockRadicalAd R b p) :=
  Representation.coe_detChar_apply _ p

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
  rw [val_blockRadicalAdDet_apply, blockRadicalAd_apply_eq_strictMulLeftRight,
    BlockTriangular.det_strictMulLeftRight]
  simp only [Units.coe_prod, Units.val_mul, Units.val_pow_eq_pow_val, ← inv_pow, ← map_inv,
    GeneralLinearGroup.val_det_apply, coe_diagBlock, InvMemClass.coe_inv]

/-- The determinant of the adjoint action is trivial on the unipotent radical. -/
theorem blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup (p : blockTriangularGroup R b)
    (hp : (p : GL m R) ∈ unitriangularSubgroup b R) : blockRadicalAdDet R b p = 1 :=
  Units.ext <| by
    rw [val_blockRadicalAdDet_apply, blockRadicalAd_apply_eq_strictMulLeftRight, Units.val_one]
    exact BlockUnitriangular.det_strictMulLeftRight_eq_one ((mem_unitriangularSubgroup b).1 hp)
      ((mem_unitriangularSubgroup b).1 (inv_mem hp))

end Radical

section Parabolic

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (R : Type*) [CommRing R]
  (b : m → α)

/-- **The adjoint action of a parabolic subgroup of `GL_n` on its Lie algebra**: a block upper
triangular `p` sends a block upper triangular `X` to `p X p⁻¹`. -/
noncomputable def blockTriangularAd :
    Representation R (blockTriangularGroup R b) (blockTriangularSubalgebra R R b).toSubmodule :=
  (adRepresentation (blockTriangularGroup R b).subtype).subrepresentation _ fun p X hX ↦ by
    simpa using ((mem_blockTriangularGroup_iff.1 p.property).mul hX).mul
      (mem_blockTriangularGroup_iff.1 (inv_mem p.property))

variable {R b}

/-- `blockTriangularAd R b p` sends `X` to `p X p⁻¹`. -/
@[simp]
theorem coe_blockTriangularAd_apply (p : blockTriangularGroup R b)
    (X : (blockTriangularSubalgebra R R b).toSubmodule) :
    (blockTriangularAd R b p X : Matrix m m R) = (p : GL m R).val * X * (p : GL m R)⁻¹.val := by
  simp [blockTriangularAd]

end Parabolic

section Borel

variable {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R]

/-- **For the upper triangular subgroup** the determinant of the adjoint action on the strictly
upper triangular matrices is `∏_{i < j} p_i / p_j`, in terms of the diagonal entries `p_i`. -/
theorem blockRadicalAdDet_id (p : upperTriangularGroup m R) :
    blockRadicalAdDet R (id : m → m)
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p) =
      borelModulusChar (MonoidHom.id Rˣ) (UpperTriangularGroup.diag p) := by
  simp [blockRadicalAdDet_eq_prod, borelModulusChar_apply]

variable (m R) in
/-- An upper triangular matrix is given by its diagonal and its strictly upper triangular part. -/
private def upperTriangularEquivProd :
    (blockTriangularSubalgebra R R (id : m → m)).toSubmodule ≃ₗ[R]
      (m → R) × strictBlockTriangularSubmodule R (id : m → m) where
  toFun X := (diag X.val, ⟨X.val - diagonal (diag X.val),
    mem_strictBlockTriangularSubmodule.2 fun i j hij ↦ by
      rcases hij.eq_or_lt with h | h
      · obtain rfl : j = i := h
        simp
      · simp [X.property h, (show j ≠ i from h.ne).symm]⟩)
  map_add' X Y := Prod.ext rfl <| Subtype.ext <| Matrix.ext fun i j ↦ by
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  map_smul' c X := Prod.ext rfl <| Subtype.ext <| Matrix.ext fun i j ↦ by
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  invFun Y := ⟨diagonal Y.1 + Y.2.val,
    (blockTriangular_diagonal _).add
      (mem_strictBlockTriangularSubmodule.1 Y.2.property).blockTriangular⟩
  left_inv X := by ext; simp
  right_inv Y := by
    have h (i) : Y.2.val i i = 0 := mem_strictBlockTriangularSubmodule.1 Y.2.property le_rfl
    ext i j <;> simp [h, diagonal_apply]

/-- **The determinant of the adjoint action of the upper triangular subgroup on its Lie algebra**
is that of its action on the strictly upper triangular matrices, `∏_{i < j} p_i / p_j` in terms of
the diagonal entries `p_i`: conjugation does not change the diagonal of an upper triangular
matrix. -/
theorem detChar_blockTriangularAd_id (p : upperTriangularGroup m R) :
    (blockTriangularAd R (id : m → m)).detChar
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p) =
      borelModulusChar (MonoidHom.id Rˣ) (UpperTriangularGroup.diag p) := by
  rw [← blockRadicalAdDet_id]
  set q := Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p
  have hq : IsUpperTriangular (q : GL m R).val := mem_blockTriangularGroup_iff.1 q.property
  have hq' : IsUpperTriangular (q : GL m R)⁻¹.val :=
    mem_blockTriangularGroup_iff.1 (inv_mem q.property)
  -- Conjugation by `q` does not change the diagonal of an upper triangular matrix.
  have hdiag {X : Matrix m m R} (hX : X.IsUpperTriangular) :
      diag ((q : GL m R).val * X * (q : GL m R)⁻¹.val) = diag X := by
    rw [IsUpperTriangular.diag_mul (hq.mul hX) hq', IsUpperTriangular.diag_mul hq hX,
      mul_right_comm, ← IsUpperTriangular.diag_mul hq hq', Units.mul_inv, diag_one, one_mul]
  let e := upperTriangularEquivProd m R
  refine Units.ext ?_
  rw [Representation.coe_detChar_apply, val_blockRadicalAdDet_apply,
    ← LinearMap.det_conj (blockTriangularAd R id q) e, LinearMap.det_eq_det_snd_comp_comp_inr]
  · congr 1
    ext1 X
    have hX' := mem_strictBlockTriangularSubmodule.1 X.property
    have hX : diag X.val = 0 := funext fun i ↦ hX' le_rfl
    have h := (hdiag hX'.blockTriangular).trans hX
    rw [coe_units_inv] at h
    exact Subtype.ext <| by simp [e, upperTriangularEquivProd, h]
  · intro z
    obtain ⟨X, rfl⟩ := e.surjective z
    have h := hdiag X.property
    rw [coe_units_inv] at h
    simp [e, upperTriangularEquivProd, h]

end Borel

end TauCeti
