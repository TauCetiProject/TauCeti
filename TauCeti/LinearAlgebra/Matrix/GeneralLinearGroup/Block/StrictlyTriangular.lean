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
import TauCeti.LinearAlgebra.Matrix.Triangular.Factor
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
* `TauCeti.blockRadicalAdDet_toDual_mul`: on block diagonal matrices, the determinants for the two
  opposite parabolic subgroups are inverse to each other.
* `TauCeti.blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup`: the determinant is trivial on
  `N`, and on the block upper unitriangular matrices in `P` for any other ranking.
* `RingHom.map_blockRadicalAdDet`: the determinant commutes with ring homomorphisms.
* `TauCeti.blockRadicalAdDet_const`: the determinant is trivial for a constant ranking.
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

open BlockTriangularGroup OrderDual in
/-- **The determinants for opposite parabolic subgroups are inverse to each other**: on a block
diagonal matrix, the determinant of the adjoint action on the block lower triangular radical is the
inverse of that on the block upper triangular one. -/
theorem blockRadicalAdDet_toDual_mul {p : blockTriangularGroup R b}
    {p' : blockTriangularGroup R (toDual ∘ b)} (h : (p' : GL m R) = p) :
    blockRadicalAdDet R (toDual ∘ b) p' * blockRadicalAdDet R b p = 1 := by
  have hd (a : α) : GeneralLinearGroup.det (diagBlock (toDual ∘ b) (toDual a) p') =
      GeneralLinearGroup.det (diagBlock b a p) := Units.ext <| by
    rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, coe_diagBlock,
      coe_diagBlock, h]
    rfl
  rw [blockRadicalAdDet_eq_prod, blockRadicalAdDet_eq_prod, mul_eq_one_iff_eq_inv,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_bij' (fun x _ ↦ (ofDual x.2, ofDual x.1))
    (fun x _ ↦ (toDual x.2, toDual x.1))
    (by simp +contextual) (by simp +contextual) (by simp) (by simp) fun x _ ↦ ?_
  have h₁ := hd (ofDual x.1)
  have h₂ := hd (ofDual x.2)
  rw [toDual_ofDual] at h₁ h₂
  rw [h₁, h₂, _root_.mul_inv_rev, inv_inv]
  rfl

open BlockTriangularGroup in
/-- The determinant of the adjoint action commutes with ring homomorphisms: if `q` is the image of
`p` under `f : R →+* S`, then the determinant of `q` is the image of that of `p`. -/
theorem _root_.RingHom.map_blockRadicalAdDet {S : Type*} [CommRing S] (f : R →+* S)
    {p : blockTriangularGroup R b} {q : blockTriangularGroup S b}
    (hq : (q : GL m S) = GeneralLinearGroup.map f p) :
    Units.map f (blockRadicalAdDet R b p) = blockRadicalAdDet S b q := by
  have hdet (a : α) : Units.map f (GeneralLinearGroup.det (diagBlock b a p)) =
      GeneralLinearGroup.det (diagBlock b a q) := by
    rw [← GeneralLinearGroup.map_det]
    refine congrArg _ (Units.ext ?_)
    rw [GeneralLinearGroup.val_map_apply, coe_diagBlock, coe_diagBlock, hq,
      GeneralLinearGroup.val_map_apply, map_toSquareBlock]
  simp only [blockRadicalAdDet_eq_prod, map_prod, map_mul, map_inv, map_pow, hdet]

/-- For a constant ranking the parabolic subgroup is the whole group and the unipotent radical is
trivial, so the determinant of the adjoint action is trivial. -/
@[simp]
theorem blockRadicalAdDet_const (c : α) : blockRadicalAdDet R (fun _ : m ↦ c) = 1 := by
  ext1 p
  rw [blockRadicalAdDet_eq_prod, one_apply]
  -- No pair of labels `x` in the image of a constant map satisfies `x.1 < x.2`.
  exact Finset.prod_eq_one fun x hx ↦ by grind

/-- The determinant of the adjoint action is trivial on the unipotent radical, and more generally at
every element of the parabolic subgroup that is block upper unitriangular for some ranking `b'`. -/
theorem blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup {β : Type*} [LinearOrder β]
    {b' : m → β} (p : blockTriangularGroup R b) (hp : (p : GL m R) ∈ unitriangularSubgroup b' R) :
    blockRadicalAdDet R b p = 1 := by
  -- The diagonal blocks of `p` for `b` are block upper unitriangular for `b'`.
  have hdet (a : α) : GeneralLinearGroup.det (BlockTriangularGroup.diagBlock b a p) = 1 := by
    refine Units.ext ?_
    rw [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock]
    exact (((mem_unitriangularSubgroup b').1 hp).toSquareBlockProp (b · = a)).det_eq_one
  simp [blockRadicalAdDet_eq_prod, hdet]

end Radical

section Parabolic

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (R : Type*) [CommRing R]
  (b : m → α)

/-- **The adjoint action of a parabolic subgroup of `GL_n` on its Lie algebra**: a block upper
triangular `p` sends a block upper triangular `X` to `p X p⁻¹`. -/
noncomputable def blockTriangularAd :
    Representation R (blockTriangularGroup R b) (blockTriangularSubalgebra R R b).toSubmodule :=
  (adRepresentation (blockTriangularGroup R b).subtype).subrepresentation _ fun p X hX ↦ by
    simpa using ((mem_blockTriangularGroup_iff.1 p.property).mul
      (mem_blockTriangularSubalgebra.1 ((Subalgebra.mem_toSubmodule _).1 hX))).mul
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
  let e := upperTriangularEquivProd m R
  refine Units.ext ?_
  rw [Representation.coe_detChar_apply, val_blockRadicalAdDet_apply,
    ← LinearMap.det_conj (blockTriangularAd R id q) e, LinearMap.det_eq_det_snd_comp_comp_inr]
  · congr 1
    ext1 X
    have h : e (blockTriangularAd R id q (e.symm (0, X))) = (0, blockRadicalAd R id q X) := by
      rw [← e.eq_symm_apply]
      exact Subtype.ext <| by simp [e]
    simp [h]
  · intro z
    obtain ⟨X, rfl⟩ := e.surjective z
    -- Conjugation by `q` does not change the diagonal of an upper triangular matrix.
    simpa [e] using hq.diag_mul_mul_inv
      (mem_blockTriangularSubalgebra.1 ((Subalgebra.mem_toSubmodule _).1 X.property))
      (isUnits_det_units (q : GL m R))

end Borel

end TauCeti
