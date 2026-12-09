/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Algebra.Group.Equiv.Opposite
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
* `Matrix.GeneralLinearGroup.inverseTranspose_inv_eq_iff_isSymm`: an invertible matrix is
  symmetric exactly when it equals the inverse transpose of its inverse.
* `Matrix.GeneralLinearGroup.map_inverseTranspose`: naturality under ring homomorphisms.
* `Matrix.GeneralLinearGroup.inverseTranspose_mem_range_map_subtype_iff`: inverse transpose
  preserves the invertible matrices that come from a subring.
* `Matrix.GeneralLinearGroup.bijective_coe_inv_of_isSymm`: the inverses of symmetric
  representatives of the left cosets of `GLₙ(s)` again visit each left coset exactly once.
* `Subgroup.map_inverseTranspose_eq_self`: a subgroup stable under inverse transpose is its own
  image.
* `TauCeti.inverseTranspose_diagGL`: action on diagonal matrices.
* `TauCeti.inverseTranspose_permutationGL`: permutation matrices are fixed.
* `TauCeti.inverseTranspose_transvectionUnit`: action on elementary transvections.
* `TauCeti.mem_unitarySubgroup_GL_iff_inverseTranspose_eq`: over a commutative star ring, an
  invertible matrix is unitary exactly when its inverse transpose is its entrywise star.
* `Matrix.inverseTranspose_mem_unitaryGroupOf`: for `S * K = 1`, `g ∈ unitaryGroupOf S` implies
  `inverseTranspose g ∈ unitaryGroupOf Kᵀ`.
* `Matrix.unitaryGroup.inverseTranspose`: restriction to the standard unitary group, with
  `Matrix.unitaryGroup.coe_inverseTranspose` giving its matrix `(star u)ᵀ`.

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
theorem map_inverseTranspose (f : A →+* B) (g : GL n A) :
    Units.map (MonoidHom.ofClass (f.mapMatrix (m := n))) (inverseTranspose g) =
      inverseTranspose (Units.map (MonoidHom.ofClass (f.mapMatrix (m := n))) g) := by
  apply Units.ext
  simp [coe_inverseTranspose, ← map_inv, Matrix.transpose_map]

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

end Subgroup

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Type*}

/-- Inverse transpose inverts the entries of an invertible diagonal matrix. -/
@[simp]
theorem inverseTranspose_diagGL [CommSemiring A] (d : n → Aˣ) :
    Matrix.GeneralLinearGroup.inverseTranspose (diagGL d) = diagGL (fun i => (d i)⁻¹) := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv, diagGL_coe]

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

end TauCeti

namespace Matrix

variable {R n : Type*} [CommSemiring R] [StarRing R] [Fintype n] [DecidableEq n]

/-- If `S * K = 1` over a commutative star semiring, then the inverse-transpose automorphism maps
`unitaryGroupOf S` into `unitaryGroupOf Kᵀ`. -/
theorem inverseTranspose_mem_unitaryGroupOf {S K : Matrix n n R} (hSK : S * K = 1)
    {g : GL n R} (hg : g ∈ unitaryGroupOf S) :
    GeneralLinearGroup.inverseTranspose g ∈ unitaryGroupOf Kᵀ := by
  have h := mem_unitaryGroupOf_iff.mp (star_inv_mem_unitaryGroupOf hSK hg)
  rw [mem_unitaryGroupOf_iff]
  simpa [GeneralLinearGroup.coe_inverseTranspose, Matrix.transpose_mul, Matrix.mul_assoc,
    star_eq_conjTranspose, conjTranspose_transpose_eq_transpose_conjTranspose] using
    congrArg Matrix.transpose h

end Matrix

namespace Matrix.unitaryGroup

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

/-- Inverse transpose maps the standard unitary group to itself. -/
theorem inverseTranspose_mem_unitaryGroup (u : unitaryGroup n R) :
    (GeneralLinearGroup.inverseTranspose (Unitary.toUnits u) : Matrix n n R) ∈
      unitaryGroup n R := by
  have hu : Unitary.toUnits u ∈ unitaryGroupOf (1 : Matrix n n R) := by
    simpa only [mem_unitaryGroupOf_iff, mul_one, Unitary.val_toUnits_apply,
      ← mem_unitaryGroup_iff'] using u.property
  simpa only [transpose_one, mem_unitaryGroupOf_iff, mul_one, ← mem_unitaryGroup_iff'] using
    inverseTranspose_mem_unitaryGroupOf (K := 1) (mul_one _) hu

/-- Inverse transpose on `U(n)` in the standard matrix realization. -/
def inverseTranspose : unitaryGroup n R ≃* unitaryGroup n R where
  toFun u := ⟨_, inverseTranspose_mem_unitaryGroup u⟩
  invFun u := ⟨_, inverseTranspose_mem_unitaryGroup u⟩
  left_inv u := Subtype.ext <| by ext; simp [Matrix.star_apply]
  right_inv u := Subtype.ext <| by ext; simp [Matrix.star_apply]
  map_mul' u v := Subtype.ext <| by simp

/-- Inverse transpose of a unitary matrix, viewed in the general linear group. -/
@[simp] theorem toUnits_inverseTranspose (u : unitaryGroup n R) :
    Unitary.toUnits (inverseTranspose u) =
      GeneralLinearGroup.inverseTranspose (Unitary.toUnits u) := Units.ext rfl

/-- The matrix underlying the inverse transpose of a unitary matrix `u` is `(star u)ᵀ`. -/
@[simp] theorem coe_inverseTranspose (u : unitaryGroup n R) :
    ((inverseTranspose u : unitaryGroup n R) : Matrix n n R) = (star (u : Matrix n n R))ᵀ := by
  simpa only [Unitary.val_toUnits_apply, GeneralLinearGroup.coe_inverseTranspose,
    Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star] using
    congrArg Units.val (toUnits_inverseTranspose u)

/-- Inverse transpose is an involution on the unitary group. -/
@[simp] theorem inverseTranspose_inverseTranspose (u : unitaryGroup n R) :
    inverseTranspose (inverseTranspose u) = u :=
  Unitary.toUnits_injective <| by
    simp only [toUnits_inverseTranspose, GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- The inverse of inverse transpose on the unitary group is inverse transpose itself. -/
@[simp] theorem inverseTranspose_symm :
    (inverseTranspose : unitaryGroup n R ≃* unitaryGroup n R).symm = inverseTranspose :=
  MulEquiv.ext fun _ ↦ rfl

end Matrix.unitaryGroup
