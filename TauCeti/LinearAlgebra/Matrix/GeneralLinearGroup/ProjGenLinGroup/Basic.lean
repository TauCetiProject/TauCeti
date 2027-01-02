/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Classes of matrices in `PGL(n, R)`

Two invertible matrices have the same class in `PGL(n, R)` exactly when they differ by a scalar
unit, `Matrix.ProjGenLinGroup.mk_eq_mk_iff`. This file records consequences phrased with
scalar multiples of matrices and with scalar matrices.

## Main statements

* `Matrix.ProjGenLinGroup.exists_mul_eq_smul_mul_of_commute`: matrices whose classes in `PGL`
  commute, commute up to a scalar.
* `Matrix.ProjGenLinGroup.isDiag_or_diag_eq_zero_of_commute_mk_diagonal`: a matrix whose class
  commutes with that of a diagonal matrix with distinct entries is diagonal or has zero diagonal.
* `Matrix.ProjGenLinGroup.mk_eq_mk_of_val_eq_smul`: an invertible matrix that is a scalar
  multiple of another has the same class.
* `Matrix.ProjGenLinGroup.mk_comp_map`: the projection of `GL` to `PGL` commutes with a change of
  rings.
* `Matrix.ProjGenLinGroup.map_injective`: extending scalars along an injection preserves
  distinct projective classes.
* `Matrix.ProjGenLinGroup.quotientCenterEquiv`: a basis of a free module `V` identifies the
  quotient of `GL(V)` by its centre with `PGL(n, R)`.
* `Matrix.ProjGenLinGroup.map_mk_eq_one_of_map_eq_scalar`: an invertible matrix that becomes a
  scalar matrix under a ring homomorphism `f` is trivial in `PGL` after `f`.
* `Matrix.ProjGenLinGroup.exists_mulVec_eq_smul_of_mk_eq_mk`: matrices with the same class have
  the same eigenvectors.
-/

public section

open Matrix

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two invertible matrices whose classes in `PGL(n, R)` commute, commute up to a scalar. -/
theorem exists_mul_eq_smul_mul_of_commute {R : Type*} [CommRing R] {X Y : GL n R}
    (h : Commute (mk X) (mk Y)) :
    ∃ c : R, (X : Matrix n n R) * Y = c • ((Y : Matrix n n R) * X) := by
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.1
    (by rw [map_mul, map_mul]; exact h.eq.symm : mk (Y * X) = mk (X * Y))
  refine ⟨(u : R), ?_⟩
  rw [← Units.val_mul, ← hu]
  simp [Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal]

/-- An invertible matrix whose class in `PGL(n, R)` commutes with that of a diagonal matrix with
pairwise distinct entries is diagonal, or all its diagonal entries vanish. -/
theorem isDiag_or_diag_eq_zero_of_commute_mk_diagonal {R : Type*} [CommRing R] [NoZeroDivisors R]
    {X : GL n R} {t : n → Rˣ} (ht : Function.Injective t)
    (h : Commute (mk X) (mk (GeneralLinearGroup.diagonal t))) :
    (X : Matrix n n R).IsDiag ∨ (X : Matrix n n R).diag = 0 := by
  obtain ⟨c, hc⟩ := exists_mul_eq_smul_mul_of_commute h
  rw [GeneralLinearGroup.coe_diagonal_apply] at hc
  by_cases h1 : c = 1
  · rw [h1, one_smul] at hc
    exact Or.inl (TauCeti.isDiag_of_commute_diagonal (Units.val_injective.comp ht) hc.symm)
  · -- The `(i, i)` entries of the two products are `X i i * t i` and `c * t i * X i i`.
    rw [← smul_mul_assoc, ← diagonal_smul] at hc
    refine Or.inr (funext fun i ↦ ?_)
    rw [diag_apply, Pi.zero_apply]
    exact TauCeti.apply_eq_zero_of_mul_diagonal_eq_diagonal_mul hc fun hi ↦
      h1 ((t i).isUnit.mul_eq_right.1 hi)

/-- An invertible matrix that is a scalar multiple of another has the same class in
`PGL(n, R)`. -/
theorem mk_eq_mk_of_val_eq_smul {R : Type*} [CommRing R] {X Y : GL n R} {c : R}
    (h : (X : Matrix n n R) = c • (Y : Matrix n n R)) : mk X = mk Y := by
  -- Over the empty index type `GL n R` is trivial; otherwise `c` is a unit, since
  -- `det X = c ^ card n * det Y` is one.
  rcases isEmpty_or_nonempty n with hn | hn
  · exact congrArg mk (Subsingleton.elim X Y)
  have hc : IsUnit c := by
    have hdet : IsUnit (c ^ Fintype.card n * (Y : Matrix n n R).det) := by
      rw [← Matrix.det_smul, ← h]; exact X.isUnit.map Matrix.detMonoidHom
    exact (isUnit_pow_iff Fintype.card_ne_zero).1 (isUnit_of_mul_isUnit_left hdet)
  refine mk_eq_mk_iff.2 ⟨hc.unit⁻¹, Units.ext ?_⟩
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, h]
  simp [Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal, smul_smul]

/-- The projection of `GL n` to `PGL n` commutes with a change of rings. -/
theorem mk_comp_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (mk (n := n)).comp (GeneralLinearGroup.map f) = (map f).comp mk :=
  MonoidHom.ext fun g ↦ (map_mk f g).symm

/-- An injective ring map induces an injection of projective general linear groups. -/
theorem map_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (map (n := n) f) :=
  (QuotientGroup.map_injective_iff _ _ _ (GeneralLinearGroup.map_center_le f)).mpr
    (Subgroup.comap_center_le_center (GeneralLinearGroup.map_injective hf))

/-- The identification of the quotient of `GL(V)` by its centre with `PGL(n, R)` given by a basis of
the module `V`: it sends the class of an automorphism to the class of its matrix. -/
noncomputable def quotientCenterEquiv {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Module.Basis n R V) :
    LinearMap.GeneralLinearGroup R V ⧸ Subgroup.center (LinearMap.GeneralLinearGroup R V) ≃*
      PGL(n, R) :=
  QuotientGroup.congr _ _ (GeneralLinearGroup.toLin' b).symm (Subgroup.map_center_eq _)

@[simp]
theorem quotientCenterEquiv_mk {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Module.Basis n R V) (g : LinearMap.GeneralLinearGroup R V) :
    quotientCenterEquiv b g = mk ((GeneralLinearGroup.toLin' b).symm g) :=
  (rfl)

@[simp]
theorem quotientCenterEquiv_symm_mk {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Module.Basis n R V) (A : GL n R) :
    (quotientCenterEquiv b).symm (mk A) = GeneralLinearGroup.toLin' b A := by
  rw [MulEquiv.symm_apply_eq, quotientCenterEquiv_mk, MulEquiv.symm_apply_apply]

/-- An invertible matrix whose image under a ring homomorphism `f` is a scalar matrix has trivial
class in `PGL(n, S)` after `f`. For instance, an integral matrix that is scalar modulo `p` is
trivial in `PGL(n, ℤ/p)`. -/
theorem map_mk_eq_one_of_map_eq_scalar {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {g : GL n R} {c : S} (hg : (g : Matrix n n R).map f = Matrix.scalar n c) :
    map f (mk g) = 1 := by
  rw [map_mk, mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  exact ⟨c, hg.symm⟩

/-- Two invertible matrices with the same class in `PGL(n, R)` have the same eigenvectors: an
eigenvector of the first is an eigenvector of the second. -/
theorem exists_mulVec_eq_smul_of_mk_eq_mk {R : Type*} [CommRing R] {A B : GL n R}
    (h : mk A = mk B) {c : R} {w : n → R} (hw : (A : Matrix n n R) *ᵥ w = c • w) :
    ∃ d : R, (B : Matrix n n R) *ᵥ w = d • w := by
  obtain ⟨u, rfl⟩ := mk_eq_mk_iff.1 h
  refine ⟨u * c, ?_⟩
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, ← mulVec_mulVec, Matrix.scalar_apply,
    diagonal_const_mulVec, mulVec_smul, hw, smul_smul]

end Matrix.ProjGenLinGroup
