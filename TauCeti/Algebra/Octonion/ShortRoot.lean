/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Automorphism
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.Algebra.Octonion.Idempotent
import TauCeti.LinearAlgebra.Matrix.CrossProduct
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Elementary

/-!
# Short root groups in the Zorn model of G₂

The vector automorphisms of the split octonions are additive along each fixed direction.
The three coordinate directions in each of the two vector entries give the six short
root groups `upperRootHom` and `lowerRootHom`. Conjugation by the long-root SL₃ acts on
the vector parameters through the standard representation and its dual, respectively.
The diagonal torus therefore normalizes all six groups.

For distinct indices the mixed commutator is an elementary transvection with coefficient
`-3ab` (`commutatorElement_upperRootHom_lowerRootHom`). These formulas hold over every
commutative ring, including rings with nilpotents.

Over a field of characteristic different from three, the six short root groups generate
the full automorphism group (`eq_top_of_upperRootHom_of_lowerRootHom`). Thus to prove
surjectivity of a comparison homomorphism on these field points it suffices to realize
these six families. The proof uses elementary generation of SL₃ and the stabilizer
of a diagonal idempotent from `TauCeti.Algebra.Octonion.Idempotent`.
-/

public section

namespace TauCeti.Octonion

open Matrix

variable {R : Type*} [CommRing R]

/-- The upper vector parameter can be recovered from the first diagonal idempotent. -/
theorem upperAut_injective : Function.Injective (upperAut (R := R)) := by
  intro u v h
  simpa only [upperAut_apply_diagIdempotent] using
    congrArg (fun g : automorphismGroup R (Octonion R) =>
      ((g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩).v) h

/-- The lower vector parameter can be recovered from the first diagonal idempotent. -/
theorem lowerAut_injective : Function.Injective (lowerAut (R := R)) := by
  intro u v h
  simpa only [lowerAut_apply_diagIdempotent] using
    congrArg (fun g : automorphismGroup R (Octonion R) =>
      ((g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩).w) h

section Lines

attribute [local simp] LinearMap.map_smul₂

/-- The upper vector automorphisms form a one-parameter group along each line. -/
theorem upperAut_add_smul (u : Fin 3 → R) (a b : R) :
    upperAut ((a + b) • u) = upperAut (a • u) * upperAut (b • u) := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  · ring
  · ring
  · module
  · module

/-- The lower vector automorphisms form a one-parameter group along each line. -/
theorem lowerAut_add_smul (u : Fin 3 → R) (a b : R) :
    lowerAut ((a + b) • u) = lowerAut (a • u) * lowerAut (b • u) := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp
  · ring
  · ring
  · module
  · module

end Lines

/-- The short root homomorphism in the upper coordinate of weight εᵢ. -/
def upperRootHom (i : Fin 3) : Multiplicative R →* automorphismGroup R (Octonion R) where
  toFun a := upperAut (Pi.single i a.toAdd)
  map_one' := by simp
  map_mul' a b := by
    simpa [← Pi.single_smul'] using
      upperAut_add_smul (Pi.single i (1 : R)) a.toAdd b.toAdd

/-- The short root homomorphism in the lower coordinate of weight −εᵢ. -/
def lowerRootHom (i : Fin 3) : Multiplicative R →* automorphismGroup R (Octonion R) where
  toFun a := lowerAut (Pi.single i a.toAdd)
  map_one' := by simp
  map_mul' a b := by
    simpa [← Pi.single_smul'] using
      lowerAut_add_smul (Pi.single i (1 : R)) a.toAdd b.toAdd

@[simp]
theorem upperRootHom_apply (i : Fin 3) (a : Multiplicative R) :
    upperRootHom i a = upperAut (Pi.single i a.toAdd) := (rfl)

@[simp]
theorem lowerRootHom_apply (i : Fin 3) (a : Multiplicative R) :
    lowerRootHom i a = lowerAut (Pi.single i a.toAdd) := (rfl)

/-- Each upper root group is a copy of the additive group. -/
theorem upperRootHom_injective (i : Fin 3) :
    Function.Injective (upperRootHom (R := R) i) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  simp only [upperRootHom_apply] at h
  exact Pi.single_injective i (upperAut_injective h)

/-- Each lower root group is a copy of the additive group. -/
theorem lowerRootHom_injective (i : Fin 3) :
    Function.Injective (lowerRootHom (R := R) i) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  simp only [lowerRootHom_apply] at h
  exact Pi.single_injective i (lowerAut_injective h)

section Conjugation

variable (A : SpecialLinearGroup (Fin 3) R) (u : Fin 3 → R)

/-- Conjugation by the long-root SL₃ acts on upper parameters by the standard action. -/
theorem specialLinearAut_mul_upperAut :
    specialLinearAut A * upperAut u = upperAut (A.val *ᵥ u) * specialLinearAut A := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  have hd : A.val *ᵥ u ⬝ᵥ A.val.adjugateᵀ *ᵥ x.w = u ⬝ᵥ x.w := by
    rw [dotProduct_transpose_mulVec, mulVec_mulVec, adjugate_mul, dotProduct_comm]
    simp
  refine Octonion.ext ?_ ?_ ?_ ?_ <;>
    simp [hd, mulVec_add, mulVec_sub, mulVec_smul, mulVec_cross_mulVec]

/-- Conjugation by the long-root SL₃ acts on lower parameters by the dual action. -/
theorem specialLinearAut_mul_lowerAut :
    specialLinearAut A * lowerAut u = lowerAut (A.val.adjugateᵀ *ᵥ u) * specialLinearAut A := by
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  have hd : A.val.adjugateᵀ *ᵥ u ⬝ᵥ A.val *ᵥ x.v = u ⬝ᵥ x.v := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec, mulVec_mulVec, adjugate_mul]
    simp
  have hc : A.val.adjugateᵀ.adjugateᵀ = A.val := by
    rw [adjugate_transpose, transpose_transpose, adjugate_adjugate _ (by simp)]
    simp
  refine Octonion.ext ?_ ?_ ?_ ?_ <;>
    simp [hd, mulVec_add, mulVec_sub, mulVec_smul, mulVec_cross_mulVec, hc]

end Conjugation

open scoped commutatorElement

/-- For orthogonal parameters the mixed commutator is the long-root shear
`1 - 3 u tᵀ`. In particular the two automorphisms commute in characteristic three. -/
theorem commutatorElement_upperAut_lowerAut {u t : Fin 3 → R} (h : t ⬝ᵥ u = 0) :
    ⁅upperAut u, lowerAut t⁆ =
      specialLinearAut ⟨1 + (-3 : R) • vecMulVec u t, by
        rw [← smul_vecMulVec, det_add_vecMulVec]
        simp [h]⟩ := by
  -- Name the determinant-one matrix so the SL₃ action formulas apply before
  -- simplifying its entries or its adjugate.
  suffices ∀ A : SpecialLinearGroup (Fin 3) R, A.val = 1 + (-3 : R) • vecMulVec u t →
      ⁅upperAut u, lowerAut t⁆ = specialLinearAut A from this _ rfl
  intro A hA
  let M := vecMulVec u t
  have hM : M * M = 0 := by simp [M, vecMulVec_mul_vecMulVec, h]
  have hadj : A.val.adjugate = 1 + (3 : R) • vecMulVec u t := by
    have hi : (1 + (-3 : R) • M) * (1 + (3 : R) • M) = 1 := by
      simp [add_mul, mul_add, hM]
    exact left_inv_eq_right_inv (show A.val.adjugate * A.val = 1 by simp [adjugate_mul])
      (by rw [hA]; exact hi)
  -- Compare the two orders of application before cancelling the inverses.
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  have h' : u ⬝ᵥ t = 0 := (dotProduct_comm _ _).trans h
  refine Octonion.ext ?_ ?_ ?_ ?_ <;>
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, specialLinearAut_apply_w, hadj] <;>
    simp [hA, -neg_smul, transpose_vecMulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul, cross_cross_eq_smul_sub_smul', h, h']
  · ring
  · ring
  · module
  · module

/-- For distinct indices the mixed commutator is the elementary long-root
transvection with parameter `-3ab` in the Zorn sign convention. -/
theorem commutatorElement_upperRootHom_lowerRootHom {i j : Fin 3} (h : i ≠ j) (a b : R) :
    ⁅upperRootHom i (.ofAdd a), lowerRootHom j (.ofAdd b)⁆ =
      specialLinearAut (SpecialLinearGroup.transvection h (-3 * a * b)) := by
  have ht : (Pi.single j b : Fin 3 → R) ⬝ᵥ Pi.single i a = 0 := by
    simp [h]
  simp only [upperRootHom_apply, lowerRootHom_apply, toAdd_ofAdd,
    commutatorElement_upperAut_lowerAut ht]
  apply congrArg specialLinearAut
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.transvection_coe]
  ext k l
  simp [vecMulVec, Pi.single_apply, Matrix.single_apply, ite_and, eq_comm, mul_assoc]
  split_ifs <;> simp

section Torus

variable {A : SpecialLinearGroup (Fin 3) R} (hA : A ∈ SpecialLinearGroup.diagonalTorus R 3)
include hA

/-- The upper root group has the `i`th diagonal character. -/
theorem conj_specialLinearAut_upperRootHom (i : Fin 3) (a : R) :
    MulAut.conj (specialLinearAut A) (upperRootHom i (.ofAdd a)) =
      upperRootHom i (.ofAdd (A.val i i * a)) := by
  have hd := (SpecialLinearGroup.mem_diagonalTorus_iff.mp hA).diagonal_diag
  have hv : A.val *ᵥ Pi.single i a = Pi.single i (A.val i i * a) := by
    simpa only [hd, diag_apply] using diagonal_mulVec_single A.val.diag i a
  simp [MulAut.conj_apply, specialLinearAut_mul_upperAut, hv]

/-- The lower root group has the inverse of the `i`th diagonal character. -/
theorem conj_specialLinearAut_lowerRootHom (i : Fin 3) (a : R) :
    MulAut.conj (specialLinearAut A) (lowerRootHom i (.ofAdd a)) =
      lowerRootHom i (.ofAdd ((A⁻¹).val i i * a)) := by
  have hi := (SpecialLinearGroup.diagonalTorus R 3).inv_mem hA
  have hd := (SpecialLinearGroup.mem_diagonalTorus_iff.mp hi).diagonal_diag
  have hv : A.val.adjugateᵀ *ᵥ Pi.single i a = Pi.single i ((A⁻¹).val i i * a) := by
    rw [← SpecialLinearGroup.coe_inv, ← hd, diagonal_transpose, diagonal_mulVec_single]
    simp
  simp [MulAut.conj_apply, specialLinearAut_mul_lowerAut, hv]

end Torus

section Generation

variable {K : Type*} [Field K] {H : Subgroup (automorphismGroup K (Octonion K))}

/-- Over a field, adjoining one nonzero upper and one nonzero lower vector automorphism
to the long-root SL₃ generates the full automorphism group. -/
theorem eq_top_of_specialLinearAut_of_upperAut_of_lowerAut
    (hs : (specialLinearAut (R := K)).range ≤ H)
    {u t : Fin 3 → K} (hu : u ≠ 0) (ht : t ≠ 0)
    (huH : upperAut u ∈ H) (htH : lowerAut t ∈ H) : H = ⊤ := by
  have hA (A : SpecialLinearGroup (Fin 3) K) : specialLinearAut A ∈ H :=
    hs ⟨A, rfl⟩
  apply eq_top_of_specialLinearAut_of_vectorAut hs
  · intro v
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨A, hAv⟩ := exists_specialLinearGroup_smul_eq_of_ne_zero (by simp) hu hv
    rw [SpecialLinearGroup.smul_def, smul_eq_mulVec] at hAv
    apply (H.mul_mem_cancel_right (hA A)).mp
    rw [← hAv, ← specialLinearAut_mul_upperAut]
    exact H.mul_mem (hA A) huH
  · intro w
    by_cases hw : w = 0
    · simp [hw]
    obtain ⟨B, hBw⟩ := exists_specialLinearGroup_smul_eq_of_ne_zero (by simp) ht hw
    rw [SpecialLinearGroup.smul_def, smul_eq_mulVec] at hBw
    -- Choose the inverse transpose so its dual action is B.
    let A := B.transpose⁻¹
    have hAB : A.val.adjugateᵀ = B.val := by
      rw [← SpecialLinearGroup.coe_inv]
      simp [A, SpecialLinearGroup.coe_transpose]
    apply (H.mul_mem_cancel_right (hA A)).mp
    rw [← hBw, ← hAB, ← specialLinearAut_mul_lowerAut]
    exact H.mul_mem (hA A) htH

/-- Over fields of characteristic different from three, the six short root groups alone
generate the full automorphism group of the split octonions. -/
theorem eq_top_of_upperRootHom_of_lowerRootHom [NeZero (3 : K)]
    (hu : ∀ i, (upperRootHom (R := K) i).range ≤ H)
    (hl : ∀ i, (lowerRootHom (R := K) i).range ≤ H) : H = ⊤ := by
  have hU (i : Fin 3) (a : K) : upperRootHom i (.ofAdd a) ∈ H := hu i ⟨_, rfl⟩
  have hL (i : Fin 3) (a : K) : lowerRootHom i (.ofAdd a) ∈ H := hl i ⟨_, rfl⟩
  have hu₀ := hU 0 1
  have hl₀ := hL 0 1
  simp only [upperRootHom_apply, lowerRootHom_apply, toAdd_ofAdd] at hu₀ hl₀
  refine eq_top_of_specialLinearAut_of_upperAut_of_lowerAut ?_
    (Pi.single_ne_zero_iff.mpr one_ne_zero) (Pi.single_ne_zero_iff.mpr one_ne_zero) hu₀ hl₀
  -- The mixed commutators supply all elementary transvections in SL₃.
  rw [← Subgroup.map_top, Subgroup.map_le_iff_le_comap,
    ← SpecialLinearGroup.elementary_eq_top_of_field, SpecialLinearGroup.elementary_le_iff]
  intro i j hij c
  rw [Subgroup.mem_comap]
  have hc : -3 * (c / -3) * 1 = c := by
    rw [mul_one, mul_div_cancel₀ _ (neg_ne_zero.mpr (NeZero.ne (3 : K)))]
  rw [← hc, ← commutatorElement_upperRootHom_lowerRootHom hij]
  exact H.commutator_le_self (Subgroup.commutator_mem_commutator (hU _ _) (hL _ _))

end Generation

end TauCeti.Octonion
