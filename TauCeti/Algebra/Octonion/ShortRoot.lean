/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Automorphism
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.Algebra.Octonion.Idempotent
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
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

Over a local ring in which three is a unit, the six short root groups generate
the full automorphism group (`eq_top_of_upperRootHom_of_lowerRootHom`). Thus to prove
surjectivity of a comparison homomorphism on points over such rings it suffices to realize
these six families. The proof uses elementary generation of SL₃ and the stabilizer
of a diagonal idempotent from `TauCeti.Algebra.Octonion.Idempotent`.
-/

public section

namespace TauCeti.Octonion

open Matrix

variable {R : Type*} [CommRing R]

private theorem cross_single_same (i : Fin 3) (a b : R) :
    (Pi.single i a : Fin 3 → R) ⨯₃ Pi.single i b = 0 := by
  let e : Fin 3 → R := Pi.single i 1
  simpa [e, ← Pi.single_smul'] using
    (show (a • e) ⨯₃ (b • e) = 0 by simp)

/-- The short root homomorphism in the upper coordinate of weight εᵢ. -/
def upperRootHom (i : Fin 3) : Multiplicative R →* automorphismGroup R (Octonion R) where
  toFun a := upperAut (Pi.single i a.toAdd)
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, Pi.single_add]
    exact upperAut_add (cross_single_same _ _ _)

/-- The short root homomorphism in the lower coordinate of weight −εᵢ. -/
def lowerRootHom (i : Fin 3) : Multiplicative R →* automorphismGroup R (Octonion R) where
  toFun a := lowerAut (Pi.single i a.toAdd)
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, Pi.single_add]
    exact lowerAut_add (cross_single_same _ _ _)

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
    rw [adjugate_eq_det_smul_of_mul_eq_one (B := 1 + (3 : R) • M) (by rw [hA]; exact hi),
      A.det_coe, one_smul]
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
  simp only [vecMulVec_single_single, smul_single, smul_eq_mul, mul_assoc]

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
  apply eq_top_of_specialLinearAut_of_forall_upperAut_of_forall_lowerAut hs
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

end Generation

variable {H : Subgroup (automorphismGroup R (Octonion R))}

-- The two products agree on the diagonal idempotent after correcting the cross term
-- in the opposite entry. Their quotient therefore belongs to the long-root SL₃.
private theorem vector_mem_add (hs : (specialLinearAut (R := R)).range ≤ H)
    {u v : Fin 3 → R} (hu : upperAut u ∈ H ∧ lowerAut u ∈ H)
    (hv : upperAut v ∈ H ∧ lowerAut v ∈ H)
    (hc : upperAut (u ⨯₃ v) ∈ H ∧ lowerAut (u ⨯₃ v) ∈ H) :
    upperAut (u + v) ∈ H ∧ lowerAut (u + v) ∈ H := by
  have transfer {g k : automorphismGroup R (Octonion R)} (hg : g ∈ H)
      (he : (g : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩ =
        (k : Octonion R ≃ₗ[R] Octonion R) ⟨1, 0, 0, 0⟩) : k ∈ H := by
    apply (H.mul_mem_cancel_left (H.inv_mem hg)).mp
    apply hs
    rw [range_specialLinearAut_eq_stabilizer_diagIdempotent, MulAction.mem_stabilizer_iff,
      mul_smul, inv_smul_eq_iff]
    simpa only [Subgroup.smul_def, LinearEquiv.smul_def] using he.symm
  have hd : (u ⨯₃ v) ⬝ᵥ (u + v) = 0 := by
    rw [dotProduct_comm, add_dotProduct, dot_self_cross, dot_cross_self, add_zero]
  constructor
  · apply (H.mul_mem_cancel_left hc.2).mp
    apply transfer (H.mul_mem hu.1 hv.1)
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [hd, add_comm]
  · apply (H.mul_mem_cancel_left hc.1).mp
    apply transfer (H.mul_mem hu.2 hv.2)
    refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [hd, add_comm]

private theorem vector_mem_of_single (hs : (specialLinearAut (R := R)).range ≤ H)
    (h : ∀ (i : Fin 3) (a : R), upperAut (Pi.single i a) ∈ H ∧ lowerAut (Pi.single i a) ∈ H)
    (u : Fin 3 → R) : upperAut u ∈ H ∧ lowerAut u ∈ H := by
  -- Crossing two vectors in the first coordinate plane only needs the third root pair.
  have plane (a b : R) :
      upperAut ![a, b, 0] ∈ H ∧ lowerAut ![a, b, 0] ∈ H := by
    have hab : ![a, b, 0] = Pi.single 0 a + Pi.single 1 b := by
      ext i
      fin_cases i <;> simp
    rw [hab]
    apply vector_mem_add hs (h _ _) (h _ _)
    have hc : (Pi.single 0 a : Fin 3 → R) ⨯₃ Pi.single 1 b = Pi.single 2 (a * b) := by
      ext i
      fin_cases i <;> simp [cross_apply]
    rw [hc]
    exact h _ _
  have hu : u = ![u 0, u 1, 0] + Pi.single 2 (u 2) := by
    ext i
    fin_cases i <;> simp
  rw [hu]
  apply vector_mem_add hs (plane _ _) (h _ _)
  have hc : ![u 0, u 1, 0] ⨯₃ Pi.single 2 (u 2) = ![u 1 * u 2, -(u 0 * u 2), 0] := by
    simp [cross_apply]
  rw [hc]
  exact plane _ _

/-- Over local rings in which three is a unit, the six short root groups alone
generate the full automorphism group of the split octonions. -/
theorem eq_top_of_upperRootHom_of_lowerRootHom [IsLocalRing R] (h3 : IsUnit (3 : R))
    (hu : ∀ i, (upperRootHom (R := R) i).range ≤ H)
    (hl : ∀ i, (lowerRootHom (R := R) i).range ≤ H) : H = ⊤ := by
  have hU (i : Fin 3) (a : R) : upperRootHom i (.ofAdd a) ∈ H := hu i ⟨_, rfl⟩
  have hL (i : Fin 3) (a : R) : lowerRootHom i (.ofAdd a) ∈ H := hl i ⟨_, rfl⟩
  have hs : (specialLinearAut (R := R)).range ≤ H := by
    rw [← Subgroup.map_top, Subgroup.map_le_iff_le_comap,
      ← SpecialLinearGroup.elementary_eq_top_of_finite_maximalSpectrum,
      SpecialLinearGroup.elementary_le_iff]
    intro i j hij c
    rw [Subgroup.mem_comap]
    have hc : -3 * (↑h3.neg.unit⁻¹ * c) * 1 = c := by
      rw [mul_one, ← mul_assoc, h3.neg.mul_val_inv, one_mul]
    rw [← hc, ← commutatorElement_upperRootHom_lowerRootHom hij]
    exact H.commutator_le_self (Subgroup.commutator_mem_commutator (hU _ _) (hL _ _))
  have hv := vector_mem_of_single hs fun i a => by
    simpa only [upperRootHom_apply, lowerRootHom_apply, toAdd_ofAdd] using
      And.intro (hU i a) (hL i a)
  exact eq_top_of_specialLinearAut_of_forall_upperAut_of_forall_lowerAut hs
    (fun u => (hv u).1) (fun u => (hv u).2)

end TauCeti.Octonion
