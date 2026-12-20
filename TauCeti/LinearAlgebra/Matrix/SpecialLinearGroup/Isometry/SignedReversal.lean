/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.GraphAutomorphism
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The special orthogonal group of the signed reversal form and the graph automorphism of `SL₃`

Let `Q = TauCeti.typeAGraphConjugator r R` be the signed reversal matrix, the Gram matrix of the
form fixed by the pinned graph automorphism `θ g = Q (g⁻¹)ᵀ Q⁻¹` of `SL_{r+1}(R)`
(`Matrix.SpecialLinearGroup.typeAGraphAutomorphism`). The fixed points of `θ` are exactly the
special isometries of the bilinear form of Gram matrix `Q`
(`Matrix.SpecialLinearGroup.typeAGraphAutomorphism_eq_self_iff`). For `r = 2` the matrix
`Q = !![0, 0, 1; 0, -1, 0; 1, 0, 0]` is symmetric, and this group is the split special orthogonal
group `SO₃(R)` of `Q`. Over a nontrivial ring the graph automorphism of `SL₃` is outer
(`Matrix.SpecialLinearGroup.typeAGraphAutomorphism_ne_conj`): conjugation preserves traces, while
`θ` sends a matrix of trace `1` to one of trace `0`. It acts on the centre of `SL_{r+1}`, the
scalar matrices, by inversion
(`Matrix.SpecialLinearGroup.typeAGraphAutomorphism_eq_inv_of_mem_center`).

When `2` is regular, three explicit elements of `SO₃(R)` with integer entries,
`diag(-1, 1, -1)`, `Q` itself and the unipotent matrix `!![1, 2, 2; 0, 1, 2; 0, 0, 1]`, already
act on `R³` without nonzero fixed vectors and with commutant the scalar matrices. Hence:

* `Matrix.eq_zero_of_forall_mem_specialIsometryGroup_mulVec_eq_self`: `SO₃(R)` fixes no nonzero
  vector of `R³`;
* `Matrix.mem_range_scalar_of_forall_mem_specialIsometryGroup_commute`: a matrix commuting with
  `SO₃(R)` is scalar.

These are the inputs for computing centralizers of `SO₃` inside larger groups, such as the
centralizer of `SO₃` in the split group `G₂` of automorphisms of the split octonions.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), Chapter 13, for the fixed points of
  graph automorphisms of `SL_n`.
-/

public section

open TauCeti

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **The fixed points of the pinned graph automorphism of `SL_{r+1}` are the special isometries
of the signed reversal form**: `θ g = g` exactly when `gᵀ Q g = Q`, where
`Q = TauCeti.typeAGraphConjugator r R`. -/
theorem SpecialLinearGroup.typeAGraphAutomorphism_eq_self_iff (r : ℕ)
    (g : SpecialLinearGroup (Fin (r + 1)) R) :
    SpecialLinearGroup.typeAGraphAutomorphism r R g = g ↔
      g ∈ (typeAGraphConjugator r R : Matrix (Fin (r + 1)) (Fin (r + 1)) R).specialIsometryGroup
        (RingHom.id R) := by
  rw [← SpecialLinearGroup.toGL_injective.eq_iff, SpecialLinearGroup.toGL_typeAGraphAutomorphism,
    typeAGraphAutomorphism_eq_iff_transpose_mul_conjugator_mul_eq,
    SpecialLinearGroup.coe_GL_coe_matrix, mem_specialIsometryGroup_iff, RingHom.coe_id,
    Matrix.map_id]

/-- **The pinned graph automorphism inverts the centre of `SL_{r+1}`**: a central element is a
scalar matrix, so its inverse transpose is its inverse, and it commutes with `Q`. -/
theorem SpecialLinearGroup.typeAGraphAutomorphism_eq_inv_of_mem_center (r : ℕ)
    {A : SpecialLinearGroup (Fin (r + 1)) R}
    (hA : A ∈ Subgroup.center (SpecialLinearGroup (Fin (r + 1)) R)) :
    SpecialLinearGroup.typeAGraphAutomorphism r R A = A⁻¹ := by
  obtain ⟨s, -, hs⟩ := SpecialLinearGroup.mem_center_iff.mp (inv_mem hA)
  have hQ : (typeAGraphConjugator r R : Matrix (Fin (r + 1)) (Fin (r + 1)) R) *
      (typeAGraphConjugator r R : Matrix (Fin (r + 1)) (Fin (r + 1)) R)ᵀ = 1 := by
    rw [← typeAGraphConjugator_inv_eq_transpose, mul_nonsing_inv _ (isUnits_det_units _)]
  have hst : (scalar (Fin (r + 1)) s)ᵀ = scalar (Fin (r + 1)) s := by
    simp [scalar_apply]
  ext : 1
  rw [SpecialLinearGroup.coe_typeAGraphAutomorphism, ← SpecialLinearGroup.coe_inv, ← hs, hst,
    ← (scalar_commute s (Commute.all s) _).eq, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- **The pinned graph automorphism of `SL₃` is not inner** over a nontrivial commutative ring:
it is not conjugation by any `A`. The matrix `B = !![0, 0, 1; 1, 0, 0; 0, 1, 1]` has trace `1`,
while `θ B`, which is conjugate to `(B⁻¹)ᵀ`, has the trace `0` of the adjugate of `B`. -/
theorem SpecialLinearGroup.typeAGraphAutomorphism_ne_conj [Nontrivial R]
    (A : SpecialLinearGroup (Fin 3) R) :
    SpecialLinearGroup.typeAGraphAutomorphism 2 R ≠ MulAut.conj A := by
  intro h
  let B : SpecialLinearGroup (Fin 3) R := ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 1], by simp [det_fin_three]⟩
  have hQ : (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R)ᵀ *
      (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) = 1 := by
    rw [← typeAGraphConjugator_inv_eq_transpose, nonsing_inv_mul _ (isUnits_det_units _)]
  have hB := congrArg (fun M : SpecialLinearGroup (Fin 3) R => trace (M : Matrix (Fin 3) (Fin 3) R))
    (DFunLike.congr_fun h B)
  simp only [coe_typeAGraphAutomorphism, MulAut.conj_apply, SpecialLinearGroup.coe_mul] at hB
  rw [trace_mul_cycle, hQ, Matrix.one_mul, trace_transpose, trace_mul_cycle,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, Matrix.one_mul] at hB
  simp [B, adjugate_fin_three, trace_fin_three] at hB

/-! ### Three elements of `SO₃` -/

/-- The diagonal matrix `diag(-1, 1, -1)` in `SL₃`. -/
private def negOneDiag : SpecialLinearGroup (Fin 3) R :=
  ⟨!![-1, 0, 0; 0, 1, 0; 0, 0, -1], by simp [det_fin_three]⟩

/-- The unipotent matrix `!![1, 2, 2; 0, 1, 2; 0, 0, 1]` in `SL₃`, the exponential of twice the
principal nilpotent element of `𝔰𝔬₃`. -/
private def unipotentTwo : SpecialLinearGroup (Fin 3) R :=
  ⟨!![1, 2, 2; 0, 1, 2; 0, 0, 1], by simp [det_fin_three]⟩

/-- The signed reversal matrix as an element of `SL₃`. -/
private def signedReversal : SpecialLinearGroup (Fin 3) R :=
  ⟨typeAGraphConjugator 2 R, by simp [coe_typeAGraphConjugator_two, det_fin_three]⟩

private theorem negOneDiag_mem : negOneDiag ∈
    (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R).specialIsometryGroup (RingHom.id R) := by
  rw [mem_specialIsometryGroup_iff, RingHom.coe_id, Matrix.map_id, coe_typeAGraphConjugator_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negOneDiag, Matrix.mul_apply, Fin.sum_univ_three]

private theorem unipotentTwo_mem : unipotentTwo ∈
    (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R).specialIsometryGroup (RingHom.id R) := by
  rw [mem_specialIsometryGroup_iff, RingHom.coe_id, Matrix.map_id, coe_typeAGraphConjugator_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentTwo, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private theorem signedReversal_mem : signedReversal ∈
    (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R).specialIsometryGroup (RingHom.id R) := by
  rw [mem_specialIsometryGroup_iff, RingHom.coe_id, Matrix.map_id]
  simp only [signedReversal, coe_typeAGraphConjugator_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Fixed vectors and commutant of `SO₃` -/

/-- **`SO₃` fixes no nonzero vector**: if `2` is regular (a non-zero-divisor), the only vector of
`R³` fixed by every special isometry of the signed reversal form is `0`. -/
theorem eq_zero_of_forall_mem_specialIsometryGroup_mulVec_eq_self (h2 : IsRegular (2 : R))
    {v : Fin 3 → R}
    (h : ∀ g ∈ (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R).specialIsometryGroup
      (RingHom.id R), (g : Matrix (Fin 3) (Fin 3) R) *ᵥ v = v) :
    v = 0 := by
  have two_mul_eq_zero {a : R} (ha : 2 * a = 0) : a = 0 := h2.left.mul_left_eq_zero_iff.mp ha
  have hd := h _ negOneDiag_mem
  have hu := h _ unipotentTwo_mem
  have hd0 : -v 0 = v 0 := by
    simpa [negOneDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hd 0
  have hd2 : -v 2 = v 2 := by
    simpa [negOneDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hd 2
  have hu0 : v 0 + 2 * v 1 + 2 * v 2 = v 0 := by
    simpa [unipotentTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hu 0
  have h0 : v 0 = 0 := two_mul_eq_zero (by linear_combination -hd0)
  have h2' : v 2 = 0 := two_mul_eq_zero (by linear_combination -hd2)
  have h1 : v 1 = 0 := two_mul_eq_zero (by linear_combination hu0 - 2 * h2')
  funext i
  fin_cases i <;> simp [h0, h1, h2']

/-- **`SO₃` has scalar commutant**: if `2` is regular (a non-zero-divisor), a `3 × 3` matrix
commuting with every special isometry of the signed reversal form is a scalar matrix. -/
theorem mem_range_scalar_of_forall_mem_specialIsometryGroup_commute (h2 : IsRegular (2 : R))
    {A : Matrix (Fin 3) (Fin 3) R}
    (h : ∀ g ∈ (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R).specialIsometryGroup
      (RingHom.id R), Commute (g : Matrix (Fin 3) (Fin 3) R) A) :
    A ∈ Set.range (scalar (Fin 3)) := by
  have two_mul_eq_zero {a : R} (ha : 2 * a = 0) : a = 0 := h2.left.mul_left_eq_zero_iff.mp ha
  have hd := (h _ negOneDiag_mem).eq
  have hq := (h _ signedReversal_mem).eq
  have hu := (h _ unipotentTwo_mem).eq
  -- `diag(-1, 1, -1)` kills the entries off the two blocks `{0, 2}` and `{1}`.
  have d01 : -A 0 1 = A 0 1 := by
    simpa [negOneDiag, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hd 0) 1
  have d10 : A 1 0 = -A 1 0 := by
    simpa [negOneDiag, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hd 1) 0
  have d12 : A 1 2 = -A 1 2 := by
    simpa [negOneDiag, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hd 1) 2
  have d21 : -A 2 1 = A 2 1 := by
    simpa [negOneDiag, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hd 2) 1
  -- `Q` relates the entries of the `{0, 2}` block.
  have q00 : A 2 0 = A 0 2 := by
    simpa [signedReversal, coe_typeAGraphConjugator_two, Matrix.mul_apply, Fin.sum_univ_three]
      using congrFun (congrFun hq 0) 0
  have q02 : A 2 2 = A 0 0 := by
    simpa [signedReversal, coe_typeAGraphConjugator_two, Matrix.mul_apply, Fin.sum_univ_three]
      using congrFun (congrFun hq 0) 2
  -- The unipotent element kills the corner entries and equates the two blocks.
  have u00 : A 0 0 + 2 * A 1 0 + 2 * A 2 0 = A 0 0 := by
    simpa [unipotentTwo, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hu 0) 0
  have u01 : A 0 1 + 2 * A 1 1 + 2 * A 2 1 = A 0 0 * 2 + A 0 1 := by
    simpa [unipotentTwo, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hu 0) 1
  have a01 : A 0 1 = 0 := two_mul_eq_zero (by linear_combination -d01)
  have a10 : A 1 0 = 0 := two_mul_eq_zero (by linear_combination d10)
  have a12 : A 1 2 = 0 := two_mul_eq_zero (by linear_combination d12)
  have a21 : A 2 1 = 0 := two_mul_eq_zero (by linear_combination -d21)
  have a20 : A 2 0 = 0 := two_mul_eq_zero (by linear_combination u00 - 2 * a10)
  have a02 : A 0 2 = 0 := by linear_combination -q00 + a20
  have a22 : A 2 2 = A 0 0 := by linear_combination q02
  have a11 : A 1 1 = A 0 0 :=
    sub_eq_zero.mp (two_mul_eq_zero (by linear_combination u01 - 2 * a21))
  refine ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a01, a10, a12, a21, a20, a02, a22, a11]

end Matrix
