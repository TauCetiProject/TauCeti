/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.GraphAutomorphism
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The special isometries of the signed reversal form as fixed points of the graph automorphism

Let `Q = TauCeti.typeAGraphConjugator r R` be the signed reversal matrix, the Gram matrix of the
form fixed by the pinned graph automorphism `θ g = Q (g⁻¹)ᵀ Q⁻¹` of `SL_{r+1}(R)`
(`Matrix.SpecialLinearGroup.typeAGraphAutomorphism`). The fixed points of `θ` are exactly the
special isometries of the bilinear form of Gram matrix `Q`
(`Matrix.SpecialLinearGroup.typeAGraphAutomorphism_eq_self_iff`), so the fixed subgroup of `θ`
is the special isometry group of `Q`
(`Matrix.SpecialLinearGroup.fixedSubgroup_typeAGraphAutomorphism_eq_specialIsometryGroup`). For
`r = 2` the matrix `Q = !![0, 0, 1; 0, -1, 0; 1, 0, 0]` is symmetric, and this group is the split
special orthogonal group `SO₃(R)` of `Q`.

When `2` is regular, three explicit elements of `SO₃(R)` with integer entries,
`diag(-1, 1, -1)`, `Q` itself and the unipotent matrix `!![1, 2, 2; 0, 1, 2; 0, 0, 1]`, already
act on `R³` without nonzero fixed vectors and with commutant the scalar matrices. Hence:

* `Matrix.eq_zero_of_forall_mem_specialIsometryGroup_typeAGraphConjugator_two_mulVec_eq_self`:
  `SO₃(R)` fixes no nonzero vector of `R³`;
* `Matrix.mem_range_scalar_of_commute_specialIsometryGroup_typeAGraphConjugator_two`: a matrix
  commuting with `SO₃(R)` is scalar;
* `Matrix.SpecialLinearGroup.mem_center_of_commute_specialIsometryGroup_typeAGraphConjugator_two`:
  an element of `SL₃(R)` commuting with `SO₃(R)` is central.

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

/-- **The fixed subgroup of the pinned graph automorphism of `SL_{r+1}` is the special isometry
group of the signed reversal form** `Q = TauCeti.typeAGraphConjugator r R`. -/
theorem SpecialLinearGroup.fixedSubgroup_typeAGraphAutomorphism_eq_specialIsometryGroup (r : ℕ) :
    fixedSubgroup (SpecialLinearGroup.typeAGraphAutomorphism r R :
        SpecialLinearGroup (Fin (r + 1)) R →* SpecialLinearGroup (Fin (r + 1)) R) =
      (typeAGraphConjugator r R : Matrix (Fin (r + 1)) (Fin (r + 1)) R).specialIsometryGroup
        (RingHom.id R) :=
  Subgroup.ext fun g => mem_fixedSubgroup.trans (typeAGraphAutomorphism_eq_self_iff r g)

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
theorem eq_zero_of_forall_mem_specialIsometryGroup_typeAGraphConjugator_two_mulVec_eq_self
    (h2 : IsRegular (2 : R)) {v : Fin 3 → R}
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
theorem mem_range_scalar_of_commute_specialIsometryGroup_typeAGraphConjugator_two
    (h2 : IsRegular (2 : R)) {A : Matrix (Fin 3) (Fin 3) R}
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

/-- **An element of `SL₃` commuting with `SO₃` is central**, when `2` is regular: its matrix is
scalar by `Matrix.mem_range_scalar_of_commute_specialIsometryGroup_typeAGraphConjugator_two`. -/
theorem SpecialLinearGroup.mem_center_of_commute_specialIsometryGroup_typeAGraphConjugator_two
    (h2 : IsRegular (2 : R)) {A : SpecialLinearGroup (Fin 3) R}
    (hA : ∀ B ∈ (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R).specialIsometryGroup
      (RingHom.id R), Commute B A) :
    A ∈ Subgroup.center (SpecialLinearGroup (Fin 3) R) := by
  obtain ⟨r, hr⟩ := mem_range_scalar_of_commute_specialIsometryGroup_typeAGraphConjugator_two h2
    fun B hB => by
      simpa only [Commute, SemiconjBy, SpecialLinearGroup.coe_mul] using
        congrArg (fun M : SpecialLinearGroup (Fin 3) R => (M : Matrix (Fin 3) (Fin 3) R)) (hA B hB)
  refine SpecialLinearGroup.mem_center_iff.mpr ⟨r, ?_, hr⟩
  simpa [← hr] using A.prop

end Matrix
