/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.SplitForm
import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Polar
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# `SO_l^J` and the split form in even rank

For even `l`, the form `q_J(y) = ½ yᵀ J_l y` is the standard split form
`q_l(y) = Σ_{2i < l} y_i y_{l-1-i}` itself: `yᵀ J_l y = 2 q_l(y)` over every commutative ring
(`TauCeti.AntidiagonalSpecialOrthogonal.two_mul_splitForm_of_even`). So when `2` is invertible no
conjugation by `δ` is needed: a matrix preserves `q_l` exactly when it preserves `J_l`, and the Hopf
ideal of `ker(det) ⊆ O(q_l)` is the Hopf ideal of `SO_l^J`, that is

`ker(det) ⊆ O(q_l) = SO_l^J`

as closed subgroup schemes of `GL_l` over every commutative ring in which `2` is invertible. For odd
`l` the comparison needs `δ` (`TauCeti.AntidiagonalSpecialOrthogonal.groupSchemeIsoSplitForm`).

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.two_mul_splitForm_of_even`: `2 q_l(y) = yᵀ J_l y` for
  even `l`.
* `TauCeti.AntidiagonalSpecialOrthogonal.forall_splitForm_mulVec_iff_of_even`: for even `l`, `x`
  preserves `q_l` exactly when `x J_l xᵀ = J_l`, when `2` is invertible.
* `TauCeti.AntidiagonalSpecialOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff_of_even`: the
  points of `ker(det) ⊆ O(q_l)` are the points of `SO_l^J`.
* `TauCeti.AntidiagonalSpecialOrthogonal.detKernelHopfIdeal_splitForm_of_even`: the Hopf ideals of
  `ker(det) ⊆ O(q_l)` and of `SO_l^J` agree.
-/

public section

open Matrix
open QuadraticForm (baseChangeForm baseChangeForm_self)
open TauCeti.QuadraticForm (splitForm splitForm_apply baseChangeForm_splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u

section Points

variable {R : Type*} [CommRing R] {l : ℕ}

/-- **`2 q_l(y) = yᵀ J_l y` in even rank**, over every commutative ring: each pair
`y_i y_{l-1-i}` occurs twice in `yᵀ J_l y` and once in `q_l`, and there is no middle square. -/
theorem two_mul_splitForm_of_even (hl : Even l) (y : Fin l → R) :
    2 * splitForm R l y = y ⬝ᵥ (formMatrix R l *ᵥ y) := by
  rw [← splitForm_diagonal_splitScale_mulVec, splitForm_apply, splitForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr : (i.rev : ℕ) = l - (i + 1) := Fin.val_rev i
  obtain ⟨k, rfl⟩ := hl
  simp only [mulVec_diagonal, splitScale_apply]
  by_cases h : 2 * (i : ℕ) < k + k
  · simp only [h, show 2 * (i : ℕ) + 1 < k + k by omega,
      show ¬2 * (i.rev : ℕ) + 1 < k + k by omega, ↓reduceIte]
    ring
  · simp only [h, ↓reduceIte, mul_zero]

/-- **In even rank, `x` preserves `q_l` exactly when `x J_l xᵀ = J_l`**, when `2` is
invertible. -/
theorem forall_splitForm_mulVec_iff_of_even [Invertible (2 : R)] (hl : Even l)
    (x : GL (Fin l) R) :
    (∀ z, splitForm R l ((x : Matrix (Fin l) (Fin l) R) *ᵥ z) = splitForm R l z) ↔
      (x : Matrix (Fin l) (Fin l) R) * formMatrix R l * (x : Matrix (Fin l) (Fin l) R)ᵀ =
        formMatrix R l := by
  -- The polar form of `yᵀ J_l y` has Gram matrix `J_l + J_lᵀ = 2 J_l`.
  have hB : (LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin l))
      (formMatrix R l).toQuadraticForm'.polarBilin).map (algebraMap R R) =
        (2 : R) • formMatrix R l := by
    rw [toMatrix_polarBilin_toQuadraticForm', transpose_formMatrix, Algebra.algebraMap_self,
      RingHom.coe_id, map_id, two_smul]
  have h := QuadraticOrthogonal.mem_pointsSubgroup_iff_transpose_mul_polarBilin_mul
    (R := R) (A := R) (q := (formMatrix R l).toQuadraticForm') x
  rw [QuadraticOrthogonal.mem_pointsSubgroup_iff, hB] at h
  simp only [baseChangeForm_self, toQuadraticForm'_apply] at h
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  rw [mul_formMatrix_mul_transpose_eq_iff, ← transpose_mul_formMatrix_mul_eq_iff,
    ← (isUnit_of_invertible (2 : R)).smul_left_cancel, ← h]
  simp only [← two_mul_splitForm_of_even hl, (isUnit_of_invertible (2 : R)).mul_right_inj]

/-- **In even rank, the points of `ker(det) ⊆ O(q_l)` are the points of `SO_l^J`**, when `2` is
invertible. -/
theorem mem_detKernelPointsSubgroup_splitForm_iff_of_even {A : Type*} [CommRing A] [Algebra R A]
    [Invertible (2 : A)] (hl : Even l) (x : GL (Fin l) A) :
    x ∈ QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) A ↔
      x ∈ pointsSubgroup l A := by
  rw [QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff, mem_pointsSubgroup_iff,
    QuadraticOrthogonal.mem_pointsSubgroup_iff, baseChangeForm_splitForm,
    forall_splitForm_mulVec_iff_of_even hl, and_comm]

end Points

/-- **`ker(det) ⊆ O(q_l) = SO_l^J` in even rank**: when `2` is invertible in `R` and `l` is even,
the Hopf ideal of the determinant-one subgroup of the orthogonal group scheme of the split form
`q_l` is the Hopf ideal of `SO_l^J`, so the two are the same closed subgroup scheme of `GL_l`. -/
theorem detKernelHopfIdeal_splitForm_of_even (R : Type u) [CommRing R] [Invertible (2 : R)]
    {l : ℕ} (hl : Even l) :
    QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l) = definingHopfIdeal R l := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  obtain ⟨A⟩ := A
  let _ : Invertible (2 : A) :=
    (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat (algebraMap R A) 2).symm
  ext x
  rw [← GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff,
    ← GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff,
    hopfIdealPointsSubgroup_definingHopfIdeal,
    QuadraticOrthogonal.hopfIdealPointsSubgroup_detKernelHopfIdeal,
    mem_detKernelPointsSubgroup_splitForm_iff_of_even hl]

end TauCeti.AntidiagonalSpecialOrthogonal
