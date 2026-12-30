/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Sum
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.HyperbolicPair
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.GroupTheory.Perm.Inversion
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The isotropic basis of `ℂ²ʳ` and a torus of `SO(2r)`

Write `e₀, …, e_(2r-1)` for the standard basis of `ℂ²ʳ`. The vectors

  `uᵢ = e_(2i) + I e_(2i+1)` and `vᵢ = (e_(2i) - I e_(2i+1)) / 2`, for `0 ≤ i < r`,

form a basis of `ℂ²ʳ` with `uᵢ ⬝ᵥ vⱼ = δᵢⱼ` in which the `uᵢ` and the `vᵢ` each span an isotropic
subspace for the dot product. The transformations `uᵢ ↦ tᵢ uᵢ`, `vᵢ ↦ tᵢ⁻¹ vᵢ` are therefore
elements of the special orthogonal group of the dot product.

## Main definitions

* `TauCeti.isotropicBasis r`: the basis, with `uᵢ` at the index `inl i` and `vᵢ` at `inr i`.
* `TauCeti.isotropicTorus r`: the homomorphism from `(ℂˣ)ʳ` to `SO(2r)` given by the
  transformations above.

## Main results

* `TauCeti.isotropicBasis_dotProduct`: the dot products of the basis vectors.
* `TauCeti.isHyperbolicFamily_isotropicBasis`: the pairs `(uᵢ, vᵢ / 2)` are hyperbolic pairs for the
  quadratic form `x ⬝ᵥ x`.
* `TauCeti.det_append_isotropicBasis`: the determinant of the ordered family
  `u₀, …, u_(r-1), v₀, …, v_(r-1)` is `(-1) ^ (r * (r - 1) / 2) * (-I) ^ r`.
-/

public section

noncomputable section

open Matrix Module Complex

namespace TauCeti

variable (r : ℕ)

/-- The vectors `uᵢ` and `vᵢ`, before they are known to form a basis. -/
private def isotropicFun : Fin r ⊕ Fin r → Fin (2 * r) → ℂ :=
  Sum.elim
    (fun i ↦ Pi.single (finSumFinInterleaveEquiv r (.inl i)) 1 +
      I • Pi.single (finSumFinInterleaveEquiv r (.inr i)) 1)
    fun i ↦ (2⁻¹ : ℂ) • (Pi.single (finSumFinInterleaveEquiv r (.inl i)) 1 -
      I • Pi.single (finSumFinInterleaveEquiv r (.inr i)) 1)

private theorem isotropicFun_dotProduct (x y : Fin r ⊕ Fin r) :
    isotropicFun r x ⬝ᵥ isotropicFun r y = if x = y.swap then 1 else 0 := by
  have hI : I * (2⁻¹ * I) = -2⁻¹ := by linear_combination (2⁻¹ : ℂ) * I_mul_I
  rcases x with i | i <;> rcases y with j | j <;> by_cases h : i = j <;>
    simp [isotropicFun, h, eq_comm, hI] <;> norm_num

/-- **The isotropic basis of `ℂ²ʳ`**: the vectors `uᵢ = e_(2i) + I e_(2i+1)`, at the index `inl i`,
and `vᵢ = (e_(2i) - I e_(2i+1)) / 2`, at the index `inr i`. -/
def isotropicBasis : Basis (Fin r ⊕ Fin r) ℂ (Fin (2 * r) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (isotropicFun r)
    (linearIndependent_of_dotProduct_diagonal (w := isotropicFun r ∘ Sum.swap) (c := 1)
      (fun _ ↦ isRegular_one.right) (fun x ↦ by simp [isotropicFun_dotProduct])
      fun x y h ↦ by simp [isotropicFun_dotProduct, h])
    (by simp [two_mul])

private theorem coe_isotropicBasis : ⇑(isotropicBasis r) = isotropicFun r :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- `uᵢ = e_(2i) + I e_(2i+1)`. -/
theorem isotropicBasis_inl (i : Fin r) :
    isotropicBasis r (.inl i) = Pi.single (finSumFinInterleaveEquiv r (.inl i)) 1 +
      I • Pi.single (finSumFinInterleaveEquiv r (.inr i)) 1 := by
  rw [coe_isotropicBasis, isotropicFun, Sum.elim_inl]

/-- `vᵢ = (e_(2i) - I e_(2i+1)) / 2`. -/
theorem isotropicBasis_inr (i : Fin r) :
    isotropicBasis r (.inr i) = (2⁻¹ : ℂ) • (Pi.single (finSumFinInterleaveEquiv r (.inl i)) 1 -
      I • Pi.single (finSumFinInterleaveEquiv r (.inr i)) 1) := by
  rw [coe_isotropicBasis, isotropicFun, Sum.elim_inr]

/-- **The dot products of the isotropic basis**: `uᵢ ⬝ᵥ vⱼ = vⱼ ⬝ᵥ uᵢ = δᵢⱼ`, and all the products
`uᵢ ⬝ᵥ uⱼ` and `vᵢ ⬝ᵥ vⱼ` vanish. -/
theorem isotropicBasis_dotProduct (x y : Fin r ⊕ Fin r) :
    isotropicBasis r x ⬝ᵥ isotropicBasis r y = if x = y.swap then 1 else 0 := by
  rw [coe_isotropicBasis, isotropicFun_dotProduct]

/-- The coordinate of a vector at `uᵢ` is its dot product with `vᵢ`, and its coordinate at `vᵢ` is
its dot product with `uᵢ`. -/
theorem isotropicBasis_repr_apply (v : Fin (2 * r) → ℂ) (x : Fin r ⊕ Fin r) :
    (isotropicBasis r).repr v x = isotropicBasis r x.swap ⬝ᵥ v := by
  have h := congrArg (isotropicBasis r x.swap ⬝ᵥ ·) ((isotropicBasis r).sum_repr v)
  simpa only [dotProduct_sum, dotProduct_smul, isotropicBasis_dotProduct, Sum.swap_inj,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h

/-- **The volume of the isotropic basis**: the determinant of `u₀, …, u_(r-1), v₀, …, v_(r-1)`, in
this order, against the standard basis is `(-1) ^ (r * (r - 1) / 2) * (-I) ^ r`. -/
theorem det_append_isotropicBasis :
    (Pi.basisFun ℂ (Fin (2 * r))).det
        (Fin.append (isotropicBasis r ∘ Sum.inl) (isotropicBasis r ∘ Sum.inr) ∘
          Fin.cast (two_mul r)) = (-1) ^ (r * (r - 1) / 2) * (-I) ^ r := by
  set A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of (Fin.append (isotropicBasis r ∘ Sum.inl) (isotropicBasis r ∘ Sum.inr) ∘
      Fin.cast (two_mul r)) with hA
  let c : Fin (r + r) ≃ Fin (2 * r) := finCongr (two_mul r).symm
  let σ : Equiv.Perm (Fin (r + r)) := finSumFinEquiv.symm.trans
    ((finSumFinInterleaveEquiv r).trans (finCongr (Nat.two_mul r)))
  -- Listing the columns by the even and then the odd coordinates gives a block matrix.
  have hblock : (A.submatrix c c).submatrix id σ =
      (fromBlocks 1 (I • 1) ((2⁻¹ : ℂ) • 1) (-((2⁻¹ : ℂ) * I) • 1)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext x y
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [A, c, σ, isotropicBasis_inl, isotropicBasis_inr, Matrix.one_apply, Pi.single_apply,
        eq_comm, -Fin.natAdd_eq_addNat]
  have hdet := congrArg Matrix.det hblock
  rw [Matrix.det_permute', det_submatrix_equiv_self, det_submatrix_equiv_self,
    det_fromBlocks_one₁₁, sign_finSumFinInterleaveEquiv] at hdet
  have hD : (-((2⁻¹ : ℂ) * I) • 1 - (2⁻¹ : ℂ) • 1 * I • 1 : Matrix (Fin r) (Fin r) ℂ) =
      (-I) • 1 := by
    rw [smul_mul_smul_comm, mul_one, ← sub_smul]
    congr 1
    ring
  rw [hD, det_smul, det_one, mul_one, Fintype.card_fin] at hdet
  rw [Pi.basisFun_det_apply, ← hA, ← hdet, ← Nat.choose_two_right, ← mul_assoc]
  push_cast
  rw [← mul_pow]
  simp

/-- The pairs `(uᵢ, vᵢ / 2)` are orthogonal hyperbolic pairs for the quadratic form `x ⬝ᵥ x`, whose
polar form is twice the dot product. -/
theorem isHyperbolicFamily_isotropicBasis :
    QuadraticMap.IsHyperbolicFamily (toQuadraticForm' (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ))
      (fun i ↦ isotropicBasis r (.inl i)) fun i ↦ (2⁻¹ : ℂ) • isotropicBasis r (.inr i) := by
  constructor <;> intro i <;> try intro j hij
  all_goals simp [toQuadraticForm'_one_apply, isotropicBasis_dotProduct, *]

/-- **A torus of `SO(2r)`**: `t ∈ (ℂˣ)ʳ` acts on `ℂ²ʳ` by `uᵢ ↦ tᵢ uᵢ` and `vᵢ ↦ tᵢ⁻¹ vᵢ`, where
`uᵢ` and `vᵢ` are the vectors of `isotropicBasis r`. It is the torus of the hyperbolic pairs
`(uᵢ, vᵢ / 2)`, in matrix form. -/
def isotropicTorus : (Fin r → ℂˣ) →* Matrix.specialOrthogonalGroup (Fin (2 * r)) ℂ :=
  (standardSpecialOrthogonalGroupEquiv (IsSMulRegular.of_ne_zero two_ne_zero)).toMonoidHom.comp
    (isHyperbolicFamily_isotropicBasis r).specialTorus

variable {r}

private theorem stdSpecialOrthogonalRep_isotropicTorus (t : Fin r → ℂˣ) (x : Fin (2 * r) → ℂ) :
    stdSpecialOrthogonalRep ℂ (2 * r) (isotropicTorus r t) x =
      ((isHyperbolicFamily_isotropicBasis r).specialTorus t :
        (Fin (2 * r) → ℂ) ≃ₗ[ℂ] (Fin (2 * r) → ℂ)) x := by
  simp [isotropicTorus]

/-- `isotropicTorus r t` multiplies `uᵢ` by `tᵢ`. -/
theorem stdSpecialOrthogonalRep_isotropicTorus_inl (t : Fin r → ℂˣ) (i : Fin r) :
    stdSpecialOrthogonalRep ℂ (2 * r) (isotropicTorus r t) (isotropicBasis r (.inl i)) =
      (t i : ℂ) • isotropicBasis r (.inl i) := by
  rw [stdSpecialOrthogonalRep_isotropicTorus,
    (isHyperbolicFamily_isotropicBasis r).specialTorus_apply_left t i]

/-- `isotropicTorus r t` multiplies `vᵢ` by `tᵢ⁻¹`. -/
theorem stdSpecialOrthogonalRep_isotropicTorus_inr (t : Fin r → ℂˣ) (i : Fin r) :
    stdSpecialOrthogonalRep ℂ (2 * r) (isotropicTorus r t) (isotropicBasis r (.inr i)) =
      (t i : ℂ)⁻¹ • isotropicBasis r (.inr i) := by
  have h := (isHyperbolicFamily_isotropicBasis r).specialTorus_apply_right t i
  rw [map_smul, smul_comm, Units.val_inv_eq_inv_val] at h
  rw [stdSpecialOrthogonalRep_isotropicTorus]
  exact smul_right_injective _ (inv_ne_zero two_ne_zero) h

end TauCeti
