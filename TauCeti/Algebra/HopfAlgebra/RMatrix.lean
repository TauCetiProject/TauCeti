/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.RMatrix

/-!
# The antipode formulas for R-matrices

For an R-matrix `R` of a Hopf algebra `H` with antipode `S`, the antipode exchanges `R` and
`R⁻¹` on each leg: `(S ⊗ id) R = R⁻¹` and `(id ⊗ S) R⁻¹ = R`. So `(S ⊗ S) R = R`.

## Main statements

* `TauCeti.RMatrix.antipode_rTensor_R`: `(S ⊗ id) R = R⁻¹`.
* `TauCeti.RMatrix.antipode_lTensor_R_inv`: `(id ⊗ S) R⁻¹ = R`.
* `TauCeti.RMatrix.map_antipode_antipode_R`: `(S ⊗ S) R = R`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, Chapter VIII.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.RMatrix

open _root_.Algebra.TensorProduct

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- The antipode formula `(S ⊗ id) R = R⁻¹` for an R-matrix of a Hopf algebra. -/
theorem antipode_rTensor_R (r : RMatrix k H) :
    (HopfAlgebra.antipode k).rTensor H (r.R : H ⊗[k] H) = ↑r.R⁻¹ := by
  let L : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).rTensor H
  have hΔ (z : H ⊗[k] H) :
      L (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) z) =
      (includeRight : H →ₐ[k] H ⊗[k] H) (Bialgebra.TensorProduct.projectRight z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [L, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  have hm (u v : H ⊗[k] H) :
      L (Algebra.TensorProduct.map (includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) u *
        Algebra.TensorProduct.map (includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) v) =
        (HopfAlgebra.antipode k).rTensor H u * v := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b =>
      induction v using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul c d => simp [L]
  have h := congrArg L r.comul_left
  rw [hΔ, hm, projectRight_R, map_one] at h
  exact Units.eq_inv_of_mul_eq_one_right h.symm

/-- The antipode formula `(id ⊗ S) R⁻¹ = R` for an R-matrix of a Hopf algebra. -/
theorem antipode_lTensor_R_inv (r : RMatrix k H) :
    (HopfAlgebra.antipode k).lTensor H (↑r.R⁻¹ : H ⊗[k] H) = r.R := by
  let L : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H).lTensor H
  let F := Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)
  let A := Algebra.TensorProduct.map (AlgHom.id k H) (includeRight : H →ₐ[k] H ⊗[k] H)
  let B := Algebra.TensorProduct.map (AlgHom.id k H) (includeLeft : H →ₐ[k] H ⊗[k] H)
  -- `(id ⊗ Δ) R⁻¹ = R₁₂⁻¹ R₁₃⁻¹`, since both sides are left inverses of `R₁₃ R₁₂`.
  have hinv : F ↑r.R⁻¹ = B ↑r.R⁻¹ * A ↑r.R⁻¹ := by
    have h₁ : F ↑r.R⁻¹ * F r.R = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have hF : F r.R = A r.R * B r.R := r.comul_right
    have h₂ : B ↑r.R⁻¹ * A ↑r.R⁻¹ * F r.R = 1 := by
      rw [hF, mul_assoc, ← mul_assoc (A _),
        ← map_mul A, Units.inv_mul, map_one, one_mul, ← map_mul, Units.inv_mul, map_one]
    exact (r.R.isUnit.map F).mul_left_inj.1 (h₁.trans h₂.symm)
  have hΔ (z : H ⊗[k] H) :
      L (F z) = (includeLeft : H →ₐ[k] H ⊗[k] H) (Bialgebra.TensorProduct.projectLeft z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [L, F, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy]
  have hm (u v : H ⊗[k] H) : L (B u * A v) = u * (HopfAlgebra.antipode k).lTensor H v := by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b =>
      induction v using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul c d => simp [L, A, B]
  have hε : Bialgebra.TensorProduct.projectLeft (↑r.R⁻¹ : H ⊗[k] H) = 1 := by
    have h := congrArg Bialgebra.TensorProduct.projectLeft r.R.inv_mul
    rwa [map_mul, r.projectLeft_R, mul_one, map_one] at h
  have h := congrArg L hinv
  rw [hΔ, hm, hε, map_one] at h
  exact (Units.inv_mul_eq_one.1 h.symm).symm

/-- The antipode formula `(S ⊗ S) R = R` for an R-matrix of a Hopf algebra. -/
theorem map_antipode_antipode_R (r : RMatrix k H) :
    TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) (r.R : H ⊗[k] H) = r.R := by
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, antipode_rTensor_R,
    antipode_lTensor_R_inv]

end TauCeti.RMatrix
