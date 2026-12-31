/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
public import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.RealAddValuation

/-!
# Splittable norms on a vector space over a discretely valued field

For a field `K` with a rank-one discrete valuation, a splitting basis of `Kⁿ` computes a norm by
taking the minimum of the valuations of the coordinates shifted by real weights.
This describes the norm model for the enlarged building of `GLₙ(K)`.

* `TauCeti.GLBuilding.SplittableNorm` records the function and the existence of a splitting
  basis. The empty minimum in dimension zero is `⊤`.
* `SplittableNorm.ext` compares values, `SplittableNorm.eq_top_iff` detects zero, and
  `SplittableNorm.apply_zero` evaluates at zero. `SplittableNorm.apply_smul` and
  `SplittableNorm.min_le_add` give the norm laws.
* `TauCeti.GLBuilding.SplittableNorm.smul_apply` gives the action by inverse pullback.
* `SplittableNorm.scalar_smul_apply` translates by the valuation of the inverse scalar.
  For a nonarchimedean local field, `SplittableNorm.scalar_smul_apply_of_isUniformizer`
  computes the translation by `−1` for a scalar uniformizer.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un
  corps local*, Bull. Soc. Math. France 112 (1984), §§1.1, 1.4–1.5, 1.7–1.9, pp. 262–268.
-/

public section

open Module ValuativeRel

namespace TauCeti.GLBuilding

/-- A norm on `Kⁿ` that is the minimum of the weighted coordinate valuations in some basis. -/
structure SplittableNorm (K : Type*) [Field K] [ValuativeRel K]
    [(valuation K).IsRankOneDiscrete] (n : ℕ) where
  /-- The value of the norm at a vector. -/
  toFun : (Fin n → K) → WithTop ℝ
  /-- A single basis computes the norm on every vector. -/
  exists_basis : ∃ b : Basis (Fin n) K (Fin n → K), ∃ w : Fin n → ℝ, ∀ x,
    toFun x = Finset.univ.inf fun i ↦
      (valuation K).normalizedRealAddVal (b.repr x i) + w i

namespace SplittableNorm

variable {K : Type*} [Field K] [ValuativeRel K]
  [(valuation K).IsRankOneDiscrete] {n : ℕ}

/-- Evaluate a splittable norm at a vector. -/
instance : CoeFun (SplittableNorm K n) (fun _ ↦ (Fin n → K) → WithTop ℝ) :=
  ⟨toFun⟩

/-- Splittable norms are determined by their values. -/
@[ext]
theorem ext {α β : SplittableNorm K n} (h : ∀ x, α x = β x) : α = β := by
  cases α
  cases β
  congr
  exact funext h

/-- A splittable norm has value `⊤` precisely at zero. -/
@[simp]
theorem eq_top_iff (α : SplittableNorm K n) (x : Fin n → K) : α x = ⊤ ↔ x = 0 := by
  obtain ⟨b, w, hb⟩ := α.exists_basis
  rw [hb, b.ext_elem_iff]
  simp [Finset.inf_eq_top_iff, AddValuation.top_iff]

/-- The value at zero is infinite. -/
@[simp]
theorem apply_zero (α : SplittableNorm K n) : α 0 = ⊤ :=
  (α.eq_top_iff 0).mpr rfl

/-- The nonarchimedean triangle inequality for a splittable norm. -/
theorem min_le_add (α : SplittableNorm K n) (x y : Fin n → K) :
    min (α x) (α y) ≤ α (x + y) := by
  obtain ⟨b, w, hb⟩ := α.exists_basis
  rw [hb x, hb y, hb (x + y)]
  apply Finset.le_inf
  intro i hi
  rw [map_add, add_apply]
  rcases (valuation K).normalizedRealAddVal.map_add' (b.repr x i) (b.repr y i) with h | h
  · exact (min_le_left _ _).trans (Finset.inf_le_of_le hi (add_le_add_left h _))
  · exact (min_le_right _ _).trans (Finset.inf_le_of_le hi (add_le_add_left h _))

/-- Multiplication by a scalar shifts the value by its normalized additive valuation. -/
@[simp]
theorem apply_smul (α : SplittableNorm K n) (a : K) (x : Fin n → K) :
    α (a • x) = α x + (valuation K).normalizedRealAddVal a := by
  obtain ⟨b, w, hb⟩ := α.exists_basis
  rw [hb (a • x), hb x]
  let v := (valuation K).normalizedRealAddVal
  rw [Finset.apply_inf_eq_inf_comp_of_linearOrder (fun z : WithTop ℝ ↦ z + v a)
    (fun _ _ h ↦ add_le_add h le_rfl) (by simp)]
  apply Finset.inf_congr rfl
  intro i _
  simp only [Function.comp_apply, map_smul, smul_apply, smul_eq_mul, AddValuation.map_mul]
  rw [add_comm (v a), add_right_comm]

/-- Pullback of a splittable norm along the inverse matrix. -/
instance : SMul (Matrix.GeneralLinearGroup (Fin n) K) (SplittableNorm K n) where
  smul g α := {
    toFun := fun x ↦ α (g⁻¹ • x)
    exists_basis := by
      obtain ⟨b, w, hb⟩ := α.exists_basis
      refine ⟨g • b, w, fun x ↦ ?_⟩
      rw [hb, Module.Basis.repr_smul, LinearEquiv.trans_apply,
        DistribMulAction.toLinearEquiv_symm_apply] }

/-- Pull back a norm by the inverse of the acting matrix. -/
@[simp]
theorem smul_apply (α : SplittableNorm K n) (g : Matrix.GeneralLinearGroup (Fin n) K)
    (x : Fin n → K) : (g • α) x = α (g⁻¹ • x) :=
  (rfl)

/-- The general linear group acts on splittable norms by inverse pullback. -/
instance : MulAction (Matrix.GeneralLinearGroup (Fin n) K) (SplittableNorm K n) where
  one_smul α := ext fun x ↦ by simp only [smul_apply, inv_one, one_smul]
  mul_smul g h α := ext fun x ↦ by simp only [smul_apply, mul_inv_rev, mul_smul]

/-- A scalar matrix shifts the norm by the valuation of the inverse scalar. -/
theorem scalar_smul_apply (α : SplittableNorm K n) (u : Kˣ) (x : Fin n → K) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) u • α) x =
      α x + (valuation K).normalizedRealAddVal (↑(u⁻¹) : K) := by
  rw [smul_apply, ← map_inv, Matrix.GeneralLinearGroup.smul_eq_mulVec]
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_const_mulVec]
  exact α.apply_smul _ _

/-- A scalar uniformizer translates the norm by `−1`, including at `⊤`. -/
theorem scalar_smul_apply_of_isUniformizer [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (α : SplittableNorm K n) {π : Kˣ}
    (hπ : IsUniformizer K π) (x : Fin n → K) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) π • α) x = α x + ((-1 : ℝ) : WithTop ℝ) := by
  rw [scalar_smul_apply, normalizedRealAddVal_valuation_coe_unit, map_inv,
    (isUniformizer_def π).mp hπ]
  simp

end SplittableNorm
end TauCeti.GLBuilding
