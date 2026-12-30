/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
public import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.NumberTheory.LocalField.RealAddValuation

/-!
# Splittable norms on a vector space over a local field

For a nonarchimedean local field `K`, a splitting basis of `Kⁿ` computes a norm by taking
the minimum of the valuations of the coordinates shifted by real weights.
This describes the norm model for the enlarged building of `GLₙ(K)`.

* `TauCeti.GLBuilding.SplittableNorm` records the function and the existence of a splitting
  basis. The empty minimum in dimension zero is `⊤`.
* `SplittableNorm.ext` compares values, `SplittableNorm.eq_top_iff` detects zero, and
  `SplittableNorm.apply_smul` and `SplittableNorm.min_le_add` give the norm laws.
* `TauCeti.GLBuilding.SplittableNorm.smul_apply` gives the action by inverse pullback.
* `TauCeti.GLBuilding.SplittableNorm.scalar_smul_apply_of_isUniformizer` computes the
  translation by `−1` for a scalar uniformizer.

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un
  corps local*, Bull. Soc. Math. France 112 (1984), §§1.1, 1.4–1.5, 1.7–1.9, pp. 262–268.
-/

public section

open Module ValuativeRel

namespace TauCeti.GLBuilding

/-- A norm on `Kⁿ` that is the minimum of the weighted coordinate valuations in some basis. -/
structure SplittableNorm (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) where
  /-- The value of the norm at a vector. -/
  toFun : (Fin n → K) → WithTop ℝ
  /-- A single basis computes the norm on every vector. -/
  exists_basis : ∃ b : Basis (Fin n) K (Fin n → K), ∃ w : Fin n → ℝ, ∀ x,
    toFun x = Finset.univ.inf fun i ↦
      (valuation K).normalizedRealAddVal (b.repr x i) + w i

namespace SplittableNorm

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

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
  rw [hb]
  constructor
  · intro h
    apply b.repr.injective
    ext i
    have hi := Finset.inf_le (f := fun j ↦
      (valuation K).normalizedRealAddVal (b.repr x j) + w j) (Finset.mem_univ i)
    rw [h, top_le_iff, WithTop.add_eq_top] at hi
    have hx := hi.resolve_right (WithTop.coe_ne_top)
    rw [map_zero, zero_apply]
    exact (valuation K).zero_iff.mp
      ((valuation K).normalizedRealAddVal_eq_top_iff.mp hx)
  · rintro rfl
    simp [AddValuation.map_zero]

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
theorem apply_smul (α : SplittableNorm K n) (a : K) (x : Fin n → K) :
    α (a • x) = α x + (valuation K).normalizedRealAddVal a := by
  by_cases ha : a = 0
  · simp [ha, AddValuation.map_zero, (α.eq_top_iff 0).mpr (Eq.refl _)]
  let u := Units.mk0 a ha
  have hua : (u : K) = a := Units.val_mk0 ha
  rw [← hua]
  obtain ⟨b, w, hb⟩ := α.exists_basis
  rw [hb ((u : K) • x), hb x]
  let v := (valuation K).normalizedRealAddVal
  have hu : v (u : K) ≠ ⊤ :=
    (valuation K).normalizedRealAddVal_eq_top_iff.not.mpr
      ((valuation K).zero_iff.not.mpr u.ne_zero)
  have h (i : Fin n) : v (b.repr ((u : K) • x) i) + w i =
      (v (b.repr x i) + w i) + v (u : K) := by
    rw [map_smul, smul_apply, smul_eq_mul, v.map_mul, add_comm (v (u : K))]
    exact add_right_comm _ _ _
  apply le_antisymm
  · let t : WithTop ℝ := (-((normalizedValuation K u).toAdd : ℝ) : ℝ)
    apply (WithTop.add_le_add_iff_right (z := t) (WithTop.coe_ne_top)).mp
    have ht : v (u : K) + t = 0 := by
      simp [v, t, normalizedRealAddVal_valuation_coe_unit]
    rw [add_assoc, ht, add_zero]
    apply Finset.le_inf
    intro i hi
    apply (WithTop.add_le_add_iff_right hu).mp
    rw [add_assoc, add_comm t, ht, add_zero, ← h i]
    exact Finset.inf_le hi
  · apply Finset.le_inf
    intro i hi
    rw [h i]
    exact add_le_add_left (Finset.inf_le hi) _

/-- Pullback of a splittable norm along the inverse matrix. -/
instance : SMul (Matrix.GeneralLinearGroup (Fin n) K) (SplittableNorm K n) where
  smul g α := {
    toFun := fun x ↦ α (g⁻¹ • x)
    exists_basis := by
      obtain ⟨b, w, hb⟩ := α.exists_basis
      let e := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
      refine ⟨b.map e, w, fun x ↦ ?_⟩
      have he (y : Fin n → K) : e y = g • y := by
        dsimp only [e]
        rw [LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
          Matrix.GeneralLinearGroup.toLin_apply, Matrix.GeneralLinearGroup.smul_eq_mulVec]
        exact Matrix.mulVecLin_apply _ _
      have hx : e (g⁻¹ • x) = x := by rw [he, smul_inv_smul]
      have hr := b.repr_map_eq_of_map_basis (b.map e) e
        (fun i ↦ (b.map_apply e i).symm) (g⁻¹ • x)
      rw [hx] at hr
      rw [hb, hr] }

/-- Pull back a norm by the inverse of the acting matrix. -/
@[simp]
theorem smul_apply (g : Matrix.GeneralLinearGroup (Fin n) K) (α : SplittableNorm K n)
    (x : Fin n → K) : (g • α) x = α (g⁻¹ • x) :=
  (rfl)

/-- The general linear group acts on splittable norms by inverse pullback. -/
instance : MulAction (Matrix.GeneralLinearGroup (Fin n) K) (SplittableNorm K n) where
  one_smul α := ext fun x ↦ by simp only [smul_apply, inv_one, one_smul]
  mul_smul g h α := ext fun x ↦ by simp only [smul_apply, mul_inv_rev, mul_smul]

/-- A scalar uniformizer translates the norm by `−1`, including at `⊤`. -/
theorem scalar_smul_apply_of_isUniformizer (α : SplittableNorm K n) {π : Kˣ}
    (hπ : IsUniformizer K π) (x : Fin n → K) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) π • α) x = α x + ((-1 : ℝ) : WithTop ℝ) := by
  rw [smul_apply, ← map_inv, Matrix.GeneralLinearGroup.smul_eq_mulVec]
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_const_mulVec]
  rw [α.apply_smul, normalizedRealAddVal_valuation_coe_unit, map_inv, (isUniformizer_def π).mp hπ]
  simp

end SplittableNorm
end TauCeti.GLBuilding
