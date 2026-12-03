/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic

/-!
# `K₁` of orthogonal sums of star homomorphisms

Let `α β : A →⋆ₙₐ[ℂ] B` be star homomorphisms of C⋆-algebras with orthogonal ranges in the sense
that `α a * β b = 0` for all `a b : A`, and let `σ` be a star homomorphism with `σ a = α a + β a`.
Then `σ` induces on `K₁` the product of the maps induced by `α` and `β`
(`TauCeti.UnitizationKOne.map_apply_eq_mul_of_mul_eq_zero`).

On a representative `u = 1 + x` of a class of `K₁(A)` with scalar part `1`, the entrywise images
satisfy `(1 + α(x)) (1 + β(x)) = 1 + α(x) + β(x) + α(x) β(x) = 1 + σ(x)`, since the matrix
product `α(x) β(x)` vanishes entrywise.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace UnitizationKOne

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The unitization of a star homomorphism, applied to the entries of `1 + x`. -/
private theorem map_starMap_one_add_map_inr {n : Type*} [DecidableEq n] (φ : A →⋆ₙₐ[ℂ] B)
    (x : Matrix n n A) :
    (1 + x.map ((↑) : A → Unitization ℂ A)).map (Unitization.starMap φ) =
      1 + (x.map φ).map ((↑) : B → Unitization ℂ B) := by
  ext i j : 1
  by_cases hij : i = j <;> simp [hij]

/-- **`K₁` of an orthogonal sum.** If `σ a = α a + β a` and `α a * β b = 0` for all `a b`, then
`σ` induces on `K₁` the product of the maps induced by `α` and `β`. -/
theorem map_apply_eq_mul_of_mul_eq_zero {σ α β : A →⋆ₙₐ[ℂ] B} (hσ : ∀ a, σ a = α a + β a)
    (hαβ : ∀ a b, α a * β b = 0) (x : UnitizationKOne ℂ A) :
    map σ x = map α x * map β x := by
  obtain ⟨n, u, hu, hx⟩ := exists_mk_eq x.property
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_map, coe_map, coe_map, ← hx, StableComponentGroup.map_mk,
    StableComponentGroup.map_mk, StableComponentGroup.map_mk, ← map_mul]
  congr 1
  apply Units.ext
  have hfst : (u : Matrix (Fin n) (Fin n) (Unitization ℂ A)).map (fun y ↦ y.fst) = 1 := by
    ext i j
    simpa using congr_fun₂ (mem_unitizationGLFstOne_iff.1 hu) i j
  set X := (u : Matrix (Fin n) (Fin n) (Unitization ℂ A)).map fun y ↦ y.snd
  have hu' : 1 + X.map ((↑) : A → Unitization ℂ A) = u := Matrix.one_add_map_inr_map_snd hfst
  have h0 : X.map α * X.map β = 0 := by
    ext i j
    simp [Matrix.mul_apply, hαβ]
  change (u : Matrix (Fin n) (Fin n) (Unitization ℂ A)).map (Unitization.starMap σ) =
    (u : Matrix (Fin n) (Fin n) (Unitization ℂ A)).map (Unitization.starMap α) *
      (u : Matrix (Fin n) (Fin n) (Unitization ℂ A)).map (Unitization.starMap β)
  rw [← hu', map_starMap_one_add_map_inr, map_starMap_one_add_map_inr,
    map_starMap_one_add_map_inr, Matrix.one_add_map_inr_mul_one_add_map_inr, h0, add_zero]
  congr 2
  ext i j
  simp [hσ, add_comm]

end UnitizationKOne

end TauCeti
