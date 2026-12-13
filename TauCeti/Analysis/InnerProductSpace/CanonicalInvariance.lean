/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.InnerProductSpace.Gram.Pair
import Mathlib.Tactic.Module

/-!
# Canonical invariance of the Gram defect

For linear operators `A`, `B` on a complex inner product space, a unit vector `ψ`, a linear
isometric equivalence `U`, real scales `a`, `c` and real shifts `b`, `e`, set
`A' = a U A U⁻¹ + b`, `B' = c U B U⁻¹ + e` and `ψ' = U ψ`. The centered vectors are carried by
`U` and scaled, so the Gram defect `TauCeti.gramDefect ℂ (δA ψ) (δB ψ)` scales by `a² c²`. Its
sign, and so whether a state saturates the Robertson–Schrödinger relation, does not depend on the
representative: on the base, the units, or the origin.

## Main results

- `InnerProductSpace.gramDefect_smul_map` : `gramDefect ℂ (a • U x) (c • U y)` is `a² c²` times
  `gramDefect ℂ x y`.
- `InnerProductSpace.centered_canon` : `δA' ψ' = a U (δA ψ)`.
- `InnerProductSpace.gramDefect_centered_canon` : the Gram defect of the centered vectors scales
  by `a² c²`.
- `InnerProductSpace.gramDefect_centered_canon_pos_iff` : its sign is invariant for `a, c ≠ 0`.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The Gram defect under isometries and real scalings**: carrying both vectors by a linear
isometric equivalence and scaling them by real numbers multiplies the Gram defect by the squares
of the scales. -/
theorem gramDefect_smul_map (U : E ≃ₗᵢ[ℂ] E) (a c : ℝ) (x y : E) :
    TauCeti.gramDefect ℂ ((a : ℂ) • U x) ((c : ℂ) • U y) =
      a ^ 2 * c ^ 2 * TauCeti.gramDefect ℂ x y := by
  simp only [TauCeti.gramDefect_def, norm_smul, LinearIsometryEquiv.norm_map, inner_smul_left,
    inner_smul_right, LinearIsometryEquiv.inner_map_map, Complex.conj_ofReal, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The mean `Re ⟪ψ, A ψ⟫` of an operator in a state. -/
noncomputable def mean (A : E →ₗ[ℂ] E) (ψ : E) : ℝ := (⟪ψ, A ψ⟫_ℂ).re

@[simp]
theorem mean_eq (A : E →ₗ[ℂ] E) (ψ : E) : mean A ψ = (⟪ψ, A ψ⟫_ℂ).re := by
  unfold mean
  rfl

/-- The centered vector `A ψ − ⟨A⟩ ψ`. -/
noncomputable def centered (A : E →ₗ[ℂ] E) (ψ : E) : E := A ψ - ((mean A ψ : ℝ) : ℂ) • ψ

@[simp]
theorem centered_eq (A : E →ₗ[ℂ] E) (ψ : E) :
    centered A ψ = A ψ - ((mean A ψ : ℝ) : ℂ) • ψ := by
  unfold centered
  rfl

/-- The canonical representative `a U A U⁻¹ + b` of an operator. -/
noncomputable def canon (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (a : ℂ) • (U.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ U.symm.toLinearEquiv.toLinearMap) +
    (b : ℂ) • LinearMap.id

@[simp]
theorem canon_apply_map (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) (ψ : E) :
    canon U a b A (U ψ) = (a : ℂ) • U (A ψ) + (b : ℂ) • U ψ := by
  unfold canon
  simp

theorem mean_canon (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) :
    mean (canon U a b A) (U ψ) = a * mean A ψ + b := by
  rw [mean_eq, canon_apply_map, inner_add_right, inner_smul_right, inner_smul_right,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- The centered vector of the representative is the centered vector carried by `U`, scaled. -/
theorem centered_canon (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) :
    centered (canon U a b A) (U ψ) = (a : ℂ) • U (centered A ψ) := by
  rw [centered_eq, centered_eq, mean_canon U a b A hψ, canon_apply_map, map_sub, map_smul]
  push_cast
  module

/-- **Canonical invariance.** The Gram defect of the centered vectors of the representatives is
`a² c²` times that of the original pair. -/
theorem gramDefect_centered_canon (U : E ≃ₗᵢ[ℂ] E) (a b c e : ℝ) (A B : E →ₗ[ℂ] E) {ψ : E}
    (hψ : ‖ψ‖ = 1) :
    TauCeti.gramDefect ℂ (centered (canon U a b A) (U ψ)) (centered (canon U c e B) (U ψ)) =
      a ^ 2 * c ^ 2 * TauCeti.gramDefect ℂ (centered A ψ) (centered B ψ) := by
  rw [centered_canon U a b A hψ, centered_canon U c e B hψ, gramDefect_smul_map]

/-- The sign of the Gram defect is an invariant of the canonical class. -/
theorem gramDefect_centered_canon_pos_iff (U : E ≃ₗᵢ[ℂ] E) {a c : ℝ} (b e : ℝ) (ha : a ≠ 0)
    (hc : c ≠ 0) (A B : E →ₗ[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) :
    0 < TauCeti.gramDefect ℂ (centered (canon U a b A) (U ψ)) (centered (canon U c e B) (U ψ)) ↔
      0 < TauCeti.gramDefect ℂ (centered A ψ) (centered B ψ) := by
  rw [gramDefect_centered_canon U a b c e A B hψ]
  exact mul_pos_iff_of_pos_left (by positivity)

end InnerProductSpace
