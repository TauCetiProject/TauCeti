/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.PoincareBirkhoffLift

/-!
# Examples: rigid rotations of the annulus and the boundary twist

The strict annulus fixed-point theorem (the Poincaré–Birkhoff theorem) asks of a lift `F` of an
area-preserving diffeomorphism of the annulus `(ℝ / ℤ) × [0, 1]` that it displace the two boundary
circles strictly in opposite directions (`TauCeti.IsPoincareBirkhoffLift`). This file shows that
this hypothesis cannot be dropped.

The rigid rotation `R_α(x, y) = (x + α, y)` of the strip `ℝ × [0, 1]`
(`TauCeti.Examples.Annulus.rigidRotation`) is the lift of the rotation of the annulus by `α`. It
satisfies every other clause of `TauCeti.IsPoincareBirkhoffLift` for the standard area form
`dx ∧ dy`: it is a smooth diffeomorphism of the plane with smooth inverse, maps the strip onto
itself, commutes with the deck translation `(x, y) ↦ (x + 1, y)`, has Jacobian determinant `1`, and
preserves both boundary lines. But it displaces both boundary lines by the same amount `α`, so it
is a Poincaré–Birkhoff lift for no density and no `α`
(`TauCeti.Examples.Annulus.not_isPoincareBirkhoffLift_rigidRotation`).

For `α` not an integer the rotation of the annulus has no fixed point at all: no point `p` of the
plane satisfies `R_α p = p + (n, 0)` for an integer `n`
(`TauCeti.Examples.Annulus.rigidRotation_eq_add_iff`), so no lift of the rotation has a fixed point.
For `α = 1 / 4`, both boundary circles turn a quarter of the way in the same direction and there
is no fixed point (`TauCeti.Examples.Annulus.rigidRotation_quarter_ne_add`), whereas the
Poincaré–Birkhoff theorem gives every Poincaré–Birkhoff lift two fixed points in the fundamental
domain `[0, 1) × (0, 1)`.

## Main results

* `TauCeti.Examples.Annulus.not_isPoincareBirkhoffLift_rigidRotation`: a rigid rotation is never a
  Poincaré–Birkhoff lift.
* `TauCeti.Examples.Annulus.rigidRotation_eq_add_iff`: a point is moved by an integer translation
  `(n, 0)` exactly when the angle of rotation is `n`.
* `TauCeti.Examples.Annulus.rigidRotation_quarter_ne_add`: the quarter rotation, which preserves
  area and both boundary circles, moves every point of the annulus.

## References

* P. Le Calvez and J. Wang, *Some remarks on the Poincaré–Birkhoff theorem*, Proc. Amer. Math.
  Soc. 138 (2010), 703–715, Theorem 1.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace TauCeti.Examples.Annulus

/-- The rigid rotation `(x, y) ↦ (x + α, y)` of the plane, the lift to the strip `ℝ × [0, 1]` of the
rotation of the annulus `(ℝ / ℤ) × [0, 1]` by `α`. -/
def rigidRotation (α : ℝ) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (Homeomorph.addRight ((α, 0) : ℝ × ℝ)).toOpenPartialHomeomorph

variable {α : ℝ}

@[simp]
theorem rigidRotation_apply (α : ℝ) (p : ℝ × ℝ) : rigidRotation α p = (p.1 + α, p.2) := by
  ext <;> simp [rigidRotation]

@[simp]
theorem rigidRotation_symm_apply (α : ℝ) (p : ℝ × ℝ) :
    (rigidRotation α).symm p = (p.1 - α, p.2) := by
  rw [eq_comm, (rigidRotation α).eq_symm_apply (by simp [rigidRotation]) (by simp [rigidRotation]),
    rigidRotation_apply, sub_add_cancel]

/-- A rigid rotation is the translation by `(α, 0)`. -/
theorem coe_rigidRotation (α : ℝ) : ⇑(rigidRotation α) = (· + ((α, 0) : ℝ × ℝ)) := by
  ext <;> simp

/-- The inverse of a rigid rotation is the translation by `-(α, 0)`. -/
theorem coe_rigidRotation_symm (α : ℝ) : ⇑(rigidRotation α).symm = (· - ((α, 0) : ℝ × ℝ)) := by
  ext <;> simp

@[simp]
theorem rigidRotation_source (α : ℝ) : (rigidRotation α).source = univ := by
  simp [rigidRotation]

@[simp]
theorem rigidRotation_target (α : ℝ) : (rigidRotation α).target = univ := by
  simp [rigidRotation]

/-- A rigid rotation is smooth. -/
theorem contDiff_rigidRotation (α : ℝ) : ContDiff ℝ ∞ (rigidRotation α) := by
  rw [coe_rigidRotation]
  fun_prop

/-- The inverse of a rigid rotation is smooth. -/
theorem contDiff_rigidRotation_symm (α : ℝ) : ContDiff ℝ ∞ (rigidRotation α).symm := by
  rw [coe_rigidRotation_symm]
  fun_prop

/-- A rigid rotation maps every horizontal band `ℝ × s`, such as the strip and its boundary lines,
onto itself. -/
theorem image_rigidRotation_univ_prod (α : ℝ) (s : Set ℝ) :
    rigidRotation α '' (univ ×ˢ s) = univ ×ˢ s := by
  ext ⟨x, y⟩
  simp only [mem_image, mem_prod, mem_univ, true_and, rigidRotation_apply, Prod.mk.injEq,
    Prod.exists]
  exact ⟨fun ⟨_, _, hb, _, hy⟩ ↦ hy ▸ hb, fun hy ↦ ⟨x - α, y, hy, by ring, rfl⟩⟩

/-- A rigid rotation commutes with the deck translation `(x, y) ↦ (x + 1, y)`. -/
theorem rigidRotation_add_fst (α : ℝ) (p : ℝ × ℝ) :
    rigidRotation α (p + (1, 0)) = rigidRotation α p + (1, 0) := by
  ext <;> simp [add_right_comm]

/-- The differential of a rigid rotation is the identity. -/
@[simp]
theorem fderiv_rigidRotation (α : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (rigidRotation α) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [coe_rigidRotation, fderiv_add_const, fderiv_fun_id]

/-- A rigid rotation preserves the area form `dx ∧ dy`: its Jacobian determinant is `1`. -/
theorem det_fderiv_rigidRotation (α : ℝ) (p : ℝ × ℝ) :
    (fderiv ℝ (rigidRotation α) p).det = 1 := by
  rw [fderiv_rigidRotation, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]

/-- A rigid rotation moves every point, in particular every point of the two boundary lines of the
strip, by `α` in the first coordinate: it displaces both boundary circles in the same direction. -/
theorem fst_rigidRotation_sub (α : ℝ) (p : ℝ × ℝ) : (rigidRotation α p).1 - p.1 = α := by
  simp

/-- **A rigid rotation is not a Poincaré–Birkhoff lift.** It displaces the lower boundary line by
`α`, which a Poincaré–Birkhoff lift needs negative, and the upper one by `α`, which it needs
positive. This holds for every density `ρ`. -/
theorem not_isPoincareBirkhoffLift_rigidRotation (ρ : ℝ × ℝ → ℝ) (α : ℝ) :
    ¬ IsPoincareBirkhoffLift ρ (rigidRotation α) := fun hF ↦ by
  have h₀ := hF.fst_apply_mk_zero_lt 0
  have h₁ := hF.lt_fst_apply_mk_one 0
  simp only [rigidRotation_apply, zero_add] at h₀ h₁
  exact lt_asymm h₀ h₁

/-- A rigid rotation by `α` moves a point `p` of the plane to its translate `p + (n, 0)` by an
integer `n`, which has the same image in the annulus, exactly when `α = n`. So for `α` not an
integer, the rotation of the annulus by `α` fixes no point. -/
theorem rigidRotation_eq_add_iff {p : ℝ × ℝ} {n : ℤ} :
    rigidRotation α p = p + ((n : ℝ), 0) ↔ α = n := by
  simp [Prod.ext_iff]

/-- A rigid rotation by `α ≠ 0` has no fixed point in the plane. -/
theorem rigidRotation_ne_self (hα : α ≠ 0) (p : ℝ × ℝ) : rigidRotation α p ≠ p := by
  simpa [Prod.ext_iff] using hα

/-- **The opposite boundary twist cannot be dropped from the Poincaré–Birkhoff theorem.** The
rotation of the annulus by a quarter turn preserves the area form and both boundary circles, but
it turns both boundary circles in the same direction, and it fixes no point of the annulus: no
point `p` of the plane is moved to an integer translate `p + (n, 0)`. -/
theorem rigidRotation_quarter_ne_add (p : ℝ × ℝ) (n : ℤ) :
    rigidRotation 4⁻¹ p ≠ p + ((n : ℝ), 0) := by
  rw [Ne, rigidRotation_eq_add_iff]
  intro h
  have h₀ : (0 : ℤ) < n := by exact_mod_cast h ▸ (by norm_num : (0 : ℝ) < 4⁻¹)
  have h₁ : n < 1 := by exact_mod_cast h ▸ (by norm_num : (4⁻¹ : ℝ) < 1)
  omega

end TauCeti.Examples.Annulus
