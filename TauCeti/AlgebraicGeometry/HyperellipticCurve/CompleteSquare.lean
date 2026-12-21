/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Smooth

/-!
# Completing the square in a hyperelliptic Weierstrass model

The substitution `w = 2y + h(x)` turns the equation `y² + h(x) y = f(x)` of a model `W` of genus
`g` into `w² = 4f(x) + h(x)²`, whose right-hand side is the Weierstrass form of `W`. This file
defines the model `y² = 4f + h²` (`Model.completeSquare`), which makes sense over every commutative
ring, and compares it with `W`.

When `2` is a unit of `R`, completing the square is a change of coordinates: the triple
`(1, 1/2, -h/2)`, which substitutes `y = (y' - h(x)) / 2`, carries `W` to its completed square
(`Model.completeSquareCoordChange_smul`). Over every ring the discriminant of the completed square
is `2^{4(2g+1)} Δ(W)` (`Model.Δ_completeSquare`). Since a change of coordinates multiplies the
discriminant by a unit, the converse holds as well: if `Δ(W)` is not a zero divisor, `W` can be
moved to its completed square by a change of coordinates only when `2` is a unit
(`Model.exists_smul_eq_completeSquare_iff`). Over `ℤ`, for instance, the model `y² = 4x⁵ + 1`
obtained from `y² + y = x⁵` has discriminant `2²⁰ · 3125` and is not the image of `y² + y = x⁵`
under any change of coordinates defined over `ℤ`: the simplified equation `y² = 4f + h²` of an
integral model carries the extra factor `2^{4(2g+1)}` in its discriminant.

## Main definitions

* `TauCeti.HyperellipticCurve.Model.completeSquare`: the model `y² = 4f + h²`.
* `TauCeti.HyperellipticCurve.Model.completeSquareCoordChange`: the change of coordinates
  `(1, 1/2, -h/2)`, when `2` is a unit.

## Main results

* `Model.completeSquareCoordChange_smul`: when `2` is a unit, `(1, 1/2, -h/2) • W` is the completed
  square of `W`.
* `Model.Δ_completeSquare`: the discriminant of the completed square is `2^{4(2g+1)} Δ(W)`, in
  every characteristic.
* `Model.isSmooth_completeSquare_iff`: the completed square is smooth exactly when `2` is a unit
  and `W` is smooth.
* `Model.exists_smul_eq_completeSquare_iff`: if `Δ(W)` is not a zero divisor, some change of
  coordinates carries `W` to its completed square exactly when `2` is a unit.

## References

* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.
* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342
  (1994), §1.
-/

public section

open Polynomial

namespace TauCeti.HyperellipticCurve

namespace Model

variable {R S : Type*} [CommRing R] [CommRing S] {g : ℕ}

/-! ### The completed square -/

/-- The **completed square** of a model `y² + h(x) y = f(x)`: the model `y² = 4f(x) + h(x)²`,
whose right-hand side is the Weierstrass form `Model.weierstrassForm`. When `2` is a unit it is the
image of the model under the change of coordinates `y = (y' - h(x)) / 2`
(`Model.completeSquareCoordChange_smul`). -/
noncomputable def completeSquare (W : Model R g) : Model R g where
  f := W.weierstrassForm
  h := 0
  natDegree_f_le := W.natDegree_weierstrassForm_le
  natDegree_h_le := by simp

variable (W : Model R g)

@[simp]
theorem completeSquare_f : W.completeSquare.f = W.weierstrassForm :=
  (rfl)

@[simp]
theorem completeSquare_h : W.completeSquare.h = 0 :=
  (rfl)

/-- The Weierstrass form of the completed square is `4 (4f + h²)`. -/
@[simp]
theorem weierstrassForm_completeSquare :
    W.completeSquare.weierstrassForm = 4 * W.weierstrassForm := by
  simp [weierstrassForm_def (W := W.completeSquare)]

/-- Completing the square commutes with ring homomorphisms. -/
@[simp]
theorem map_completeSquare (φ : R →+* S) :
    W.completeSquare.map φ = (W.map φ).completeSquare := by
  ext : 1 <;> simp

/-! ### The discriminant and smoothness -/

/-- **The discriminant of the completed square** is `2^{4(2g+1)} Δ(W)`, in every characteristic.
At `g = 2` the factor is `2²⁰`. -/
@[simp]
theorem Δ_completeSquare : W.completeSquare.Δ = 2 ^ (4 * (2 * g + 1)) * W.Δ := by
  rw [Δ_of_h_eq_zero W.completeSquare_h, completeSquare_f, ← two_pow_mul_Δ, ← mul_assoc,
    ← pow_add]
  congr 2
  ring

/-- The completed square of a model is smooth exactly when `2` is a unit and the model is
smooth. In particular, over a ring in which `2` is not a unit, such as `ℤ` or `ℤ_(2)`, it is never
smooth. -/
theorem isSmooth_completeSquare_iff :
    W.completeSquare.IsSmooth ↔ IsUnit (2 : R) ∧ W.IsSmooth := by
  rw [isSmooth_iff, isSmooth_iff, Δ_completeSquare, IsUnit.mul_iff, isUnit_pow_iff (by omega)]

/-! ### Completing the square as a change of coordinates -/

/-- The change of coordinates `(1, 1/2, -h/2)`, which substitutes `y = (y' - h(x)) / 2`, for a
model over a ring in which `2` is a unit. It carries the model to its completed square
(`Model.completeSquareCoordChange_smul`). -/
noncomputable def completeSquareCoordChange (h2 : IsUnit (2 : R)) : CoordChange R g :=
  ⟨1, h2.unit⁻¹, -(C ((h2.unit⁻¹ : Rˣ) : R) * W.h), by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans W.natDegree_h_le⟩

variable (h2 : IsUnit (2 : R))

@[simp]
theorem completeSquareCoordChange_M : (W.completeSquareCoordChange h2).M = 1 :=
  (rfl)

@[simp]
theorem completeSquareCoordChange_e : (W.completeSquareCoordChange h2).e = h2.unit⁻¹ :=
  (rfl)

@[simp]
theorem completeSquareCoordChange_t :
    (W.completeSquareCoordChange h2).t = -(C ((h2.unit⁻¹ : Rˣ) : R) * W.h) :=
  (rfl)

/-- **Completing the square.** When `2` is a unit, the change of coordinates `(1, 1/2, -h/2)`
carries the model `y² + h(x) y = f(x)` to its completed square `y² = 4f(x) + h(x)²`. -/
theorem completeSquareCoordChange_smul :
    W.completeSquareCoordChange h2 • W = W.completeSquare := by
  have hi : 2 * C ((h2.unit⁻¹ : Rˣ) : R) = 1 := by
    rw [← C_ofNat, ← C_mul, h2.mul_val_inv, C_1]
  ext : 1
  · rw [CoordChange.smul_f, completeSquareCoordChange_M, Units.val_one,
      homogSubst_one _ W.natDegree_f_le, homogSubst_one _ W.natDegree_h_le]
    simp only [completeSquareCoordChange_e, inv_inv, IsUnit.unit_spec,
      completeSquareCoordChange_t, completeSquare_f, weierstrassForm_def, C_ofNat]
    linear_combination (1 - 2 * C ((h2.unit⁻¹ : Rˣ) : R)) * W.h ^ 2 * hi
  · rw [CoordChange.smul_h, completeSquareCoordChange_M, Units.val_one,
      homogSubst_one _ W.natDegree_h_le]
    simp only [completeSquareCoordChange_e, inv_inv, IsUnit.unit_spec,
      completeSquareCoordChange_t, completeSquare_h, C_ofNat]
    linear_combination (-2 * W.h) * hi

/-- The change of coordinates `completeSquareCoordChange` commutes with ring homomorphisms. -/
@[simp]
theorem map_completeSquareCoordChange (φ : R →+* S) :
    CoordChange.map φ (W.completeSquareCoordChange h2) =
      (W.map φ).completeSquareCoordChange (by simpa [map_ofNat] using h2.map φ) := by
  have h2' : IsUnit (2 : S) := by simpa [map_ofNat] using h2.map φ
  -- Both sides have the inverse of `2` in `S` as their scaling.
  have hi : φ ((h2.unit⁻¹ : Rˣ) : R) = ((h2'.unit⁻¹ : Sˣ) : S) := by
    rw [← h2'.mul_right_inj, h2'.mul_val_inv, ← map_ofNat φ 2, ← map_mul, h2.mul_val_inv, map_one]
  ext : 1
  · simp
  · ext
    simpa using hi
  · simp [Polynomial.map_mul, hi]

/-- **Completing the square needs `2` to be a unit.** If the discriminant of `W` is not a zero
divisor, some change of coordinates carries `W` to its completed square `y² = 4f + h²` exactly when
`2` is a unit: a change of coordinates multiplies `Δ` by a unit, while completing the square
multiplies it by `2^{4(2g+1)}`. Over `ℤ`, a model with `Δ ≠ 0` is never isomorphic to its
completed square by a change of coordinates. -/
theorem exists_smul_eq_completeSquare_iff {W : Model R g} (hΔ : W.Δ ∈ nonZeroDivisors R) :
    (∃ γ : CoordChange R g, γ • W = W.completeSquare) ↔ IsUnit (2 : R) := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun h2 ↦ ⟨_, W.completeSquareCoordChange_smul h2⟩⟩
  have hdet : IsUnit (γ.M : Matrix (Fin 2) (Fin 2) R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp γ.M.isUnit
  have h := congrArg Model.Δ hγ
  rw [CoordChange.Δ_smul, Δ_completeSquare] at h
  have hu : IsUnit ((2 : R) ^ (4 * (2 * g + 1))) :=
    (mul_cancel_right_mem_nonZeroDivisors hΔ).mp h ▸ ((γ.e⁻¹).isUnit.pow _).mul (hdet.pow _)
  exact (isUnit_pow_iff (by omega)).mp hu

end Model

/-! ### Examples -/

section Examples

open Model

/-- Completing the square on `y² + y = x⁵` gives `y² = 4x⁵ + 1`. -/
example : (⟨X ^ 5, 1, by compute_degree!, by simp⟩ : Model ℤ 2).completeSquare =
    ⟨4 * X ^ 5 + 1, 0, by compute_degree!, by simp⟩ := by
  ext : 1 <;> simp [weierstrassForm_def]

/-- Over `ℤ`, a model with nonzero discriminant is never carried to its completed square by a
change of coordinates, since `2` is not a unit of `ℤ`. -/
example {g : ℕ} (W : Model ℤ g) (hΔ : W.Δ ≠ 0) :
    ¬∃ γ : CoordChange ℤ g, γ • W = W.completeSquare := by
  rw [exists_smul_eq_completeSquare_iff (mem_nonZeroDivisors_of_ne_zero hΔ), Int.isUnit_iff]
  decide

end Examples

end TauCeti.HyperellipticCurve
