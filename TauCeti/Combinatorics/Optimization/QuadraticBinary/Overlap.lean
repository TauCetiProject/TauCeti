/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# The overlap of two spin configurations

The overlap `R(x, y) = (1/N) Σ_i σ_i(x) σ_i(y)` of two configurations `x, y : ι → Bool` of `N`
sites is the normalized dot product of their spin vectors `spin x` and `spin y`. It measures the
similarity of two configurations in mean-field spin models: in the Sherrington–Kirkpatrick model
the energies of `x` and `y` have covariance `N ξ(R(x, y))`, and in the Hopfield model the overlaps
of a configuration with the patterns determine its weight.

## Main declarations

* `TauCeti.spinOverlap`: the overlap; it is `0` when there are no sites.
* `TauCeti.abs_spinOverlap_le_one`: the overlap lies in `[-1, 1]`, and `TauCeti.spinOverlap_self`:
  it is `1` on the diagonal when there is at least one site.
* `TauCeti.posSemidef_spinOverlap`: the overlap matrix is positive semidefinite, being `1/N` times
  the Gram matrix of the spin vectors.
* `TauCeti.spinOverlap_comp_equiv`, `TauCeti.spinOverlap_xor`: relabelling the sites, and flipping
  the spins on a fixed set of sites, do not change the overlap.
-/

noncomputable section

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The overlap `R(x, y) = (1/N) Σ_i σ_i(x) σ_i(y)` of two configurations of the `N` sites `ι`, the
normalized dot product of their spin vectors; it is `0` when there are no sites. -/
def spinOverlap (x y : ι → Bool) : ℝ := spin x ⬝ᵥ spin y / Fintype.card ι

theorem spinOverlap_def (x y : ι → Bool) :
    spinOverlap x y = spin x ⬝ᵥ spin y / Fintype.card ι :=
  (rfl)

theorem spinOverlap_comm (x y : ι → Bool) : spinOverlap x y = spinOverlap y x := by
  rw [spinOverlap_def, spinOverlap_def, dotProduct_comm]

@[simp]
theorem spinOverlap_self [Nonempty ι] (x : ι → Bool) : spinOverlap x x = 1 := by
  simp [spinOverlap_def, dotProduct, Fintype.card_ne_zero]

theorem abs_spinOverlap_le_one (x y : ι → Bool) : |spinOverlap x y| ≤ 1 := by
  rw [spinOverlap_def, abs_div, Nat.abs_cast, dotProduct]
  refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  simp [abs_mul, abs_spin]

/-- The overlap matrix `(R(x, y))_{x, y}` is positive semidefinite: it is `1/N` times the Gram
matrix of the spin vectors. -/
theorem posSemidef_spinOverlap :
    (Matrix.of fun x y : ι → Bool ↦ spinOverlap x y).PosSemidef := by
  let A : Matrix ι (ι → Bool) ℝ := Matrix.of fun i x ↦ spin x i
  have h : (Matrix.of fun x y : ι → Bool ↦ spinOverlap x y) =
      ((Fintype.card ι : ℝ)⁻¹) • (Aᴴ * A) := by
    ext x y
    simp [A, spinOverlap_def, dotProduct, Matrix.mul_apply, div_eq_inv_mul]
  rw [h]
  exact (posSemidef_conjTranspose_mul_self A).smul (by positivity)

/-- Relabelling the sites along a bijection does not change the overlap. -/
@[simp]
theorem spinOverlap_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (x y : ι' → Bool) :
    spinOverlap (x ∘ e) (y ∘ e) = spinOverlap x y := by
  have h (z : ι' → Bool) : spin (z ∘ e) = spin z ∘ e := funext (spin_comp z e)
  rw [spinOverlap_def, spinOverlap_def, h, h, comp_equiv_dotProduct_comp_equiv,
    Fintype.card_congr e]

/-- Flipping the spins at the sites where `ε` is `true` does not change the overlap. -/
@[simp]
theorem spinOverlap_xor (ε x y : ι → Bool) :
    spinOverlap (fun i ↦ xor (ε i) (x i)) (fun i ↦ xor (ε i) (y i)) = spinOverlap x y := by
  simp only [spinOverlap_def, dotProduct, spin_xor]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_mul_mul_comm, spin_mul_spin, one_mul]

end TauCeti
