/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial.Characteristic

/-!
# The normalizations of the characteristic polynomials

Checks of the signs and factors of the invariant polynomials whose Chern–Weil forms are the Chern,
Pontryagin and Euler forms, on lines and planes.

* If `dρ(X)` is the scalar `-2π i ω`, the value of the curvature of `O(1)` for the Fubini–Study
  form `ω`, then `c₁(X) = ω`, with a plus sign
  (`TauCeti.Examples.CharacteristicPolynomial.chernInvariantPolynomial_one_of_smul`).
* If `dρ(X) = !![0, a; -a, 0]`, then `e(X) = a / 2π` and `p₁(X) = (a / 2π) ^ 2`
  (`TauCeti.Examples.CharacteristicPolynomial.eulerInvariantPolynomial_plane`,
  `TauCeti.Examples.CharacteristicPolynomial.pontryaginInvariantPolynomial_plane`).
* The complex line with `dρ(X) = i α` has the underlying real plane with
  `dρ(X) = !![0, -α; α, 0]`, and `c₁(X) = e(X) = -α / 2π`
  (`TauCeti.Examples.CharacteristicPolynomial.chernInvariantPolynomial_one_eq_euler`).
-/

public section

noncomputable section

open Matrix TauCeti.Lie
open scoped Manifold Matrix.Norms.Operator Real

-- Use the operator-norm matrix topology for the differential of a matrix representation.
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.Examples.CharacteristicPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- If `dρ(X)` is the scalar `-2π i ω`, then `c₁(X) = ω`. -/
theorem chernInvariantPolynomial_one_of_smul {ρ : G →* Matrix (Fin 1) (Fin 1) ℂ} {X : E} {ω : ℝ}
    (hX : mvfderiv I ρ 1 X = !![-(2 * π * Complex.I * ω)]) :
    (chernInvariantPolynomial (I := I) ρ 1).val (fun _ ↦ X) = ω := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [chernInvariantPolynomial_one_apply, hX, Matrix.trace_fin_one]
  simp only [Matrix.of_apply, Matrix.cons_val_fin_one]
  field_simp
  linear_combination (-ω : ℂ) * Complex.I_sq

variable {ρ : G →* Matrix (Fin 2) (Fin 2) ℝ}
  {hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ} {X : E} {a : ℝ}

/-- The Euler polynomial of an oriented plane, at `X` with `dρ(X) = !![0, a; -a, 0]`, is
`a / 2π`. -/
theorem eulerInvariantPolynomial_plane (hX : mvfderiv I ρ 1 X = !![0, a; -a, 0]) :
    (eulerInvariantPolynomial (I := I) (k := 1) ρ hρ (Fintype.card_fin 2)).val (fun _ ↦ X) =
      a / (2 * π) := by
  rw [eulerInvariantPolynomial_apply_const, hX, Matrix.pfaffian_fin_two]
  simp [div_eq_inv_mul]

include hρ in
/-- The Pontryagin polynomial `p₁` of an oriented plane, at `X` with `dρ(X) = !![0, a; -a, 0]`, is
the square `(a / 2π) ^ 2` of the Euler polynomial. -/
theorem pontryaginInvariantPolynomial_plane (hX : mvfderiv I ρ 1 X = !![0, a; -a, 0]) :
    (pontryaginInvariantPolynomial (I := I) ρ 1).val (fun _ ↦ X) = (a / (2 * π)) ^ 2 := by
  rw [← eulerInvariantPolynomial_apply_const_sq (hρ := hρ) (Fintype.card_fin 2),
    eulerInvariantPolynomial_plane hX]

/-- **The first Chern polynomial of a line is the Euler polynomial of its underlying oriented
plane**: if `dρ'(X) = i α` for a complex line and `dρ(X) = !![0, -α; α, 0]` for the underlying real
plane with basis `(v, i v)`, then both are `-α / 2π`. -/
theorem chernInvariantPolynomial_one_eq_euler {ρ' : G →* Matrix (Fin 1) (Fin 1) ℂ} {α : ℝ}
    (hX' : mvfderiv I ρ' 1 X = !![Complex.I * α]) (hX : mvfderiv I ρ 1 X = !![0, -α; α, 0]) :
    (chernInvariantPolynomial (I := I) ρ' 1).val (fun _ ↦ X) =
      ((eulerInvariantPolynomial (I := I) (k := 1) ρ hρ (Fintype.card_fin 2)).val
        fun _ ↦ X : ℝ) := by
  rw [eulerInvariantPolynomial_plane (a := -α) (by rw [hX, neg_neg]),
    chernInvariantPolynomial_one_apply, hX', Matrix.trace_fin_one]
  simp only [Matrix.of_apply, Matrix.cons_val_fin_one]
  push_cast
  linear_combination (α / (2 * π) : ℂ) * Complex.I_sq

end TauCeti.Examples.CharacteristicPolynomial
