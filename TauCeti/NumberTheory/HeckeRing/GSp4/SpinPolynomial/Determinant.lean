/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GSp4.SpinPolynomial.Basic
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Dual

/-!
# The dual spin polynomial as a characteristic polynomial

Let `D` be a four-dimensional determinant (in the sense of Chenevier) and suppose that its
characteristic polynomial at a unit `u` is the monic `GSp₄` spin polynomial
`X⁴ - T₂ X³ + (q T₁ + (q³ + q) T₀) X² - q³ T₂ T₀ X + q⁶ T₀²`, with `T₀` a unit. Then the
characteristic polynomial of `D` at `q³ u⁻¹` is the dual spin polynomial
`TauCeti.gsp4DualSpinPolynomial q T₀ T₁ T₂`. The residue cardinality `q` need not be assumed
invertible: the constant term `q⁶ T₀² = D(u)` is automatically a unit.

For a determinant on a group algebra `A[G]` and `g ∈ G`, this identifies the characteristic
polynomial of the contragredient `D∨` at `q³ g`, and that of the twist `D∨ ⊗ θ` at `g` for any
character `θ` with `θ(g) = q³`. In the application `g` is a geometric Frobenius element at a place
with residue cardinality `q`, at which the cyclotomic character `ε` takes the value `q⁻¹`, and
`θ = ε⁻³`. Thus if `det(X - ρ(g))` is the monic spin polynomial, then `det(X - (ρ∨ ⊗ ε⁻³)(g))` is
the dual spin polynomial. Arithmetic Frobenius values are the normalized reciprocals of these
polynomials (`TauCeti.Determinant.charpoly_inv`).

## Main results

* `TauCeti.Determinant.charpoly_smul_inv_eq_gsp4DualSpinPolynomial`: `χ_D(q³ u⁻¹) = P`.
* `TauCeti.Determinant.charpoly_dual_smul_eq_gsp4DualSpinPolynomial`: `χ_{D∨}(q³ g) = P`.
* `TauCeti.Determinant.charpoly_twist_dual_eq_gsp4DualSpinPolynomial`:
  `χ_{D∨ ⊗ θ}(g) = P` when `θ(g) = q³`.

## References

* G. Boxer, F. Calegari, T. Gee and V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645, Lemma 1.8.28.
-/

public section

open Polynomial

namespace TauCeti

namespace Determinant

variable {A : Type*} [CommRing A]

section Units

variable {R : Type*} [Semiring R] [Algebra A R]

/-- **The dual spin polynomial at the inverse.** If the characteristic polynomial of a
four-dimensional determinant `D` at a unit `u` is the monic spin polynomial with parameters
`q, T₀, T₁, T₂`, then its characteristic polynomial at `q³ u⁻¹` is the dual spin polynomial. -/
theorem charpoly_smul_inv_eq_gsp4DualSpinPolynomial (D : Determinant A R 4) (u : Rˣ) {q T₁ T₂ : A}
    {T₀ : Aˣ} (h : D.charpoly u = (gsp4SpinPolynomial q T₀ T₁ T₂).reflect 4) :
    D.charpoly (q ^ 3 • (↑u⁻¹ : R)) = gsp4DualSpinPolynomial q T₀ T₁ T₂ := by
  -- The constant term `q⁶ T₀²` of the monic spin polynomial is `D u`, a unit.
  have heval : (D.charpoly u).eval 0 = q ^ 6 * (T₀ : A) ^ 2 := by
    rw [← coeff_zero_eq_eval_zero, h, coeff_zero_reflect_gsp4SpinPolynomial]
  have hunit : IsUnit (q ^ 6 * (T₀ : A) ^ 2) := by
    rw [← heval, eval_zero_charpoly, Even.neg_one_pow (by decide), one_mul]
    exact D.isUnit_apply u.isUnit
  ext j
  refine hunit.mul_left_cancel ?_
  rcases le_or_gt j 4 with hj | hj
  · have key := mul_coeff_gsp4DualSpinPolynomial q T₀ T₁ T₂ (Nat.sub_le 4 j)
    rw [Nat.sub_sub_self hj, ← h] at key
    rw [coeff_charpoly_smul, key, ← D.coeff_charpoly_inv_mul_eval_zero u hj, heval, ← pow_mul]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt ((D.charpoly_natDegree_le _).trans_lt hj),
      coeff_eq_zero_of_natDegree_lt ((natDegree_gsp4DualSpinPolynomial_le q T₀ T₁ T₂).trans_lt hj)]

end Units

section Group

variable {G : Type*} [Group G] (D : Determinant A (MonoidAlgebra A G) 4) (g : G)
  {q T₁ T₂ : A} {T₀ : Aˣ}

/-- **The dual spin polynomial of the contragredient.** If the characteristic polynomial of a
four-dimensional determinant `D` on `A[G]` at `g` is the monic spin polynomial with parameters
`q, T₀, T₁, T₂`, then the characteristic polynomial of the contragredient `D∨` at `q³ g` is the
dual spin polynomial. -/
theorem charpoly_dual_smul_eq_gsp4DualSpinPolynomial
    (h : D.charpoly (MonoidAlgebra.of A G g) = (gsp4SpinPolynomial q T₀ T₁ T₂).reflect 4) :
    D.dual.charpoly (q ^ 3 • MonoidAlgebra.of A G g) = gsp4DualSpinPolynomial q T₀ T₁ T₂ := by
  -- `g` as a unit of `A[G]`, whose inverse is `g⁻¹`.
  set u := Units.map (MonoidAlgebra.of A G) (toUnits g)
  have hu : (u : MonoidAlgebra A G) = MonoidAlgebra.of A G g := by simp [u]
  have hu_inv : (↑u⁻¹ : MonoidAlgebra A G) = MonoidAlgebra.of A G g⁻¹ := by simp [u]
  -- The antipode sends `q³ g` to `q³ g⁻¹`.
  have hdual : D.dual.charpoly (q ^ 3 • MonoidAlgebra.of A G g) =
      D.charpoly (q ^ 3 • MonoidAlgebra.of A G g⁻¹) := by
    simp [MonoidAlgebra.antipode_single]
  rw [hdual, ← hu_inv]
  exact D.charpoly_smul_inv_eq_gsp4DualSpinPolynomial u (hu ▸ h)

/-- **Geometric-Frobenius dual spin conversion.** If the characteristic polynomial of a
four-dimensional determinant `D` on `A[G]` at `g` is the monic spin polynomial with parameters
`q, T₀, T₁, T₂`, and `θ` is a character with `θ(g) = q³`, then the characteristic polynomial of
the twisted contragredient `D∨ ⊗ θ` at `g` is the dual spin polynomial. For `g` a geometric
Frobenius element and `θ = ε⁻³`, with `ε` the cyclotomic character, this is the characteristic
polynomial of `ρ∨ ⊗ ε⁻³` when `D = det ∘ ρ`. -/
theorem charpoly_twist_dual_eq_gsp4DualSpinPolynomial (θ : G →* Aˣ) (hθ : (θ g : A) = q ^ 3)
    (h : D.charpoly (MonoidAlgebra.of A G g) = (gsp4SpinPolynomial q T₀ T₁ T₂).reflect 4) :
    (D.dual.twist θ).charpoly (MonoidAlgebra.of A G g) = gsp4DualSpinPolynomial q T₀ T₁ T₂ := by
  rw [charpoly_twist, MonoidAlgebra.charTwist_of, hθ]
  exact D.charpoly_dual_smul_eq_gsp4DualSpinPolynomial g h

end Group

end Determinant

end TauCeti
