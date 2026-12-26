/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The Weierstrass curve of a relation in pole order six

Let `z`, `x` and `y` be elements of a commutative ring, thought of as the coefficients of
sections of weights one, two and three of a line bundle in a common frame: in the classical case,
`z = 1` and `x`, `y` are functions with poles of orders two and three at a point `O` of a curve.
The six products of weight six are `z⁶, xz⁴, yz³, x²z², xyz, x³`
(`TauCeti.AlgebraicGeometry.weierstrassWeightedMonomials`). Suppose that

`y² = c₀ z⁶ + c₁ x z⁴ + c₂ y z³ + c₃ x² z² + c₄ x y z + c₅ x³`.

Multiplying by `c₅² z³` and putting `X = c₅ x z`, `Y = c₅ y` and `Z = z³` turns this relation
into the homogeneous Weierstrass equation

`Y² Z + a₁ X Y Z + a₃ Y Z² = X³ + a₂ X² Z + a₄ X Z² + a₆ Z³`

of the curve `TauCeti.AlgebraicGeometry.weierstrassCurveOfPoleRelation c`, whose coefficients are
`a₁ = -c₄`, `a₂ = c₃`, `a₃ = -c₅ c₂`, `a₄ = c₅ c₁` and `a₆ = c₅² c₀`
(`TauCeti.AlgebraicGeometry.weierstrassCurveOfPoleRelation_toProjective_equation`). For `z = 1`
this is the affine equation at `(c₅ x, c₅ y)`
(`TauCeti.AlgebraicGeometry.weierstrassCurveOfPoleRelation_toAffine_equation`). No hypothesis on
`c₅` is needed for the equation; when `c₅` is a unit the rescaling is invertible.

The six monomials are linearly independent over a field `k` in a local `k`-algebra when `z` is a
non-zero-divisor in the maximal ideal and `x` and `y` are units
(`TauCeti.AlgebraicGeometry.linearIndependent_weierstrassWeightedMonomials_of_isLocalRing`): at a
zero of `z` where `x` and `y` do not vanish, reading the monomials in increasing powers of `z`
kills the coefficients one at a time.

This algebra is shared by the function-field construction of Weierstrass coordinates
(`TauCeti.Place.exists_isWeierstrassCoordinates_of_genus_eq_one`) and the construction over an
arbitrary scheme from sections of a line bundle
(`TauCeti.AlgebraicGeometry.sectionEquation_weierstrassPoleCoordinates`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.5–2.2.6.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Proposition III.3.1.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry

section Monomials

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The coefficients `z⁶, xz⁴, yz³, x²z², xyz, x³` of the six weight-six monomials in elements
`z`, `x`, `y` of weights one, two and three. -/
def weierstrassWeightedMonomials (z x y : A) : Fin 6 → A :=
  ![z ^ 6, x * z ^ 4, y * z ^ 3, x ^ 2 * z ^ 2, x * y * z, x ^ 3]

variable (z x y : A)

/-- The first weight-six monomial is `z⁶`. -/
@[simp]
theorem weierstrassWeightedMonomials_zero : weierstrassWeightedMonomials z x y 0 = z ^ 6 :=
  (rfl)

/-- The second weight-six monomial is `x z⁴`. -/
@[simp]
theorem weierstrassWeightedMonomials_one : weierstrassWeightedMonomials z x y 1 = x * z ^ 4 :=
  (rfl)

/-- The third weight-six monomial is `y z³`. -/
@[simp]
theorem weierstrassWeightedMonomials_two : weierstrassWeightedMonomials z x y 2 = y * z ^ 3 :=
  (rfl)

/-- The fourth weight-six monomial is `x² z²`. -/
@[simp]
theorem weierstrassWeightedMonomials_three :
    weierstrassWeightedMonomials z x y 3 = x ^ 2 * z ^ 2 :=
  (rfl)

/-- The fifth weight-six monomial is `x y z`. -/
@[simp]
theorem weierstrassWeightedMonomials_four : weierstrassWeightedMonomials z x y 4 = x * y * z :=
  (rfl)

/-- The last weight-six monomial is `x³`. -/
@[simp]
theorem weierstrassWeightedMonomials_five : weierstrassWeightedMonomials z x y 5 = x ^ 3 :=
  (rfl)

/-- For `z = 1` the weight-six monomials are `1, x, y, x², xy, x³`. -/
theorem weierstrassWeightedMonomials_one_left :
    weierstrassWeightedMonomials 1 x y = ![1, x, y, x ^ 2, x * y, x ^ 3] := by
  ext i
  fin_cases i <;> simp

/-- For `z = 0` only the monomial `x³` contributes to a combination of the weight-six monomials. -/
theorem sum_mul_weierstrassWeightedMonomials_zero_left (c : Fin 6 → A) :
    ∑ i, c i * weierstrassWeightedMonomials 0 x y i = c 5 * x ^ 3 := by
  simp [Fin.sum_univ_six]

/-- Ring homomorphisms commute with the weight-six monomials. -/
@[simp]
theorem map_weierstrassWeightedMonomials (f : A →+* B) (i : Fin 6) :
    f (weierstrassWeightedMonomials z x y i) =
      weierstrassWeightedMonomials (f z) (f x) (f y) i := by
  fin_cases i <;> simp

end Monomials

section Curve

variable {R A : Type*} [CommRing R] [CommRing A]

/-- The Weierstrass curve of a relation `y² = Σ cᵢ mᵢ` among the weight-six monomials `mᵢ`:
scaling the two affine coordinates by the coefficient `c₅` of `x³` makes the leading terms
monic, with coefficients `a₁ = -c₄`, `a₂ = c₃`, `a₃ = -c₅ c₂`, `a₄ = c₅ c₁` and `a₆ = c₅² c₀`. -/
def weierstrassCurveOfPoleRelation (c : Fin 6 → R) : WeierstrassCurve R :=
  ⟨-c 4, c 3, -(c 5 * c 2), c 5 * c 1, c 5 ^ 2 * c 0⟩

variable (c : Fin 6 → R)

/-- The coefficient `a₁` of the curve of a pole relation is `-c₄`. -/
@[simp]
theorem weierstrassCurveOfPoleRelation_a₁ : (weierstrassCurveOfPoleRelation c).a₁ = -c 4 :=
  (rfl)

/-- The coefficient `a₂` of the curve of a pole relation is `c₃`. -/
@[simp]
theorem weierstrassCurveOfPoleRelation_a₂ : (weierstrassCurveOfPoleRelation c).a₂ = c 3 :=
  (rfl)

/-- The coefficient `a₃` of the curve of a pole relation is `-c₅ c₂`. -/
@[simp]
theorem weierstrassCurveOfPoleRelation_a₃ :
    (weierstrassCurveOfPoleRelation c).a₃ = -(c 5 * c 2) :=
  (rfl)

/-- The coefficient `a₄` of the curve of a pole relation is `c₅ c₁`. -/
@[simp]
theorem weierstrassCurveOfPoleRelation_a₄ : (weierstrassCurveOfPoleRelation c).a₄ = c 5 * c 1 :=
  (rfl)

/-- The coefficient `a₆` of the curve of a pole relation is `c₅² c₀`. -/
@[simp]
theorem weierstrassCurveOfPoleRelation_a₆ :
    (weierstrassCurveOfPoleRelation c).a₆ = c 5 ^ 2 * c 0 :=
  (rfl)

/-- Applying a ring homomorphism to the coefficients of a pole relation applies it to the
coefficients of its curve, so the curve of a pole relation commutes with base change. -/
@[simp]
theorem map_weierstrassCurveOfPoleRelation (φ : R →+* A) :
    (weierstrassCurveOfPoleRelation c).map φ = weierstrassCurveOfPoleRelation (φ ∘ c) := by
  ext <;> simp

/-- **A relation in pole order six gives a Weierstrass equation.** If
`y² = Σ φ(cᵢ) mᵢ(z, x, y)` in a `R`-algebra `A`, then `(c₅ x z : c₅ y : z³)` satisfies the
homogeneous equation of `weierstrassCurveOfPoleRelation c` over `A`. -/
theorem weierstrassCurveOfPoleRelation_toProjective_equation (φ : R →+* A) (z x y : A)
    (h : y ^ 2 = ∑ i, φ (c i) * weierstrassWeightedMonomials z x y i) :
    ((weierstrassCurveOfPoleRelation c).map φ).toProjective.Equation
      ![φ (c 5) * x * z, φ (c 5) * y, z ^ 3] := by
  rw [map_weierstrassCurveOfPoleRelation, WeierstrassCurve.Projective.equation_iff]
  simp only [Fin.sum_univ_six, weierstrassWeightedMonomials_zero, weierstrassWeightedMonomials_one,
    weierstrassWeightedMonomials_two, weierstrassWeightedMonomials_three,
    weierstrassWeightedMonomials_four, weierstrassWeightedMonomials_five] at h
  simp only [weierstrassCurveOfPoleRelation_a₁, weierstrassCurveOfPoleRelation_a₂,
    weierstrassCurveOfPoleRelation_a₃, weierstrassCurveOfPoleRelation_a₄,
    weierstrassCurveOfPoleRelation_a₆, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination φ (c 5) ^ 2 * z ^ 3 * h

/-- **A relation in pole order six gives an affine Weierstrass equation.** If
`y² = Σ φ(cᵢ) mᵢ(1, x, y)`, that is `y² = φ(c₀) + φ(c₁) x + φ(c₂) y + φ(c₃) x² + φ(c₄) x y +
φ(c₅) x³`, then `(c₅ x, c₅ y)` satisfies the affine equation of
`weierstrassCurveOfPoleRelation c` over `A`. -/
theorem weierstrassCurveOfPoleRelation_toAffine_equation (φ : R →+* A) (x y : A)
    (h : y ^ 2 = ∑ i, φ (c i) * weierstrassWeightedMonomials 1 x y i) :
    ((weierstrassCurveOfPoleRelation c).map φ).toAffine.Equation (φ (c 5) * x) (φ (c 5) * y) := by
  have hP := weierstrassCurveOfPoleRelation_toProjective_equation c φ 1 x y h
  rwa [mul_one, one_pow, WeierstrassCurve.Projective.equation_some] at hP

end Curve

section LocalRing

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]

/-- In a local ring over a field, a non-zero-divisor `z` in the maximal ideal and two units `x`
and `y` give linearly independent weight-six monomials. -/
theorem linearIndependent_weierstrassWeightedMonomials_of_isLocalRing
    {z x y : A} (hz : z ∈ nonZeroDivisors A) (hm : z ∈ IsLocalRing.maximalIdeal A)
    (hx : IsUnit x) (hy : IsUnit y) : LinearIndependent k (weierstrassWeightedMonomials z x y) := by
  -- One step of the descent: in `a u + z v = 0` with `u` a unit, the scalar `a` vanishes modulo
  -- the maximal ideal, hence `a = 0`, and then `v = 0` since `z` is a non-zero-divisor.
  have step (a : k) (u v : A) (hu : IsUnit u) (h : algebraMap k A a * u + z * v = 0) :
      a = 0 ∧ v = 0 := by
    let φ := (IsLocalRing.residue A).comp (algebraMap k A)
    have h' : φ a * IsLocalRing.residue A u = 0 := by
      simpa [φ, (IsLocalRing.residue_eq_zero_iff z).mpr hm] using congrArg (IsLocalRing.residue A) h
    have ha : a = 0 := (map_eq_zero φ).mp ((mul_eq_zero.mp h').resolve_right
      (hu.map (IsLocalRing.residue A)).ne_zero)
    rw [ha, map_zero, zero_mul, zero_add] at h
    exact ⟨ha, (mul_left_mem_nonZeroDivisors_eq_zero_iff hz).mp h⟩
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  let a := (algebraMap k A) ∘ r
  let v₄ := a 1 * x + z * (a 0 * z)
  let v₃ := a 2 * y + z * v₄
  let v₂ := a 3 * x ^ 2 + z * v₃
  let v₁ := a 4 * (x * y) + z * v₂
  have h₅ : a 5 * x ^ 3 + z * v₁ = 0 := by
    simp only [Fin.sum_univ_six, weierstrassWeightedMonomials_zero,
      weierstrassWeightedMonomials_one, weierstrassWeightedMonomials_two,
      weierstrassWeightedMonomials_three, weierstrassWeightedMonomials_four,
      weierstrassWeightedMonomials_five, Algebra.smul_def] at hr
    dsimp only [v₁, v₂, v₃, v₄, a, Function.comp_apply]
    linear_combination hr
  obtain ⟨h5, h₄⟩ := step (r 5) _ _ (hx.pow 3) h₅
  obtain ⟨h4, h₃⟩ := step (r 4) _ _ (hx.mul hy) h₄
  obtain ⟨h3, h₂⟩ := step (r 3) _ _ (hx.pow 2) h₃
  obtain ⟨h2, h₁⟩ := step (r 2) _ _ hy h₂
  obtain ⟨h1, h₀⟩ := step (r 1) _ _ hx h₁
  have h0 := (map_eq_zero (algebraMap k A)).mp
    ((mul_right_mem_nonZeroDivisors_eq_zero_iff hz).mp h₀)
  fin_cases i <;> assumption

end LocalRing

end TauCeti.AlgebraicGeometry
