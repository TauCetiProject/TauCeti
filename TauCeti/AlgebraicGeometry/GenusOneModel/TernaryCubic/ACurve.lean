/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
public import TauCeti.AlgebraicGeometry.GenusOneModel.TernaryCubic.Basic
public import TauCeti.AlgebraicGeometry.GenusOneModel.TernaryCubic.Coeff

/-!
# The Weierstrass curve of the `a`-invariants of a ternary cubic

Artin, Rodriguez-Villegas and Tate attach to a ternary cubic

`U = a x³ + b y³ + c z³ + a₂ x²y + a₃ x²z + b₁ xy² + b₃ y²z + c₁ xz² + c₂ yz² + m xyz`

over a commutative ring a Weierstrass curve `aCurve U`, whose coefficients `a₁, a₂, a₃, a₄, a₆` are
integral polynomials of degrees `1, 2, 3, 4, 6` in the ten coefficients of `U`. When `U = 0` is a
smooth plane cubic over a field, this curve is its Jacobian, in every characteristic; that theorem
is not proved here. The invariants `c₄`, `c₆` and `Δ` of the cubic are those of `aCurve U`.

The `a`-invariants are not themselves invariants of the action of `𝒢₃ = Gₘ × GL₃` on ternary
cubics, but the curve changes only by a change of variables. For the substitution
`xᵢ ← xᵢ + t xⱼ` this is an explicit integral change of variables `[1; r, s, t']`, and scaling the
variables by `d₁, d₂, d₃` multiplies each `aᵢ` by `(d₁ d₂ d₃)ⁱ`. Over a field these generate the
action, so `g ∈ 𝒢₃` acts on `aCurve U` through a change of variables with scaling factor
`u = (det g)⁻¹`. On the cubic `y²z + a₁xyz + a₃yz² - x³ - a₂x²z - a₄xz² - a₆z³` of a Weierstrass
curve the construction returns that curve.

## Main definitions

* `TauCeti.GenusOneModel.TernaryCubic.aCurve`: the Weierstrass curve of the `a`-invariants.
* `TauCeti.GenusOneModel.TernaryCubic.ofWeierstrass`: the ternary cubic of a Weierstrass curve.

## Main results

* `TauCeti.GenusOneModel.TernaryCubic.exists_smul_aCurve_eq_linearSubstRep_transvection`: an
  elementary substitution changes `aCurve U` by a change of variables with `u = 1`, over every
  commutative ring.
* `TauCeti.GenusOneModel.TernaryCubic.exists_smul_aCurve_eq_rep`: over a field, `g ∈ 𝒢₃` changes
  `aCurve U` by a change of variables with `u = (det g)⁻¹`.
* `TauCeti.GenusOneModel.TernaryCubic.aCurve_ofWeierstrass`: `aCurve` recovers a Weierstrass curve
  from its ternary cubic.
* `TauCeti.GenusOneModel.TernaryCubic.aCurve_mapHomogeneousSubmodule`: base change.

## References

* M. Artin, F. Rodriguez-Villegas, J. Tate, *On the Jacobians of plane cubics*, Adv. Math. 198
  (2005), 366–382.
* J. E. Cremona, T. A. Fisher, M. Stoll, *Minimisation and reduction of 2-, 3- and 4-coverings
  of elliptic curves*, Algebra Number Theory 4 (2010), 763–820, Lemma 2.9.
* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, §§6–7.
-/

public section

open MvPolynomial Matrix MulOpposite

namespace TauCeti.GenusOneModel.TernaryCubic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **Weierstrass curve of the `a`-invariants** of a ternary cubic, given by the
Artin–Rodriguez-Villegas–Tate formulas. Its coefficients are integral polynomials in the
coefficients `(a, b, c, a₂, a₃, b₁, b₃, c₁, c₂, m)` of the cubic, so it is defined over every
commutative ring. -/
noncomputable def aCurve (U : homogeneousSubmodule (Fin 3) R 3) : WeierstrassCurve R :=
  let a := coeffEquiv R U 0
  let b := coeffEquiv R U 1
  let c := coeffEquiv R U 2
  let a₂ := coeffEquiv R U 3
  let a₃ := coeffEquiv R U 4
  let b₁ := coeffEquiv R U 5
  let b₃ := coeffEquiv R U 6
  let c₁ := coeffEquiv R U 7
  let c₂ := coeffEquiv R U 8
  let m := coeffEquiv R U 9
  { a₁ := m
    a₂ := -(a₂ * c₂ + a₃ * b₃ + b₁ * c₁)
    a₃ := 9 * a * b * c - (a * b₃ * c₂ + b * a₃ * c₁ + c * a₂ * b₁) -
      (a₂ * b₃ * c₁ + a₃ * b₁ * c₂)
    a₄ := -3 * (a * b * c₁ * c₂ + a * c * b₁ * b₃ + b * c * a₂ * a₃) +
      a * (b₁ * c₂ ^ 2 + b₃ ^ 2 * c₁) + b * (a₂ * c₁ ^ 2 + a₃ ^ 2 * c₂) +
      c * (a₂ ^ 2 * b₃ + a₃ * b₁ ^ 2) + a₂ * c₂ * a₃ * b₃ + b₁ * c₁ * a₂ * c₂ + a₃ * b₃ * b₁ * c₁
    a₆ := -27 * a ^ 2 * b ^ 2 * c ^ 2 +
      9 * a * b * c * (a * b₃ * c₂ + b * a₃ * c₁ + c * a₂ * b₁) +
      3 * a * b * c * (a₂ * b₃ * c₁ + a₃ * b₁ * c₂) -
      a ^ 2 * (b * c₂ ^ 3 + c * b₃ ^ 3) - b ^ 2 * (a * c₁ ^ 3 + c * a₃ ^ 3) -
      c ^ 2 * (a * b₁ ^ 3 + b * a₂ ^ 3) +
      a * b * c₁ * c₂ * (2 * a₂ * c₂ + 2 * b₁ * c₁ - a₃ * b₃) +
      a * c * b₁ * b₃ * (2 * a₃ * b₃ + 2 * b₁ * c₁ - a₂ * c₂) +
      b * c * a₂ * a₃ * (2 * a₂ * c₂ + 2 * a₃ * b₃ - b₁ * c₁) -
      a * (a₂ * b₃ ^ 2 * c₁ * c₂ + a₃ * b₁ * b₃ * c₂ ^ 2 + b₁ * b₃ ^ 2 * c₁ ^ 2 +
        b₁ ^ 2 * c₁ * c₂ ^ 2) -
      b * (a₂ * a₃ * b₃ * c₁ ^ 2 + a₂ * a₃ ^ 2 * c₂ ^ 2 + a₂ ^ 2 * c₁ ^ 2 * c₂ +
        a₃ ^ 2 * b₁ * c₁ * c₂) -
      c * (a₂ * a₃ * b₁ ^ 2 * c₂ + a₂ ^ 2 * a₃ * b₃ ^ 2 + a₂ ^ 2 * b₁ * b₃ * c₁ +
        a₃ ^ 2 * b₁ ^ 2 * b₃) -
      a₂ * a₃ * b₁ * b₃ * c₁ * c₂ +
      m * (a * b * (a₃ * c₂ ^ 2 + b₃ * c₁ ^ 2) + a * c * (a₂ * b₃ ^ 2 + b₁ ^ 2 * c₂) +
        b * c * (a₂ ^ 2 * c₁ + a₃ ^ 2 * b₁) + a * b₁ * b₃ * c₁ * c₂ + b * a₂ * a₃ * c₁ * c₂ +
        c * a₂ * a₃ * b₁ * b₃ - 3 * a * b * c * (a₂ * c₂ + a₃ * b₃ + b₁ * c₁)) -
      m ^ 2 * (a * b * c₁ * c₂ + a * c * b₁ * b₃ + b * c * a₂ * a₃) + m ^ 3 * a * b * c }

/-- The Artin–Rodriguez-Villegas–Tate formulas for the `a`-invariants of a ternary cubic. -/
theorem aCurve_def (U : homogeneousSubmodule (Fin 3) R 3) :
    aCurve U =
      let a := coeffEquiv R U 0
      let b := coeffEquiv R U 1
      let c := coeffEquiv R U 2
      let a₂ := coeffEquiv R U 3
      let a₃ := coeffEquiv R U 4
      let b₁ := coeffEquiv R U 5
      let b₃ := coeffEquiv R U 6
      let c₁ := coeffEquiv R U 7
      let c₂ := coeffEquiv R U 8
      let m := coeffEquiv R U 9
      { a₁ := m
        a₂ := -(a₂ * c₂ + a₃ * b₃ + b₁ * c₁)
        a₃ := 9 * a * b * c - (a * b₃ * c₂ + b * a₃ * c₁ + c * a₂ * b₁) -
          (a₂ * b₃ * c₁ + a₃ * b₁ * c₂)
        a₄ := -3 * (a * b * c₁ * c₂ + a * c * b₁ * b₃ + b * c * a₂ * a₃) +
          a * (b₁ * c₂ ^ 2 + b₃ ^ 2 * c₁) + b * (a₂ * c₁ ^ 2 + a₃ ^ 2 * c₂) +
          c * (a₂ ^ 2 * b₃ + a₃ * b₁ ^ 2) +
          a₂ * c₂ * a₃ * b₃ + b₁ * c₁ * a₂ * c₂ + a₃ * b₃ * b₁ * c₁
        a₆ := -27 * a ^ 2 * b ^ 2 * c ^ 2 +
          9 * a * b * c * (a * b₃ * c₂ + b * a₃ * c₁ + c * a₂ * b₁) +
          3 * a * b * c * (a₂ * b₃ * c₁ + a₃ * b₁ * c₂) -
          a ^ 2 * (b * c₂ ^ 3 + c * b₃ ^ 3) - b ^ 2 * (a * c₁ ^ 3 + c * a₃ ^ 3) -
          c ^ 2 * (a * b₁ ^ 3 + b * a₂ ^ 3) +
          a * b * c₁ * c₂ * (2 * a₂ * c₂ + 2 * b₁ * c₁ - a₃ * b₃) +
          a * c * b₁ * b₃ * (2 * a₃ * b₃ + 2 * b₁ * c₁ - a₂ * c₂) +
          b * c * a₂ * a₃ * (2 * a₂ * c₂ + 2 * a₃ * b₃ - b₁ * c₁) -
          a * (a₂ * b₃ ^ 2 * c₁ * c₂ + a₃ * b₁ * b₃ * c₂ ^ 2 + b₁ * b₃ ^ 2 * c₁ ^ 2 +
            b₁ ^ 2 * c₁ * c₂ ^ 2) -
          b * (a₂ * a₃ * b₃ * c₁ ^ 2 + a₂ * a₃ ^ 2 * c₂ ^ 2 + a₂ ^ 2 * c₁ ^ 2 * c₂ +
            a₃ ^ 2 * b₁ * c₁ * c₂) -
          c * (a₂ * a₃ * b₁ ^ 2 * c₂ + a₂ ^ 2 * a₃ * b₃ ^ 2 + a₂ ^ 2 * b₁ * b₃ * c₁ +
            a₃ ^ 2 * b₁ ^ 2 * b₃) -
          a₂ * a₃ * b₁ * b₃ * c₁ * c₂ +
          m * (a * b * (a₃ * c₂ ^ 2 + b₃ * c₁ ^ 2) + a * c * (a₂ * b₃ ^ 2 + b₁ ^ 2 * c₂) +
            b * c * (a₂ ^ 2 * c₁ + a₃ ^ 2 * b₁) + a * b₁ * b₃ * c₁ * c₂ + b * a₂ * a₃ * c₁ * c₂ +
            c * a₂ * a₃ * b₁ * b₃ - 3 * a * b * c * (a₂ * c₂ + a₃ * b₃ + b₁ * c₁)) -
          m ^ 2 * (a * b * c₁ * c₂ + a * c * b₁ * b₃ + b * c * a₂ * a₃) + m ^ 3 * a * b * c } :=
  (rfl)

/-- The cubic with coefficients `v` after the substitution `X i ← X i + t X j`. -/
private theorem coe_transvection (i j : Fin 3) (t : R) (v : Fin 10 → R) :
    (linearSubstRep (Fin 3) R 3 (op (transvection i j t)) ((coeffEquiv R).symm v) :
      MvPolynomial (Fin 3) R) =
      let X' : Fin 3 → MvPolynomial (Fin 3) R := fun k ↦ X k + if k = i then C t * X j else 0
      C (v 0) * X' 0 ^ 3 + C (v 1) * X' 1 ^ 3 + C (v 2) * X' 2 ^ 3 + C (v 3) * X' 0 ^ 2 * X' 1 +
        C (v 4) * X' 0 ^ 2 * X' 2 + C (v 5) * X' 0 * X' 1 ^ 2 + C (v 6) * X' 1 ^ 2 * X' 2 +
        C (v 7) * X' 0 * X' 2 ^ 2 + C (v 8) * X' 1 * X' 2 ^ 2 +
        C (v 9) * X' 0 * X' 1 * X' 2 := by
  have h (k : Fin 3) : ∑ l, C (transvection i j t k l) * (X l : MvPolynomial (Fin 3) R) =
      X k + if k = i then C t * X j else 0 := by
    simp only [transvection, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp [Matrix.one_apply, apply_ite C, ite_mul]
    · by_cases hk : k = i
      · subst hk; simp [Matrix.single_apply, apply_ite C, ite_mul]
      · simp [hk, Ne.symm hk]
  simp [coe_coeffEquiv_symm, linearSubst_X, h]

/-- If a substitution sends the coefficients `v` to `w`, a change of variables from the curve of `v`
to the curve of `w` is one to the curve of the substituted cubic. -/
private theorem exists_smul_aCurve_aux {M : Matrix (Fin 3) (Fin 3) R} {v : Fin 10 → R}
    (w : Fin 10 → R) (r s t : R)
    (hw : (linearSubstRep (Fin 3) R 3 (op M) ((coeffEquiv R).symm v) : MvPolynomial (Fin 3) R) =
      (coeffEquiv R).symm w)
    (hc : (⟨1, r, s, t⟩ : WeierstrassCurve.VariableChange R) • aCurve ((coeffEquiv R).symm v) =
      aCurve ((coeffEquiv R).symm w)) :
    ∃ C : WeierstrassCurve.VariableChange R, C.u = 1 ∧ C • aCurve ((coeffEquiv R).symm v) =
      aCurve (linearSubstRep (Fin 3) R 3 (op M) ((coeffEquiv R).symm v)) :=
  ⟨_, rfl, hc.trans (congrArg aCurve (Subtype.ext hw).symm)⟩

/-- The two substitutions `X 0 ← X 0 + t X j` with `j ≠ 0`. -/
private theorem exists_smul_aCurve_transvection_zero {j : Fin 3} (hj : 0 ≠ j) (t : R)
    (v : Fin 10 → R) :
    ∃ C : WeierstrassCurve.VariableChange R, C.u = 1 ∧ C • aCurve ((coeffEquiv R).symm v) =
      aCurve (linearSubstRep (Fin 3) R 3 (op (transvection 0 j t)) ((coeffEquiv R).symm v)) := by
  fin_cases j
  · exact absurd rfl hj
  · -- `X 0 ← X 0 + t X 1`
    exact exists_smul_aCurve_aux ![v 0, v 1 + v 5 * t + v 3 * t ^ 2 + v 0 * t ^ 3, v 2, v 3 +
      3 * v 0 * t, v 4, v 5 + 2 * v 3 * t + 3 * v 0 * t ^ 2, v 6 + v 9 * t + v 4 * t ^ 2, v 7, v 8
      + v 7 * t, v 9 + 2 * v 4 * t]
      (-v 0 * v 8 * t - v 3 * v 7 * t - 2 * v 0 * v 7 * t ^ 2) (v 4 * t)
      (3 * v 0 * v 5 * v 2 * t - 2 * v 0 * v 6 * v 7 * t - v 3 * v 4 * v 8 * t - v 3 ^ 2 * v 2 * t
        - v 4 * v 5 * v 7 * t - 2 * v 0 * v 4 * v 8 * t ^ 2 - v 0 * v 7 * v 9 * t ^ 2 -
        2 * v 3 * v 4 * v 7 * t ^ 2 - 4 * v 0 * v 4 * v 7 * t ^ 3)
      (by rw [coe_transvection, coe_coeffEquiv_symm]; simp [map_ofNat]; ring)
      (by ext <;> simp [aCurve, WeierstrassCurve.variableChange_def] <;> ring)
  · -- `X 0 ← X 0 + t X 2`
    exact exists_smul_aCurve_aux ![v 0, v 1, v 2 + v 7 * t + v 4 * t ^ 2 + v 0 * t ^ 3, v 3, v 4
      + 3 * v 0 * t, v 5, v 6 + v 5 * t, v 7 + 2 * v 4 * t + 3 * v 0 * t ^ 2, v 8 + v 9 * t +
      v 3 * t ^ 2, v 9 + 2 * v 3 * t]
      (-v 0 * v 6 * t - v 4 * v 5 * t - 2 * v 0 * v 5 * t ^ 2) (v 3 * t)
      (3 * v 0 * v 1 * v 7 * t - 2 * v 0 * v 5 * v 8 * t - v 3 * v 4 * v 6 * t -
        v 3 * v 5 * v 7 * t - v 4 ^ 2 * v 1 * t - 2 * v 0 * v 3 * v 6 * t ^ 2 -
        v 0 * v 5 * v 9 * t ^ 2 - 2 * v 3 * v 4 * v 5 * t ^ 2 - 4 * v 0 * v 3 * v 5 * t ^ 3)
      (by rw [coe_transvection, coe_coeffEquiv_symm]; simp [map_ofNat]; ring)
      (by ext <;> simp [aCurve, WeierstrassCurve.variableChange_def] <;> ring)

/-- The two substitutions `X 1 ← X 1 + t X j` with `j ≠ 1`. -/
private theorem exists_smul_aCurve_transvection_one {j : Fin 3} (hj : 1 ≠ j) (t : R)
    (v : Fin 10 → R) :
    ∃ C : WeierstrassCurve.VariableChange R, C.u = 1 ∧ C • aCurve ((coeffEquiv R).symm v) =
      aCurve (linearSubstRep (Fin 3) R 3 (op (transvection 1 j t)) ((coeffEquiv R).symm v)) := by
  fin_cases j
  · -- `X 1 ← X 1 + t X 0`
    exact exists_smul_aCurve_aux ![v 0 + v 3 * t + v 5 * t ^ 2 + v 1 * t ^ 3, v 1, v 2, v 3 +
      2 * v 5 * t + 3 * v 1 * t ^ 2, v 4 + v 9 * t + v 6 * t ^ 2, v 5 + 3 * v 1 * t, v 6, v 7 +
      v 8 * t, v 8, v 9 + 2 * v 6 * t]
      (-v 1 * v 7 * t - v 5 * v 8 * t - 2 * v 1 * v 8 * t ^ 2) (v 6 * t)
      (3 * v 3 * v 1 * v 2 * t - v 3 * v 6 * v 8 * t - 2 * v 4 * v 1 * v 8 * t -
        v 5 * v 6 * v 7 * t - v 5 ^ 2 * v 2 * t - 2 * v 1 * v 6 * v 7 * t ^ 2 -
        v 1 * v 8 * v 9 * t ^ 2 - 2 * v 5 * v 6 * v 8 * t ^ 2 - 4 * v 1 * v 6 * v 8 * t ^ 3)
      (by rw [coe_transvection, coe_coeffEquiv_symm]; simp [map_ofNat]; ring)
      (by ext <;> simp [aCurve, WeierstrassCurve.variableChange_def] <;> ring)
  · exact absurd rfl hj
  · -- `X 1 ← X 1 + t X 2`
    exact exists_smul_aCurve_aux ![v 0, v 1, v 2 + v 8 * t + v 6 * t ^ 2 + v 1 * t ^ 3, v 3, v 4
      + v 3 * t, v 5, v 6 + 3 * v 1 * t, v 7 + v 9 * t + v 5 * t ^ 2, v 8 + 2 * v 6 * t +
      3 * v 1 * t ^ 2, v 9 + 2 * v 5 * t]
      (-v 3 * v 6 * t - v 4 * v 1 * t - 2 * v 3 * v 1 * t ^ 2) (v 5 * t)
      (3 * v 0 * v 1 * v 8 * t - v 0 * v 6 ^ 2 * t - 2 * v 3 * v 1 * v 7 * t - v 3 * v 5 * v 8 * t
        - v 4 * v 5 * v 6 * t - v 3 * v 1 * v 9 * t ^ 2 - 2 * v 3 * v 5 * v 6 * t ^ 2 -
        2 * v 4 * v 1 * v 5 * t ^ 2 - 4 * v 3 * v 1 * v 5 * t ^ 3)
      (by rw [coe_transvection, coe_coeffEquiv_symm]; simp [map_ofNat]; ring)
      (by ext <;> simp [aCurve, WeierstrassCurve.variableChange_def] <;> ring)

/-- The two substitutions `X 2 ← X 2 + t X j` with `j ≠ 2`. -/
private theorem exists_smul_aCurve_transvection_two {j : Fin 3} (hj : 2 ≠ j) (t : R)
    (v : Fin 10 → R) :
    ∃ C : WeierstrassCurve.VariableChange R, C.u = 1 ∧ C • aCurve ((coeffEquiv R).symm v) =
      aCurve (linearSubstRep (Fin 3) R 3 (op (transvection 2 j t)) ((coeffEquiv R).symm v)) := by
  fin_cases j
  · -- `X 2 ← X 2 + t X 0`
    exact exists_smul_aCurve_aux ![v 0 + v 4 * t + v 7 * t ^ 2 + v 2 * t ^ 3, v 1, v 2, v 3 +
      v 9 * t + v 8 * t ^ 2, v 4 + 2 * v 7 * t + 3 * v 2 * t ^ 2, v 5 + v 6 * t, v 6, v 7 +
      3 * v 2 * t, v 8, v 9 + 2 * v 8 * t]
      (-v 5 * v 2 * t - v 6 * v 7 * t - 2 * v 6 * v 2 * t ^ 2) (v 8 * t)
      (-2 * v 3 * v 6 * v 2 * t + 3 * v 4 * v 1 * v 2 * t - v 4 * v 6 * v 8 * t -
        v 1 * v 7 ^ 2 * t - v 5 * v 7 * v 8 * t - 2 * v 5 * v 2 * v 8 * t ^ 2 -
        v 6 * v 2 * v 9 * t ^ 2 - 2 * v 6 * v 7 * v 8 * t ^ 2 - 4 * v 6 * v 2 * v 8 * t ^ 3)
      (by rw [coe_transvection, coe_coeffEquiv_symm]; simp [map_ofNat]; ring)
      (by ext <;> simp [aCurve, WeierstrassCurve.variableChange_def] <;> ring)
  · -- `X 2 ← X 2 + t X 1`
    exact exists_smul_aCurve_aux ![v 0, v 1 + v 6 * t + v 8 * t ^ 2 + v 2 * t ^ 3, v 2, v 3 +
      v 4 * t, v 4, v 5 + v 9 * t + v 7 * t ^ 2, v 6 + 2 * v 8 * t + 3 * v 2 * t ^ 2, v 7, v 8 +
      3 * v 2 * t, v 9 + 2 * v 7 * t]
      (-v 3 * v 2 * t - v 4 * v 8 * t - 2 * v 4 * v 2 * t ^ 2) (v 7 * t)
      (3 * v 0 * v 6 * v 2 * t - v 0 * v 8 ^ 2 * t - v 3 * v 7 * v 8 * t - 2 * v 4 * v 5 * v 2 * t
        - v 4 * v 6 * v 7 * t - 2 * v 3 * v 2 * v 7 * t ^ 2 - v 4 * v 2 * v 9 * t ^ 2 -
        2 * v 4 * v 7 * v 8 * t ^ 2 - 4 * v 4 * v 2 * v 7 * t ^ 3)
      (by rw [coe_transvection, coe_coeffEquiv_symm]; simp [map_ofNat]; ring)
      (by ext <;> simp [aCurve, WeierstrassCurve.variableChange_def] <;> ring)
  · exact absurd rfl hj

/-- **Elementary substitutions.** Over every commutative ring, the substitution
`xᵢ ← xᵢ + t xⱼ` with `i ≠ j` changes the curve of the `a`-invariants by a change of variables with
scaling factor `u = 1`. -/
theorem exists_smul_aCurve_eq_linearSubstRep_transvection {i j : Fin 3} (hij : i ≠ j) (t : R)
    (U : homogeneousSubmodule (Fin 3) R 3) :
    ∃ C : WeierstrassCurve.VariableChange R, C.u = 1 ∧
      C • aCurve U = aCurve (linearSubstRep (Fin 3) R 3 (op (transvection i j t)) U) := by
  obtain ⟨v, rfl⟩ := (coeffEquiv R).symm.surjective U
  fin_cases i
  · exact exists_smul_aCurve_transvection_zero hij t v
  · exact exists_smul_aCurve_transvection_one hij t v
  · exact exists_smul_aCurve_transvection_two hij t v

/-- The `a`-invariants `a₁, a₂, a₃, a₄, a₆` are homogeneous of degrees `1, 2, 3, 4, 6` in the
coefficients of the cubic. -/
theorem aCurve_smul (r : R) (U : homogeneousSubmodule (Fin 3) R 3) :
    aCurve (r • U) = ⟨r * (aCurve U).a₁, r ^ 2 * (aCurve U).a₂, r ^ 3 * (aCurve U).a₃,
      r ^ 4 * (aCurve U).a₄, r ^ 6 * (aCurve U).a₆⟩ := by
  ext <;> simp [aCurve] <;> ring

/-- Scaling the variables by `d` multiplies each `aᵢ` by `(d₀ d₁ d₂)ⁱ`. -/
theorem aCurve_linearSubstRep_diagonal (d : Fin 3 → R) (U : homogeneousSubmodule (Fin 3) R 3) :
    aCurve (linearSubstRep (Fin 3) R 3 (op (diagonal d)) U) =
      ⟨(∏ i, d i) * (aCurve U).a₁, (∏ i, d i) ^ 2 * (aCurve U).a₂, (∏ i, d i) ^ 3 * (aCurve U).a₃,
        (∏ i, d i) ^ 4 * (aCurve U).a₄, (∏ i, d i) ^ 6 * (aCurve U).a₆⟩ := by
  obtain ⟨v, rfl⟩ := (coeffEquiv R).symm.surjective U
  have h : linearSubstRep (Fin 3) R 3 (op (diagonal d)) ((coeffEquiv R).symm v) =
      (coeffEquiv R).symm ![d 0 ^ 3 * v 0, d 1 ^ 3 * v 1, d 2 ^ 3 * v 2, d 0 ^ 2 * d 1 * v 3,
        d 0 ^ 2 * d 2 * v 4, d 0 * d 1 ^ 2 * v 5, d 1 ^ 2 * d 2 * v 6, d 0 * d 2 ^ 2 * v 7,
        d 1 * d 2 ^ 2 * v 8, d 0 * d 1 * d 2 * v 9] := by
    ext1
    simp [coe_coeffEquiv_symm, linearSubst_X, Matrix.diagonal_apply, apply_ite C, ite_mul]
    ring
  rw [h]
  ext <;> simp [aCurve, Fin.prod_univ_three] <;> ring

/-- The curve of the `a`-invariants commutes with base change along a ring homomorphism. -/
@[simp]
theorem aCurve_mapHomogeneousSubmodule (φ : R →+* S) (U : homogeneousSubmodule (Fin 3) R 3) :
    aCurve (mapHomogeneousSubmodule φ 3 U) = (aCurve U).map φ := by
  ext <;> simp [aCurve, map_ofNat]

/-- Over a field, an invertible linear change of variables `M` changes the curve of the
`a`-invariants by a change of variables with scaling factor `u = (det M)⁻¹`. -/
theorem exists_smul_aCurve_eq_linearSubstRep {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) (U : homogeneousSubmodule (Fin 3) K 3) :
    ∃ C : WeierstrassCurve.VariableChange K, ((C.u⁻¹ : Kˣ) : K) = M.det ∧
      C • aCurve U = aCurve (linearSubstRep (Fin 3) K 3 (op M) U) := by
  refine diagonal_transvection_induction_of_det_ne_zero (fun M ↦ ∀ U,
    ∃ C : WeierstrassCurve.VariableChange K, ((C.u⁻¹ : Kˣ) : K) = M.det ∧
      C • aCurve U = aCurve (linearSubstRep (Fin 3) K 3 (op M) U)) M hM
    (fun d hd U ↦ ?_) (fun t U ↦ ?_) (fun M N _ _ ihM ihN U ↦ ?_) U
  · rw [det_diagonal] at hd ⊢
    refine ⟨⟨(Units.mk0 _ hd)⁻¹, 0, 0, 0⟩, by simp, ?_⟩
    rw [aCurve_linearSubstRep_diagonal]
    ext <;> simp [WeierstrassCurve.variableChange_def]
  · obtain ⟨C, hC, h⟩ := exists_smul_aCurve_eq_linearSubstRep_transvection t.hij t.c U
    exact ⟨C, by simp [hC], h⟩
  · obtain ⟨C, hC, h⟩ := ihM U
    obtain ⟨C', hC', h'⟩ := ihN (linearSubstRep (Fin 3) K 3 (op M) U)
    refine ⟨C' * C, ?_, ?_⟩
    · simp [WeierstrassCurve.VariableChange.mul_def, hC, hC']
    · rw [mul_smul, h, h', op_mul, map_mul, mul_apply_eq_comp]

/-- Over a field, `g ∈ 𝒢₃` changes the curve of the `a`-invariants by a change of variables with
scaling factor `u = (det g)⁻¹`. -/
theorem exists_smul_aCurve_eq_rep {K : Type*} [Field K] (g : Kˣ × GL (Fin 3) K)
    (U : homogeneousSubmodule (Fin 3) K 3) :
    ∃ C : WeierstrassCurve.VariableChange K, C.u = (det K g)⁻¹ ∧
      C • aCurve U = aCurve (rep K g U) := by
  obtain ⟨C, hC, h⟩ := exists_smul_aCurve_eq_linearSubstRep
    (M := (g.2 : Matrix (Fin 3) (Fin 3) K)ᵀ)
    (by simpa using (GeneralLinearGroup.det g.2).ne_zero) U
  refine ⟨⟨g.1⁻¹, 0, 0, 0⟩ * C, ?_, ?_⟩
  · rw [← _root_.inv_inj, inv_inv]
    ext
    simp [WeierstrassCurve.VariableChange.mul_def, hC, mul_comm]
  · rw [mul_smul, h, rep_eq_smul_linearSubstRep, aCurve_smul]
    ext <;> simp [WeierstrassCurve.variableChange_def]

/-- The **ternary cubic of a Weierstrass curve**,
`y²z + a₁xyz + a₃yz² - x³ - a₂x²z - a₄xz² - a₆z³`: Mathlib's Weierstrass polynomial in projective
coordinates, Fisher's map `π₃` from Weierstrass equations to genus-one models of degree three. -/
noncomputable def ofWeierstrass (E : WeierstrassCurve R) : homogeneousSubmodule (Fin 3) R 3 :=
  ⟨E.toProjective.polynomial,
    (mem_homogeneousSubmodule 3 _).mpr E.toProjective.isHomogeneous_polynomial⟩

@[simp]
theorem coe_ofWeierstrass (E : WeierstrassCurve R) :
    (ofWeierstrass E : MvPolynomial (Fin 3) R) = E.toProjective.polynomial :=
  (rfl)

/-- The ten coefficients of the ternary cubic of a Weierstrass curve. -/
theorem coeffEquiv_ofWeierstrass (E : WeierstrassCurve R) :
    coeffEquiv R (ofWeierstrass E) = ![-1, 0, -E.a₆, 0, -E.a₂, 0, 1, -E.a₄, E.a₃, E.a₁] := by
  rw [← LinearEquiv.eq_symm_apply]
  ext1
  simp [coe_coeffEquiv_symm, WeierstrassCurve.Projective.polynomial]
  ring

/-- The curve of the `a`-invariants of the ternary cubic of a Weierstrass curve is that curve. -/
@[simp]
theorem aCurve_ofWeierstrass (E : WeierstrassCurve R) : aCurve (ofWeierstrass E) = E := by
  ext <;> simp [aCurve, coeffEquiv_ofWeierstrass]

end TauCeti.GenusOneModel.TernaryCubic
