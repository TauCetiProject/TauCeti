/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic

/-!
# The singular points of a Weierstrass model

A Weierstrass model has at most one singular point. This file introduces the predicate for it and
proves that uniqueness, over any reduced commutative ring.

Singularity is taken to be the Jacobian criterion: the equation and both of its formal partial
derivatives vanish. That is what makes sense over an arbitrary commutative ring, and over a field
it is Mathlib's condition, whose `Nonsingular` carries the note that it "is only mathematically
accurate for fields".

Over a general commutative ring uniqueness is not available, but the cube of the difference of the
`x`-coordinates and the fourth power of the difference of the `y`-coordinates vanish, so the two
points differ by a nilpotent in each coordinate; reducedness is exactly what turns that into
equality. The statements here hold in any characteristic, including two and three, except
`exists_isSingular_of_Δ_eq_zero_of_two_ne_zero_of_three_ne_zero`, which assumes that `2` and `3` are
invertible instead of assuming that the field is perfect.

## Main definitions

* `WeierstrassCurve.Affine.IsSingular`: the equation and both formal partials vanish at a point.

## Main results

* `WeierstrassCurve.Affine.isSingular_iff'` and `WeierstrassCurve.Affine.isSingular_iff`: the
  coefficient-level restatements, the second as the two equalities `Nonsingular` negates.
* `WeierstrassCurve.Affine.isSingular_zero`: singularity at the origin is `a₃ = a₄ = a₆ = 0`.
* `WeierstrassCurve.Affine.equation_iff_of_isSingular`: the equation expanded at a singular point
  `(x₁, y₁)` has no constant or linear terms.
* `WeierstrassCurve.Affine.sub_eq_of_isSingular`: in a domain, a solution with
  `y - y₀ = z (x - x₀)` and `x ≠ x₀` satisfies `x - x₀ = z² + a₁ z - (3x₀ + a₂)`.
* `WeierstrassCurve.Affine.equation_iff_of_isSingular_zero`: so the equation of a model singular at
  the origin is `y² + a₁ x y = x³ + a₂ x²`.
* `WeierstrassCurve.Affine.equation_iff_mul_eq_cube_of_isSingular` and
  `WeierstrassCurve.Affine.equation_iff_sq_eq_cube_of_isSingular`: factor the equation along the
  tangents at a singular point, with a square when the tangent quadratic has a double root.
* `WeierstrassCurve.Affine.c₄_eq_b₂_sq_of_isSingular_zero`: at such a model, `c₄ = b₂²`.
* `WeierstrassCurve.Affine.c₄_eq_of_isSingular`: at any singular point with tangent slope `α`,
  `c₄ = (2 α + a₁) ^ 4`.
* `WeierstrassCurve.Affine.variableChange_eq_of_isSingular`: the change of variables `⟨1, x, α, y⟩`
  brings the model to `y² + (a₁ + 2 α) x y = x³`.
* `WeierstrassCurve.Affine.isSingular_iff_variableChange`: singularity at a point is singularity at
  the origin of the model translated there.
* `WeierstrassCurve.Affine.isSingular_iff_equation_and_not_nonsingular`: the comparison with
  Mathlib's `Nonsingular`.
* `WeierstrassCurve.Affine.IsSingular.map`, `map_isSingular`, `IsSingular.baseChange` and
  `baseChange_isSingular`: singularity is carried along a coefficient map or a base change, and
  reflected by an injective one.
* `WeierstrassCurve.Affine.IsSingular.evalEval_polynomialX_mem_ker` and
  `IsSingular.evalEval_polynomialY_mem_ker`: at a point which a ring homomorphism maps to a singular
  point, both partial values lie in its kernel.
* `WeierstrassCurve.Affine.IsSingular.evalEval_polynomialX_mem_maximalIdeal` and
  `IsSingular.evalEval_polynomialY_mem_maximalIdeal`: over a local ring, at a solution reducing to
  a singular point both partial values lie in the maximal ideal.
* `WeierstrassCurve.Δ_mem_sq_of_a₆_eq_zero`: if `a₆ = 0` and `a₃`, `a₄` lie in an ideal `I`,
  then `Δ ∈ I²`.
* `WeierstrassCurve.Affine.Δ_mem_sq_of_equation`: at a solution `(x, y)` whose two partial
  values lie in `I`, `Δ ∈ I²`; for `I = 0` this is `IsSingular.Δ_eq_zero`.
* `WeierstrassCurve.exists_notMem_mul_Δ_mem_sq_of_c₄_mem`: if a prime ideal `p` contains `c₄` and
  `Δ`, some multiple `s Δ` with `s ∉ p` lies in `p²`.
* `WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero`: over any field, a model
  with `Δ = 0` and `c₄ ≠ 0` has a rational singular point.
* `WeierstrassCurve.Affine.evalEval_notMem_sq_of_Δ_notMem_sq`: at a singular point `(x, y)` of the
  reduction modulo `I`, the value of the Weierstrass polynomial at `(x, y)` does not lie in `I²` if
  `I²` does not contain the discriminant.
* `WeierstrassCurve.Affine.exists_isSingular_of_Δ_notMem_sq`: if a maximal ideal `p` contains the
  discriminant but `p²` does not, the reduction modulo `p` has a rational singular point.
* `WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero`: over a perfect field, vanishing of the
  discriminant produces a rational singular point. If `2` and `3` are invertible, perfectness is not
  needed (`WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero_of_two_ne_zero_of_three_ne_zero`).
* `WeierstrassCurve.Affine.Δ_eq_zero_iff_exists_isSingular`: the resulting characterization of
  singular Weierstrass models over a perfect field.
* `WeierstrassCurve.Affine.exists_isSingular_and_tangent_root_of_Δ_eq_zero`: over an algebraically
  closed field, vanishing of the discriminant produces a singular point together with a root of
  its tangent quadratic.
* `WeierstrassCurve.Affine.pow_sub_eq_zero_of_isSingular_of_isSingular`: two singular points
  satisfy `(x₂ - x₁) ^ 3 = 0` and `(y₂ - y₁) ^ 4 = 0`.
* `WeierstrassCurve.Affine.isNilpotent_sub_of_isSingular_of_isSingular`: so each coordinate
  difference is nilpotent.
* `WeierstrassCurve.Affine.subsingleton_singular`: over a reduced ring they coincide, so a
  Weierstrass model has at most one singular point.
* `WeierstrassCurve.Affine.nonsingular_of_isSingular_zero` and
  `WeierstrassCurve.Affine.ne_zero_of_isSingular_zero`: on a model singular at the origin, the
  solutions with `x ≠ 0` are exactly the nonsingular points.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.
-/

public section

namespace WeierstrassCurve.Affine

open Polynomial

variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x₁ y₁ x₂ y₂ : R}

/-- **A point of a Weierstrass model where the equation and both formal partial derivatives
vanish** — the Jacobian criterion for singularity, which makes sense over any commutative ring.

Over a field this is `W.Equation x y ∧ ¬ W.Nonsingular x y`, recorded as
`isSingular_iff_equation_and_not_nonsingular`. It is stated separately because Mathlib's
`Nonsingular` carries the note that it "is only mathematically accurate for fields", so over a
general ring the three vanishing conditions are what one can actually say. -/
def IsSingular (W : WeierstrassCurve.Affine R) (x y : R) : Prop :=
  W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧ W.polynomialY.evalEval x y = 0

/-- **The coefficient-level form of the Jacobian criterion.** -/
theorem isSingular_iff' (W : WeierstrassCurve.Affine R) (x y : R) : W.IsSingular x y ↔
    W.Equation x y ∧ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  rw [IsSingular, evalEval_polynomialX, evalEval_polynomialY]

private theorem isSingular_of_twoTorsionPolynomial_eq_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0) (x : F)
    (hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0)
    (hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0) :
    W.IsSingular x (-(W.a₁ * x + W.a₃) / 2) := by
  rw [isSingular_iff', equation_iff']
  simp only [b₂, b₄, b₆] at hD hD'
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h2]
    linear_combination -hD
  · have h4 : (4 : F) ≠ 0 := by
      have h4' : (4 : F) = 2 * 2 := by norm_num
      rw [h4']
      exact mul_ne_zero h2 h2
    apply (mul_eq_zero.mp ?_).resolve_left h4
    calc
      4 * (W.a₁ * (-(W.a₁ * x + W.a₃) / 2) -
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) =
          -(12 * x ^ 2 + 2 * (W.a₁ ^ 2 + 4 * W.a₂) * x +
            2 * (2 * W.a₄ + W.a₁ * W.a₃)) := by
        field_simp [h2]
        ring
      _ = 0 := by rw [hD']; simp
  · field_simp [h2]
    ring

/-- **The Jacobian criterion as two equalities**, the form `Nonsingular` negates. -/
theorem isSingular_iff (W : WeierstrassCurve.Affine R) (x y : R) : W.IsSingular x y ↔
    W.Equation x y ∧ W.a₁ * y = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∧ y = -y - W.a₁ * x - W.a₃ := by
  rw [isSingular_iff', sub_eq_zero, ← sub_eq_zero (a := y)]
  congr! 3
  ring1

/-- **A Weierstrass model is singular at the origin exactly when `a₃`, `a₄` and `a₆` vanish**, so
its equation reads `y (y + a₁x) = x² (x + a₂)`. -/
@[simp]
theorem isSingular_zero (W : WeierstrassCurve.Affine R) :
    W.IsSingular 0 0 ↔ W.a₆ = 0 ∧ W.a₄ = 0 ∧ W.a₃ = 0 := by
  rw [IsSingular, equation_zero, evalEval_polynomialX_zero, evalEval_polynomialY_zero, neg_eq_zero]

/-- **The equation expanded at a singular point**: at a singular point `(x₁, y₁)` the constant
and linear terms of the equation vanish, so it reads
`(y - y₁)² + a₁ (x - x₁) (y - y₁) = (x - x₁)³ + (3 x₁ + a₂) (x - x₁)²`. -/
theorem equation_iff_of_isSingular (h : W.IsSingular x₁ y₁) (x y : R) :
    W.Equation x y ↔ (y - y₁) ^ 2 + W.a₁ * (x - x₁) * (y - y₁) =
      (x - x₁) ^ 3 + (3 * x₁ + W.a₂) * (x - x₁) ^ 2 := by
  obtain ⟨hE, hX, hY⟩ := (isSingular_iff' _ _ _).mp h
  rw [equation_iff] at hE ⊢
  constructor <;> intro h'
  · linear_combination h' - hE - (y - y₁) * hY - (x - x₁) * hX
  · linear_combination h' + hE + (y - y₁) * hY + (x - x₁) * hX

/-- At a model singular at the origin the equation reads `y² + a₁ x y = x³ + a₂ x²`. -/
theorem equation_iff_of_isSingular_zero (h : W.IsSingular 0 0) (x y : R) :
    W.Equation x y ↔ y ^ 2 + W.a₁ * x * y = x ^ 3 + W.a₂ * x ^ 2 := by
  simpa using equation_iff_of_isSingular h x y

/-- If `α` is a root of the tangent quadratic at a singular point `(x₁, y₁)`, the equation
factors as `u w = (x - x₁)³`, where `u` and `w` vanish along the two tangent lines. The roots need
not be distinct, and the identity holds over any commutative ring. -/
theorem equation_iff_mul_eq_cube_of_isSingular (h : W.IsSingular x₁ y₁) {α : R}
    (hα : α ^ 2 + W.a₁ * α - (3 * x₁ + W.a₂) = 0) (x y : R) :
    W.Equation x y ↔ (y - y₁ - α * (x - x₁)) *
      (y - y₁ + (W.a₁ + α) * (x - x₁)) = (x - x₁) ^ 3 := by
  rw [equation_iff_of_isSingular h]
  constructor <;> intro hE
  · linear_combination hE - (x - x₁) ^ 2 * hα
  · linear_combination hE + (x - x₁) ^ 2 * hα

/-- If `α` is a double root of the tangent quadratic at a singular point `(x₁, y₁)`, the equation
reads `(y - y₁ - α (x - x₁))² = (x - x₁)³`. -/
theorem equation_iff_sq_eq_cube_of_isSingular (h : W.IsSingular x₁ y₁) {α : R}
    (hα : α ^ 2 + W.a₁ * α - (3 * x₁ + W.a₂) = 0) (hc : 2 * α + W.a₁ = 0) (x y : R) :
    W.Equation x y ↔ (y - y₁ - α * (x - x₁)) ^ 2 = (x - x₁) ^ 3 := by
  have hβ : W.a₁ + α = -α := by linear_combination hc
  rw [equation_iff_mul_eq_cube_of_isSingular h hα, hβ]
  constructor <;> intro hE <;> linear_combination hE


/-- For a model singular at the origin, `c₄` is the square of `b₂`, the discriminant of the
tangent quadratic `T² + a₁ T - a₂`. -/
theorem c₄_eq_b₂_sq_of_isSingular_zero (h : W.IsSingular 0 0) : W.c₄ = W.b₂ ^ 2 := by
  obtain ⟨-, h₄, h₃⟩ := (isSingular_zero _).1 h
  simp [c₄, b₄, h₄, h₃]

/-- **The Jacobian criterion is Mathlib's singularity condition**, `Nonsingular` being the
conjunction of the equation with the negation of both partials vanishing. -/
theorem isSingular_iff_equation_and_not_nonsingular {W : WeierstrassCurve.Affine R} {x y : R} :
    W.IsSingular x y ↔ W.Equation x y ∧ ¬ W.Nonsingular x y := by
  rw [IsSingular, Nonsingular, not_and_or, not_or, not_ne_iff, not_ne_iff]
  exact and_congr_right fun h ↦ ⟨Or.inr, fun hd ↦ hd.resolve_left (not_not_intro h)⟩

/-- **Singularity at a point is singularity at the origin of the model translated there**,
parallel to `equation_iff_variableChange` and `nonsingular_iff_variableChange`. -/
theorem isSingular_iff_variableChange (W : WeierstrassCurve.Affine R) (x y : R) :
    W.IsSingular x y ↔ (VariableChange.mk 1 x 0 y • W).toAffine.IsSingular 0 0 := by
  rw [isSingular_iff_equation_and_not_nonsingular, isSingular_iff_equation_and_not_nonsingular,
    ← equation_iff_variableChange, ← nonsingular_iff_variableChange]

/-- **`c₄` at a singular point is the fourth power of the difference of the tangent slopes.** If
`α` is a root of the tangent quadratic `T² + a₁ T - (3 x + a₂)` at a singular point `(x, y)`, the
other root is `-a₁ - α`, and `c₄ = (2 α + a₁) ^ 4`. Over a domain the singular point is therefore a
node, with two distinct tangents, exactly when `c₄ ≠ 0`. -/
theorem c₄_eq_of_isSingular {x y α : R} (h : W.IsSingular x y)
    (hα : α ^ 2 + W.a₁ * α - (3 * x + W.a₂) = 0) : W.c₄ = (2 * α + W.a₁) ^ 4 := by
  rw [← variableChange_translate_c₄ W x y,
    c₄_eq_b₂_sq_of_isSingular_zero ((isSingular_iff_variableChange _ _ _).1 h)]
  simp only [b₂, variableChange_a₁, variableChange_a₂, inv_one, Units.val_one]
  linear_combination (-8 * (W.a₁ ^ 2 + 4 * (3 * x + W.a₂)) -
    16 * (α ^ 2 + W.a₁ * α - (3 * x + W.a₂))) * hα

/-- **Bringing a singular Weierstrass model with a tangent slope to `y² + (a₁ + 2 α) x y = x³`.**
At a singular point `(x, y)` with tangent slope `α` satisfying `α² + a₁ α - (3 x + a₂) = 0`, the
change of variables `⟨1, x, α, y⟩` kills `a₂`, `a₃`, `a₄`, and `a₆`, leaving `a₁' = a₁ + 2 α`
(whose fourth power is `c₄` by `c₄_eq_of_isSingular`). -/
theorem variableChange_eq_of_isSingular {x y α : R} (h : W.IsSingular x y)
    (hα : α ^ 2 + W.a₁ * α - (3 * x + W.a₂) = 0) :
    VariableChange.mk 1 x α y • W = ⟨W.a₁ + 2 * α, 0, 0, 0, 0⟩ := by
  obtain ⟨hE, hX, hY⟩ := (isSingular_iff' _ _ _).mp h
  rw [equation_iff'] at hE
  ext <;> simp only [variableChange_def, inv_one, Units.val_one]
  · ring
  · linear_combination -hα
  · linear_combination hY
  · linear_combination -hX - α * hY
  · linear_combination -hE

/-- **Singularity is carried along a coefficient map.** -/
theorem IsSingular.map {S : Type*} [CommRing S] (f : R →+* S) {x y : R} (h : W.IsSingular x y) :
    (W.map f).IsSingular (f x) (f y) := by
  obtain ⟨hE, hX, hY⟩ := h
  refine ⟨hE.map f, ?_, ?_⟩
  · rw [map_polynomialX, map_mapRingHom_evalEval, hX, map_zero]
  · rw [map_polynomialY, map_mapRingHom_evalEval, hY, map_zero]

/-- **The singular-point identity.** Let `(x₀, y₀)` be a singular point of `W` over `R` and `(x, y)`
a solution of the equation of `W` in a domain `A` over `R` with `x ≠ x₀`. If `y - y₀ = z (x - x₀)`,
then `x - x₀ = z² + a₁ z - (3x₀ + a₂)`: the equation expanded at the singular point, divided by
`(x - x₀)²`. -/
theorem sub_eq_of_isSingular {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]
    {x₀ y₀ : R} {x y z : A} (hs : W.IsSingular x₀ y₀) (h : (W⁄A).toAffine.Equation x y)
    (hx : x ≠ algebraMap R A x₀) (hz : y - algebraMap R A y₀ = z * (x - algebraMap R A x₀)) :
    x - algebraMap R A x₀ =
      z ^ 2 + algebraMap R A W.a₁ * z - algebraMap R A (3 * x₀ + W.a₂) := by
  have hX0 : x - algebraMap R A x₀ ≠ 0 := sub_ne_zero.mpr hx
  have key := (equation_iff_of_isSingular (hs.map (algebraMap R A)) x y).mp h
  simp only [map_a₁, map_a₂, ← map_ofNat (algebraMap R A) 3, ← map_mul, ← map_add] at key
  rw [hz] at key
  have : (x - algebraMap R A x₀) ^ 2 * ((x - algebraMap R A x₀) -
      (z ^ 2 + algebraMap R A W.a₁ * z - algebraMap R A (3 * x₀ + W.a₂))) = 0 := by
    linear_combination -key
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hX0))

/-- **An injective coefficient map reflects singularity as well.** -/
theorem map_isSingular {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Injective f)
    (W : WeierstrassCurve.Affine R) (x y : R) :
    (W.map f).IsSingular (f x) (f y) ↔ W.IsSingular x y := by
  simp only [IsSingular, W.map_equation hf, map_polynomialX, map_polynomialY,
    map_mapRingHom_evalEval, map_eq_zero_iff f hf]

/-- **Singularity is carried along a base change.** -/
theorem IsSingular.baseChange {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) {x y : A} (h : (W⁄A).IsSingular x y) : (W⁄B).IsSingular (f x) (f y) := by
  convert! IsSingular.map f.toRingHom h using 2
  rw [AlgHom.toRingHom_eq_coe, map_baseChange]

/-- **An injective base change reflects singularity as well.** -/
theorem baseChange_isSingular {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    {f : A →ₐ[R] B} (hf : Function.Injective f)
    (W : WeierstrassCurve.Affine R) (x y : A) :
    (W⁄B).IsSingular (f x) (f y) ↔ (W⁄A).IsSingular x y := by
  rw [← map_isSingular hf, AlgHom.toRingHom_eq_coe, map_baseChange, RingHom.coe_coe]

/-- **A singular point forces the discriminant to vanish.** -/
theorem IsSingular.Δ_eq_zero {x y : R} (h : W.IsSingular x y) : W.Δ = 0 := by
  obtain ⟨hE, hn⟩ := isSingular_iff_equation_and_not_nonsingular.mp h
  by_contra hΔ
  exact hn ((W.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hE)

/-- If `(x, y)` maps to a singular point under a ring homomorphism `f`, the value at `(x, y)` of the
`X`-partial derivative of the Weierstrass polynomial lies in the kernel of `f`. -/
theorem IsSingular.evalEval_polynomialX_mem_ker {S : Type*} [CommRing S] {W : WeierstrassCurve R}
    {f : R →+* S} {x y : R} (h : (W.map f).toAffine.IsSingular (f x) (f y)) :
    W.toAffine.polynomialX.evalEval x y ∈ RingHom.ker f := by
  obtain ⟨-, hX, -⟩ := (isSingular_iff' _ _ _).mp h
  rwa [← evalEval_polynomialX, map_polynomialX, map_mapRingHom_evalEval, ← RingHom.mem_ker] at hX

/-- If `(x, y)` maps to a singular point under a ring homomorphism `f`, the value at `(x, y)` of the
`Y`-partial derivative of the Weierstrass polynomial lies in the kernel of `f`. -/
theorem IsSingular.evalEval_polynomialY_mem_ker {S : Type*} [CommRing S] {W : WeierstrassCurve R}
    {f : R →+* S} {x y : R} (h : (W.map f).toAffine.IsSingular (f x) (f y)) :
    W.toAffine.polynomialY.evalEval x y ∈ RingHom.ker f := by
  obtain ⟨-, -, hY⟩ := (isSingular_iff' _ _ _).mp h
  rwa [← evalEval_polynomialY, map_polynomialY, map_mapRingHom_evalEval, ← RingHom.mem_ker] at hY

open IsLocalRing in
/-- **At a solution reducing to a singular point, the `X`-partial lies in `𝔪`.** Over a local ring,
if `(x, y)` reduces to a singular point of the reduced curve, the `X`-partial derivative of the
Weierstrass polynomial takes a value at `(x, y)` in the maximal ideal. -/
theorem IsSingular.evalEval_polynomialX_mem_maximalIdeal [IsLocalRing R] {W : WeierstrassCurve R}
    {x y : R} (h : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.toAffine.polynomialX.evalEval x y ∈ maximalIdeal R :=
  ker_residue (R := R) ▸ h.evalEval_polynomialX_mem_ker

open IsLocalRing in
/-- **At a solution reducing to a singular point, the `Y`-partial lies in `𝔪`.** Over a local ring,
if `(x, y)` reduces to a singular point of the reduced curve, the `Y`-partial derivative of the
Weierstrass polynomial takes a value at `(x, y)` in the maximal ideal. -/
theorem IsSingular.evalEval_polynomialY_mem_maximalIdeal [IsLocalRing R] {W : WeierstrassCurve R}
    {x y : R} (h : (W.map (residue R)).toAffine.IsSingular (residue R x) (residue R y)) :
    W.toAffine.polynomialY.evalEval x y ∈ maximalIdeal R :=
  ker_residue (R := R) ▸ h.evalEval_polynomialY_mem_ker

end WeierstrassCurve.Affine

/-! ### The discriminant at a point of the curve -/

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- **The discriminant of an equation through the origin.** If `a₆ = 0`, so that the origin lies
on the curve, and `a₃` and `a₄` lie in an ideal `I`, then the discriminant lies in `I²`. At the
origin the two partial derivatives of the Weierstrass polynomial take the values `-a₄` and `a₃`. -/
theorem Δ_mem_sq_of_a₆_eq_zero (W : WeierstrassCurve R) {I : Ideal R} (h₆ : W.a₆ = 0)
    (h₃ : W.a₃ ∈ I) (h₄ : W.a₄ ∈ I) : W.Δ ∈ I ^ 2 := by
  have hΔ : W.Δ = (-W.b₂ ^ 2 * W.a₂ - 8 * (2 * W.a₄ + W.a₁ * W.a₃) * W.a₁ ^ 2 - 27 * W.a₃ ^ 2 +
      9 * W.b₂ * (2 * W.a₄ + W.a₁ * W.a₃)) * (W.a₃ * W.a₃) +
      (W.b₂ ^ 2 * W.a₁ - 32 * (2 * W.a₄ + W.a₁ * W.a₃) * W.a₁) * (W.a₃ * W.a₄) +
      (W.b₂ ^ 2 - 32 * (2 * W.a₄ + W.a₁ * W.a₃)) * (W.a₄ * W.a₄) := by
    simp only [Δ, b₄, b₆, b₈, h₆]
    ring
  rw [hΔ, pow_two]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₃ h₃))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₃ h₄)))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h₄ h₄))

/-- **The discriminant at a point of the curve.** If `(x, y)` is a solution of the Weierstrass
equation at which both partial derivatives of the Weierstrass polynomial take values in an ideal
`I`, then the discriminant lies in `I²`. For `I = 0` this is the vanishing of the discriminant at a
singular point (`WeierstrassCurve.Affine.IsSingular.Δ_eq_zero`). -/
theorem Affine.Δ_mem_sq_of_equation (W : Affine R) {I : Ideal R} {x y : R}
    (h : W.Equation x y) (hX : W.polynomialX.evalEval x y ∈ I)
    (hY : W.polynomialY.evalEval x y ∈ I) : W.Δ ∈ I ^ 2 := by
  have := (VariableChange.mk 1 x 0 y • W).Δ_mem_sq_of_a₆_eq_zero
    ((variableChange_translate_a₆ W x y).trans (neg_eq_zero.mpr h))
    (variableChange_translate_a₃ W x y ▸ hY) (variableChange_translate_a₄ W x y ▸ I.neg_mem hX)
  rwa [variableChange_translate_Δ] at this

/-- **Where `c₄` and `Δ` vanish, `Δ` vanishes to order two**: if a prime ideal `p` contains `c₄` and
`Δ`, then `p ^ 2` contains a multiple of `Δ` by an element outside `p`. No assumption is made on the
residue characteristic. -/
theorem exists_notMem_mul_Δ_mem_sq_of_c₄_mem (W : WeierstrassCurve R) {p : Ideal R} [hp : p.IsPrime]
    (hc₄ : W.c₄ ∈ p) (hΔ : W.Δ ∈ p) : ∃ s ∉ p, s * W.Δ ∈ p ^ 2 := by
  have h1 : (1 : R) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  have hsq {a b : R} (ha : a ∈ p) (hb : b ∈ p) (c : R) : c * (a * b) ∈ p ^ 2 :=
    pow_two p ▸ Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ha hb)
  -- in residue characteristics two and three `b₂` lies in `p`
  have hb₂ (h : (24 : R) ∈ p) : W.b₂ ∈ p := hp.mem_of_pow_mem 2 <| by
    rw [show W.b₂ ^ 2 = W.c₄ + W.b₄ * 24 by rw [c₄]; ring]
    exact add_mem hc₄ (p.mul_mem_left _ h)
  by_cases h2 : (2 : R) ∈ p
  · have hb₂ := hb₂ (by convert p.mul_mem_left 12 h2 using 1; norm_num)
    have ha₁ : W.a₁ ∈ p := hp.mem_of_pow_mem 2 <| by
      rw [show W.a₁ ^ 2 = W.b₂ - 2 * W.a₂ * 2 by rw [b₂]; ring]
      exact sub_mem hb₂ (p.mul_mem_left _ h2)
    have hb₆ : W.b₆ ∈ p := hp.mem_of_pow_mem 2 <| by
      rw [show W.b₆ ^ 2 = -W.Δ + (9 * W.b₄ * W.b₆ - W.b₂ * W.b₈) * W.b₂ -
        (4 * W.b₄ ^ 3 + 13 * W.b₆ ^ 2) * 2 by rw [Δ]; ring]
      exact sub_mem (add_mem (neg_mem hΔ) (p.mul_mem_left _ hb₂)) (p.mul_mem_left _ h2)
    refine ⟨1, h1, ?_⟩
    rw [show 1 * W.Δ = (9 * W.b₄ * W.b₆ - W.b₂ * W.b₈) * (W.a₁ * W.a₁) +
      ((9 * W.b₄ * W.b₆ - W.b₂ * W.b₈) * W.a₂ - 2 * W.b₄ ^ 3) * (2 * 2) +
      -27 * (W.b₆ * W.b₆) by simp only [Δ, b₂]; ring]
    exact add_mem (add_mem (hsq ha₁ ha₁ _) (hsq h2 h2 _)) (hsq hb₆ hb₆ _)
  by_cases h3 : (3 : R) ∈ p
  · have hb₂ := hb₂ (by convert p.mul_mem_left 8 h3 using 1; norm_num)
    have hb₄ : W.b₄ ∈ p := hp.mem_of_pow_mem 3 <| by
      rw [show W.b₄ ^ 3 = W.Δ + (W.b₂ * W.b₈ - 9 * W.b₄ * W.b₆) * W.b₂ +
        (3 * W.b₄ ^ 3 + 9 * W.b₆ ^ 2) * 3 by rw [Δ]; ring]
      exact add_mem (add_mem hΔ (p.mul_mem_left _ hb₂)) (p.mul_mem_left _ h3)
    refine ⟨1, h1, ?_⟩
    rw [show 1 * W.Δ = -W.b₈ * (W.b₂ * W.b₂) + -8 * W.b₄ * (W.b₄ * W.b₄) +
      (W.b₂ * W.b₄ * W.b₆ - 3 * W.b₆ ^ 2) * (3 * 3) by rw [Δ]; ring]
    exact add_mem (add_mem (hsq hb₂ hb₂ _) (hsq hb₄ hb₄ _)) (hsq h3 h3 _)
  have hc₆ : W.c₆ ∈ p := hp.mem_of_pow_mem 2 <| by
    rw [show W.c₆ ^ 2 = W.c₄ ^ 2 * W.c₄ - 1728 * W.Δ by linear_combination W.c_relation]
    exact sub_mem (p.mul_mem_left _ hc₄) (p.mul_mem_left _ hΔ)
  refine ⟨2 ^ 6 * 3 ^ 3, fun h ↦ (hp.mem_or_mem h).elim (h2 <| hp.mem_of_pow_mem _ ·)
    (h3 <| hp.mem_of_pow_mem _ ·), ?_⟩
  rw [show 2 ^ 6 * 3 ^ 3 * W.Δ = W.c₄ * (W.c₄ * W.c₄) + -1 * (W.c₆ * W.c₆) by
    linear_combination W.c_relation]
  exact add_mem (hsq hc₄ hc₄ _) (hsq hc₆ hc₆ _)

end WeierstrassCurve

namespace WeierstrassCurve.Affine

open Polynomial

variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x₁ y₁ x₂ y₂ : R}

private theorem exists_isSingular_of_Δ_eq_zero_of_two_eq_zero_of_a₁_ne_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) = 0) (hΔ : W.Δ = 0) (ha₁ : W.a₁ ≠ 0) :
    ∃ x y : F, W.IsSingular x y := by
  let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
  let x : F := W.a₃ / W.a₁
  let y : F := (x ^ 2 + W.a₄) / W.a₁
  refine ⟨x, y, (isSingular_iff' W x y).2 ⟨?_, ?_, ?_⟩⟩
  · rw [equation_iff']
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 ha₁)
    calc
      W.a₁ ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
          (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = W.Δ := by
        dsimp [x, y]
        rw [W.Δ_of_char_two, W.b₈_of_char_two]
        field_simp [ha₁]
        simp only [CharTwo.sub_eq_add]
        linear_combination
          (W.a₃ * W.a₁ ^ 5 * W.a₄ + W.a₃ ^ 2 * W.a₁ ^ 2 * W.a₄ +
            W.a₃ ^ 3 * W.a₁ ^ 3) * h2
      _ = 0 := hΔ
  · dsimp [x, y]
    field_simp [ha₁]
    simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, CharTwo.sub_eq_add, Nat.cast_zero,
      Nat.cast_one]
    linear_combination (W.a₃ ^ 2 + W.a₁ ^ 2 * W.a₄) * h2
  · dsimp [x, y]
    field_simp [ha₁]
    linear_combination
      (W.a₃ * W.a₁ ^ 3 + W.a₃ ^ 2 + W.a₁ ^ 2 * W.a₄) * h2

private theorem exists_isSingular_of_Δ_eq_zero_of_two_eq_zero {F : Type*} [Field F]
    [PerfectField F] (W : WeierstrassCurve.Affine F) (h2 : (2 : F) = 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  classical
  let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
  by_cases ha₁ : W.a₁ = 0
  · have ha₃pow : W.a₃ ^ 4 = 0 := by
      rw [W.Δ_of_char_two, ha₁] at hΔ
      simpa using hΔ
    have ha₃ : W.a₃ = 0 := (pow_eq_zero_iff (by omega)).mp ha₃pow
    let x : F := (frobeniusEquiv F 2).symm W.a₄
    have hx : x ^ 2 = W.a₄ := frobeniusEquiv_symm_pow_p F 2 W.a₄
    let y : F := (frobeniusEquiv F 2).symm
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hy : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      frobeniusEquiv_symm_pow_p F 2
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    refine ⟨x, y, (isSingular_iff' W x y).2 ⟨?_, ?_, ?_⟩⟩
    · rw [equation_iff', ha₁, ha₃, hy]
      ring
    · rw [ha₁, zero_mul, hx]
      linear_combination -(2 * W.a₄ + W.a₂ * x) * h2
    · rw [ha₁, ha₃]
      linear_combination y * h2
  · exact exists_isSingular_of_Δ_eq_zero_of_two_eq_zero_of_a₁_ne_zero W h2 hΔ ha₁

private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_eq_zero
    {F : Type*} [Field F] [PerfectField F] (W : WeierstrassCurve.Affine F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) = 0) (hc₄ : W.c₄ = 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  let _ : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).2 h3
  have h24 : (24 : F) = 0 := by linear_combination (8 : F) * h3
  have hb₂sq : W.b₂ ^ 2 = 0 := by
    rw [c₄] at hc₄
    linear_combination hc₄ + W.b₄ * h24
  have hb₂ : W.b₂ = 0 := (pow_eq_zero_iff two_ne_zero).mp hb₂sq
  have hb₄cube : W.b₄ ^ 3 = 0 := by
    rw [Δ, hb₂] at hΔ
    linear_combination hΔ + (3 * W.b₄ ^ 3 + 9 * W.b₆ ^ 2) * h3
  have hb₄ : W.b₄ = 0 := (pow_eq_zero_iff three_ne_zero).mp hb₄cube
  let x : F := (frobeniusEquiv F 3).symm (-W.b₆)
  have hx : x ^ 3 = -W.b₆ := frobeniusEquiv_symm_pow_p F 3 (-W.b₆)
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    rw [hx, hb₂, hb₄]
    linear_combination -W.b₆ * h3
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    rw [hb₂, hb₄]
    linear_combination (4 * x ^ 2) * h3
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩

private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_ne_zero
    {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (hc₄ : W.c₄ = 0) (hc₆ : W.c₆ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  let x : F := -W.b₂ / 12
  have h12 : (12 : F) ≠ 0 := by
    have h12' : (12 : F) = 2 * 2 * 3 := by norm_num
    rw [h12']
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h216 : (216 : F) ≠ 0 := by
    have h216' : (216 : F) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [h216']
    exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    calc
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = -W.c₆ / 216 := by
        dsimp [x]
        simp only [c₆]
        field_simp [h12, h216]
        ring
      _ = 0 := by simp [hc₆]
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    calc
      12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = -W.c₄ / 12 := by
        dsimp [x]
        simp only [c₄]
        field_simp [h12]
        ring
      _ = 0 := by simp [hc₄]
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩

private theorem exists_isSingular_of_discr_eq_zero_of_c₄_ne_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0)
    (hdisc : W.twoTorsionPolynomial.discr = 0) (hc₄ : W.c₄ ≠ 0) :
    ∃ x y : F, W.IsSingular x y := by
  let n : F := 18 * W.b₆ - W.b₂ * W.b₄
  let x : F := n / W.c₄
  have h4 : (4 : F) ≠ 0 := by
    have h4' : (4 : F) = 2 * 2 := by norm_num
    rw [h4']
    exact mul_ne_zero h2 h2
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    have hmul : W.c₄ ^ 3 *
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) = 0 := by
      calc
        W.c₄ ^ 3 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) =
            -((12 * n + W.b₂ * W.c₄) / 4) * W.twoTorsionPolynomial.discr := by
          dsimp [x, n]
          field_simp [h4, hc₄]
          simp only [c₄, twoTorsionPolynomial, Cubic.discr]
          ring
        _ = 0 := by rw [hdisc, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hc₄)
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    have hmul : W.c₄ ^ 2 * (12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄) = 0 := by
      calc
        W.c₄ ^ 2 * (12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄) =
            -9 * W.twoTorsionPolynomial.discr := by
          dsimp [x, n]
          field_simp [hc₄]
          simp only [c₄, twoTorsionPolynomial, Cubic.discr]
          ring
        _ = 0 := by rw [hdisc, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hc₄)
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩

/-- **A Weierstrass model with `Δ = 0` and `c₄ ≠ 0` has a rational singular point**, over any
field: the node of a nodal cubic is rational. -/
theorem exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (hΔ : W.Δ = 0) (hc₄ : W.c₄ ≠ 0) :
    ∃ x y : F, W.IsSingular x y := by
  by_cases h2 : (2 : F) = 0
  · refine exists_isSingular_of_Δ_eq_zero_of_two_eq_zero_of_a₁_ne_zero W h2 hΔ fun ha₁ ↦ hc₄ ?_
    rw [c₄, b₂, b₄, ha₁]
    linear_combination (8 * W.a₂ ^ 2 - 24 * W.a₄) * h2
  · exact exists_isSingular_of_discr_eq_zero_of_c₄_ne_zero W h2
      (by rw [W.twoTorsionPolynomial_discr, hΔ, mul_zero]) hc₄

/-- **The value at a singular point of a reduction.** If `(x, y)` reduces to a singular point modulo
an ideal `I` whose square does not contain the discriminant, then `I²` does not contain the value
`F(x, y)` of the Weierstrass polynomial. -/
theorem evalEval_notMem_sq_of_Δ_notMem_sq {I : Ideal R} {x y : R}
    (h : (W.map (Ideal.Quotient.mk I)).toAffine.IsSingular (Ideal.Quotient.mk I x)
      (Ideal.Quotient.mk I y)) (hΔ : W.Δ ∉ I ^ 2) : W.polynomial.evalEval x y ∉ I ^ 2 := by
  -- otherwise `(x, y)` solves the equation modulo `I ^ 2`, with partial derivatives in `I`
  refine fun hF ↦ hΔ ?_
  have hX := Ideal.mk_ker (I := I) ▸ h.evalEval_polynomialX_mem_ker
  have hY := Ideal.mk_ker (I := I) ▸ h.evalEval_polynomialY_mem_ker
  have := Δ_mem_sq_of_equation (W.map (Ideal.Quotient.mk (I ^ 2)))
    (I := I.map (Ideal.Quotient.mk (I ^ 2))) (x := Ideal.Quotient.mk _ x)
    (y := Ideal.Quotient.mk _ y)
    (by rwa [Equation, map_polynomial, map_mapRingHom_evalEval, Ideal.Quotient.eq_zero_iff_mem])
    (by rw [map_polynomialX, map_mapRingHom_evalEval]; exact Ideal.mem_map_of_mem _ hX)
    (by rw [map_polynomialY, map_mapRingHom_evalEval]; exact Ideal.mem_map_of_mem _ hY)
  rwa [← Ideal.map_pow, Ideal.map_quotient_self, Ideal.mem_bot, map_Δ,
    Ideal.Quotient.eq_zero_iff_mem] at this

/-- **At a simple zero of the discriminant, the reduction has a rational singular point.** If a
maximal ideal `p` contains the discriminant and `p²` does not, then the reduction of `W` modulo `p`
has a singular point with coordinates in the residue field `R ⧸ p`, which need not be perfect. -/
theorem exists_isSingular_of_Δ_notMem_sq {p : Ideal R} [p.IsMaximal] (hΔ : W.Δ ∈ p)
    (hΔ2 : W.Δ ∉ p ^ 2) : ∃ x y : R, (W.map (Ideal.Quotient.mk p)).toAffine.IsSingular
      (Ideal.Quotient.mk p x) (Ideal.Quotient.mk p y) := by
  have hc₄ : W.c₄ ∉ p := fun hc₄ ↦ by
    obtain ⟨s, hs, hsΔ⟩ := W.exists_notMem_mul_Δ_mem_sq_of_c₄_mem hc₄ hΔ
    exact hΔ2 ((Ideal.IsMaximal.mul_mem_pow p hsΔ).resolve_left hs)
  let := Ideal.Quotient.field p
  obtain ⟨x, y, h⟩ := exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero (W.map (Ideal.Quotient.mk p))
    (by rwa [map_Δ, Ideal.Quotient.eq_zero_iff_mem])
    (by rwa [map_c₄, Ne, Ideal.Quotient.eq_zero_iff_mem])
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, y, h⟩

/-- **A Weierstrass model of discriminant zero over a field in which `2` and `3` are invertible has
a rational singular point.** The field need not be perfect. -/
theorem exists_isSingular_of_Δ_eq_zero_of_two_ne_zero_of_three_ne_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  by_cases hc₄ : W.c₄ = 0
  · have hc₆ : W.c₆ = 0 := by
      have h := W.c_relation
      rw [hΔ, hc₄] at h
      apply (pow_eq_zero_iff two_ne_zero).mp
      simpa using (congrArg Neg.neg h).symm
    exact exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_ne_zero W h2 h3 hc₄ hc₆
  · exact exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero W hΔ hc₄

/-- **A Weierstrass model of discriminant zero over a perfect field has a rational singular
point.** The perfectness hypothesis is used only for the inseparable residual cases in
characteristics two and three; in particular, the theorem applies to every finite field. -/
theorem exists_isSingular_of_Δ_eq_zero {F : Type*} [Field F] [PerfectField F]
    (W : WeierstrassCurve.Affine F) (hΔ : W.Δ = 0) : ∃ x y : F, W.IsSingular x y := by
  by_cases hc₄ : W.c₄ = 0
  · by_cases h2 : (2 : F) = 0
    · exact exists_isSingular_of_Δ_eq_zero_of_two_eq_zero W h2 hΔ
    by_cases h3 : (3 : F) = 0
    · exact exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_eq_zero W h2 h3 hc₄ hΔ
    · exact exists_isSingular_of_Δ_eq_zero_of_two_ne_zero_of_three_ne_zero W h2 h3 hΔ
  · exact exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero W hΔ hc₄

/-- **Over a perfect field, a Weierstrass model is singular exactly when its discriminant
vanishes.** -/
theorem Δ_eq_zero_iff_exists_isSingular {F : Type*} [Field F] [PerfectField F]
    (W : WeierstrassCurve.Affine F) : W.Δ = 0 ↔ ∃ x y : F, W.IsSingular x y :=
  ⟨exists_isSingular_of_Δ_eq_zero W, fun ⟨_, _, h⟩ ↦ h.Δ_eq_zero⟩

/-- **Over an algebraically closed field, a singular Weierstrass model has a singular point
together with a root of its tangent quadratic.** That is, vanishing of `Δ` supplies `(x, y)` with
`W.IsSingular x y` and a slope `α` satisfying `α² + a₁ α - (3 x + a₂) = 0`. -/
theorem exists_isSingular_and_tangent_root_of_Δ_eq_zero {F : Type*} [Field F] [IsAlgClosed F]
    (W : WeierstrassCurve.Affine F) (hΔ : W.Δ = 0) :
    ∃ x y α : F, W.IsSingular x y ∧ α ^ 2 + W.a₁ * α - (3 * x + W.a₂) = 0 := by
  obtain ⟨x, y, h⟩ := W.exists_isSingular_of_Δ_eq_zero hΔ
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C W.a₁ * X + C (-(3 * x + W.a₂)))
    (by rw [degree_quadratic one_ne_zero]; decide)
  exact ⟨x, y, α, h, by simpa [sub_eq_add_neg] using hα⟩

/-- **Two singular points of a Weierstrass model have `(x₂ - x₁) ^ 3 = 0` and
`(y₂ - y₁) ^ 4 = 0`.** The nilpotence and equality forms below follow from these. -/
theorem pow_sub_eq_zero_of_isSingular_of_isSingular (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : (x₂ - x₁) ^ 3 = 0 ∧ (y₂ - y₁) ^ 4 = 0 := by
  obtain ⟨hE₁, hX₁, hY₁⟩ := h₁
  obtain ⟨hE₂, hX₂, hY₂⟩ := h₂
  rw [evalEval_polynomialX] at hX₁ hX₂
  rw [evalEval_polynomialY] at hY₁ hY₂
  rw [equation_iff'] at hE₁ hE₂
  -- one linear combination of the six relations, with no division by `2` or `3`
  have hu3 : (x₂ - x₁) ^ 3 = 0 := by
    linear_combination (x₁ - x₂) * hX₂ + (y₁ - y₂) * hY₂ + 2 * hE₂ + (x₁ - x₂) * hX₁ +
      (y₁ - y₂) * hY₁ - 2 * hE₁
  refine ⟨hu3, ?_⟩
  -- the equation at the second point, reduced by the first; `a₂ + 3 x₁` is the translated `a₂`
  have hv2 : (y₂ - y₁) ^ 2 =
      (W.a₂ + 3 * x₁) * (x₂ - x₁) ^ 2 - W.a₁ * (x₂ - x₁) * (y₂ - y₁) := by
    linear_combination hE₂ + hu3 + (x₁ - x₂) * hX₁ - hE₁ + (y₁ - y₂) * hY₁
  have hu4 : (x₂ - x₁) ^ 4 = 0 := pow_eq_zero_of_le (by omega) hu3
  have hu3v : (x₂ - x₁) ^ 3 * (y₂ - y₁) = 0 := by simp [hu3]
  have hu2v2 : (x₂ - x₁) ^ 2 * (y₂ - y₁) ^ 2 = 0 := by
    rw [hv2]; linear_combination (W.a₂ + 3 * x₁) * hu4 - W.a₁ * hu3v
  -- the reshape exposes the square that `hv2` rewrites; `linear_combination` cannot see it
  rw [show (y₂ - y₁) ^ 4 = ((y₂ - y₁) ^ 2) ^ 2 by ring, hv2]
  linear_combination (W.a₂ + 3 * x₁) ^ 2 * hu4 -
    2 * W.a₁ * (W.a₂ + 3 * x₁) * hu3v + W.a₁ ^ 2 * hu2v2

/-- **Each coordinate difference of two singular points of a Weierstrass model is nilpotent.** -/
theorem isNilpotent_sub_of_isSingular_of_isSingular (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : IsNilpotent (x₂ - x₁) ∧ IsNilpotent (y₂ - y₁) := by
  obtain ⟨hx, hy⟩ := pow_sub_eq_zero_of_isSingular_of_isSingular h₁ h₂
  exact ⟨⟨3, hx⟩, 4, hy⟩

/-- **Over a reduced ring a Weierstrass model has at most one singular point.** -/
theorem eq_of_isSingular_of_isSingular [IsReduced R] (h₁ : W.IsSingular x₁ y₁)
    (h₂ : W.IsSingular x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨hx, hy⟩ := isNilpotent_sub_of_isSingular_of_isSingular h₁ h₂
  exact ⟨(sub_eq_zero.1 hx.eq_zero).symm, (sub_eq_zero.1 hy.eq_zero).symm⟩

/-- **A Weierstrass model over a reduced ring has at most one singular point**, in Mathlib's
vocabulary. -/
theorem subsingleton_singular [IsReduced R] (W : WeierstrassCurve.Affine R) (p q : R × R)
    (hp : W.Equation p.1 p.2) (hp' : ¬ W.Nonsingular p.1 p.2) (hq : W.Equation q.1 q.2)
    (hq' : ¬ W.Nonsingular q.1 q.2) : p = q := by
  obtain ⟨hx, hy⟩ :=
    eq_of_isSingular_of_isSingular (isSingular_iff_equation_and_not_nonsingular.2 ⟨hp, hp'⟩)
      (isSingular_iff_equation_and_not_nonsingular.2 ⟨hq, hq'⟩)
  exact Prod.ext hx hy

/-- **On a model over a reduced ring singular at the origin, a solution with `x ≠ 0` is a
nonsingular point**, since the origin is the only singular point. -/
theorem nonsingular_of_isSingular_zero [IsReduced R] (h0 : W.IsSingular 0 0) {x y : R}
    (h : W.Equation x y) (hx : x ≠ 0) : W.Nonsingular x y := by
  by_contra hn
  exact hx (eq_of_isSingular_of_isSingular
    (isSingular_iff_equation_and_not_nonsingular.2 ⟨h, hn⟩) h0).1

/-- **On a model over a reduced ring singular at the origin, a nonsingular point has `x ≠ 0`**:
the equation forces `y ^ 2 = 0`, hence `y = 0`, when `x = 0`. -/
theorem ne_zero_of_isSingular_zero [IsReduced R] (h0 : W.IsSingular 0 0) {x y : R}
    (h : W.Nonsingular x y) : x ≠ 0 := by
  rintro rfl
  have hy : y ^ 2 = 0 := by simpa using (equation_iff_of_isSingular_zero h0 0 y).1 h.1
  obtain rfl : y = 0 := IsNilpotent.eq_zero ⟨2, hy⟩
  exact (isSingular_iff_equation_and_not_nonsingular.1 h0).2 h

end WeierstrassCurve.Affine

end
