/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial gauge charts of tame two-dimensional deformation rings

Breuil, Herzig, Hu, Morra and Schraen describe the framed potentially crystalline deformation
rings of tame type of a generic semisimple residual representation `G_K → GL₂(𝔽)`, with labelled
Hodge–Tate weights `(3,0)` or `(2,1)` at every embedding, by explicit charts. At one embedding,
the Frobenius matrix of a lift of the residual Kisin module in a gauge basis is, with
`z = v + p`, one of

* shape `t^(2,1)`: `[[z² e₁₁* + z d₁₁ + c₁₁, c₁₂], [v (z d₂₁ + c₂₁), z d₂₂* + c₂₂]]`,
* shape `w t^(2,1)`: `[[z d₁₁ + c₁₁, z d₁₂* + c₁₂], [v (z d₂₁* + c₂₁), z d₂₂ + c₂₂]]`,
* shape `t^(1,2)`: `[[z d₁₁* + c₁₁, z d₁₂ + c₁₂], [v c₂₁, z² e₂₂* + z d₂₂ + c₂₂]]`,

where the starred coefficients lift nonzero residual values. The finite height and monodromy
conditions on the eight coefficients are approximated, modulo a power of `p` depending on the
genericity of the type, by five explicit equations `G₁, …, G₅`. These are polynomial in the
parameters of a dense polynomial subring, in which two coefficients are replaced by their ratios
with starred ones. This file writes down these five equations, the ideal they generate, the
polynomial model of the chart, and its two component ideals.

All three shapes use the same eight parameters `Param`: four coordinates `solved i`, which the
first four equations express in terms of the others, two starred coordinates `u` and `d`, and two
ratios `x` and `y`:

| shape        | `solved 0, 1, 2, 3`  | `u`    | `d`    | `x`         | `y`         |
|--------------|----------------------|--------|--------|-------------|-------------|
| `t^(2,1)`    | `d₁₁, c₂₂, c₂₁, c₁₁` | `e₁₁*` | `d₂₂*` | `c₁₂ / e₁₁*` | `d₂₁ / d₂₂*` |
| `w t^(2,1)`  | `c₂₁, c₁₂, c₁₁, c₂₂` | `d₁₂*` | `d₂₁*` | `d₁₁ / d₁₂*` | `d₂₂ / d₂₁*` |
| `t^(1,2)`    | `d₂₂, c₁₁, c₁₂, c₂₂` | `d₁₁*` | `e₂₂*` | `d₁₂ / d₁₁*` | `c₂₁ / e₂₂*` |

The equations depend on an element `a` of the coefficient ring, the oriented exponent difference
of the type divided by `e′`, and on `p`. Their denominators, the integers `a`, `a + 1`, `a - 1`
and `a - 2` evaluated at the constant, are units under the genericity hypotheses of the source;
here division is `Ring.inverse`, so that the equations are defined over every commutative ring.

The last equation `G₅` is a product of two factors, `factor21` and `factor30`. Adding one of them
to the chart ideal gives the component of labelled Hodge–Tate weight `(2,1)`, respectively
`(3,0)`, at this embedding: `componentIdeal21` and `componentIdeal30`. Their product lies in the
chart ideal, so the zero locus of the chart is the union of the two components.

## Main definitions

* `TauCeti.GaugeChart.Param`: the eight parameters of a chart.
* `TauCeti.GaugeChart.Shape`: the three admissible shapes `t^(2,1)`, `w t^(2,1)`, `t^(1,2)`.
* `TauCeti.GaugeChart.equations`: the five chart equations `G₁, …, G₅`.
* `TauCeti.GaugeChart.ideal`: the ideal they generate.
* `TauCeti.GaugeChart.componentIdeal21`, `TauCeti.GaugeChart.componentIdeal30`: the chart ideal
  plus one factor of `G₅`.

## Main results

* `TauCeti.GaugeChart.componentIdeal21_mul_componentIdeal30_le`: the product of the two component
  ideals lies in the chart ideal.
* `TauCeti.GaugeChart.map_ideal`, `TauCeti.GaugeChart.map_componentIdeal21`,
  `TauCeti.GaugeChart.map_componentIdeal30`: a local homomorphism `f` of coefficient rings carries
  the chart ideal and the component ideals with constants `a` and `p` to those with constants
  `f a` and `f p`.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod `p` cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128; arXiv:2009.03127v7, §4.2
  (proof of Proposition 4.2.1, pp. 28–31) and Tables 1–3 (pp. 41–43).
-/

public section

namespace TauCeti.GaugeChart

open MvPolynomial

/-- The eight parameters of a polynomial gauge chart: the coordinates `solved i`, eliminated by
the first four equations, the starred coordinates `u` and `d`, and the ratios `x` and `y`. -/
inductive Param
  /-- The coordinate eliminated by the equation `G_{i+1}`. -/
  | solved (i : Fin 4)
  /-- The first starred coordinate. -/
  | u
  /-- The second starred coordinate. -/
  | d
  /-- The first ratio parameter. -/
  | x
  /-- The second ratio parameter. -/
  | y
  deriving DecidableEq, Fintype

/-- The three admissible shapes of a residual Kisin module at one embedding: the Iwahori double
cosets of `diag(v², v)`, of `[[0, v], [v², 0]]` and of `diag(v, v²)`. -/
inductive Shape
  /-- The shape `t^(2,1)`, of `diag(v², v)`. -/
  | t21
  /-- The shape `w t^(2,1)`, of `[[0, v], [v², 0]]`. -/
  | wt21
  /-- The shape `t^(1,2)`, of `diag(v, v²)`. -/
  | t12
  deriving DecidableEq

variable {O : Type*} [CommRing O]

/-- The coefficient `a (a - 1) / ((a - 2) (a + 1))` of the second factor of `G₅` in the chart of
shape `w t^(2,1)`, the inverse of the constant `κ` of the source. -/
noncomputable def middleCoeff (a : O) : O :=
  a * (a - 1) * Ring.inverse ((a - 2) * (a + 1))

/-- The factor of `G₅` cutting out the component of labelled Hodge–Tate weight `(2,1)`: the
coefficient `c₁₂ = u x` for `t^(2,1)`, `x y + p` for `w t^(2,1)` and `c₂₁ = d y` for
`t^(1,2)`. -/
noncomputable def factor21 : Shape → O → O → MvPolynomial Param O
  | .t21, _, _ => X .u * X .x
  | .wt21, _, p => X .x * X .y + C p
  | .t12, _, _ => X .d * X .y

/-- The factor of `G₅` cutting out the component of labelled Hodge–Tate weight `(3,0)`:
`(a - 1) (a - 2) x y - 2 p` for `t^(2,1)`, `x y / κ + p` for `w t^(2,1)` and
`a (a + 1) x y - 2 p` for `t^(1,2)`. -/
noncomputable def factor30 : Shape → O → O → MvPolynomial Param O
  | .t21, a, p => C ((a - 1) * (a - 2)) * (X .x * X .y) - C (2 * p)
  | .wt21, a, p => C (middleCoeff a) * (X .x * X .y) + C p
  | .t12, a, p => C (a * (a + 1)) * (X .x * X .y) - C (2 * p)

/-- The five equations `G₁, …, G₅` of the polynomial gauge chart of shape `w` with constant `a`.
The first four have the form `X (solved i)` plus a polynomial in `u`, `d`, `x`, `y`, and the
last is `factor21 w a p * factor30 w a p`. -/
noncomputable def equations : Shape → O → O → Fin 5 → MvPolynomial Param O
  | .t21, a, p => ![X (.solved 0) + C (a - 2) * X .u * (X .x * X .y),
      X (.solved 1) - C (a - 1) * X .d * (X .x * X .y),
      X (.solved 2) + C ((a - 1) * (a - 2) * Ring.inverse a) * X .d * (X .x * X .y) * X .y,
      X (.solved 3) - X .u * (X .x * X .y) *
        (C ((a - 1) ^ 2 * (a - 2) * Ring.inverse a) * (X .x * X .y) - C p),
      factor21 .t21 a p * factor30 .t21 a p]
  | .wt21, a, p => ![X (.solved 0) + C (a - 1) * X .d * (X .x * X .y + C p),
      X (.solved 1) - C a * X .u * (X .x * X .y + C p),
      X (.solved 2) + C (a * (a - 1) * Ring.inverse (a + 1)) * X .u * X .x * (X .x * X .y + C p),
      X (.solved 3) - C (a * (a - 1) * Ring.inverse (a - 2)) * X .d * X .y * (X .x * X .y + C p),
      factor21 .wt21 a p * factor30 .wt21 a p]
  | .t12, a, p => ![X (.solved 0) - C (a + 1) * X .d * (X .x * X .y),
      X (.solved 1) + C a * X .u * (X .x * X .y),
      X (.solved 2) - C (a * (a + 1) * Ring.inverse (a - 1)) * X .u * X .x * (X .x * X .y),
      X (.solved 3) - X .d * (X .x * X .y) *
        (C (a ^ 2 * (a + 1) * Ring.inverse (a - 1)) * (X .x * X .y) - C p),
      factor21 .t12 a p * factor30 .t12 a p]

/-- The ideal of the polynomial gauge chart, generated by its five equations. -/
noncomputable def ideal (w : Shape) (a p : O) : Ideal (MvPolynomial Param O) :=
  Ideal.span (Set.range (equations w a p))

/-- The component of the chart of labelled Hodge–Tate weight `(2,1)` at this embedding. -/
noncomputable def componentIdeal21 (w : Shape) (a p : O) : Ideal (MvPolynomial Param O) :=
  ideal w a p ⊔ Ideal.span {factor21 w a p}

/-- The component of the chart of labelled Hodge–Tate weight `(3,0)` at this embedding. -/
noncomputable def componentIdeal30 (w : Shape) (a p : O) : Ideal (MvPolynomial Param O) :=
  ideal w a p ⊔ Ideal.span {factor30 w a p}

theorem middleCoeff_def (a : O) :
    middleCoeff a = a * (a - 1) * Ring.inverse ((a - 2) * (a + 1)) := (rfl)

/-- When `(a - 2) (a + 1)` is a unit, `1 - middleCoeff a = -2 / ((a - 2) (a + 1))`. -/
theorem one_sub_middleCoeff {a : O} (ha : IsUnit ((a - 2) * (a + 1))) :
    1 - middleCoeff a = -2 * Ring.inverse ((a - 2) * (a + 1)) := by
  rw [middleCoeff_def]
  linear_combination (-1 : O) * Ring.mul_inverse_cancel _ ha

/-- When `2` is a unit, so is `1 - middleCoeff a`. -/
theorem isUnit_one_sub_middleCoeff (a : O) (h2 : IsUnit (2 : O)) :
    IsUnit (1 - middleCoeff a) := by
  by_cases ha : IsUnit ((a - 2) * (a + 1))
  · rw [one_sub_middleCoeff ha]
    exact h2.neg.mul ha.ringInverse
  · simp [middleCoeff_def, Ring.inverse_non_unit _ ha]

/-- `middleCoeff a` is a unit when `a`, `a - 1`, `a - 2` and `a + 1` are. -/
theorem isUnit_middleCoeff {a : O} (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    IsUnit (middleCoeff a) := by
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ :
      ((IsUnit a ∧ IsUnit (a - 1)) ∧ IsUnit (a - 2)) ∧ IsUnit (a + 1) := by
    simpa only [IsUnit.mul_iff] using ha
  exact middleCoeff_def a ▸ (h₀.mul h₁).mul (h₂.mul h₃).ringInverse

@[simp] theorem factor21_t21 (a p : O) :
    factor21 .t21 a p = (X .u * X .x : MvPolynomial Param O) := (rfl)

@[simp] theorem factor21_wt21 (a p : O) :
    factor21 .wt21 a p = (X .x * X .y + C p : MvPolynomial Param O) := (rfl)

@[simp] theorem factor21_t12 (a p : O) :
    factor21 .t12 a p = (X .d * X .y : MvPolynomial Param O) := (rfl)

@[simp] theorem factor30_t21 (a p : O) :
    factor30 .t21 a p = C ((a - 1) * (a - 2)) * (X .x * X .y) - C (2 * p) := (rfl)

@[simp] theorem factor30_wt21 (a p : O) :
    factor30 .wt21 a p = C (middleCoeff a) * (X .x * X .y) + C p := (rfl)

@[simp] theorem factor30_t12 (a p : O) :
    factor30 .t12 a p = C (a * (a + 1)) * (X .x * X .y) - C (2 * p) := (rfl)

/-- The equations of the chart of shape `t^(2,1)`. -/
theorem equations_t21 (a p : O) : equations .t21 a p =
    ![X (.solved 0) + C (a - 2) * X .u * (X .x * X .y),
      X (.solved 1) - C (a - 1) * X .d * (X .x * X .y),
      X (.solved 2) + C ((a - 1) * (a - 2) * Ring.inverse a) * X .d * (X .x * X .y) * X .y,
      X (.solved 3) - X .u * (X .x * X .y) *
        (C ((a - 1) ^ 2 * (a - 2) * Ring.inverse a) * (X .x * X .y) - C p),
      factor21 .t21 a p * factor30 .t21 a p] := (rfl)

/-- The equations of the chart of shape `w t^(2,1)`. -/
theorem equations_wt21 (a p : O) : equations .wt21 a p =
    ![X (.solved 0) + C (a - 1) * X .d * (X .x * X .y + C p),
      X (.solved 1) - C a * X .u * (X .x * X .y + C p),
      X (.solved 2) + C (a * (a - 1) * Ring.inverse (a + 1)) * X .u * X .x * (X .x * X .y + C p),
      X (.solved 3) - C (a * (a - 1) * Ring.inverse (a - 2)) * X .d * X .y * (X .x * X .y + C p),
      factor21 .wt21 a p * factor30 .wt21 a p] := (rfl)

/-- The equations of the chart of shape `t^(1,2)`. -/
theorem equations_t12 (a p : O) : equations .t12 a p =
    ![X (.solved 0) - C (a + 1) * X .d * (X .x * X .y),
      X (.solved 1) + C a * X .u * (X .x * X .y),
      X (.solved 2) - C (a * (a + 1) * Ring.inverse (a - 1)) * X .u * X .x * (X .x * X .y),
      X (.solved 3) - X .d * (X .x * X .y) *
        (C (a ^ 2 * (a + 1) * Ring.inverse (a - 1)) * (X .x * X .y) - C p),
      factor21 .t12 a p * factor30 .t12 a p] := (rfl)

/-- The last chart equation `G₅` is the product of the two component factors. -/
@[simp] theorem equations_four (w : Shape) (a p : O) :
    equations w a p 4 = factor21 w a p * factor30 w a p := by
  cases w <;> rfl

theorem ideal_def (w : Shape) (a p : O) :
    ideal w a p = Ideal.span (Set.range (equations w a p)) := (rfl)

theorem equations_mem_ideal (w : Shape) (a p : O) (i : Fin 5) :
    equations w a p i ∈ ideal w a p :=
  Ideal.subset_span (Set.mem_range_self i)

/-- An ideal contains the chart ideal exactly when it contains the five chart equations. -/
theorem ideal_le_iff (w : Shape) (a p : O) (I : Ideal (MvPolynomial Param O)) :
    ideal w a p ≤ I ↔ ∀ i, equations w a p i ∈ I := by
  rw [ideal_def, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe]

theorem componentIdeal21_def (w : Shape) (a p : O) :
    componentIdeal21 w a p = ideal w a p ⊔ Ideal.span {factor21 w a p} := (rfl)

theorem componentIdeal30_def (w : Shape) (a p : O) :
    componentIdeal30 w a p = ideal w a p ⊔ Ideal.span {factor30 w a p} := (rfl)

theorem ideal_le_componentIdeal21 (w : Shape) (a p : O) : ideal w a p ≤ componentIdeal21 w a p :=
  le_sup_left

theorem ideal_le_componentIdeal30 (w : Shape) (a p : O) : ideal w a p ≤ componentIdeal30 w a p :=
  le_sup_left

theorem factor21_mem_componentIdeal21 (w : Shape) (a p : O) :
    factor21 w a p ∈ componentIdeal21 w a p :=
  Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem factor30_mem_componentIdeal30 (w : Shape) (a p : O) :
    factor30 w a p ∈ componentIdeal30 w a p :=
  Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- The product of the two component ideals lies in the chart ideal, so every prime ideal
containing the chart ideal contains one of the two components. -/
theorem componentIdeal21_mul_componentIdeal30_le (w : Shape) (a p : O) :
    componentIdeal21 w a p * componentIdeal30 w a p ≤ ideal w a p := by
  rw [componentIdeal21_def, componentIdeal30_def, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
  refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_le, Set.singleton_subset_iff,
    ← equations_four]
  exact equations_mem_ideal w a p 4

/-! ### Change of coefficients

A local homomorphism `f : O →+* O'`, such as the inclusion of the integers of a finite extension
of `p`-adic fields, commutes with `Ring.inverse`. So it sends the equations, the chart ideal and
the component ideals of the chart with constant `a` to those with constant `f a`. -/

section Map

variable {O' : Type*} [CommRing O'] (f : O →+* O')

@[simp] theorem map_factor21 (w : Shape) (a p : O) :
    MvPolynomial.map f (factor21 w a p) = factor21 w (f a) (f p) := by
  cases w <;> simp

variable [IsLocalHom f]

@[simp] theorem map_middleCoeff (a : O) : f (middleCoeff a) = middleCoeff (f a) := by
  simp [middleCoeff_def, map_ringInverse, map_ofNat]

@[simp] theorem map_factor30 (w : Shape) (a p : O) :
    MvPolynomial.map f (factor30 w a p) = factor30 w (f a) (f p) := by
  cases w <;> simp [map_ofNat]

@[simp] theorem map_equations (w : Shape) (a p : O) (i : Fin 5) :
    MvPolynomial.map f (equations w a p i) = equations w (f a) (f p) i := by
  cases w <;> fin_cases i <;>
    simp [equations_t21, equations_wt21, equations_t12, map_ringInverse, map_ofNat]

/-- Along a local homomorphism `f`, the chart ideal with constant `a` extends to the chart ideal
with constant `f a`. -/
@[simp]
theorem map_ideal (w : Shape) (a p : O) :
    Ideal.map (MvPolynomial.map f) (ideal w a p) = ideal w (f a) (f p) := by
  rw [ideal_def, ideal_def, Ideal.map_span, ← Set.range_comp]
  simp [Function.comp_def]

/-- Along a local homomorphism `f`, the `(2,1)` component ideal with constants `a`, `p` extends to
the one with constants `f a`, `f p`. -/
@[simp]
theorem map_componentIdeal21 (w : Shape) (a p : O) :
    Ideal.map (MvPolynomial.map f) (componentIdeal21 w a p) = componentIdeal21 w (f a) (f p) := by
  rw [componentIdeal21_def, componentIdeal21_def, Ideal.map_sup, map_ideal, Ideal.map_span,
    Set.image_singleton, map_factor21]

/-- Along a local homomorphism `f`, the `(3,0)` component ideal with constants `a`, `p` extends to
the one with constants `f a`, `f p`. -/
@[simp]
theorem map_componentIdeal30 (w : Shape) (a p : O) :
    Ideal.map (MvPolynomial.map f) (componentIdeal30 w a p) = componentIdeal30 w (f a) (f p) := by
  rw [componentIdeal30_def, componentIdeal30_def, Ideal.map_sup, map_ideal, Ideal.map_span,
    Set.image_singleton, map_factor30]

end Map

end TauCeti.GaugeChart
