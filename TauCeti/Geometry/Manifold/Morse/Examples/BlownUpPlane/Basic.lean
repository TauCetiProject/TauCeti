/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.NormSq
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The circle-invariant height on the plane blown up at a point, in charts

The blow-up of `ℂP²` at `[0 : 1 : 0]` is the incidence surface

`B = {([z₀ : z₁ : z₂], [a : b]) | z₀ b = z₂ a} ⊆ ℂP² × ℂP¹`.

Its projection to `ℂP²` is an isomorphism away from `[0 : 1 : 0]`, over which it has the
exceptional sphere `E = {[0 : 1 : 0]} × ℂP¹`. The circle acts on `B` by

`t • ([z₀ : z₁ : z₂], [a : b]) = ([e^{it} z₀ : z₁ : e^{-it} z₂], [e^{it} a : e^{-it} b])`,

and, for a real parameter `ε`, the function

`f = -(|z₀|² - |z₂|²) / (|z₀|² + |z₁|² + |z₂|²) - ε (|a|² - |b|²) / (|a|² + |b|²)`

is invariant. For `0 < ε`, up to normalization and sign conventions, it is expected to be a moment
map of this action for the restriction to `B` of the Kähler form `pr₁^* ω_FS + ε pr₂^* ω_FS` of
`ℂP² × ℂP¹`; that identification is not proved here and plays no role below.

This file works in homogeneous coordinates: `B` is the set `TauCeti.blownUpPlane` of pairs of
nonzero vectors `(z, w) ∈ ℂ³ × ℂ²` with `z₀ w₁ = z₂ w₀`, which is invariant under independent
rescaling of `z` and `w` (`TauCeti.smul_mem_blownUpPlane_iff`), and `f` is
`TauCeti.blownUpPlaneHeight ε`, which is invariant under the same rescalings
(`TauCeti.blownUpPlaneHeight_smul`) and under the circle action
(`TauCeti.blownUpPlaneHeight_circleAction`).

The fixed points of the action are the two poles `([0 : 1 : 0], [1 : 0])` and
`([0 : 1 : 0], [0 : 1])` of `E` and the points `([1 : 0 : 0], [1 : 0])` and
`([0 : 0 : 1], [0 : 1])`. Around each one, `B` has an affine chart by `ℂ × ℂ`:

* `(u, v) ↦ ([u : 1 : u v], [1 : v])` at the lower pole of `E`
  (`TauCeti.blownUpPlaneLowerPoleChart`), where `E` is `u = 0`;
* `(s, w) ↦ ([s w : 1 : w], [s : 1])` at the upper pole of `E`
  (`TauCeti.blownUpPlaneUpperPoleChart`), where `E` is `w = 0`;
* `(x, y) ↦ ([1 : x : y], [1 : y])` at `([1 : 0 : 0], [1 : 0])` (`TauCeti.blownUpPlaneMinChart`);
* `(x, y) ↦ ([x : y : 1], [x : 1])` at `([0 : 0 : 1], [0 : 1])` (`TauCeti.blownUpPlaneMaxChart`).

Each chart lands in `B`, and every point of `B` in the corresponding affine open set is a rescaling
of a chart point (for instance `TauCeti.exists_eq_smul_blownUpPlaneLowerPoleChart`). In the pole
charts the circle acts linearly with weights `(1, -2)` and `(2, -1)`
(`TauCeti.blownUpPlaneCircleAction_lowerPoleChart`,
`TauCeti.blownUpPlaneCircleAction_upperPoleChart`): along `E` the weight is `∓2`, normal to it
`±1`.

In each chart `f` is a function `g (‖p.1‖ ², ‖p.2‖ ²)` of the two squared moduli, so its Hessian at
the origin is read off from the partial derivatives of `g`
(`TauCeti.hessianQuadraticForm_comp_norm_sq_prod_zero`). This gives the critical values and
Hessians

| fixed point | value | Hessian at `0` | Morse index |
|---|---|---|---|
| lower pole | `-ε` | `-2 ‖v₁‖² + 4 ε ‖v₂‖²` | `2` for `0 ≤ ε` |
| upper pole | `ε` | `-4 ε ‖v₁‖² + 2 ‖v₂‖²` | `2` for `0 < ε` |
| `([1 : 0 : 0], [1 : 0])` | `-1 - ε` | `2 ‖v₁‖² + 4 (1 + ε) ‖v₂‖²` | `0` for `-1 ≤ ε` |
| `([0 : 0 : 1], [0 : 1])` | `1 + ε` | `-4 (1 + ε) ‖v₁‖² - 2 ‖v₂‖²` | `4` for `-1 < ε` |

and the critical points are nondegenerate when `ε ≠ 0`, respectively `ε ≠ -1`. In particular for
`0 < ε` both poles of the exceptional sphere are nondegenerate critical points of the same index
`2`, with values `-ε < ε`. These are the local inputs of the classical observation that this
invariant height admits no invariant Morse–Smale metric. The circle does not fix `E` pointwise; it
acts on `E` with weight `∓2`. But `E` is fixed pointwise by the subgroup of order two (`t = π`),
and is a connected component of that subgroup's fixed set. So the gradient of an invariant
function for an invariant metric is tangent to `E`, and the gradient lines inside `E` join two
critical points of equal index. The fixed points of the action and the fixed set of the subgroup
of order two are described in `TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.FixedPoints`;
that argument itself is not formalized.

For `0 < ε` the centre is moreover the only critical point in each chart
(`TauCeti.fderiv_blownUpPlaneHeight_comp_lowerPoleChart_eq_zero_iff` and its analogues): in each
chart one partial derivative of `g` never vanishes, and the other does not vanish once the
corresponding coordinate is zero. Since the four charts cover `B`, the height is a Morse function
on `B` with exactly these four critical points
(`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Morse`).
-/

public section

open Complex

namespace TauCeti

/-! ### The incidence surface, the height and the circle action -/

/-- The plane blown up at `[0 : 1 : 0]`, in homogeneous coordinates: the pairs `(z, w)` of nonzero
vectors of `ℂ³` and `ℂ²` with `z₀ w₁ = z₂ w₀`, that is `([z₀ : z₁ : z₂], [w₀ : w₁])` lies on the
incidence surface in `ℂP² × ℂP¹`. -/
def blownUpPlane : Set ((Fin 3 → ℂ) × (Fin 2 → ℂ)) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 0 * p.2 1 = p.1 2 * p.2 0}

theorem mem_blownUpPlane_iff {p : (Fin 3 → ℂ) × (Fin 2 → ℂ)} :
    p ∈ blownUpPlane ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 0 * p.2 1 = p.1 2 * p.2 0 :=
  (Iff.rfl)

/-- The blown-up plane is invariant under rescaling of either homogeneous coordinate vector. -/
@[simp]
theorem smul_mem_blownUpPlane_iff {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) {z : Fin 3 → ℂ}
    {w : Fin 2 → ℂ} : (c • z, d • w) ∈ blownUpPlane ↔ (z, w) ∈ blownUpPlane := by
  simp only [mem_blownUpPlane_iff, ne_eq, smul_eq_zero, hc, hd, false_or, Pi.smul_apply,
    smul_eq_mul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [show c * z 0 * (d * w 1) = c * d * (z 0 * w 1) by ring,
    show c * z 2 * (d * w 0) = c * d * (z 2 * w 0) by ring,
    mul_right_inj' (mul_ne_zero hc hd)]

/-- The circle-invariant height on the blown-up plane in homogeneous coordinates,
`-(|z₀|² - |z₂|²) / (|z₀|² + |z₁|² + |z₂|²) - ε (|w₀|² - |w₁|²) / (|w₀|² + |w₁|²)`. -/
noncomputable def blownUpPlaneHeight (ε : ℝ) (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) : ℝ :=
  -(‖p.1 0‖ ^ 2 - ‖p.1 2‖ ^ 2) / (‖p.1 0‖ ^ 2 + ‖p.1 1‖ ^ 2 + ‖p.1 2‖ ^ 2) -
    ε * (‖p.2 0‖ ^ 2 - ‖p.2 1‖ ^ 2) / (‖p.2 0‖ ^ 2 + ‖p.2 1‖ ^ 2)

variable {ε : ℝ}

theorem blownUpPlaneHeight_def (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    blownUpPlaneHeight ε p =
      -(‖p.1 0‖ ^ 2 - ‖p.1 2‖ ^ 2) / (‖p.1 0‖ ^ 2 + ‖p.1 1‖ ^ 2 + ‖p.1 2‖ ^ 2) -
        ε * (‖p.2 0‖ ^ 2 - ‖p.2 1‖ ^ 2) / (‖p.2 0‖ ^ 2 + ‖p.2 1‖ ^ 2) :=
  (rfl)

/-- The height does not depend on the choice of homogeneous coordinates. -/
@[simp]
theorem blownUpPlaneHeight_smul {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (z : Fin 3 → ℂ)
    (w : Fin 2 → ℂ) : blownUpPlaneHeight ε (c • z, d • w) = blownUpPlaneHeight ε (z, w) := by
  simp only [blownUpPlaneHeight_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  -- each quotient has numerator and denominator scaled by `‖c‖ ^ 2`, respectively `‖d‖ ^ 2`
  congr 1
  · convert mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hc)) using 2 <;> ring
  · convert mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)) using 2 <;> ring

/-- The circle action `([z₀ : z₁ : z₂], [w₀ : w₁]) ↦ ([e^{it} z₀ : z₁ : e^{-it} z₂],
[e^{it} w₀ : e^{-it} w₁])` on homogeneous coordinates of the blown-up plane. -/
noncomputable def blownUpPlaneCircleAction (t : ℝ) (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    (Fin 3 → ℂ) × (Fin 2 → ℂ) :=
  (![exp (t * I) * p.1 0, p.1 1, exp (-(t * I)) * p.1 2],
    ![exp (t * I) * p.2 0, exp (-(t * I)) * p.2 1])

@[simp]
theorem blownUpPlaneCircleAction_fst (t : ℝ) (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    (blownUpPlaneCircleAction t p).1 = ![exp (t * I) * p.1 0, p.1 1, exp (-(t * I)) * p.1 2] :=
  (rfl)

@[simp]
theorem blownUpPlaneCircleAction_snd (t : ℝ) (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    (blownUpPlaneCircleAction t p).2 = ![exp (t * I) * p.2 0, exp (-(t * I)) * p.2 1] :=
  (rfl)

@[simp]
theorem blownUpPlaneCircleAction_zero (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    blownUpPlaneCircleAction 0 p = p := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [blownUpPlaneCircleAction]

/-- The circle action is an action of the additive group `ℝ`. -/
theorem blownUpPlaneCircleAction_add (s t : ℝ) (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    blownUpPlaneCircleAction (s + t) p =
      blownUpPlaneCircleAction s (blownUpPlaneCircleAction t p) := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    simp [blownUpPlaneCircleAction, add_mul, exp_add, mul_assoc, mul_left_comm]

/-- The circle action preserves the blown-up plane. -/
theorem blownUpPlaneCircleAction_mem_blownUpPlane {p : (Fin 3 → ℂ) × (Fin 2 → ℂ)}
    (hp : p ∈ blownUpPlane) (t : ℝ) : blownUpPlaneCircleAction t p ∈ blownUpPlane := by
  obtain ⟨h₁, h₂, h⟩ := hp
  refine ⟨fun h₀ ↦ h₁ ?_, fun h₀ ↦ h₂ ?_, ?_⟩
  · funext i
    have h := congrFun h₀ i
    fin_cases i <;> simpa [blownUpPlaneCircleAction, exp_ne_zero] using h
  · funext i
    have h := congrFun h₀ i
    fin_cases i <;> simpa [blownUpPlaneCircleAction, exp_ne_zero] using h
  · simp only [blownUpPlaneCircleAction, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
    linear_combination exp (t * I) * exp (-(t * I)) * h

/-- The circle action keeps the first homogeneous coordinate vector nonzero. -/
theorem blownUpPlaneCircleAction_fst_ne_zero (t : ℝ) {p : (Fin 3 → ℂ) × (Fin 2 → ℂ)}
    (hp : p.1 ≠ 0) : (blownUpPlaneCircleAction t p).1 ≠ 0 := fun h₀ ↦ hp <| funext fun i ↦ by
  have h := congrFun h₀ i
  fin_cases i <;> simpa [blownUpPlaneCircleAction, exp_ne_zero] using h

/-- The circle action keeps the second homogeneous coordinate vector nonzero. -/
theorem blownUpPlaneCircleAction_snd_ne_zero (t : ℝ) {p : (Fin 3 → ℂ) × (Fin 2 → ℂ)}
    (hp : p.2 ≠ 0) : (blownUpPlaneCircleAction t p).2 ≠ 0 := fun h₀ ↦ hp <| funext fun i ↦ by
  have h := congrFun h₀ i
  fin_cases i <;> simpa [blownUpPlaneCircleAction, exp_ne_zero] using h

/-- The height is invariant under the circle action. -/
@[simp]
theorem blownUpPlaneHeight_circleAction (t : ℝ) (p : (Fin 3 → ℂ) × (Fin 2 → ℂ)) :
    blownUpPlaneHeight ε (blownUpPlaneCircleAction t p) = blownUpPlaneHeight ε p := by
  simp [blownUpPlaneHeight_def, norm_exp]

/-! ### The four affine charts around the fixed points -/

/-- The chart `(u, v) ↦ ([u : 1 : u v], [1 : v])` of the blown-up plane around the lower pole
`([0 : 1 : 0], [1 : 0])` of the exceptional sphere, which is `u = 0` in this chart. -/
def blownUpPlaneLowerPoleChart (q : ℂ × ℂ) : (Fin 3 → ℂ) × (Fin 2 → ℂ) :=
  (![q.1, 1, q.1 * q.2], ![1, q.2])

/-- The chart `(s, w) ↦ ([s w : 1 : w], [s : 1])` of the blown-up plane around the upper pole
`([0 : 1 : 0], [0 : 1])` of the exceptional sphere, which is `w = 0` in this chart. -/
def blownUpPlaneUpperPoleChart (q : ℂ × ℂ) : (Fin 3 → ℂ) × (Fin 2 → ℂ) :=
  (![q.1 * q.2, 1, q.2], ![q.1, 1])

/-- The chart `(x, y) ↦ ([1 : x : y], [1 : y])` of the blown-up plane around the fixed point
`([1 : 0 : 0], [1 : 0])`. The name refers to the case `-1 < ε`, where the height has Morse
index `0` there (`TauCeti.morseIndex_blownUpPlaneHeight_comp_minChart`). -/
def blownUpPlaneMinChart (q : ℂ × ℂ) : (Fin 3 → ℂ) × (Fin 2 → ℂ) :=
  (![1, q.1, q.2], ![1, q.2])

/-- The chart `(x, y) ↦ ([x : y : 1], [x : 1])` of the blown-up plane around the fixed point
`([0 : 0 : 1], [0 : 1])`. The name refers to the case `-1 < ε`, where the height has Morse
index `4` there (`TauCeti.morseIndex_blownUpPlaneHeight_comp_maxChart`). -/
def blownUpPlaneMaxChart (q : ℂ × ℂ) : (Fin 3 → ℂ) × (Fin 2 → ℂ) :=
  (![q.1, q.2, 1], ![q.1, 1])

@[simp]
theorem blownUpPlaneLowerPoleChart_fst (q : ℂ × ℂ) :
    (blownUpPlaneLowerPoleChart q).1 = ![q.1, 1, q.1 * q.2] :=
  (rfl)

@[simp]
theorem blownUpPlaneLowerPoleChart_snd (q : ℂ × ℂ) :
    (blownUpPlaneLowerPoleChart q).2 = ![1, q.2] :=
  (rfl)

@[simp]
theorem blownUpPlaneUpperPoleChart_fst (q : ℂ × ℂ) :
    (blownUpPlaneUpperPoleChart q).1 = ![q.1 * q.2, 1, q.2] :=
  (rfl)

@[simp]
theorem blownUpPlaneUpperPoleChart_snd (q : ℂ × ℂ) :
    (blownUpPlaneUpperPoleChart q).2 = ![q.1, 1] :=
  (rfl)

@[simp]
theorem blownUpPlaneMinChart_fst (q : ℂ × ℂ) :
    (blownUpPlaneMinChart q).1 = ![1, q.1, q.2] :=
  (rfl)

@[simp]
theorem blownUpPlaneMinChart_snd (q : ℂ × ℂ) :
    (blownUpPlaneMinChart q).2 = ![1, q.2] :=
  (rfl)

@[simp]
theorem blownUpPlaneMaxChart_fst (q : ℂ × ℂ) :
    (blownUpPlaneMaxChart q).1 = ![q.1, q.2, 1] :=
  (rfl)

@[simp]
theorem blownUpPlaneMaxChart_snd (q : ℂ × ℂ) :
    (blownUpPlaneMaxChart q).2 = ![q.1, 1] :=
  (rfl)

theorem blownUpPlaneLowerPoleChart_mem_blownUpPlane (q : ℂ × ℂ) :
    blownUpPlaneLowerPoleChart q ∈ blownUpPlane :=
  ⟨fun h ↦ one_ne_zero (congrFun h 1), fun h ↦ one_ne_zero (congrFun h 0), by
    simp [blownUpPlaneLowerPoleChart]⟩

theorem blownUpPlaneUpperPoleChart_mem_blownUpPlane (q : ℂ × ℂ) :
    blownUpPlaneUpperPoleChart q ∈ blownUpPlane :=
  ⟨fun h ↦ one_ne_zero (congrFun h 1), fun h ↦ one_ne_zero (congrFun h 1), by
    simp [blownUpPlaneUpperPoleChart, mul_comm]⟩

theorem blownUpPlaneMinChart_mem_blownUpPlane (q : ℂ × ℂ) :
    blownUpPlaneMinChart q ∈ blownUpPlane :=
  ⟨fun h ↦ one_ne_zero (congrFun h 0), fun h ↦ one_ne_zero (congrFun h 0), by
    simp [blownUpPlaneMinChart]⟩

theorem blownUpPlaneMaxChart_mem_blownUpPlane (q : ℂ × ℂ) :
    blownUpPlaneMaxChart q ∈ blownUpPlane :=
  ⟨fun h ↦ one_ne_zero (congrFun h 2), fun h ↦ one_ne_zero (congrFun h 1), by
    simp [blownUpPlaneMaxChart, mul_comm]⟩

/-- Every point of the blown-up plane with `z₁ ≠ 0` and `w₀ ≠ 0` is a rescaling of a point of the
lower pole chart. -/
theorem exists_eq_smul_blownUpPlaneLowerPoleChart {p : (Fin 3 → ℂ) × (Fin 2 → ℂ)}
    (hp : p ∈ blownUpPlane) (h₁ : p.1 1 ≠ 0) (h₂ : p.2 0 ≠ 0) :
    ∃ q : ℂ × ℂ, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      p = (c • (blownUpPlaneLowerPoleChart q).1, d • (blownUpPlaneLowerPoleChart q).2) := by
  refine ⟨(p.1 0 / p.1 1, p.2 1 / p.2 0), p.1 1, p.2 0, h₁, h₂,
    Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩ <;> fin_cases i
  · simp
    field_simp
  · simp
  · -- the coordinate `z₂ = z₀ w₁ / w₀` is where the incidence relation enters
    simp
    field_simp
    linear_combination -hp.2.2
  · simp
  · simp
    field_simp

/-- Every point of the blown-up plane with `z₁ ≠ 0` and `w₁ ≠ 0` is a rescaling of a point of the
upper pole chart. -/
theorem exists_eq_smul_blownUpPlaneUpperPoleChart {p : (Fin 3 → ℂ) × (Fin 2 → ℂ)}
    (hp : p ∈ blownUpPlane) (h₁ : p.1 1 ≠ 0) (h₂ : p.2 1 ≠ 0) :
    ∃ q : ℂ × ℂ, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      p = (c • (blownUpPlaneUpperPoleChart q).1, d • (blownUpPlaneUpperPoleChart q).2) := by
  refine ⟨(p.2 0 / p.2 1, p.1 2 / p.1 1), p.1 1, p.2 1, h₁, h₂,
    Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩ <;> fin_cases i
  · -- the coordinate `z₀ = z₂ w₀ / w₁` is where the incidence relation enters
    simp
    field_simp
    linear_combination hp.2.2
  · simp
  · simp
    field_simp
  · simp
    field_simp
  · simp

/-- Every point of the blown-up plane with `z₀ ≠ 0` and `w₀ ≠ 0` is a rescaling of a point of the
chart around `([1 : 0 : 0], [1 : 0])`. -/
theorem exists_eq_smul_blownUpPlaneMinChart {p : (Fin 3 → ℂ) × (Fin 2 → ℂ)}
    (hp : p ∈ blownUpPlane) (h₁ : p.1 0 ≠ 0) (h₂ : p.2 0 ≠ 0) :
    ∃ q : ℂ × ℂ, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      p = (c • (blownUpPlaneMinChart q).1, d • (blownUpPlaneMinChart q).2) := by
  refine ⟨(p.1 1 / p.1 0, p.1 2 / p.1 0), p.1 0, p.2 0, h₁, h₂,
    Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩ <;> fin_cases i
  · simp
  · simp
    field_simp
  · simp
    field_simp
  · simp
  · -- the coordinate `w₁ = z₂ w₀ / z₀` is where the incidence relation enters
    simp
    field_simp
    linear_combination hp.2.2

/-- Every point of the blown-up plane with `z₂ ≠ 0` and `w₁ ≠ 0` is a rescaling of a point of the
chart around `([0 : 0 : 1], [0 : 1])`. -/
theorem exists_eq_smul_blownUpPlaneMaxChart {p : (Fin 3 → ℂ) × (Fin 2 → ℂ)}
    (hp : p ∈ blownUpPlane) (h₁ : p.1 2 ≠ 0) (h₂ : p.2 1 ≠ 0) :
    ∃ q : ℂ × ℂ, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      p = (c • (blownUpPlaneMaxChart q).1, d • (blownUpPlaneMaxChart q).2) := by
  refine ⟨(p.1 0 / p.1 2, p.1 1 / p.1 2), p.1 2, p.2 1, h₁, h₂,
    Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩ <;> fin_cases i
  · simp
    field_simp
  · simp
    field_simp
  · simp
  · -- the coordinate `w₀ = z₀ w₁ / z₂` is where the incidence relation enters
    simp
    field_simp
    linear_combination -hp.2.2
  · simp

/-- In the lower pole chart the circle acts linearly with weights `1` normal to the exceptional
sphere and `-2` along it: up to rescaling of the `ℂ²` coordinate vector by `e^{it}`, the point
`(u, v)` moves to `(e^{it} u, e^{-2it} v)`. -/
theorem blownUpPlaneCircleAction_lowerPoleChart (t : ℝ) (q : ℂ × ℂ) :
    blownUpPlaneCircleAction t (blownUpPlaneLowerPoleChart q) =
      ((blownUpPlaneLowerPoleChart (exp (t * I) * q.1, exp (-(2 * t * I)) * q.2)).1,
        exp (t * I) •
          (blownUpPlaneLowerPoleChart (exp (t * I) * q.1, exp (-(2 * t * I)) * q.2)).2) := by
  have he : exp (-(t * I)) = exp (t * I) * exp (-(2 * t * I)) := by
    rw [← exp_add]
    congr 1
    ring
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
  · simp
  · simp
  · simp [he]
    ring
  · simp
  · simp [he]
    ring

/-- In the upper pole chart the circle acts linearly with weights `2` along the exceptional
sphere and `-1` normal to it: up to rescaling of the `ℂ²` coordinate vector by `e^{-it}`, the point
`(s, w)` moves to `(e^{2it} s, e^{-it} w)`. -/
theorem blownUpPlaneCircleAction_upperPoleChart (t : ℝ) (q : ℂ × ℂ) :
    blownUpPlaneCircleAction t (blownUpPlaneUpperPoleChart q) =
      ((blownUpPlaneUpperPoleChart (exp (2 * t * I) * q.1, exp (-(t * I)) * q.2)).1,
        exp (-(t * I)) •
          (blownUpPlaneUpperPoleChart (exp (2 * t * I) * q.1, exp (-(t * I)) * q.2)).2) := by
  have he : exp (t * I) = exp (-(t * I)) * exp (2 * t * I) := by
    rw [← exp_add]
    congr 1
    ring
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
  · simp [he]
    ring
  · simp
  · simp
  · simp [he]
    ring
  · simp

/-! ### The height in the charts -/

theorem blownUpPlaneHeight_lowerPoleChart (q : ℂ × ℂ) :
    blownUpPlaneHeight ε (blownUpPlaneLowerPoleChart q) =
      -(‖q.1‖ ^ 2 - ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) / (‖q.1‖ ^ 2 + 1 + ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) -
        ε * (1 - ‖q.2‖ ^ 2) / (1 + ‖q.2‖ ^ 2) := by
  simp [blownUpPlaneHeight_def, mul_pow]

/-- The height in the lower pole chart, as a function of the two chart coordinates. -/
theorem blownUpPlaneHeight_comp_lowerPoleChart :
    blownUpPlaneHeight ε ∘ blownUpPlaneLowerPoleChart = fun q ↦
      -(‖q.1‖ ^ 2 - ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) / (‖q.1‖ ^ 2 + 1 + ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) -
        ε * (1 - ‖q.2‖ ^ 2) / (1 + ‖q.2‖ ^ 2) :=
  funext blownUpPlaneHeight_lowerPoleChart

theorem blownUpPlaneHeight_upperPoleChart (q : ℂ × ℂ) :
    blownUpPlaneHeight ε (blownUpPlaneUpperPoleChart q) =
      -(‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - ‖q.2‖ ^ 2) / (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 + 1 + ‖q.2‖ ^ 2) -
        ε * (‖q.1‖ ^ 2 - 1) / (‖q.1‖ ^ 2 + 1) := by
  simp [blownUpPlaneHeight_def, mul_pow]

/-- The height in the upper pole chart, as a function of the two chart coordinates. -/
theorem blownUpPlaneHeight_comp_upperPoleChart :
    blownUpPlaneHeight ε ∘ blownUpPlaneUpperPoleChart = fun q ↦
      -(‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - ‖q.2‖ ^ 2) / (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 + 1 + ‖q.2‖ ^ 2) -
        ε * (‖q.1‖ ^ 2 - 1) / (‖q.1‖ ^ 2 + 1) :=
  funext blownUpPlaneHeight_upperPoleChart

theorem blownUpPlaneHeight_minChart (q : ℂ × ℂ) :
    blownUpPlaneHeight ε (blownUpPlaneMinChart q) =
      -(1 - ‖q.2‖ ^ 2) / (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) - ε * (1 - ‖q.2‖ ^ 2) / (1 + ‖q.2‖ ^ 2) := by
  simp [blownUpPlaneHeight_def]

/-- The height in the chart around `([1 : 0 : 0], [1 : 0])`, as a function of the two chart
coordinates. -/
theorem blownUpPlaneHeight_comp_minChart :
    blownUpPlaneHeight ε ∘ blownUpPlaneMinChart = fun q ↦
      -(1 - ‖q.2‖ ^ 2) / (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) - ε * (1 - ‖q.2‖ ^ 2) / (1 + ‖q.2‖ ^ 2) :=
  funext blownUpPlaneHeight_minChart

theorem blownUpPlaneHeight_maxChart (q : ℂ × ℂ) :
    blownUpPlaneHeight ε (blownUpPlaneMaxChart q) =
      -(‖q.1‖ ^ 2 - 1) / (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + 1) - ε * (‖q.1‖ ^ 2 - 1) / (‖q.1‖ ^ 2 + 1) := by
  simp [blownUpPlaneHeight_def]

/-- The height in the chart around `([0 : 0 : 1], [0 : 1])`, as a function of the two chart
coordinates. -/
theorem blownUpPlaneHeight_comp_maxChart :
    blownUpPlaneHeight ε ∘ blownUpPlaneMaxChart = fun q ↦
      -(‖q.1‖ ^ 2 - 1) / (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 + 1) - ε * (‖q.1‖ ^ 2 - 1) / (‖q.1‖ ^ 2 + 1) :=
  funext blownUpPlaneHeight_maxChart

/-- The height at the lower pole of the exceptional sphere is `-ε`. -/
@[simp]
theorem blownUpPlaneHeight_lowerPoleChart_zero :
    blownUpPlaneHeight ε (blownUpPlaneLowerPoleChart 0) = -ε := by
  simp [blownUpPlaneHeight_lowerPoleChart]

/-- The height at the upper pole of the exceptional sphere is `ε`. -/
@[simp]
theorem blownUpPlaneHeight_upperPoleChart_zero :
    blownUpPlaneHeight ε (blownUpPlaneUpperPoleChart 0) = ε := by
  simp [blownUpPlaneHeight_upperPoleChart]

/-- The height at `([1 : 0 : 0], [1 : 0])` is `-1 - ε`. -/
@[simp]
theorem blownUpPlaneHeight_minChart_zero :
    blownUpPlaneHeight ε (blownUpPlaneMinChart 0) = -1 - ε := by
  simp [blownUpPlaneHeight_minChart]

/-- The height at `([0 : 0 : 1], [0 : 1])` is `1 + ε`. -/
@[simp]
theorem blownUpPlaneHeight_maxChart_zero :
    blownUpPlaneHeight ε (blownUpPlaneMaxChart 0) = 1 + ε := by
  simp [blownUpPlaneHeight_maxChart]

/-! ### Profiles of the height in the charts and their partial derivatives -/

private theorem contDiffAt_lowerProfile :
    ContDiffAt ℝ 2 (fun x : ℝ × ℝ ↦ -(x.1 - x.1 * x.2) / (x.1 + 1 + x.1 * x.2) -
      ε * (1 - x.2) / (1 + x.2)) 0 := by
  fun_prop (disch := simp)

private theorem contDiffAt_upperProfile :
    ContDiffAt ℝ 2 (fun x : ℝ × ℝ ↦ -(x.1 * x.2 - x.2) / (x.1 * x.2 + 1 + x.2) -
      ε * (x.1 - 1) / (x.1 + 1)) 0 := by
  fun_prop (disch := simp)

private theorem contDiffAt_minProfile :
    ContDiffAt ℝ 2 (fun x : ℝ × ℝ ↦ -(1 - x.2) / (1 + x.1 + x.2) -
      ε * (1 - x.2) / (1 + x.2)) 0 := by
  fun_prop (disch := simp)

private theorem contDiffAt_maxProfile :
    ContDiffAt ℝ 2 (fun x : ℝ × ℝ ↦ -(x.1 - 1) / (x.1 + x.2 + 1) -
      ε * (x.1 - 1) / (x.1 + 1)) 0 := by
  fun_prop (disch := simp)

/-! The partial derivatives of the profiles at a point `(a, b)` of squared moduli, `0 ≤ a` and
`0 ≤ b`, and at the origin. -/

section Profile

variable {a b : ℝ}

private theorem hasDerivAt_lowerProfile_fst (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (fun x : ℝ ↦ -(x - x * b) / (x + 1 + x * b) - ε * (1 - b) / (1 + b))
      (-(1 - b) / (a + 1 + a * b) ^ 2) a := by
  have hx := hasDerivAt_id' a
  convert ((hx.mul_const (b - 1)).div ((hx.mul_const (1 + b)).add_const 1)
    (by positivity)).sub_const (ε * (1 - b) / (1 + b)) using 1
  · ext x
    simp only [Pi.div_apply]
    ring
  · field_simp
    ring

private theorem hasDerivAt_lowerProfile_snd (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (fun y : ℝ ↦ -(a - a * y) / (a + 1 + a * y) - ε * (1 - y) / (1 + y))
      ((a + 2 * a ^ 2) / (a + 1 + a * b) ^ 2 + 2 * ε / (1 + b) ^ 2) b := by
  have hD : a + 1 + a * b ≠ 0 := by positivity
  have hE : 1 + b ≠ 0 := by positivity
  have hy := hasDerivAt_id' b
  convert (((hy.const_mul a).sub_const a).div ((hy.const_mul a).const_add (a + 1))
    (by positivity)).sub (((hy.const_mul ε).const_sub ε).div (hy.const_add 1)
      (by positivity)) using 1
  · ext y
    simp only [Pi.sub_apply, Pi.div_apply]
    ring
  · field_simp
    ring

private theorem hasDerivAt_upperProfile_fst (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (fun x : ℝ ↦ -(x * b - b) / (x * b + 1 + b) - ε * (x - 1) / (x + 1))
      (-((b + 2 * b ^ 2) / (a * b + 1 + b) ^ 2 + 2 * ε / (a + 1) ^ 2)) a := by
  have hE : a + 1 ≠ 0 := by positivity
  have hx := hasDerivAt_id' a
  convert (((hx.mul_const b).const_sub b).div ((hx.mul_const b).add_const (1 + b))
    (by positivity)).sub (((hx.mul_const ε).sub_const ε).div (hx.add_const 1)
      (by positivity)) using 1
  · ext x
    simp only [Pi.sub_apply, Pi.div_apply]
    ring
  · field_simp
    ring

private theorem hasDerivAt_upperProfile_snd (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (fun y : ℝ ↦ -(a * y - y) / (a * y + 1 + y) - ε * (a - 1) / (a + 1))
      ((1 - a) / (a * b + 1 + b) ^ 2) b := by
  have hD : a * b + 1 + b ≠ 0 := by positivity
  have hy := hasDerivAt_id' b
  convert ((hy.mul_const (1 - a)).div ((hy.mul_const (a + 1)).add_const 1)
    (by positivity)).sub_const (ε * (a - 1) / (a + 1)) using 1
  · ext y
    simp only [Pi.div_apply]
    ring
  · field_simp
    ring

private theorem hasDerivAt_minProfile_fst (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (fun x : ℝ ↦ -(1 - b) / (1 + x + b) - ε * (1 - b) / (1 + b))
      ((1 - b) / (1 + a + b) ^ 2) a := by
  have hD : 1 + a + b ≠ 0 := by positivity
  have hx := hasDerivAt_id' a
  convert ((hasDerivAt_const a (-(1 - b))).div (hx.add_const (1 + b))
    (by positivity)).sub_const (ε * (1 - b) / (1 + b)) using 1
  · ext x
    simp only [Pi.div_apply]
    ring
  · field_simp
    ring

private theorem hasDerivAt_minProfile_snd (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (fun y : ℝ ↦ -(1 - y) / (1 + a + y) - ε * (1 - y) / (1 + y))
      ((2 + a) / (1 + a + b) ^ 2 + 2 * ε / (1 + b) ^ 2) b := by
  have hD : 1 + a + b ≠ 0 := by positivity
  have hE : 1 + b ≠ 0 := by positivity
  have hy := hasDerivAt_id' b
  convert ((hy.sub_const 1).div (hy.const_add (1 + a)) (by positivity)).sub
    (((hy.const_mul ε).const_sub ε).div (hy.const_add 1) (by positivity)) using 1
  · ext y
    simp only [Pi.sub_apply, Pi.div_apply]
    ring
  · field_simp
    ring

private theorem hasDerivAt_maxProfile_fst (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (fun x : ℝ ↦ -(x - 1) / (x + b + 1) - ε * (x - 1) / (x + 1))
      (-((b + 2) / (a + b + 1) ^ 2 + 2 * ε / (a + 1) ^ 2)) a := by
  have hD : a + b + 1 ≠ 0 := by positivity
  have hE : a + 1 ≠ 0 := by positivity
  have hx := hasDerivAt_id' a
  convert ((hx.const_sub 1).div (hx.add_const (b + 1)) (by positivity)).sub
    (((hx.mul_const ε).sub_const ε).div (hx.add_const 1) (by positivity)) using 1
  · ext x
    simp only [Pi.sub_apply, Pi.div_apply]
    ring
  · field_simp
    ring

private theorem hasDerivAt_maxProfile_snd (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasDerivAt (fun y : ℝ ↦ -(a - 1) / (a + y + 1) - ε * (a - 1) / (a + 1))
      ((a - 1) / (a + b + 1) ^ 2) b := by
  have hD : a + b + 1 ≠ 0 := by positivity
  have hy := hasDerivAt_id' b
  convert ((hasDerivAt_const b (-(a - 1))).div (hy.const_add (a + 1))
    (by positivity)).sub_const (ε * (a - 1) / (a + 1)) using 1
  · ext y
    simp only [Pi.div_apply]
    ring
  · field_simp
    ring

end Profile

private theorem hasDerivAt_lowerProfile_fst_zero :
    HasDerivAt (fun x : ℝ ↦ -(x - x * 0) / (x + 1 + x * 0) - ε * (1 - 0) / (1 + 0)) (-1) 0 := by
  exact (hasDerivAt_lowerProfile_fst (a := 0) (b := 0) le_rfl le_rfl).congr_deriv (by ring)

private theorem hasDerivAt_lowerProfile_snd_zero :
    HasDerivAt (fun y : ℝ ↦ -(0 - 0 * y) / (0 + 1 + 0 * y) - ε * (1 - y) / (1 + y)) (2 * ε) 0 := by
  exact (hasDerivAt_lowerProfile_snd (a := 0) (b := 0) le_rfl le_rfl).congr_deriv (by ring)

private theorem hasDerivAt_upperProfile_fst_zero :
    HasDerivAt (fun x : ℝ ↦ -(x * 0 - 0) / (x * 0 + 1 + 0) - ε * (x - 1) / (x + 1)) (-2 * ε) 0 := by
  exact (hasDerivAt_upperProfile_fst (a := 0) (b := 0) le_rfl le_rfl).congr_deriv (by ring)

private theorem hasDerivAt_upperProfile_snd_zero :
    HasDerivAt (fun y : ℝ ↦ -(0 * y - y) / (0 * y + 1 + y) - ε * (0 - 1) / (0 + 1)) 1 0 := by
  exact (hasDerivAt_upperProfile_snd (a := 0) (b := 0) le_rfl le_rfl).congr_deriv (by ring)

private theorem hasDerivAt_minProfile_fst_zero :
    HasDerivAt (fun x : ℝ ↦ -(1 - 0) / (1 + x + 0) - ε * (1 - 0) / (1 + 0)) 1 0 := by
  exact (hasDerivAt_minProfile_fst (a := 0) (b := 0) le_rfl le_rfl).congr_deriv (by ring)

private theorem hasDerivAt_minProfile_snd_zero :
    HasDerivAt (fun y : ℝ ↦ -(1 - y) / (1 + 0 + y) - ε * (1 - y) / (1 + y)) (2 + 2 * ε) 0 := by
  exact (hasDerivAt_minProfile_snd (a := 0) (b := 0) le_rfl le_rfl).congr_deriv (by ring)

private theorem hasDerivAt_maxProfile_fst_zero :
    HasDerivAt (fun x : ℝ ↦ -(x - 1) / (x + 0 + 1) - ε * (x - 1) / (x + 1)) (-2 - 2 * ε) 0 := by
  exact (hasDerivAt_maxProfile_fst (a := 0) (b := 0) le_rfl le_rfl).congr_deriv (by ring)

private theorem hasDerivAt_maxProfile_snd_zero :
    HasDerivAt (fun y : ℝ ↦ -(0 - 1) / (0 + y + 1) - ε * (0 - 1) / (0 + 1)) (-1) 0 := by
  exact (hasDerivAt_maxProfile_snd (a := 0) (b := 0) le_rfl le_rfl).congr_deriv (by ring)

/-! ### Hessians, nondegeneracy and Morse indices at the fixed points -/

/-- The Hessian of the height at the lower pole of the exceptional sphere, in the lower pole
chart, is `-2 ‖v₁‖² + 4 ε ‖v₂‖²`. -/
theorem hessianQuadraticForm_blownUpPlaneHeight_comp_lowerPoleChart (v : ℂ × ℂ) :
    hessianQuadraticForm (blownUpPlaneHeight ε ∘ blownUpPlaneLowerPoleChart) 0 v =
      -2 * ‖v.1‖ ^ 2 + 4 * ε * ‖v.2‖ ^ 2 := by
  rw [blownUpPlaneHeight_comp_lowerPoleChart, hessianQuadraticForm_comp_norm_sq_prod_zero
    contDiffAt_lowerProfile hasDerivAt_lowerProfile_fst_zero hasDerivAt_lowerProfile_snd_zero]
  ring

/-- For `ε ≠ 0`, the lower pole of the exceptional sphere is a nondegenerate critical point of
the height. -/
theorem isNondegenerateCriticalPoint_blownUpPlaneHeight_comp_lowerPoleChart (hε : ε ≠ 0) :
    IsNondegenerateCriticalPoint (blownUpPlaneHeight ε ∘ blownUpPlaneLowerPoleChart) 0 := by
  rw [blownUpPlaneHeight_comp_lowerPoleChart]
  exact isNondegenerateCriticalPoint_comp_norm_sq_prod_zero contDiffAt_lowerProfile
    hasDerivAt_lowerProfile_fst_zero hasDerivAt_lowerProfile_snd_zero (by norm_num)
    (by simpa using hε)

/-- For `0 ≤ ε`, the height has Morse index `2` at the lower pole of the exceptional sphere: it
decreases normal to the sphere. -/
theorem morseIndex_blownUpPlaneHeight_comp_lowerPoleChart (hε : 0 ≤ ε) :
    morseIndex (blownUpPlaneHeight ε ∘ blownUpPlaneLowerPoleChart) 0 = 2 := by
  rw [blownUpPlaneHeight_comp_lowerPoleChart, morseIndex_comp_norm_sq_prod_zero
    contDiffAt_lowerProfile hasDerivAt_lowerProfile_fst_zero hasDerivAt_lowerProfile_snd_zero]
  simp [hε, Complex.finrank_real_complex]

/-- The Hessian of the height at the upper pole of the exceptional sphere, in the upper pole
chart, is `-4 ε ‖v₁‖² + 2 ‖v₂‖²`. -/
theorem hessianQuadraticForm_blownUpPlaneHeight_comp_upperPoleChart (v : ℂ × ℂ) :
    hessianQuadraticForm (blownUpPlaneHeight ε ∘ blownUpPlaneUpperPoleChart) 0 v =
      -4 * ε * ‖v.1‖ ^ 2 + 2 * ‖v.2‖ ^ 2 := by
  rw [blownUpPlaneHeight_comp_upperPoleChart, hessianQuadraticForm_comp_norm_sq_prod_zero
    contDiffAt_upperProfile hasDerivAt_upperProfile_fst_zero hasDerivAt_upperProfile_snd_zero]
  ring

/-- For `ε ≠ 0`, the upper pole of the exceptional sphere is a nondegenerate critical point of
the height. -/
theorem isNondegenerateCriticalPoint_blownUpPlaneHeight_comp_upperPoleChart (hε : ε ≠ 0) :
    IsNondegenerateCriticalPoint (blownUpPlaneHeight ε ∘ blownUpPlaneUpperPoleChart) 0 := by
  rw [blownUpPlaneHeight_comp_upperPoleChart]
  exact isNondegenerateCriticalPoint_comp_norm_sq_prod_zero contDiffAt_upperProfile
    hasDerivAt_upperProfile_fst_zero hasDerivAt_upperProfile_snd_zero (by simpa using hε)
    one_ne_zero

/-- For `0 < ε`, the height has Morse index `2` at the upper pole of the exceptional sphere: it
decreases along the sphere. -/
theorem morseIndex_blownUpPlaneHeight_comp_upperPoleChart (hε : 0 < ε) :
    morseIndex (blownUpPlaneHeight ε ∘ blownUpPlaneUpperPoleChart) 0 = 2 := by
  rw [blownUpPlaneHeight_comp_upperPoleChart, morseIndex_comp_norm_sq_prod_zero
    contDiffAt_upperProfile hasDerivAt_upperProfile_fst_zero hasDerivAt_upperProfile_snd_zero]
  simp [hε, Complex.finrank_real_complex]

/-- The Hessian of the height at `([1 : 0 : 0], [1 : 0])` is `2 ‖v₁‖² + 4 (1 + ε) ‖v₂‖²`. -/
theorem hessianQuadraticForm_blownUpPlaneHeight_comp_minChart (v : ℂ × ℂ) :
    hessianQuadraticForm (blownUpPlaneHeight ε ∘ blownUpPlaneMinChart) 0 v =
      2 * ‖v.1‖ ^ 2 + 4 * (1 + ε) * ‖v.2‖ ^ 2 := by
  rw [blownUpPlaneHeight_comp_minChart, hessianQuadraticForm_comp_norm_sq_prod_zero
    contDiffAt_minProfile hasDerivAt_minProfile_fst_zero hasDerivAt_minProfile_snd_zero]
  ring

/-- For `ε ≠ -1`, the point `([1 : 0 : 0], [1 : 0])` is a nondegenerate critical point of the
height. -/
theorem isNondegenerateCriticalPoint_blownUpPlaneHeight_comp_minChart (hε : ε ≠ -1) :
    IsNondegenerateCriticalPoint (blownUpPlaneHeight ε ∘ blownUpPlaneMinChart) 0 := by
  rw [blownUpPlaneHeight_comp_minChart]
  refine isNondegenerateCriticalPoint_comp_norm_sq_prod_zero contDiffAt_minProfile
    hasDerivAt_minProfile_fst_zero hasDerivAt_minProfile_snd_zero one_ne_zero fun h ↦ hε ?_
  linarith

/-- For `-1 ≤ ε`, the height has Morse index `0` at `([1 : 0 : 0], [1 : 0])`. -/
theorem morseIndex_blownUpPlaneHeight_comp_minChart (hε : -1 ≤ ε) :
    morseIndex (blownUpPlaneHeight ε ∘ blownUpPlaneMinChart) 0 = 0 := by
  rw [blownUpPlaneHeight_comp_minChart, morseIndex_comp_norm_sq_prod_zero
    contDiffAt_minProfile hasDerivAt_minProfile_fst_zero hasDerivAt_minProfile_snd_zero]
  have : ¬ 2 + 2 * ε < 0 := by linarith
  simp [this]

/-- The Hessian of the height at `([0 : 0 : 1], [0 : 1])` is `-4 (1 + ε) ‖v₁‖² - 2 ‖v₂‖²`. -/
theorem hessianQuadraticForm_blownUpPlaneHeight_comp_maxChart (v : ℂ × ℂ) :
    hessianQuadraticForm (blownUpPlaneHeight ε ∘ blownUpPlaneMaxChart) 0 v =
      -4 * (1 + ε) * ‖v.1‖ ^ 2 - 2 * ‖v.2‖ ^ 2 := by
  rw [blownUpPlaneHeight_comp_maxChart, hessianQuadraticForm_comp_norm_sq_prod_zero
    contDiffAt_maxProfile hasDerivAt_maxProfile_fst_zero hasDerivAt_maxProfile_snd_zero]
  ring

/-- For `ε ≠ -1`, the point `([0 : 0 : 1], [0 : 1])` is a nondegenerate critical point of the
height. -/
theorem isNondegenerateCriticalPoint_blownUpPlaneHeight_comp_maxChart (hε : ε ≠ -1) :
    IsNondegenerateCriticalPoint (blownUpPlaneHeight ε ∘ blownUpPlaneMaxChart) 0 := by
  rw [blownUpPlaneHeight_comp_maxChart]
  refine isNondegenerateCriticalPoint_comp_norm_sq_prod_zero contDiffAt_maxProfile
    hasDerivAt_maxProfile_fst_zero hasDerivAt_maxProfile_snd_zero (fun h ↦ hε ?_) (by norm_num)
  linarith

/-- For `-1 < ε`, the height has Morse index `4` at `([0 : 0 : 1], [0 : 1])`. -/
theorem morseIndex_blownUpPlaneHeight_comp_maxChart (hε : -1 < ε) :
    morseIndex (blownUpPlaneHeight ε ∘ blownUpPlaneMaxChart) 0 = 4 := by
  rw [blownUpPlaneHeight_comp_maxChart, morseIndex_comp_norm_sq_prod_zero
    contDiffAt_maxProfile hasDerivAt_maxProfile_fst_zero hasDerivAt_maxProfile_snd_zero]
  have : -2 - 2 * ε < 0 := by linarith
  simp [this, Complex.finrank_real_complex]

/-! ### Critical points in the charts -/

/-- The centre of the lower pole chart is a critical point of the height, for every `ε`. -/
theorem fderiv_blownUpPlaneHeight_comp_lowerPoleChart_zero :
    fderiv ℝ (blownUpPlaneHeight ε ∘ blownUpPlaneLowerPoleChart) 0 = 0 := by
  rw [blownUpPlaneHeight_comp_lowerPoleChart]
  exact fderiv_comp_norm_sq_prod_zero (contDiffAt_lowerProfile.differentiableAt two_ne_zero)

/-- The centre of the upper pole chart is a critical point of the height, for every `ε`. -/
theorem fderiv_blownUpPlaneHeight_comp_upperPoleChart_zero :
    fderiv ℝ (blownUpPlaneHeight ε ∘ blownUpPlaneUpperPoleChart) 0 = 0 := by
  rw [blownUpPlaneHeight_comp_upperPoleChart]
  exact fderiv_comp_norm_sq_prod_zero (contDiffAt_upperProfile.differentiableAt two_ne_zero)

/-- The centre of the chart around `([1 : 0 : 0], [1 : 0])` is a critical point of the height, for
every `ε`. -/
theorem fderiv_blownUpPlaneHeight_comp_minChart_zero :
    fderiv ℝ (blownUpPlaneHeight ε ∘ blownUpPlaneMinChart) 0 = 0 := by
  rw [blownUpPlaneHeight_comp_minChart]
  exact fderiv_comp_norm_sq_prod_zero (contDiffAt_minProfile.differentiableAt two_ne_zero)

/-- The centre of the chart around `([0 : 0 : 1], [0 : 1])` is a critical point of the height, for
every `ε`. -/
theorem fderiv_blownUpPlaneHeight_comp_maxChart_zero :
    fderiv ℝ (blownUpPlaneHeight ε ∘ blownUpPlaneMaxChart) 0 = 0 := by
  rw [blownUpPlaneHeight_comp_maxChart]
  exact fderiv_comp_norm_sq_prod_zero (contDiffAt_maxProfile.differentiableAt two_ne_zero)

/-- For `0 < ε`, the only critical point of the height in the lower pole chart is its centre: the
height increases along the exceptional sphere `v`, and at `v = 0` it decreases normal to it. -/
theorem fderiv_blownUpPlaneHeight_comp_lowerPoleChart_eq_zero_iff (hε : 0 < ε) (q : ℂ × ℂ) :
    fderiv ℝ (blownUpPlaneHeight ε ∘ blownUpPlaneLowerPoleChart) q = 0 ↔ q = 0 := by
  have ha : (0 : ℝ) ≤ ‖q.1‖ ^ 2 := by positivity
  have hb : (0 : ℝ) ≤ ‖q.2‖ ^ 2 := by positivity
  have hga := hasDerivAt_lowerProfile_fst (ε := ε) ha hb
  have hgb := hasDerivAt_lowerProfile_snd (ε := ε) ha hb
  rw [blownUpPlaneHeight_comp_lowerPoleChart]
  refine (fderiv_comp_norm_sq_prod_eq_zero_iff (g := fun x : ℝ × ℝ ↦
    -(x.1 - x.1 * x.2) / (x.1 + 1 + x.1 * x.2) - ε * (1 - x.2) / (1 + x.2))
    (by fun_prop (disch := positivity)) hga hgb).trans ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have h₂ : q.2 = 0 := h₂.resolve_left (by positivity)
  have h₁ : q.1 = 0 := h₁.resolve_left (by
    rw [h₂, norm_zero]
    exact div_ne_zero (by norm_num) (by positivity))
  exact Prod.ext h₁ h₂

/-- For `0 < ε`, the only critical point of the height in the upper pole chart is its centre: the
height decreases along the exceptional sphere `s`, and at `s = 0` it increases normal to it. -/
theorem fderiv_blownUpPlaneHeight_comp_upperPoleChart_eq_zero_iff (hε : 0 < ε) (q : ℂ × ℂ) :
    fderiv ℝ (blownUpPlaneHeight ε ∘ blownUpPlaneUpperPoleChart) q = 0 ↔ q = 0 := by
  have ha : (0 : ℝ) ≤ ‖q.1‖ ^ 2 := by positivity
  have hb : (0 : ℝ) ≤ ‖q.2‖ ^ 2 := by positivity
  have hga := hasDerivAt_upperProfile_fst (ε := ε) ha hb
  have hgb := hasDerivAt_upperProfile_snd (ε := ε) ha hb
  rw [blownUpPlaneHeight_comp_upperPoleChart]
  refine (fderiv_comp_norm_sq_prod_eq_zero_iff (g := fun x : ℝ × ℝ ↦
    -(x.1 * x.2 - x.2) / (x.1 * x.2 + 1 + x.2) - ε * (x.1 - 1) / (x.1 + 1))
    (by fun_prop (disch := positivity)) hga hgb).trans ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have h₁ : q.1 = 0 := h₁.resolve_left (neg_ne_zero.2 (by positivity))
  have h₂ : q.2 = 0 := h₂.resolve_left (by
    rw [h₁, norm_zero]
    exact div_ne_zero (by norm_num) (by positivity))
  exact Prod.ext h₁ h₂

/-- For `0 < ε`, the only critical point of the height in the chart around
`([1 : 0 : 0], [1 : 0])` is its centre. -/
theorem fderiv_blownUpPlaneHeight_comp_minChart_eq_zero_iff (hε : 0 < ε) (q : ℂ × ℂ) :
    fderiv ℝ (blownUpPlaneHeight ε ∘ blownUpPlaneMinChart) q = 0 ↔ q = 0 := by
  have ha : (0 : ℝ) ≤ ‖q.1‖ ^ 2 := by positivity
  have hb : (0 : ℝ) ≤ ‖q.2‖ ^ 2 := by positivity
  have hga := hasDerivAt_minProfile_fst (ε := ε) ha hb
  have hgb := hasDerivAt_minProfile_snd (ε := ε) ha hb
  rw [blownUpPlaneHeight_comp_minChart]
  refine (fderiv_comp_norm_sq_prod_eq_zero_iff (g := fun x : ℝ × ℝ ↦
    -(1 - x.2) / (1 + x.1 + x.2) - ε * (1 - x.2) / (1 + x.2))
    (by fun_prop (disch := positivity)) hga hgb).trans ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have h₂ : q.2 = 0 := h₂.resolve_left (by positivity)
  have h₁ : q.1 = 0 := h₁.resolve_left (by
    rw [h₂, norm_zero]
    exact div_ne_zero (by norm_num) (by positivity))
  exact Prod.ext h₁ h₂

/-- For `0 < ε`, the only critical point of the height in the chart around
`([0 : 0 : 1], [0 : 1])` is its centre. -/
theorem fderiv_blownUpPlaneHeight_comp_maxChart_eq_zero_iff (hε : 0 < ε) (q : ℂ × ℂ) :
    fderiv ℝ (blownUpPlaneHeight ε ∘ blownUpPlaneMaxChart) q = 0 ↔ q = 0 := by
  have ha : (0 : ℝ) ≤ ‖q.1‖ ^ 2 := by positivity
  have hb : (0 : ℝ) ≤ ‖q.2‖ ^ 2 := by positivity
  have hga := hasDerivAt_maxProfile_fst (ε := ε) ha hb
  have hgb := hasDerivAt_maxProfile_snd (ε := ε) ha hb
  rw [blownUpPlaneHeight_comp_maxChart]
  refine (fderiv_comp_norm_sq_prod_eq_zero_iff (g := fun x : ℝ × ℝ ↦
    -(x.1 - 1) / (x.1 + x.2 + 1) - ε * (x.1 - 1) / (x.1 + 1))
    (by fun_prop (disch := positivity)) hga hgb).trans ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have h₁ : q.1 = 0 := h₁.resolve_left (neg_ne_zero.2 (by positivity))
  have h₂ : q.2 = 0 := h₂.resolve_left (by
    rw [h₁, norm_zero]
    exact div_ne_zero (by norm_num) (by positivity))
  exact Prod.ext h₁ h₂

end TauCeti
