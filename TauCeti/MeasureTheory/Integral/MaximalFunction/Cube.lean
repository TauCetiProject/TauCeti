/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Haar.Cube
-- `TauCeti.MeasureTheory.Integral.Average` is imported privately: it supplies
-- `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`, used only in proofs.
import TauCeti.MeasureTheory.Integral.Average

/-!
# Maximal functions over cubes

Fix an orthonormal basis `b` of a finite-dimensional real inner product space `E`, which fixes an
orientation of cubes (`OrthonormalBasis.cube`). The **centred cube maximal function**
`TauCeti.cubeMaximalFunction μ b f x` is the supremum of the averages of `‖f‖ₑ` over the cubes
`b.cube x r`, `r > 0`, centred at `x`. The **uncentred cube maximal function**
`TauCeti.uncenteredCubeMaximalFunction μ b f x` is the supremum over all cubes `b.cube y r`
containing `x`. For the standard basis of `EuclideanSpace ℝ ι` these are the maximal functions
over axis-parallel cubes.

For an additive Haar measure on a space of dimension `d`, both are comparable with the
corresponding maximal functions over balls (`TauCeti.maximalFunction` and
`TauCeti.uncenteredMaximalFunction`), with the constant `√d ^ d` in each direction and for every
orientation. A cube of half-side `r` contains the ball of radius `r` about its centre and lies in
the concentric ball of radius `√d r`, whose measure is `√d ^ d` times that of the smaller ball.
A cube containing `x` lies in the cube of twice the half-side centred at `x`, which gives the
comparison `M_u f ≤ 2ᵈ M f` between the two cube maximal functions, exactly as for balls
(`TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction`).

These comparisons let bounds proved for the ball maximal functions, such as the weak type `(1, 1)`
and strong type `(p, p)` inequalities, be used for cubes, at the cost of a dimensional factor.

## Main declarations

* `TauCeti.cubeMaximalFunction`, `TauCeti.uncenteredCubeMaximalFunction`: the two maximal
  functions over cubes with edges parallel to `b`.
* `TauCeti.setLAverage_cube_le_mul_setLAverage_ball`,
  `TauCeti.setLAverage_ball_le_mul_setLAverage_cube`: an average over a cube and an average over a
  concentric ball bound each other, up to the factor `√d ^ d`.
* `TauCeti.cubeMaximalFunction_le_mul_maximalFunction`,
  `TauCeti.maximalFunction_le_mul_cubeMaximalFunction`: the centred comparisons.
* `TauCeti.uncenteredCubeMaximalFunction_le_mul_uncenteredMaximalFunction`,
  `TauCeti.uncenteredMaximalFunction_le_mul_uncenteredCubeMaximalFunction`: the uncentred
  comparisons.
* `TauCeti.uncenteredCubeMaximalFunction_le_two_pow_mul_cubeMaximalFunction`: `M_u f ≤ 2ᵈ M f`
  for cubes.

## References

* E. Stein, *Harmonic Analysis*, Chapter I.
* L. Grafakos, *Classical Fourier Analysis*, Section 2.1.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Set
open scoped ENNReal

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [ENorm F] {μ : Measure E} {b : OrthonormalBasis ι ℝ E} {f : E → F}
  {x y : E} {r : ℝ} {a t : ℝ≥0∞}

section Defs

/-- The **centred cube maximal function** of `f` with respect to `μ`, for cubes with edges parallel
to the orthonormal basis `b`: the supremum over `r > 0` of the averages of `‖f‖ₑ` over the cubes
`b.cube x r` of half-side `r` centred at `x`. -/
noncomputable def cubeMaximalFunction (μ : Measure E) (b : OrthonormalBasis ι ℝ E) (f : E → F)
    (x : E) : ℝ≥0∞ :=
  ⨆ r > 0, ⨍⁻ z in b.cube x r, ‖f z‖ₑ ∂μ

theorem cubeMaximalFunction_def (μ : Measure E) (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    cubeMaximalFunction μ b f x = ⨆ r > 0, ⨍⁻ z in b.cube x r, ‖f z‖ₑ ∂μ :=
  (rfl)

/-- Every average over a cube centred at `x` is at most the centred cube maximal function at
`x`. -/
theorem setLAverage_le_cubeMaximalFunction (μ : Measure E) (b : OrthonormalBasis ι ℝ E) (f : E → F)
    (x : E) (hr : 0 < r) : ⨍⁻ z in b.cube x r, ‖f z‖ₑ ∂μ ≤ cubeMaximalFunction μ b f x := by
  rw [cubeMaximalFunction_def]
  exact le_iSup₂ (f := fun r (_ : 0 < r) => ⨍⁻ z in b.cube x r, ‖f z‖ₑ ∂μ) r hr

/-- A bound for the averages over all cubes centred at `x` bounds the centred cube maximal function
at `x`. -/
theorem cubeMaximalFunction_le (h : ∀ r > 0, ⨍⁻ z in b.cube x r, ‖f z‖ₑ ∂μ ≤ a) :
    cubeMaximalFunction μ b f x ≤ a := by
  rw [cubeMaximalFunction_def]
  exact iSup₂_le h

/-- The **uncentred cube maximal function** of `f` with respect to `μ`, for cubes with edges
parallel to the orthonormal basis `b`: the supremum of the averages of `‖f‖ₑ` over the cubes
`b.cube y r` containing `x`. -/
noncomputable def uncenteredCubeMaximalFunction (μ : Measure E) (b : OrthonormalBasis ι ℝ E)
    (f : E → F) (x : E) : ℝ≥0∞ :=
  ⨆ (y : E) (r : ℝ) (_ : x ∈ b.cube y r), ⨍⁻ z in b.cube y r, ‖f z‖ₑ ∂μ

theorem uncenteredCubeMaximalFunction_def (μ : Measure E) (b : OrthonormalBasis ι ℝ E) (f : E → F)
    (x : E) : uncenteredCubeMaximalFunction μ b f x =
      ⨆ (y : E) (r : ℝ) (_ : x ∈ b.cube y r), ⨍⁻ z in b.cube y r, ‖f z‖ₑ ∂μ :=
  (rfl)

/-- The average over a cube containing `x` is at most the uncentred cube maximal function at
`x`. -/
theorem setLAverage_le_uncenteredCubeMaximalFunction (μ : Measure E) (b : OrthonormalBasis ι ℝ E)
    (f : E → F) (hx : x ∈ b.cube y r) :
    ⨍⁻ z in b.cube y r, ‖f z‖ₑ ∂μ ≤ uncenteredCubeMaximalFunction μ b f x :=
  le_iSup₂_of_le y r (le_iSup (fun _ : x ∈ b.cube y r => ⨍⁻ z in b.cube y r, ‖f z‖ₑ ∂μ) hx)

/-- A bound for the averages over all cubes containing `x` bounds the uncentred cube maximal
function at `x`. -/
theorem uncenteredCubeMaximalFunction_le
    (h : ∀ y r, x ∈ b.cube y r → ⨍⁻ z in b.cube y r, ‖f z‖ₑ ∂μ ≤ a) :
    uncenteredCubeMaximalFunction μ b f x ≤ a :=
  iSup₂_le fun y r => iSup_le (h y r)

/-- The uncentred cube maximal function exceeds `t` at `x` exactly when the average over some cube
containing `x` does. -/
theorem lt_uncenteredCubeMaximalFunction_iff :
    t < uncenteredCubeMaximalFunction μ b f x ↔
      ∃ y r, x ∈ b.cube y r ∧ t < ⨍⁻ z in b.cube y r, ‖f z‖ₑ ∂μ := by
  simp only [uncenteredCubeMaximalFunction_def, lt_iSup_iff, exists_prop]

/-- The superlevel sets of the uncentred cube maximal function are open, each being a union of open
cubes. -/
theorem lowerSemicontinuous_uncenteredCubeMaximalFunction (μ : Measure E)
    (b : OrthonormalBasis ι ℝ E) (f : E → F) :
    LowerSemicontinuous (uncenteredCubeMaximalFunction μ b f) := by
  intro x t ht
  obtain ⟨y, r, hx, hlt⟩ := lt_uncenteredCubeMaximalFunction_iff.1 ht
  filter_upwards [(b.isOpen_cube y r).mem_nhds hx] with z hz
  exact hlt.trans_le (setLAverage_le_uncenteredCubeMaximalFunction μ b f hz)

/-- The uncentred cube maximal function is Borel measurable, being lower semicontinuous. -/
@[fun_prop]
theorem measurable_uncenteredCubeMaximalFunction [OpensMeasurableSpace E] (μ : Measure E)
    (b : OrthonormalBasis ι ℝ E) (f : E → F) : Measurable (uncenteredCubeMaximalFunction μ b f) :=
  (lowerSemicontinuous_uncenteredCubeMaximalFunction μ b f).measurable

/-- The centred cube maximal function is at most the uncentred one. -/
theorem cubeMaximalFunction_le_uncenteredCubeMaximalFunction (μ : Measure E)
    (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    cubeMaximalFunction μ b f x ≤ uncenteredCubeMaximalFunction μ b f x :=
  cubeMaximalFunction_le fun _ hr =>
    setLAverage_le_uncenteredCubeMaximalFunction μ b f (b.center_mem_cube hr)

end Defs

omit [MeasurableSpace E] in
/-- In dimension zero every cube of positive half-side and every ball of positive radius is the
whole space. -/
private theorem cube_eq_ball_of_isEmpty [IsEmpty ι] (b : OrthonormalBasis ι ℝ E) (y x : E)
    {s : ℝ} (hr : 0 < r) (hs : 0 < s) : b.cube y r = ball x s := by
  have : Subsingleton E := ⟨fun u v => by rw [← b.sum_repr' u, ← b.sum_repr' v]; simp⟩
  ext z
  simp [OrthonormalBasis.mem_cube, hr, hs, Subsingleton.elim z x]

omit [MeasurableSpace E] in
private theorem sqrt_finrank_pos [Nonempty ι] (b : OrthonormalBasis ι ℝ E) :
    0 < √(finrank ℝ E : ℝ) := by
  rw [finrank_eq_card_basis b.toBasis]
  exact Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)

section Haar

variable [BorelSpace E]

/-- **An average over a cube is at most `√d ^ d` times the average over the concentric ball of
radius `√d` times its half-side**, for an additive Haar measure on a space of positive dimension
`d`. -/
theorem setLAverage_cube_le_mul_setLAverage_ball [Nonempty ι] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis ι ℝ E) (g : E → ℝ≥0∞) (c : E) (r : ℝ) :
    ⨍⁻ z in b.cube c r, g z ∂μ ≤ ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E *
      ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ := by
  have := Module.Finite.of_basis b.toBasis
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr]
  have hsub : b.cube c r ⊆ ball c (√(finrank ℝ E) * r) := by
    rw [finrank_eq_card_basis b.toBasis]; exact b.cube_subset_ball c r
  have hd := sqrt_finrank_pos b
  have hvol : μ (ball c (√(finrank ℝ E) * r)) =
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * μ (ball c r) := by
    rw [Measure.addHaar_ball_of_pos μ c (mul_pos hd hr), Measure.addHaar_ball_of_pos μ c hr,
      mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hd.le, mul_assoc]
  calc ⨍⁻ z in b.cube c r, g z ∂μ
      ≤ μ (ball c (√(finrank ℝ E) * r)) / μ (b.cube c r) *
          ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset hsub measure_ball_lt_top.ne
    _ ≤ μ (ball c (√(finrank ℝ E) * r)) / μ (ball c r) *
          ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ := by
        gcongr
        exact b.ball_subset_cube c r
    _ = _ := by
        rw [hvol, ENNReal.mul_div_cancel_right (measure_ball_pos μ c hr).ne'
          measure_ball_lt_top.ne]

/-- **An average over a ball is at most `√d ^ d` times the average over a concentric cube of
half-side equal to its radius**, in any orientation, for an additive Haar measure on a space of
dimension `d`. -/
theorem setLAverage_ball_le_mul_setLAverage_cube (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis ι ℝ E) (g : E → ℝ≥0∞) (c : E) (r : ℝ) :
    ⨍⁻ z in ball c r, g z ∂μ ≤
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * ⨍⁻ z in b.cube c r, g z ∂μ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  calc ⨍⁻ z in ball c r, g z ∂μ ≤ μ (b.cube c r) / μ (ball c r) * ⨍⁻ z in b.cube c r, g z ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (b.ball_subset_cube c r)
          (b.measure_cube_lt_top (μ := μ) c r).ne
    _ ≤ _ := by
        gcongr
        exact ENNReal.div_le_of_le_mul (b.addHaar_cube_le_mul_addHaar_ball μ c hr)

/-- **The centred cube maximal function is at most `√d ^ d` times the centred maximal function**,
for an additive Haar measure on a space of dimension `d` and cubes of any orientation. -/
theorem cubeMaximalFunction_le_mul_maximalFunction (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    cubeMaximalFunction μ b f x ≤
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * maximalFunction μ f x := by
  refine cubeMaximalFunction_le fun r hr => ?_
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have hd : finrank ℝ E = 0 := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_eq_zero]
    rw [hd, pow_zero, one_mul, cube_eq_ball_of_isEmpty b x x hr hr]
    exact setLAverage_le_maximalFunction μ f x hr
  | inr _ =>
    exact (setLAverage_cube_le_mul_setLAverage_ball μ b _ x r).trans (by
      gcongr
      exact setLAverage_le_maximalFunction μ f x (mul_pos (sqrt_finrank_pos b) hr))

/-- **The centred maximal function is at most `√d ^ d` times the centred cube maximal function**,
for an additive Haar measure on a space of dimension `d` and cubes of any orientation. -/
theorem maximalFunction_le_mul_cubeMaximalFunction (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    maximalFunction μ f x ≤
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * cubeMaximalFunction μ b f x :=
  maximalFunction_le fun r hr => (setLAverage_ball_le_mul_setLAverage_cube μ b _ x r).trans
    (by gcongr; exact setLAverage_le_cubeMaximalFunction μ b f x hr)

/-- **The uncentred cube maximal function is at most `√d ^ d` times the uncentred maximal
function**, for an additive Haar measure on a space of dimension `d` and cubes of any
orientation. -/
theorem uncenteredCubeMaximalFunction_le_mul_uncenteredMaximalFunction (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    uncenteredCubeMaximalFunction μ b f x ≤
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * uncenteredMaximalFunction μ f x := by
  refine uncenteredCubeMaximalFunction_le fun y r hx => ?_
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have hd : finrank ℝ E = 0 := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_eq_zero]
    rw [hd, pow_zero, one_mul, cube_eq_ball_of_isEmpty b y x (b.pos_of_mem_cube hx) one_pos]
    exact setLAverage_le_uncenteredMaximalFunction μ f (mem_ball_self one_pos)
  | inr _ =>
    have hx' : x ∈ ball y (√(finrank ℝ E) * r) := by
      rw [finrank_eq_card_basis b.toBasis]; exact b.cube_subset_ball y r hx
    exact (setLAverage_cube_le_mul_setLAverage_ball μ b _ y r).trans
      (by gcongr; exact setLAverage_le_uncenteredMaximalFunction μ f hx')

/-- **The uncentred maximal function is at most `√d ^ d` times the uncentred cube maximal
function**, for an additive Haar measure on a space of dimension `d` and cubes of any
orientation. -/
theorem uncenteredMaximalFunction_le_mul_uncenteredCubeMaximalFunction (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    uncenteredMaximalFunction μ f x ≤
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * uncenteredCubeMaximalFunction μ b f x :=
  uncenteredMaximalFunction_le fun y r hx =>
    (setLAverage_ball_le_mul_setLAverage_cube μ b _ y r).trans
      (by
        gcongr
        exact setLAverage_le_uncenteredCubeMaximalFunction μ b f (b.ball_subset_cube y r hx))

/-- **The uncentred cube maximal function is at most `2ⁿ` times the centred one**, for an additive
Haar measure on a space of dimension `n`: a cube of half-side `r` containing `x` lies in the cube
with the same orientation and half-side `2r` centred at `x`, whose measure is `2ⁿ` times
larger. -/
theorem uncenteredCubeMaximalFunction_le_two_pow_mul_cubeMaximalFunction (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    uncenteredCubeMaximalFunction μ b f x ≤ 2 ^ finrank ℝ E * cubeMaximalFunction μ b f x := by
  refine uncenteredCubeMaximalFunction_le fun y r hx => ?_
  have hr : 0 < r := b.pos_of_mem_cube hx
  have hvol : μ (b.cube x (2 * r)) = 2 ^ finrank ℝ E * μ (b.cube y r) := by
    rw [b.addHaar_cube μ x (by positivity), b.addHaar_cube μ y hr, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      mul_assoc]
  calc ⨍⁻ z in b.cube y r, ‖f z‖ₑ ∂μ
      ≤ μ (b.cube x (2 * r)) / μ (b.cube y r) * ⨍⁻ z in b.cube x (2 * r), ‖f z‖ₑ ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (b.cube_subset_cube_two_mul hx)
          (b.measure_cube_lt_top (μ := μ) x _).ne
    _ ≤ 2 ^ finrank ℝ E * cubeMaximalFunction μ b f x := by
        rw [hvol, ENNReal.mul_div_cancel_right (b.measure_cube_pos μ y hr).ne'
          (b.measure_cube_lt_top (μ := μ) y r).ne]
        gcongr
        exact setLAverage_le_cubeMaximalFunction μ b f x (by positivity)

end Haar

end TauCeti
