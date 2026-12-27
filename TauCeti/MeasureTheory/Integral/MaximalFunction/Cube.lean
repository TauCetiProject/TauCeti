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
orientation. In positive dimension a cube of half-side `r` contains the open ball of radius `r`
about its centre and lies in the concentric open ball of radius `√d r`, whose measure is at most
`√d ^ d` times that of the smaller ball (`TauCeti.setLAverage_cube_le_mul_setLAverage_ball`,
`TauCeti.setLAverage_ball_le_mul_setLAverage_cube`). In dimension zero every cube and every ball of
positive size is the whole space, so the maximal functions over cubes and over balls coincide.
A cube containing `x` lies in the cube of twice the half-side centred at `x`, which gives the
comparison `M_u f ≤ 2ᵈ M f` between the two cube maximal functions, exactly as for balls
(`TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction`).

These comparisons let bounds proved for the ball maximal functions, such as the weak type `(1, 1)`
and strong type `(p, p)` inequalities, be used for cubes, at the cost of a dimensional factor.

There is also an exact comparison, for every measure `μ`. In the coordinates
`e = b.toBasis.equivFunL : E ≃L[ℝ] (ι → ℝ)` of `b`, the cubes are the balls for the sup norm on
`ι → ℝ` (`OrthonormalBasis.cube_eq_preimage_ball`). So the two cube maximal functions of `f` at `x`
are the corresponding maximal functions over balls of `f ∘ e.symm` at `e x`, for the push-forward
measure `μ.map e` on `ι → ℝ` (`TauCeti.cubeMaximalFunction_eq_maximalFunction_map`,
`TauCeti.uncenteredCubeMaximalFunction_eq_uncenteredMaximalFunction_map`). A bound proved for the
maximal function over balls in every finite-dimensional normed space, such as a Vitali covering
bound, therefore holds for cubes with the same constant.

## Main declarations

* `TauCeti.cubeMaximalFunction`, `TauCeti.uncenteredCubeMaximalFunction`: the two maximal
  functions over cubes with edges parallel to `b`, with `TauCeti.lt_cubeMaximalFunction_iff` and
  `TauCeti.lt_uncenteredCubeMaximalFunction_iff`.
* `TauCeti.cubeMaximalFunction_le_mul_maximalFunction`,
  `TauCeti.maximalFunction_le_mul_cubeMaximalFunction`: the centred comparisons.
* `TauCeti.uncenteredCubeMaximalFunction_le_mul_uncenteredMaximalFunction`,
  `TauCeti.uncenteredMaximalFunction_le_mul_uncenteredCubeMaximalFunction`: the uncentred
  comparisons.
* `TauCeti.cubeMaximalFunction_eq_maximalFunction_map`,
  `TauCeti.uncenteredCubeMaximalFunction_eq_uncenteredMaximalFunction_map`: the cube maximal
  functions are maximal functions for the sup norm in the coordinates of `b`.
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

/-- The centred cube maximal function exceeds `t` at `x` exactly when the average over some cube
centred at `x` does. -/
theorem lt_cubeMaximalFunction_iff :
    t < cubeMaximalFunction μ b f x ↔ ∃ r > 0, t < ⨍⁻ z in b.cube x r, ‖f z‖ₑ ∂μ := by
  simp only [cubeMaximalFunction_def, lt_iSup_iff, exists_prop]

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

section Coordinates

variable [BorelSpace E]

/-- **The centred cube maximal function is a centred maximal function for the sup norm in
coordinates.** For every measure `μ`, `cubeMaximalFunction μ b f x` is the centred maximal function
of `f ∘ e.symm` with respect to `μ.map e` at `e x`, where `e = b.toBasis.equivFunL` is the
coordinate map `E ≃L[ℝ] (ι → ℝ)` of `b` and `ι → ℝ` carries the sup norm. -/
theorem cubeMaximalFunction_eq_maximalFunction_map (μ : Measure E) (b : OrthonormalBasis ι ℝ E)
    (f : E → F) (x : E) :
    cubeMaximalFunction μ b f x =
      maximalFunction (μ.map b.toBasis.equivFunL) (f ∘ b.toBasis.equivFunL.symm)
        (b.toBasis.equivFunL x) := by
  simp_rw [cubeMaximalFunction_def, maximalFunction_def, setLAverage_cube_eq_setLAverage_ball_map,
    Function.comp_apply]

/-- **The uncentred cube maximal function is an uncentred maximal function for the sup norm in
coordinates.** For every measure `μ`, `uncenteredCubeMaximalFunction μ b f x` is the uncentred
maximal function of `f ∘ e.symm` with respect to `μ.map e` at `e x`, where
`e = b.toBasis.equivFunL` is the coordinate map `E ≃L[ℝ] (ι → ℝ)` of `b` and `ι → ℝ` carries the
sup norm. Estimates for the uncentred maximal function on a finite-dimensional normed space thus
hold for the cube maximal function with the same constants. -/
theorem uncenteredCubeMaximalFunction_eq_uncenteredMaximalFunction_map (μ : Measure E)
    (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    uncenteredCubeMaximalFunction μ b f x =
      uncenteredMaximalFunction (μ.map b.toBasis.equivFunL) (f ∘ b.toBasis.equivFunL.symm)
        (b.toBasis.equivFunL x) := by
  rw [uncenteredCubeMaximalFunction_def, uncenteredMaximalFunction_def,
    ← b.toBasis.equivFunL.surjective.iSup_comp]
  simp_rw [setLAverage_cube_eq_setLAverage_ball_map, b.cube_eq_preimage_ball, mem_preimage,
    Function.comp_apply]

end Coordinates

section Haar

variable [BorelSpace E]

/-- **The centred cube maximal function is at most `√d ^ d` times the centred maximal function**,
for an additive Haar measure on a space of dimension `d` and cubes of any orientation. -/
theorem cubeMaximalFunction_le_mul_maximalFunction (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis ι ℝ E) (f : E → F) (x : E) :
    cubeMaximalFunction μ b f x ≤
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * maximalFunction μ f x := by
  refine cubeMaximalFunction_le fun r hr => ?_
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [finrank_zero_of_subsingleton, pow_zero, one_mul, b.cube_eq_univ x hr,
      ← Subsingleton.eq_univ_of_nonempty ⟨x, mem_ball_self hr⟩]
    exact setLAverage_le_maximalFunction μ f x hr
  · have := Module.Finite.of_basis b.toBasis
    have hd : 0 < √(finrank ℝ E : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast finrank_pos)
    exact (setLAverage_cube_le_mul_setLAverage_ball μ b _ x r).trans (by
      gcongr
      exact setLAverage_le_maximalFunction μ f x (mul_pos hd hr))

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
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [finrank_zero_of_subsingleton, pow_zero, one_mul, b.cube_eq_univ y (b.pos_of_mem_cube hx),
      ← Subsingleton.eq_univ_of_nonempty ⟨x, mem_ball_self one_pos⟩]
    exact setLAverage_le_uncenteredMaximalFunction μ f (mem_ball_self one_pos)
  · exact (setLAverage_cube_le_mul_setLAverage_ball μ b _ y r).trans
      (by gcongr; exact setLAverage_le_uncenteredMaximalFunction μ f (b.cube_subset_ball y r hx))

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
