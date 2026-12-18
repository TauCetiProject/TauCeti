/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import TauCeti.Geometry.Symplectic.Hamiltonian.DarbouxChart
public import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.ActionAngle
public import TauCeti.Geometry.Symplectic.Manifold.Plane
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Examples: the orientation of the angle of the harmonic oscillator

On the phase plane `(ℝ², dp ∧ dq)` of position and momentum, the constant two-form
`(canSymplecticForm (V := ℝ)).constSmooth`, the oscillator `f = (q² + p²) / 2`
(`TauCeti.oscillatorHamiltonian 1 1`) has polar coordinates of two orientations. This file shows
that only one of them is a canonical chart, in the sense of `TauCeti.SmoothTwoForm.IsDarbouxChart`,
with `f` as its momentum. All declarations are in the namespace
`TauCeti.Examples.OscillatorAngle`.

On the right half-plane `q > 0`, which contains the point `(1, 0)`, write `r = √(q² + p²)` and
`I = f = r² / 2`.

* **The clockwise angle.** Let `θ ∈ (0, π)` be the angle of `(q, p)` measured clockwise from the
  `p`-axis, so that `(q, p) = (√(2I) sin θ, √(2I) cos θ)` (`clockwiseAngle`), a real lift of the
  oscillator angle `TauCeti.oscillatorAngle 1 1` (`coe_clockwiseAngle`). The chart
  `(q, p) ↦ (θ, I)` (`clockwiseChart`), with target `(0, π) × (0, ∞)`, is the inverse of Tau
  Ceti's action–angle parametrization `TauCeti.oscillatorActionAngle 1 1`
  (`clockwiseChart_symm_apply`). Since `dθ = (p dq - q dp) / r²` and `dI = q dq + p dp`, it pulls
  `dI ∧ dθ` back to `dp ∧ dq`: it is a Darboux chart (`isDarbouxChart_clockwiseChart`) whose
  momentum is `f`. So `(θ, I)` is a canonical chart with `f` as its momentum, around `(1, 0)`,
  where `(θ, I) = (π / 2, 1 / 2)` (`clockwiseChart_one_zero`), and the Hamiltonian vector field of
  `f` is the coordinate field `∂_θ` (`mvfderiv_clockwiseChart_hamiltonianVectorField`).
* **The counterclockwise angle.** Let `φ = π / 2 - θ ∈ (-π / 2, π / 2)` be the angle measured
  counterclockwise from the `q`-axis, so that `(q, p) = (√(2I) cos φ, √(2I) sin φ)`
  (`counterclockwiseAngle`), the polar angle of Mathlib's `polarCoord`
  (`counterclockwiseAngle_eq_polarCoord_snd`). The chart `(q, p) ↦ (φ, I)`
  (`counterclockwiseChart`) reverses the sign of the angle, so it pulls `dI ∧ dφ` back to
  `-dp ∧ dq`: it is a Darboux chart for the negative form
  (`isDarbouxChart_neg_counterclockwiseChart`), and therefore not for `dp ∧ dq` itself
  (`not_isDarbouxChart_counterclockwiseChart`). Accordingly the oscillator turns the
  plane clockwise: the Hamiltonian vector field of `f` is `-∂_φ`
  (`mvfderiv_counterclockwiseChart_hamiltonianVectorField`), whereas a Darboux chart sends the
  Hamiltonian vector field of its momentum to `+∂_φ`
  (`TauCeti.SmoothTwoForm.IsDarbouxChart.mvfderiv_hamiltonianVectorField_eq_of_eqOn_snd`).

With the conventions `ι_{X_f} σ = -df` and `σ = ∑ dpᵢ ∧ dqᵢ` in Darboux coordinates `(q, p)`, the
oscillator is thus brought into the normal form of the Carathéodory–Jacobi–Lie theorem
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_snd_castAdd_eq`) by its clockwise angle,
and the counterclockwise angle, the more familiar polar angle, has the wrong orientation.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, §50 (action–angle variables of the harmonic oscillator).
* C. Laurent-Gengoux, E. Miranda and P. Vanhaecke, *Action-angle coordinates for integrable
  systems on Poisson manifolds*, International Mathematics Research Notices 2011, Theorem 2.1.
-/

public section

noncomputable section

open Real Set ContinuousLinearMap
open scoped ContDiff Manifold

namespace TauCeti.Examples.OscillatorAngle

/-! ### The two angles of a point of the right half-plane -/

/-- The angle of a point `(q, p)` of the right half-plane `q > 0` measured counterclockwise from
the `q`-axis: the `φ ∈ (-π / 2, π / 2)` with `(q, p) = r (cos φ, sin φ)`, `r = √(q² + p²)`. -/
def counterclockwiseAngle (y : ℝ × ℝ) : ℝ :=
  arctan (y.2 / y.1)

theorem counterclockwiseAngle_apply (y : ℝ × ℝ) : counterclockwiseAngle y = arctan (y.2 / y.1) :=
  (rfl)

/-- The angle of a point `(q, p)` of the right half-plane `q > 0` measured clockwise from the
`p`-axis: the `θ ∈ (0, π)` with `(q, p) = r (sin θ, cos θ)`, `r = √(q² + p²)`. -/
def clockwiseAngle (y : ℝ × ℝ) : ℝ :=
  π / 2 - counterclockwiseAngle y

theorem clockwiseAngle_apply (y : ℝ × ℝ) : clockwiseAngle y = π / 2 - arctan (y.2 / y.1) :=
  (rfl)

theorem counterclockwiseAngle_mem_Ioo (y : ℝ × ℝ) :
    counterclockwiseAngle y ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

theorem clockwiseAngle_mem_Ioo (y : ℝ × ℝ) : clockwiseAngle y ∈ Ioo 0 π := by
  have h := counterclockwiseAngle_mem_Ioo y
  constructor <;> rw [clockwiseAngle] <;> linarith [h.1, h.2]

/-- The derivative of the counterclockwise angle off the `p`-axis: `dφ = (q dp - p dq) / r²`. -/
theorem hasFDerivAt_counterclockwiseAngle {y : ℝ × ℝ} (hy : y.1 ≠ 0) :
    HasFDerivAt counterclockwiseAngle
      ((y.1 ^ 2 + y.2 ^ 2)⁻¹ • (y.1 • snd ℝ ℝ ℝ - y.2 • fst ℝ ℝ ℝ)) y := by
  have hdiv : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 * z.1⁻¹)
      (y.2 • ((-(y.1 ^ 2)⁻¹) • fst ℝ ℝ ℝ) + y.1⁻¹ • snd ℝ ℝ ℝ) y := by
    have hinv := ((hasDerivAt_inv hy).comp_hasFDerivAt y (hasFDerivAt_fst (𝕜 := ℝ) (p := y)))
    exact hasFDerivAt_snd.mul hinv
  refine (hdiv.arctan.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  · have h2 : y.1 ^ 2 + y.2 ^ 2 ≠ 0 := by positivity
    ext <;> simp [field]
  · simp [counterclockwiseAngle, div_eq_mul_inv]

/-- The derivative of the clockwise angle off the `p`-axis: `dθ = (p dq - q dp) / r²`. -/
theorem hasFDerivAt_clockwiseAngle {y : ℝ × ℝ} (hy : y.1 ≠ 0) :
    HasFDerivAt clockwiseAngle
      (-((y.1 ^ 2 + y.2 ^ 2)⁻¹ • (y.1 • snd ℝ ℝ ℝ - y.2 • fst ℝ ℝ ℝ))) y :=
  (hasFDerivAt_counterclockwiseAngle hy).const_sub (π / 2)

/-- For `q > 0`, `√(1 + (p / q)²) = r / q` with `r = √(q² + p²)`. -/
private theorem sqrt_one_add_div_sq {y : ℝ × ℝ} (hy : 0 < y.1) :
    √(1 + (y.2 / y.1) ^ 2) = √(y.1 ^ 2 + y.2 ^ 2) / y.1 := by
  rw [show 1 + (y.2 / y.1) ^ 2 = (√(y.1 ^ 2 + y.2 ^ 2) / y.1) ^ 2 by
    rw [div_pow √_, sq_sqrt (by positivity)]
    field_simp]
  exact sqrt_sq (by positivity)

/-- On the right half-plane the counterclockwise angle is the angle of Mathlib's polar
coordinates `polarCoord`, there the argument of `q + i p`. -/
theorem counterclockwiseAngle_eq_polarCoord_snd {y : ℝ × ℝ} (hy : 0 < y.1) :
    counterclockwiseAngle y = (polarCoord y).2 := by
  have hr0 : √(y.1 ^ 2 + y.2 ^ 2) ≠ 0 := by positivity
  rw [counterclockwiseAngle_apply, polarCoord_apply, arctan_eq_arcsin, sqrt_one_add_div_sq hy,
    Complex.arg_of_re_nonneg (by simpa using hy.le)]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [field, ← sq]

/-- On the right half-plane, the point with clockwise angle `θ` and action `I = (q² + p²) / 2` is
`(√(2I) sin θ, √(2I) cos θ)`: the action–angle parametrization recovers the point. -/
theorem oscillatorActionAngle_clockwiseAngle {y : ℝ × ℝ} (hy : 0 < y.1) :
    oscillatorActionAngle 1 1 (clockwiseAngle y, oscillatorHamiltonian 1 1 y) = y := by
  have hr : √(2 * oscillatorHamiltonian 1 1 y) = √(y.1 ^ 2 + y.2 ^ 2) := by
    rw [oscillatorHamiltonian_apply]
    ring_nf
  have hr0 : √(y.1 ^ 2 + y.2 ^ 2) ≠ 0 := by positivity
  rw [oscillatorActionAngle_apply, clockwiseAngle_apply, sin_pi_div_two_sub, cos_pi_div_two_sub,
    cos_arctan, sin_arctan, sqrt_one_add_div_sq hy, hr]
  ext <;> simp [field]

/-- At a point `(√(2I) sin θ, √(2I) cos θ)` with `θ ∈ (0, π)` and `I > 0`, the clockwise angle is
`θ`. -/
theorem clockwiseAngle_oscillatorActionAngle {θ I : ℝ} (hθ : θ ∈ Ioo 0 π) (hI : 0 < I) :
    clockwiseAngle (oscillatorActionAngle 1 1 (θ, I)) = θ := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hr0 : √(2 * I) ≠ 0 := by positivity
  have hcot : (oscillatorActionAngle 1 1 (θ, I)).2 / (oscillatorActionAngle 1 1 (θ, I)).1 =
      tan (π / 2 - θ) := by
    rw [oscillatorActionAngle_apply, tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
    simp only [mul_one, sqrt_one, div_one]
    field_simp
  rw [clockwiseAngle_apply, hcot, arctan_tan (by linarith [hθ.2]) (by linarith [hθ.1])]
  ring

/-- The oscillator energy is positive off the `p`-axis. -/
private theorem oscillatorHamiltonian_pos {y : ℝ × ℝ} (hy : y.1 ≠ 0) :
    0 < oscillatorHamiltonian 1 1 y := by
  rw [oscillatorHamiltonian_apply]
  positivity

/-- On the right half-plane the clockwise angle is a real lift of the oscillator angle
`TauCeti.oscillatorAngle 1 1`, which takes values in `ℝ / 2πℤ`. -/
theorem coe_clockwiseAngle {y : ℝ × ℝ} (hy : 0 < y.1) :
    (clockwiseAngle y : Real.Angle) = oscillatorAngle 1 1 y := by
  conv_rhs => rw [← oscillatorActionAngle_clockwiseAngle hy]
  exact (oscillatorAngle_oscillatorActionAngle
    (y := (clockwiseAngle y, oscillatorHamiltonian 1 1 y)) one_pos one_pos
    (oscillatorHamiltonian_pos (ne_of_gt hy))).symm

/-! ### The clockwise chart -/

/-- The first coordinate of `(√(2I) sin θ, √(2I) cos θ)` is positive for `θ ∈ (0, π)` and
`I > 0`. -/
private theorem oscillatorActionAngle_fst_pos {θ I : ℝ} (hθ : θ ∈ Ioo 0 π) (hI : 0 < I) :
    0 < (oscillatorActionAngle 1 1 (θ, I)).1 := by
  rw [oscillatorActionAngle_apply]
  have := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  simp only [mul_one, sqrt_one, div_one]
  positivity

/-- The **clockwise angle–action chart** `(q, p) ↦ (θ, I)` of the oscillator, from the right
half-plane `q > 0` onto `(0, π) × (0, ∞)`, where `θ` is the angle measured clockwise from the
`p`-axis and `I = (q² + p²) / 2`. Its inverse is the action–angle parametrization
`(θ, I) ↦ (√(2I) sin θ, √(2I) cos θ)` (`TauCeti.oscillatorActionAngle 1 1`). The coordinates are
indexed by `Fin 1`, as for the Darboux charts of `TauCeti.SmoothTwoForm.IsDarbouxChart`. -/
def clockwiseChart : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) (ℝ × ℝ)
    ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ where
  toFun y := (fun _ ↦ clockwiseAngle y, fun _ ↦ oscillatorHamiltonian 1 1 y)
  invFun z := oscillatorActionAngle 1 1 (z.1 0, z.2 0)
  source := {y | 0 < y.1}
  target := (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (z.1 0, z.2 0)) ⁻¹' (Ioo 0 π ×ˢ Ioi 0)
  map_source' y hy := ⟨clockwiseAngle_mem_Ioo y, oscillatorHamiltonian_pos (ne_of_gt hy)⟩
  map_target' z hz := oscillatorActionAngle_fst_pos hz.1 hz.2
  left_inv' y hy := oscillatorActionAngle_clockwiseAngle hy
  right_inv' z hz := by
    rw [clockwiseAngle_oscillatorActionAngle hz.1 hz.2,
      oscillatorHamiltonian_oscillatorActionAngle one_pos one_pos (le_of_lt hz.2), one_mul]
    exact Prod.ext (eq_const_of_unique z.1).symm (eq_const_of_unique z.2).symm
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := (isOpen_Ioo.prod isOpen_Ioi).preimage (by fun_prop)
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 <|
    (contDiffOn_pi.2 fun _ ↦ contDiffOn_const.sub
      ((contDiff_snd.contDiffOn.div contDiff_fst.contDiffOn fun _ hy ↦ ne_of_gt hy).arctan)).prodMk
      (contDiffOn_pi.2 fun _ ↦ (contDiff_oscillatorHamiltonian 1 1).contDiffOn)
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 <|
    contDiffOn_oscillatorActionAngle.comp (by fun_prop) fun _ hz ↦ hz.2

@[simp]
theorem clockwiseChart_apply (y : ℝ × ℝ) :
    clockwiseChart y = (fun _ ↦ clockwiseAngle y, fun _ ↦ oscillatorHamiltonian 1 1 y) :=
  (rfl)

/-- The inverse of the clockwise chart is the action–angle parametrization. -/
@[simp]
theorem clockwiseChart_symm_apply (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    clockwiseChart.toPartialEquiv.symm z = oscillatorActionAngle 1 1 (z.1 0, z.2 0) :=
  (rfl)

@[simp]
theorem mem_clockwiseChart_source {y : ℝ × ℝ} : y ∈ clockwiseChart.source ↔ 0 < y.1 :=
  Iff.rfl

@[simp]
theorem mem_clockwiseChart_target {z : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    z ∈ clockwiseChart.target ↔ z.1 0 ∈ Ioo 0 π ∧ 0 < z.2 0 :=
  Iff.rfl

/-- The clockwise chart sends `(1, 0)` to `(θ, I) = (π / 2, 1 / 2)`. -/
theorem clockwiseChart_one_zero :
    clockwiseChart (1, 0) = (fun _ ↦ π / 2, fun _ ↦ 1 / 2) := by
  simp [clockwiseAngle_apply, oscillatorHamiltonian_apply]

/-- The momentum of the clockwise chart is the oscillator energy `f = (q² + p²) / 2`. -/
theorem eqOn_oscillatorHamiltonian_clockwiseChart :
    EqOn (oscillatorHamiltonian 1 1) (fun y ↦ (clockwiseChart y).2 0) clockwiseChart.source :=
  fun _ _ ↦ rfl

/-- The derivative of the oscillator energy is `dI = q dq + p dp`. -/
private theorem hasFDerivAt_oscillatorHamiltonian_one (y : ℝ × ℝ) :
    HasFDerivAt (oscillatorHamiltonian 1 1) (y.1 • fst ℝ ℝ ℝ + y.2 • snd ℝ ℝ ℝ) y := by
  simpa using hasFDerivAt_oscillatorHamiltonian 1 1 y

/-- The differential of an angle–action chart `(q, p) ↦ (α, I)` whose angle `α` has derivative
`L` at `y`: `(dα, dI) = (L, q dq + p dp)`. -/
private theorem mvfderiv_angleChart_apply {α : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {y : ℝ × ℝ}
    (hα : HasFDerivAt α L y) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ)
        (fun y ↦ (fun _ : Fin 1 ↦ α y, fun _ : Fin 1 ↦ oscillatorHamiltonian 1 1 y)) y v =
      (fun _ ↦ L v, fun _ ↦ y.1 * v.1 + y.2 * v.2) := by
  have h := (hasFDerivAt_pi.2 fun _ : Fin 1 ↦ hα).prodMk
    (hasFDerivAt_pi.2 fun _ : Fin 1 ↦ hasFDerivAt_oscillatorHamiltonian_one y)
  rw [mvfderiv_eq_fderiv_apply, h.fderiv]
  -- Read the tangent vector as a vector of the model space, where the evaluation lemmas apply.
  obtain ⟨a, b⟩ : ℝ × ℝ := v
  ext
  all_goals simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, add_apply,
    smul_apply, coe_fst', coe_snd', smul_eq_mul]

/-- The differential of the clockwise chart: `(dθ, dI) = ((p dq - q dp) / r², q dq + p dp)`. -/
theorem mvfderiv_clockwiseChart_apply {y : ℝ × ℝ} (hy : 0 < y.1)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) clockwiseChart y v =
      (fun _ ↦ (y.2 * v.1 - y.1 * v.2) / (y.1 ^ 2 + y.2 ^ 2),
        fun _ ↦ y.1 * v.1 + y.2 * v.2) := by
  refine (mvfderiv_angleChart_apply (hasFDerivAt_clockwiseAngle (ne_of_gt hy)) v).trans
    (Prod.ext (funext fun _ ↦ ?_) rfl)
  -- Read the tangent vector as a vector of the model space, where the evaluation lemmas apply.
  obtain ⟨a, b⟩ : ℝ × ℝ := v
  simp only [neg_apply, smul_apply, sub_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

/-- **The clockwise angle–action chart is a Darboux chart.** It pulls `dI ∧ dθ` back to
`dp ∧ dq` on the right half-plane. -/
theorem isDarbouxChart_clockwiseChart :
    (canSymplecticForm (V := ℝ)).constSmooth.IsDarbouxChart clockwiseChart where
  eval₂_eq y hy v w := by
    have hy' : y.1 ≠ 0 := ne_of_gt (mem_clockwiseChart_source.1 hy)
    have h : y.1 ^ 2 + y.2 ^ 2 ≠ 0 := by positivity
    rw [eval₂_constSmooth_canSymplecticForm, mvfderiv_clockwiseChart_apply hy,
      mvfderiv_clockwiseChart_apply hy]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    field_simp
    ring

/-- **The oscillator flow in the clockwise chart.** The Hamiltonian vector field of
`f = (q² + p²) / 2` is the coordinate field `∂_θ` of the clockwise chart, since `f` is its
momentum. -/
theorem mvfderiv_clockwiseChart_hamiltonianVectorField {y : ℝ × ℝ} (hy : 0 < y.1) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) clockwiseChart y
        ((canSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField
          (oscillatorHamiltonian 1 1) y) =
      (Pi.single 0 1, 0) :=
  isDarbouxChart_clockwiseChart.mvfderiv_hamiltonianVectorField_eq_of_eqOn_snd
    eqOn_oscillatorHamiltonian_clockwiseChart hy

/-! ### The counterclockwise chart -/

/-- The clockwise angle `π / 2 - φ` of a counterclockwise angle `φ ∈ (-π / 2, π / 2)` lies in
`(0, π)`. -/
private theorem pi_div_two_sub_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    π / 2 - φ ∈ Ioo 0 π :=
  ⟨by linarith [hφ.2], by linarith [hφ.1, pi_pos]⟩

/-- The **counterclockwise angle–action chart** `(q, p) ↦ (φ, I)` of the oscillator, from the
right half-plane `q > 0` onto `(-π / 2, π / 2) × (0, ∞)`, where `φ` is the angle measured
counterclockwise from the `q`-axis and `I = (q² + p²) / 2`. Its inverse is
`(φ, I) ↦ (√(2I) cos φ, √(2I) sin φ)`, the action–angle parametrization at the clockwise angle
`π / 2 - φ`. -/
def counterclockwiseChart :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) (ℝ × ℝ)
      ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ where
  toFun y := (fun _ ↦ counterclockwiseAngle y, fun _ ↦ oscillatorHamiltonian 1 1 y)
  invFun z := oscillatorActionAngle 1 1 (π / 2 - z.1 0, z.2 0)
  source := {y | 0 < y.1}
  target := (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (z.1 0, z.2 0)) ⁻¹'
    (Ioo (-(π / 2)) (π / 2) ×ˢ Ioi 0)
  map_source' y hy := ⟨counterclockwiseAngle_mem_Ioo y, oscillatorHamiltonian_pos (ne_of_gt hy)⟩
  map_target' z hz := oscillatorActionAngle_fst_pos (pi_div_two_sub_mem_Ioo hz.1) hz.2
  left_inv' y hy := by
    -- The inverse evaluates the action–angle parametrization at the clockwise angle `π / 2 - φ`.
    change oscillatorActionAngle 1 1
      (π / 2 - counterclockwiseAngle y, oscillatorHamiltonian 1 1 y) = y
    rw [← clockwiseAngle.eq_1]
    exact oscillatorActionAngle_clockwiseAngle hy
  right_inv' z hz := by
    simp only [mem_preimage, mem_prod, mem_Ioi] at hz
    have h := clockwiseAngle_oscillatorActionAngle (pi_div_two_sub_mem_Ioo hz.1) hz.2
    rw [clockwiseAngle, sub_right_inj] at h
    rw [h, oscillatorHamiltonian_oscillatorActionAngle one_pos one_pos (le_of_lt hz.2), one_mul]
    exact Prod.ext (eq_const_of_unique z.1).symm (eq_const_of_unique z.2).symm
  open_source := isOpen_lt continuous_const continuous_fst
  open_target := (isOpen_Ioo.prod isOpen_Ioi).preimage (by fun_prop)
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 <|
    (contDiffOn_pi.2 fun _ ↦
      (contDiff_snd.contDiffOn.div contDiff_fst.contDiffOn fun _ hy ↦ ne_of_gt hy).arctan).prodMk
      (contDiffOn_pi.2 fun _ ↦ (contDiff_oscillatorHamiltonian 1 1).contDiffOn)
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 <|
    contDiffOn_oscillatorActionAngle.comp (by fun_prop) fun _ hz ↦ hz.2

@[simp]
theorem counterclockwiseChart_apply (y : ℝ × ℝ) :
    counterclockwiseChart y =
      (fun _ ↦ counterclockwiseAngle y, fun _ ↦ oscillatorHamiltonian 1 1 y) :=
  (rfl)

/-- The inverse of the counterclockwise chart is the action–angle parametrization at the
clockwise angle `π / 2 - φ`. -/
@[simp]
theorem counterclockwiseChart_symm_apply (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    counterclockwiseChart.toPartialEquiv.symm z =
      oscillatorActionAngle 1 1 (π / 2 - z.1 0, z.2 0) :=
  (rfl)

@[simp]
theorem mem_counterclockwiseChart_source {y : ℝ × ℝ} :
    y ∈ counterclockwiseChart.source ↔ 0 < y.1 :=
  Iff.rfl

@[simp]
theorem mem_counterclockwiseChart_target {z : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    z ∈ counterclockwiseChart.target ↔ z.1 0 ∈ Ioo (-(π / 2)) (π / 2) ∧ 0 < z.2 0 :=
  Iff.rfl

/-- The momentum of the counterclockwise chart is the oscillator energy `f = (q² + p²) / 2`. -/
theorem eqOn_oscillatorHamiltonian_counterclockwiseChart :
    EqOn (oscillatorHamiltonian 1 1) (fun y ↦ (counterclockwiseChart y).2 0)
      counterclockwiseChart.source :=
  fun _ _ ↦ rfl

/-- The differential of the counterclockwise chart:
`(dφ, dI) = ((q dp - p dq) / r², q dq + p dp)`. -/
theorem mvfderiv_counterclockwiseChart_apply {y : ℝ × ℝ} (hy : 0 < y.1)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) y) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) counterclockwiseChart y v =
      (fun _ ↦ (y.1 * v.2 - y.2 * v.1) / (y.1 ^ 2 + y.2 ^ 2),
        fun _ ↦ y.1 * v.1 + y.2 * v.2) := by
  refine (mvfderiv_angleChart_apply (hasFDerivAt_counterclockwiseAngle (ne_of_gt hy)) v).trans
    (Prod.ext (funext fun _ ↦ ?_) rfl)
  -- Read the tangent vector as a vector of the model space, where the evaluation lemmas apply.
  obtain ⟨a, b⟩ : ℝ × ℝ := v
  simp only [smul_apply, sub_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

/-- **The counterclockwise chart is a Darboux chart of `-dp ∧ dq`.** It pulls `dI ∧ dφ` back to
`-dp ∧ dq` on the right half-plane: `dp ∧ dq = -dI ∧ dφ`. -/
theorem isDarbouxChart_neg_counterclockwiseChart :
    (-(canSymplecticForm (V := ℝ)).constSmooth).IsDarbouxChart counterclockwiseChart where
  eval₂_eq y hy v w := by
    have hy' : y.1 ≠ 0 := ne_of_gt (mem_counterclockwiseChart_source.1 hy)
    have h : y.1 ^ 2 + y.2 ^ 2 ≠ 0 := by positivity
    rw [SmoothBundleForm.eval₂_neg, eval₂_constSmooth_canSymplecticForm,
      mvfderiv_counterclockwiseChart_apply hy, mvfderiv_counterclockwiseChart_apply hy]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    field_simp
    ring

/-- **The counterclockwise angle–action chart is not canonical.** It is not a Darboux chart of
`dp ∧ dq`, as it is one of `-dp ∧ dq`. -/
theorem not_isDarbouxChart_counterclockwiseChart :
    ¬(canSymplecticForm (V := ℝ)).constSmooth.IsDarbouxChart counterclockwiseChart := by
  intro h
  -- On the source, `dp ∧ dq` would be both the pullback of `dI ∧ dφ` and its negative.
  have key : ∀ y ∈ counterclockwiseChart.source, ∀ v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) y,
      v.1 * w.2 - v.2 * w.1 = 0 := by
    intro y hy v w
    have h₁ := h.eval₂_eq y hy v w
    have h₂ := isDarbouxChart_neg_counterclockwiseChart.eval₂_eq y hy v w
    rw [eval₂_constSmooth_canSymplecticForm] at h₁
    rw [SmoothBundleForm.eval₂_neg, eval₂_constSmooth_canSymplecticForm] at h₂
    linarith
  have h₀ := key (1, 0) (mem_counterclockwiseChart_source.2 one_pos) (1, 0) (0, 1)
  norm_num at h₀

/-- **The oscillator flow in the counterclockwise chart.** The Hamiltonian vector field of
`f = (q² + p²) / 2` is `-∂_φ`: the oscillator decreases the counterclockwise angle, whereas a
Darboux chart sends the Hamiltonian vector field of its momentum to `+∂_φ`. -/
theorem mvfderiv_counterclockwiseChart_hamiltonianVectorField {y : ℝ × ℝ} (hy : 0 < y.1) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) counterclockwiseChart y
        ((canSymplecticForm (V := ℝ)).constSmooth.hamiltonianVectorField
          (oscillatorHamiltonian 1 1) y) =
      (-Pi.single 0 1, 0) := by
  have h := mvfderiv_clockwiseChart_hamiltonianVectorField hy
  rw [mvfderiv_clockwiseChart_apply hy] at h
  rw [mvfderiv_counterclockwiseChart_apply hy]
  have h₁ := congrFun (congrArg Prod.fst h) 0
  have h₂ := congrFun (congrArg Prod.snd h) 0
  simp only [Pi.single_eq_same, Pi.zero_apply] at h₁ h₂
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [Subsingleton.elim i 0]
    simp only [Pi.neg_apply, Pi.single_eq_same]
    linear_combination -h₁
  · simpa using h₂

end TauCeti.Examples.OscillatorAngle
