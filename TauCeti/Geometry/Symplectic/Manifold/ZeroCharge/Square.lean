/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
public import TauCeti.Topology.Circle.Degree.Square.Direction
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Topology.Circle.Normalize

/-!
# Zero charges on the square

A continuous function `c : I² → ℂ` on the square that vanishes nowhere on the boundary `∂I²` has
two integers attached to it: the degree of its direction `c / |c|` around the boundary of the
square (`TauCeti.squareBoundaryDegree`), and the number of its zeros counted with their
topological multiplicities. This file proves that they agree, the argument principle on the
square for continuous functions.

The zeros are counted on the open square through a disc. The disc `TauCeti.squareDisc : 𝔻 → I²`
maps the open unit disc onto the open square radially: it sends `ρ ζ`, for `0 < ρ < 1` and `ζ` on
the unit circle, to the point at `sup` radius `ρ` from the centre (`TauCeti.cubeRadius`) in the
direction `ζ`, the rescaling by `ρ` of the point of `∂I²` in the direction `ζ`
(`TauCeti.squareDisc_apply_of_coe_eq_mul`). So it carries the circle of radius `ρ` onto the
boundary of the square shrunk by `ρ` about its centre. The zero charge of this disc for `c`
(`ContinuousMap.zeroCharge`) is the number of zeros of `c` in the open square, and it is the degree
of `c / |c|` around `∂I²`
(`ContinuousMap.zeroCharge_squareDisc_eq_squareBoundaryDegree`).

The proof reads both integers on the boundary of a shrunk square. The zeros of `c` form a compact
subset of the open square, so they have `sup` radius less than some `ρ < 1`. The zero charge is
the winding number of `c` along the circle of radius `ρ`
(`ContinuousMap.zeroCharge_eq_degree_toBasedLoop`),
which is the degree of `c / |c|` around the boundary of the square shrunk by `ρ`, read through the
direction from the centre (`TauCeti.circleDegree_eq_squareBoundaryDegree`). Growing the shrunk
square back to `I²` does not meet a zero of `c`, so this degree is that around `∂I²`
(`TauCeti.squareBoundaryDegree_eq_of_homotopy`).

## Main definitions

* `TauCeti.squareDisc`: the radial map of the open unit disc onto the open square.

## Main results

* `TauCeti.cubeRadius_squareDisc`, `TauCeti.squareDisc_apply_of_coe_eq_mul`: `squareDisc z` has
  `sup` radius `|z|` from the centre, in the direction of `z`.
* `ContinuousMap.zeroCharge_squareDisc_eq_squareBoundaryDegree`: the argument principle on the
  square.
-/

public section

noncomputable section

open Filter Set Topology
open scoped unitInterval Complex.UnitDisc

namespace TauCeti

/-- The direction `z / |z|` of a nonzero complex number, as a point of the circle. -/
private def circleDirection (z : ℂ) : Circle :=
  Circle.exp (Complex.arg z)

private theorem coe_circleDirection {z : ℂ} (hz : z ≠ 0) :
    (circleDirection z : ℂ) = z / ‖z‖ := by
  rw [circleDirection, Circle.coe_exp, Complex.exp_arg_mul_I hz]

private theorem continuousOn_circleDirection {Z : Type*} [TopologicalSpace Z] {g : Z → ℂ}
    {S : Set Z} (hg : ContinuousOn g S) (h₀ : ∀ z ∈ S, g z ≠ 0) :
    ContinuousOn (fun z ↦ circleDirection (g z)) S :=
  (Topology.IsInducing.subtypeVal.continuousOn_iff).2 <|
    (hg.div (Complex.continuous_ofReal.comp_continuousOn hg.norm) fun z hz ↦ by
      simpa using h₀ z hz).congr fun z hz ↦ coe_circleDirection (h₀ z hz)

/-- The **radial map of the unit disc onto the open square**: `z` goes to the point of the square at
`sup` radius `|z|` from the centre (`TauCeti.cubeRadius_squareDisc`) in the direction of `z`, the
point of `∂I²` in the direction `z / |z|` (`TauCeti.squareBoundaryPoint`) rescaled by `|z|` about
the centre (`TauCeti.squareDisc_apply_of_coe_eq_mul`). It sends the circle of radius `ρ < 1` onto
the boundary of the square shrunk by `ρ`. -/
def squareDisc : C(𝔻, Fin 2 → I) where
  toFun z := cubeScale ‖(z : ℂ)‖ (squareBoundaryPoint (circleDirection z))
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : (z : ℂ) = 0
    · -- At the centre: the rescaling by `|w|` stays within `|w| / 2` of the centre.
      have hdist (w : 𝔻) :
          dist (cubeScale ‖(w : ℂ)‖ (squareBoundaryPoint (circleDirection w))) cubeCenter ≤
            ‖(w : ℂ)‖ / 2 := by
        have hr := (cubeRadius_eq_one_iff _).2 (squareBoundaryPoint_mem_boundary
          (circleDirection w))
        have h := cubeRadius_cubeScale (norm_nonneg (w : ℂ))
          (z := squareBoundaryPoint (circleDirection w))
          (by rw [hr, mul_one]; exact w.norm_lt_one.le)
        rw [hr, mul_one, cubeRadius_def] at h
        linarith
      have hz' : cubeScale ‖(z : ℂ)‖ (squareBoundaryPoint (circleDirection z)) = cubeCenter := by
        rw [hz, norm_zero, cubeScale_zero]
      rw [ContinuousAt, hz', tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_
      have hc : Continuous fun w : 𝔻 ↦ ‖(w : ℂ)‖ / 2 :=
        (Complex.UnitDisc.continuous_coe.norm).div_const 2
      simpa [hz] using hc.tendsto z
    · have hdir : ContinuousAt (fun w : 𝔻 ↦ circleDirection w) z :=
        (continuousOn_circleDirection Complex.UnitDisc.continuous_coe.continuousOn
          fun w hw ↦ hw).continuousAt
          ((isOpen_ne_fun Complex.UnitDisc.continuous_coe continuous_const).mem_nhds hz)
      exact continuous_cubeScale.continuousAt.comp
        ((Complex.UnitDisc.continuous_coe.norm.continuousAt).prodMk
          (squareBoundaryPoint.continuous.continuousAt.comp hdir))

private theorem squareDisc_apply (z : 𝔻) :
    squareDisc z = cubeScale ‖(z : ℂ)‖ (squareBoundaryPoint (circleDirection z)) :=
  rfl

/-- `TauCeti.squareDisc` sends `z = ρ ζ`, with `ρ > 0` and `ζ` on the unit circle, to the point of
`∂I²` in the direction `ζ` rescaled by `ρ` about the centre. -/
theorem squareDisc_apply_of_coe_eq_mul {z : 𝔻} {ρ : ℝ} (hρ : 0 < ρ) {ζ : Circle}
    (hz : (z : ℂ) = ρ * ζ) : squareDisc z = cubeScale ρ (squareBoundaryPoint ζ) := by
  have hnorm : ‖(z : ℂ)‖ = ρ := by
    rw [hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hdir : circleDirection z = ζ := by
    have hz₀ : (z : ℂ) ≠ 0 := by
      rw [hz]
      exact mul_ne_zero (by exact_mod_cast hρ.ne') (Circle.coe_ne_zero ζ)
    ext1
    rw [coe_circleDirection hz₀, hnorm, hz]
    field_simp [(by exact_mod_cast hρ.ne' : (ρ : ℂ) ≠ 0)]
  rw [squareDisc_apply, hnorm, hdir]

/-- `TauCeti.squareDisc` sends the centre of the disc to the centre of the square. -/
@[simp]
theorem squareDisc_zero : squareDisc 0 = cubeCenter := by
  rw [squareDisc_apply, Complex.UnitDisc.coe_zero, norm_zero, cubeScale_zero]

/-- `TauCeti.squareDisc z` has `sup` radius `|z|` from the centre of the square. -/
@[simp]
theorem cubeRadius_squareDisc (z : 𝔻) : cubeRadius (squareDisc z) = ‖(z : ℂ)‖ := by
  have hr := (cubeRadius_eq_one_iff _).2 (squareBoundaryPoint_mem_boundary (circleDirection z))
  rw [squareDisc_apply,
    cubeRadius_cubeScale (norm_nonneg _) (by rw [hr, mul_one]; exact z.norm_lt_one.le), hr,
    mul_one]

/-- `TauCeti.squareDisc` lands in the open square. -/
theorem squareDisc_notMem_boundary (z : 𝔻) : squareDisc z ∉ Cube.boundary (Fin 2) := fun h ↦
  z.norm_ne_one (by rw [← cubeRadius_squareDisc, (cubeRadius_eq_one_iff _).2 h])

end TauCeti

namespace ContinuousMap

open TauCeti

/-- The zeros of a continuous function on the square that vanishes nowhere on `∂I²` lie at `sup`
radius less than some `ρ ∈ (0, 1)` from the centre: they form a compact subset of the open
square. -/
private theorem exists_forall_cubeRadius_lt_of_ne_zero {c : C(Fin 2 → I, ℂ)}
    (hc : ∀ y ∈ Cube.boundary (Fin 2), c y ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ y, c y = 0 → cubeRadius y < ρ := by
  have hKc : IsCompact {y | c y = 0} := (isClosed_eq c.continuous continuous_const).isCompact
  rcases {y | c y = 0}.eq_empty_or_nonempty with h | h
  · exact ⟨1 / 2, by norm_num, by norm_num, fun y hy ↦ (h.subset hy).elim⟩
  · obtain ⟨y₀, hy₀, hmax⟩ := hKc.exists_isMaxOn h continuous_cubeRadius.continuousOn
    have hlt : cubeRadius y₀ < 1 := (cubeRadius_le_one y₀).lt_of_ne fun h₁ ↦
      hc y₀ ((cubeRadius_eq_one_iff y₀).1 h₁) hy₀
    refine ⟨(1 + cubeRadius y₀) / 2, by linarith [cubeRadius_nonneg y₀], by linarith,
      fun y hy ↦ ?_⟩
    linarith [show cubeRadius y ≤ cubeRadius y₀ from hmax hy]

/-- **The argument principle on the square.** Let `c : I² → ℂ` be continuous and vanish nowhere on
the boundary `∂I²` of the square, and let `Γ` be its direction `c / |c|` on `∂I²`. Then the zero
charge of the radial disc `TauCeti.squareDisc` for `c`, the number of zeros of `c` in the open
square counted with their topological multiplicities, is the degree of `Γ` around the boundary of
the square. -/
theorem zeroCharge_squareDisc_eq_squareBoundaryDegree {c : C(Fin 2 → I, ℂ)}
    (hc : ∀ y ∈ Cube.boundary (Fin 2), c y ≠ 0) {Γ : (Fin 2 → I) → Circle}
    (hΓ : ∀ y ∈ Cube.boundary (Fin 2), (Γ y : ℂ) = c y / ‖c y‖) :
    c.zeroCharge squareDisc = squareBoundaryDegree Γ := by
  -- The zeros of `c` have `sup` radius less than some `ρ < 1`.
  obtain ⟨ρ, hρ₀, hρ₁, hK⟩ := exists_forall_cubeRadius_lt_of_ne_zero hc
  have hne {y : Fin 2 → I} (hy : ρ ≤ cubeRadius y) : c y ≠ 0 := fun h ↦ (hK y h).not_ge hy
  have hscale {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) {y : Fin 2 → I}
      (hy : y ∈ Cube.boundary (Fin 2)) : cubeRadius (cubeScale s y) = s := by
    have hr := (cubeRadius_eq_one_iff y).2 hy
    rw [cubeRadius_cubeScale hs₀ (by rw [hr, mul_one]; exact hs₁), hr, mul_one]
  -- The direction of `c` along the boundary of the square shrunk by `ρ`, read on the circle.
  let v : C(Circle, ℂ) := c.comp ((⟨cubeScale ρ, continuous_cubeScale.comp
    (continuous_const.prodMk continuous_id)⟩ : C(Fin 2 → I, Fin 2 → I)).comp squareBoundaryPoint)
  have hv (ζ : Circle) : v ζ ≠ 0 :=
    hne (hscale hρ₀.le hρ₁.le (squareBoundaryPoint_mem_boundary ζ)).ge
  let u : C(Circle, Circle) := v.normalizeToCircle hv
  -- The zero charge is the degree of `u`, by winding along the circle of radius `ρ`.
  have h₁ : c.zeroCharge squareDisc = u.circleDegree := by
    rw [zeroCharge_eq_degree_toBasedLoop (z₀ := 0) hρ₀ (Metric.closedBall_subset_ball hρ₁)
      (fun z hz ↦ ?_) (u := u) fun ζ hζ ↦ ?_, Circle.degree_toBasedLoop]
    · rw [Metric.mem_ball, dist_zero_right, ← cubeRadius_squareDisc]
      exact hK _ hz
    · rw [coe_normalizeToCircle_apply,
        squareDisc_apply_of_coe_eq_mul hρ₀ (by rw [Complex.UnitDisc.coe_mk, zero_add])]
      rfl
  -- The degree of `u` is that of the direction of `c` around the shrunk square.
  have h₂ : u.circleDegree =
      squareBoundaryDegree fun y ↦ circleDirection (c (cubeScale ρ y)) :=
    circleDegree_eq_squareBoundaryDegree fun ζ ↦ by
      ext1
      rw [coe_normalizeToCircle_apply,
        coe_circleDirection (z := c (cubeScale ρ (squareBoundaryPoint ζ))) (hv ζ)]
      rfl
  -- Growing the shrunk square back to `I²` meets no zero of `c`.
  have h₃ := squareBoundaryDegree_eq_of_homotopy
    (H := fun q : I × (Fin 2 → I) ↦ circleDirection (c (cubeScale (ρ + q.1 * (1 - ρ)) q.2))) <| by
    refine continuousOn_circleDirection (c.continuous.comp (continuous_cubeScale.comp
      (by fun_prop : Continuous fun q : I × (Fin 2 → I) ↦ (ρ + (q.1 : ℝ) * (1 - ρ), q.2)))
      ).continuousOn fun q hq ↦ hne ?_
    have hs₀ : 0 ≤ ρ + (q.1 : ℝ) * (1 - ρ) := by nlinarith [q.1.property.1]
    have hs₁ : ρ + (q.1 : ℝ) * (1 - ρ) ≤ 1 := by nlinarith [q.1.property.2]
    rw [hscale hs₀ hs₁ hq.2]
    nlinarith [q.1.property.1]
  simp only [Set.Icc.coe_zero, zero_mul, add_zero, Set.Icc.coe_one, one_mul,
    add_sub_cancel, cubeScale_one] at h₃
  rw [h₁, h₂, h₃]
  exact squareBoundaryDegree_congr fun y hy ↦ Circle.ext <| by
    rw [coe_circleDirection (hc y hy), hΓ y hy]

end ContinuousMap
