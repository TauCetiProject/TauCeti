/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
public import TauCeti.Topology.Circle.Degree.Square.Direction
import TauCeti.Topology.Circle.Normalize

/-!
# Zero charges on the square

A continuous function `c : I² → ℂ` on the square that vanishes nowhere on the boundary `∂I²` has
two integers attached to it: the degree of its direction `c / |c|` around the boundary of the
square (`TauCeti.squareBoundaryDegree`), and the number of its zeros counted with their
topological multiplicities. This file proves that they agree, the argument principle on the
square for continuous functions.

The zeros are counted on the open square through the radial disc `TauCeti.squareDisc : 𝔻 → I²`,
which carries the circle of radius `ρ < 1` onto the boundary of the square shrunk by `ρ` about its
centre (`TauCeti.squareDisc_apply_of_coe_eq_mul`). The zero charge of this disc for `c`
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

## Main results

* `ContinuousMap.zeroCharge_squareDisc_eq_squareBoundaryDegree`: the argument principle on the
  square.
-/

public section

noncomputable section

open Set
open scoped unitInterval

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
  -- The direction of `c` along the boundary of the square shrunk by `ρ`, read on the circle.
  let v : C(Circle, ℂ) := c.comp ((⟨cubeScale ρ, continuous_cubeScale.comp
    (continuous_const.prodMk continuous_id)⟩ : C(Fin 2 → I, Fin 2 → I)).comp squareBoundaryPoint)
  have hv (ζ : Circle) : v ζ ≠ 0 :=
    hne (cubeRadius_cubeScale_of_mem_boundary hρ₀.le hρ₁.le
      (squareBoundaryPoint_mem_boundary ζ)).ge
  let u : C(Circle, Circle) := v.normalizeToCircle hv
  -- The zero charge is the degree of `u`, by winding along the circle of radius `ρ`.
  have h₁ : c.zeroCharge squareDisc = u.circleDegree := by
    rw [zeroCharge_eq_degree_toBasedLoop (z₀ := 0) hρ₀ (Metric.closedBall_subset_ball hρ₁)
      (fun z hz ↦ ?_) (u := u) fun ζ hζ ↦ ?_, Circle.degree_toBasedLoop]
    · rw [Metric.mem_ball, dist_zero_right, ← cubeRadius_squareDisc]
      exact hK _ hz
    · rw [coe_normalizeToCircle_apply,
        squareDisc_apply_of_coe_eq_mul hρ₀.le (by rw [Complex.UnitDisc.coe_mk, zero_add])]
      simp only [v, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  -- The degree of `u` is that of the direction of `c` around the shrunk square.
  have h₂ : u.circleDegree =
      squareBoundaryDegree fun y ↦ (c (cubeScale ρ y)).circleDirection :=
    circleDegree_eq_squareBoundaryDegree fun ζ ↦ by
      ext1
      rw [coe_normalizeToCircle_apply,
        Complex.coe_circleDirection (z := c (cubeScale ρ (squareBoundaryPoint ζ))) (hv ζ)]
      simp only [v, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  -- Growing the shrunk square back to `I²` meets no zero of `c`.
  have h₃ := squareBoundaryDegree_eq_of_homotopy
    (H := fun q : I × (Fin 2 → I) ↦ (c (cubeScale (ρ + q.1 * (1 - ρ)) q.2)).circleDirection) <| by
    refine ContinuousOn.circleDirection
      (g := fun q : I × (Fin 2 → I) ↦ c (cubeScale (ρ + q.1 * (1 - ρ)) q.2))
      (c.continuous.comp (continuous_cubeScale.comp
        (by fun_prop : Continuous fun q : I × (Fin 2 → I) ↦ (ρ + (q.1 : ℝ) * (1 - ρ), q.2)))
        ).continuousOn fun q hq ↦ hne ?_
    have hs₀ : 0 ≤ ρ + (q.1 : ℝ) * (1 - ρ) := by nlinarith [q.1.property.1]
    have hs₁ : ρ + (q.1 : ℝ) * (1 - ρ) ≤ 1 := by nlinarith [q.1.property.2]
    rw [cubeRadius_cubeScale_of_mem_boundary hs₀ hs₁ hq.2]
    nlinarith [q.1.property.1]
  simp only [Set.Icc.coe_zero, zero_mul, add_zero, Set.Icc.coe_one, one_mul,
    add_sub_cancel, cubeScale_one] at h₃
  rw [h₁, h₂, h₃]
  exact squareBoundaryDegree_congr fun y hy ↦ Circle.ext <| by
    rw [Complex.coe_circleDirection (hc y hy), hΓ y hy]

end ContinuousMap
