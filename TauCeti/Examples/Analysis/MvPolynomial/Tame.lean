/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Tame
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# A polynomial without critical points that fails to be tame

For the polynomial `x²y - x`, the gradient `(2xy - 1, x²)` never vanishes but tends to
zero along `(1/(2r), r)` as `r` tends to infinity. Thus even an empty critical locus does
not imply tameness. This is the example following Definition 3.1 of S. A. Broughton,
*Milnor numbers and the topology of polynomial hypersurfaces*, Invent. Math. 92 (1988),
pp. 225–226.
-/

public section

open MvPolynomial Filter Bornology Topology

namespace TauCeti.Broughton

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem evalGradient_eq (z : Fin 2 → 𝕜) :
    (X 0 ^ 2 * X 1 - X 0 : MvPolynomial (Fin 2) 𝕜).evalGradient z =
      WithLp.toLp 2 ![2 * z 0 * z 1 - 1, z 0 ^ 2] := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [pderiv_X, mul_comm]

/-- The polynomial `x²y - x` has no critical points. -/
theorem evalGradient_ne_zero (z : Fin 2 → 𝕜) :
    (X 0 ^ 2 * X 1 - X 0 : MvPolynomial (Fin 2) 𝕜).evalGradient z ≠ 0 := by
  rw [evalGradient_eq, Ne, WithLp.toLp_eq_zero]
  intro h
  have hx : z 0 = 0 := by simpa using congrFun h 1
  simpa [hx] using congrFun h 0

/-- Broughton's polynomial `x²y - x` fails the exterior gradient bound. -/
theorem not_isTame (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (X 0 ^ 2 * X 1 - X 0 : MvPolynomial (Fin 2) 𝕜).IsTame := by
  let z : 𝕜 → Fin 2 → 𝕜 := fun r ↦ ![r⁻¹ / 2, r]
  have hesc : Tendsto z (cobounded 𝕜) (cocompact (Fin 2 → 𝕜)) := by
    refine (tendsto_norm_atTop_iff_cobounded.mp ?_).mono_right Metric.cobounded_le_cocompact
    refine tendsto_atTop_mono (fun r ↦ ?_) tendsto_norm_cobounded_atTop
    exact norm_le_pi_norm (z r) 1
  have hsmall : Tendsto (fun r : 𝕜 ↦ ‖r⁻¹ / 2‖ ^ 2) (cobounded 𝕜) (𝓝 0) := by
    simpa using ((tendsto_inv₀_cobounded (α := 𝕜)).div_const 2).norm.pow 2
  rw [isTame_iff]
  rintro ⟨ε, hε, h⟩
  obtain ⟨r, hr, hlt, hle⟩ := ((eventually_ne_cobounded (0 : 𝕜)).and
    ((hsmall.eventually_lt_const hε).and (hesc.eventually h))).exists
  have he : 2 * (r⁻¹ / 2) * r - 1 = 0 := by field_simp; simp
  rw [evalGradient_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two] at hle
  exact hlt.not_ge (by simpa [z, he, Real.sqrt_sq (sq_nonneg _)] using hle)

end TauCeti.Broughton
