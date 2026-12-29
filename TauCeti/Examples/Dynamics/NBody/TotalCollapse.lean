/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Dynamics.NBody.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Total collapse: masses of both signs

The theorem on total collapse,
`TauCeti.NBody.IsSolutionOn.angularMomentum_eq_zero_of_inertia_tendsto_zero`, fails for masses of
both signs. Two bodies of masses `1, -1` always have the same acceleration, so their separation is
constant if they start with the same velocity. In the plane, starting at `-1` and `0` with common
velocity `1 + i`, they move on `[0, 1)` with moment of inertia `(1 - t)²`, which tends to `0`, while
the angular momentum is not `0`.
-/

public section

namespace TauCeti.Examples.NBodyTotalCollapse

open Filter Set TauCeti.NBody Topology

/-- **Nonnegative masses are needed** in the theorem on total collapse: masses `1, -1` admit a
solution on `[0, 1)` whose moment of inertia tends to `0`, with angular momentum different from
`0`. -/
theorem exists_isSolutionOn_angularMomentum_ne_zero_of_neg_mass :
    ∃ x v : ℝ → Fin 2 → ℂ, IsSolutionOn ![1, -1] x v (Ico 0 1) ∧
      Tendsto (fun t ↦ inertia ![1, -1] (x t)) (𝓝[<] 1) (𝓝 0) ∧
      NBody.angularMomentum ![1, -1] (x 0) (v 0) ≠ 0 := by
  have hid (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hpos (c : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2 + t * Complex.I + c : ℂ))
      (1 - t + Complex.I) t := by
    simpa using ((((hid t).fun_sub (((hid t).fun_pow 2).div_const 2)).fun_add
      ((hid t).mul_const Complex.I)).add_const c)
  have hvel (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - t + Complex.I : ℂ)) (-1) t :=
    ((hid t).const_sub 1).add_const Complex.I
  refine ⟨fun t ↦ ![t - t ^ 2 / 2 + t * Complex.I + (-1), t - t ^ 2 / 2 + t * Complex.I + 0],
    fun t _ ↦ 1 - t + Complex.I, ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩, ?_, fun h ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · refine (hasDerivAt_pi.2 fun j ↦ ?_).hasDerivWithinAt
    fin_cases j
    · exact hpos (-1) t
    · exact hpos 0 t
  · refine (hasDerivAt_pi.2 fun j ↦ ?_).hasDerivWithinAt
    convert hvel t using 1
    fin_cases j <;> simp [newtonAccel_def]
  · have hI (t : ℝ) : inertia ![1, -1] ![(t - t ^ 2 / 2 + t * Complex.I + (-1) : ℂ),
        t - t ^ 2 / 2 + t * Complex.I + 0] = (1 - t) ^ 2 := by
      simp [inertia_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.ofReal_pow]
      ring
    simp only [hI]
    have : Tendsto (fun t : ℝ ↦ (1 - t) ^ 2) (𝓝 1) (𝓝 ((1 - 1) ^ 2)) :=
      ((continuous_const.sub continuous_id).pow 2).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  · have := congrFun₂ h 1 Complex.I
    simp [NBody.angularMomentum_apply, Complex.inner] at this

end TauCeti.Examples.NBodyTotalCollapse
