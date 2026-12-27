/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Examples: the Lipschitz constant of the minimizer of a strongly convex family

Let every slice `g (l, ·)` of a family `g : Λ × W → ℝ` be `μ`-strongly convex with derivative
`G l v` at every point `v`, let `‖G l v - G l' v‖ ≤ C * dist l l'` for all `l, l', v`, and let
`w l` minimize `g (l, ·)` for every `l`. For `0 < μ` the minimizer is then Lipschitz with constant
`C / μ`: `‖w l - w l'‖ ≤ C / μ * dist l l'` (Ghadimi and Wang, Lemma 2.2(b)). This file checks
that the constant `C / μ` is sharp and that the hypothesis `0 < μ` cannot be dropped.

* *Sharpness.* For `g (l, v) = 3 * v ^ 2 / 2 - 2 * l * v` on `ℝ × ℝ` every slice is `3`-strongly
  convex (`strongConvexOn_quadFamily`), its derivative `(3 * v - 2 * l) • 1`
  (`hasFDerivAt_quadFamily`) moves by exactly `2 * dist l l'` (`norm_quadDeriv_sub`), so `μ = 3`
  and `C = 2`, and the minimizer of `g (l, ·)` is `2 * l / 3` (`isMinOn_quadFamily_iff`). Every map
  of minimizers moves by exactly `C / μ * dist l l' = 2 / 3 * dist l l'`
  (`dist_argmin_quadFamily`), so it is `K`-Lipschitz exactly when `2 / 3 ≤ K`
  (`lipschitzWith_argmin_quadFamily_iff`).
* *`0 < μ` is needed.* For `g = 0`, `G = 0`, `C = 0` and `μ = 0` every other hypothesis holds,
  and `C / μ = 0 / 0 = 0` in Lean. The map `stepArgmin` with `stepArgmin 0 = 0` and
  `stepArgmin l = 1` for `l ≠ 0` is a map of minimizers (`isMinOn_stepArgmin`) that is not even
  continuous (`not_continuous_stepArgmin`), so the conclusion fails
  (`not_forall_dist_stepArgmin_le`).

All declarations are in the namespace `TauCeti.Examples.ParametricMinimizer`.

## References

* S. Ghadimi, M. Wang, *Approximation methods for bilevel programming*, arXiv:1802.02246, 2018,
  Lemma 2.2(b).
-/

public section

open Set
open scoped NNReal

namespace TauCeti.Examples.ParametricMinimizer

/-! ### Sharpness of the constant `C / μ` -/

/-- The family `g (l, v) = 3 * v ^ 2 / 2 - 2 * l * v`, whose slices are `3`-strongly convex. -/
noncomputable def quadFamily (p : ℝ × ℝ) : ℝ := 3 * p.2 ^ 2 / 2 - 2 * p.1 * p.2

/-- The derivative of the slice `quadFamily (l, ·)` at `v`: the functional
`h ↦ (3 * v - 2 * l) * h`. -/
noncomputable def quadDeriv (l v : ℝ) : StrongDual ℝ ℝ := (3 * v - 2 * l) • 1

/-- The value of `quadFamily` at `(l, v)`. -/
@[simp]
theorem quadFamily_apply (l v : ℝ) : quadFamily (l, v) = 3 * v ^ 2 / 2 - 2 * l * v := (rfl)

/-- The functional `quadDeriv l v` sends `h` to `(3 * v - 2 * l) * h`. -/
@[simp]
theorem quadDeriv_apply (l v h : ℝ) : quadDeriv l v h = (3 * v - 2 * l) * h := by
  simp [quadDeriv]

/-- Every slice of `quadFamily` is `3`-strongly convex: subtracting `3 / 2 * ‖v‖ ^ 2` leaves the
linear function `v ↦ -2 * l * v`. -/
theorem strongConvexOn_quadFamily (l : ℝ) : StrongConvexOn univ 3 fun v ↦ quadFamily (l, v) := by
  refine (strongConvexOn_iff_convex (E := ℝ)).2 ?_
  convert (LinearMap.mul ℝ ℝ (-2 * l)).convexOn convex_univ using 1
  ext v
  simp only [quadFamily_apply, LinearMap.mul_apply', Real.norm_eq_abs, sq_abs]
  ring

/-- The slice `quadFamily (l, ·)` has derivative `quadDeriv l v` at every `v`. -/
theorem hasFDerivAt_quadFamily (l v : ℝ) :
    HasFDerivAt (fun v ↦ quadFamily (l, v)) (quadDeriv l v) v := by
  have h₀ : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2 / 2 - 2 * l * u) _ v :=
    (((hasDerivAt_pow 2 v).const_mul 3).div_const 2).fun_sub
      ((hasDerivAt_id' v).const_mul (2 * l))
  have h : HasDerivAt (fun v ↦ quadFamily (l, v)) (3 * v - 2 * l) v := by
    simp only [quadFamily_apply]
    exact h₀.congr_deriv (by push_cast; ring)
  convert h.hasFDerivAt using 1
  ext
  simp

/-- The derivatives of the slices of `quadFamily` move by exactly `2 * dist l l'`, so the Lipschitz
hypothesis holds with `C = 2` and no smaller constant. -/
theorem norm_quadDeriv_sub (l l' v : ℝ) : ‖quadDeriv l v - quadDeriv l' v‖ = 2 * dist l l' := by
  have h : quadDeriv l v - quadDeriv l' v = (2 * (l' - l)) • (1 : StrongDual ℝ ℝ) := by
    ext
    simp
    ring
  rw [h, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_mul, abs_two, Real.dist_eq,
    abs_sub_comm]

/-- The slice `quadFamily (l, ·)` is minimized exactly at `2 * l / 3`. -/
theorem isMinOn_quadFamily_iff {l v : ℝ} :
    IsMinOn (fun v ↦ quadFamily (l, v)) univ v ↔ v = 2 * l / 3 := by
  have key : ∀ u, quadFamily (l, u) = 3 / 2 * (u - 2 * l / 3) ^ 2 - 2 * l ^ 2 / 3 := fun u ↦ by
    rw [quadFamily_apply]
    ring
  rw [isMinOn_univ_iff]
  refine ⟨fun h ↦ ?_, fun h u ↦ ?_⟩
  · have h' := h (2 * l / 3)
    simp only [key, sub_self] at h'
    nlinarith [sq_nonneg (v - 2 * l / 3)]
  · simp only [key, h, sub_self]
    nlinarith [sq_nonneg (u - 2 * l / 3)]

/-- **The constant `C / μ` is attained.** Every map of minimizers of `quadFamily` moves by exactly
`C / μ * dist l l'`, with `C = 2` and `μ = 3`. -/
theorem dist_argmin_quadFamily {w : ℝ → ℝ}
    (hw : ∀ l, IsMinOn (fun v ↦ quadFamily (l, v)) univ (w l)) (l l' : ℝ) :
    dist (w l) (w l') = 2 / 3 * dist l l' := by
  rw [isMinOn_quadFamily_iff.1 (hw l), isMinOn_quadFamily_iff.1 (hw l'), Real.dist_eq,
    Real.dist_eq, show 2 * l / 3 - 2 * l' / 3 = 2 / 3 * (l - l') by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]

/-- A map of minimizers of `quadFamily` is `K`-Lipschitz exactly when `2 / 3 ≤ K`: its best
Lipschitz constant is `C / μ = 2 / 3`. -/
theorem lipschitzWith_argmin_quadFamily_iff {w : ℝ → ℝ}
    (hw : ∀ l, IsMinOn (fun v ↦ quadFamily (l, v)) univ (w l)) {K : ℝ≥0} :
    LipschitzWith K w ↔ 2 / 3 ≤ (K : ℝ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .of_dist_le_mul fun l l' ↦ ?_⟩
  · have h10 := h.dist_le_mul 1 0
    rwa [dist_argmin_quadFamily hw, Real.dist_eq, sub_zero, abs_one, mul_one, mul_one] at h10
  · rw [dist_argmin_quadFamily hw]
    exact mul_le_mul_of_nonneg_right h dist_nonneg

/-! ### The hypothesis `0 < μ` is needed -/

/-- A map of minimizers of the zero family that jumps at `0`: it is `0` at `0` and `1` elsewhere. -/
noncomputable def stepArgmin (l : ℝ) : ℝ := if l = 0 then 0 else 1

/-- `stepArgmin` vanishes at `0`. -/
@[simp]
theorem stepArgmin_zero : stepArgmin 0 = 0 := by simp [stepArgmin]

/-- `stepArgmin` is `1` away from `0`. -/
@[simp]
theorem stepArgmin_of_ne_zero {l : ℝ} (hl : l ≠ 0) : stepArgmin l = 1 := by simp [stepArgmin, hl]

/-- Every slice of the zero family is `0`-strongly convex. -/
example : StrongConvexOn univ 0 fun _ : ℝ ↦ (0 : ℝ) :=
  strongConvexOn_zero.2 (convexOn_const _ convex_univ)

/-- The slices of the zero family have derivative `0` everywhere. -/
example (v : ℝ) : HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : StrongDual ℝ ℝ) v :=
  hasFDerivAt_const _ _

/-- The derivatives of the slices of the zero family satisfy the Lipschitz hypothesis with
`C = 0`. -/
example (l l' : ℝ) : ‖(0 : StrongDual ℝ ℝ) - 0‖ ≤ 0 * dist l l' := by simp

/-- `stepArgmin l` minimizes the zero slice, for every `l`. -/
theorem isMinOn_stepArgmin (l : ℝ) : IsMinOn (fun _ : ℝ ↦ (0 : ℝ)) univ (stepArgmin l) :=
  isMinOn_const

/-- The map of minimizers `stepArgmin` is not continuous. -/
theorem not_continuous_stepArgmin : ¬ Continuous stepArgmin := by
  intro h
  have ht : Filter.Tendsto stepArgmin (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun l hl ↦ by
      simp [stepArgmin_of_ne_zero (mem_compl_singleton_iff.1 hl)]
  exact not_continuousAt_of_tendsto ht nhdsWithin_le_nhds (by simp) h.continuousAt

/-- **`0 < μ` cannot be dropped.** With `μ = 0` and `C = 0`, the bound `C / μ * dist l l'` is `0`,
but the map of minimizers `stepArgmin` moves. -/
theorem not_forall_dist_stepArgmin_le :
    ¬ ∀ l l' : ℝ, dist (stepArgmin l) (stepArgmin l') ≤ 0 / 0 * dist l l' := by
  intro h
  have h10 := h 1 0
  norm_num [stepArgmin_of_ne_zero one_ne_zero] at h10

end TauCeti.Examples.ParametricMinimizer
