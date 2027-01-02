/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.ODE.LyapunovStability.CompleteOrbit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.ODE.LyapunovStability.Linear
import TauCeti.Examples.Analysis.ODE.LyapunovStability.Scalar

/-!
# The hypotheses of the Lyapunov stability theorems are needed

Each theorem below shows that one hypothesis of a theorem on the stability of an equilibrium cannot
be dropped: there is an example that satisfies the other hypotheses and for which the conclusion
fails.

* Lyapunov's stability theorem `TauCeti.isLyapunovStable_of_lyapunov` asks that `V` vanish at the
  equilibrium and be positive at the other points of a ball. For the field `x′ = x`, whose origin
  is not stable, `V x = 1 - x ^ 2` violates only the first condition and `V x = -x ^ 2` only the
  second (`TauCeti.LyapunovStabilityExample.exists_pos_fderiv_neg_not_isLyapunovStable`,
  `TauCeti.LyapunovStabilityExample.exists_eq_zero_fderiv_neg_not_isLyapunovStable`).
* LaSalle's invariance principle `TauCeti.eventually_mem_thickening_completeOrbitSet` is about
  solutions with bounded image. The solution `t ↦ t` of `x′ = 1`, with `V x = -x`, is unbounded, and
  there are no complete orbits along which the derivative of `V` vanishes for it to approach
  (`TauCeti.LyapunovStabilityExample.exists_not_eventually_mem_thickening_completeOrbitSet`).
* Chetaev's instability theorem `TauCeti.not_isLyapunovStable_of_chetaev` asks that `V` be positive
  at points arbitrarily close to the equilibrium. For `x′ = -x + x ^ 2` the function `V x = x - 1`
  increases along the field wherever it is positive, but it is negative near the stable equilibrium
  `0` (`TauCeti.LyapunovStabilityExample.exists_fderiv_pos_isLyapunovStable`).
* Lyapunov's indirect method `TauCeti.isExponentiallyStable_of_re_neg` asks that the field vanish at
  the point and that its derivative there be Hurwitz. Every square real matrix of positive size is
  the derivative at `0` of a field that does not vanish at `0`, so that `0` is not stable
  (`Matrix.exists_fderiv_eq_mulVec_not_isLyapunovStable`). For a Hurwitz matrix, such as `-1`, only
  the first hypothesis is violated.

That the radial unboundedness of `V` is needed in the Barbashin–Krasovskii theorem is shown by
`TauCeti.LyapunovStabilityExample.not_isGloballyAsymptoticallyStable_saturatingField`.
-/

public section

open Filter Matrix Metric Topology

namespace TauCeti.LyapunovStabilityExample

/-- The origin is not Lyapunov stable for the scalar field `x′ = x`. -/
private theorem not_isLyapunovStable_id : ¬IsLyapunovStable (fun x : ℝ ↦ x) 0 := fun h ↦
  absurd (isLyapunovStable_const_smul_iff.1 (by simpa using h : IsLyapunovStable
    (fun x : ℝ ↦ (1 : ℝ) • x) 0)) (by norm_num)

/-- The derivative of `c - x ^ 2` along the field `x′ = x` is negative away from the origin. -/
private theorem fderiv_const_sub_sq_neg (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    fderiv ℝ (fun y : ℝ ↦ c - y ^ 2) x x < 0 := by
  rw [fderiv_eq_smul_deriv, ((hasDerivAt_pow 2 x).const_sub c).deriv]
  norm_num
  nlinarith [mul_self_pos.2 hx]

/-- **Vanishing at the equilibrium is needed in Lyapunov's stability theorem.** There are a `C¹`
field `f` and a `C¹` function `V` on `ℝ`, positive on the unit ball about `0` and with negative
derivative along `f` away from `0`, for which `0` is not Lyapunov stable: `f x = x` and
`V x = 1 - x ^ 2`. -/
theorem exists_pos_fderiv_neg_not_isLyapunovStable :
    ∃ f V : ℝ → ℝ, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 V ∧ (∀ x ∈ ball 0 1, 0 < V x) ∧
      (∀ x ≠ 0, fderiv ℝ V x (f x) < 0) ∧ ¬IsLyapunovStable f 0 :=
  ⟨fun x ↦ x, fun x ↦ 1 - x ^ 2, by fun_prop, by fun_prop,
    fun x hx ↦ sub_pos.2 ((sq_lt_one_iff_abs_lt_one x).2 (by simpa using hx)),
    fun _ ↦ fderiv_const_sub_sq_neg 1, not_isLyapunovStable_id⟩

/-- **Positivity is needed in Lyapunov's stability theorem.** There are a `C¹` field `f` and a
`C¹` function `V` on `ℝ` that vanishes at `0` and has negative derivative along `f` away from `0`,
for which `0` is not Lyapunov stable: `f x = x` and `V x = -x ^ 2`. -/
theorem exists_eq_zero_fderiv_neg_not_isLyapunovStable :
    ∃ f V : ℝ → ℝ, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 V ∧ V 0 = 0 ∧
      (∀ x ≠ 0, fderiv ℝ V x (f x) < 0) ∧ ¬IsLyapunovStable f 0 :=
  ⟨fun x ↦ x, fun x ↦ 0 - x ^ 2, by fun_prop, by fun_prop, by simp,
    fun _ ↦ fderiv_const_sub_sq_neg 0, not_isLyapunovStable_id⟩

/-- **Boundedness is needed in LaSalle's invariance principle.** There are a `C¹` field `f`, a
`C¹` function `V` on `ℝ` with negative derivative along `f` everywhere, and a forward solution
that is not eventually near the complete orbits along which that derivative vanishes:
`f x = 1`, `V x = -x` and `t ↦ t`. There are no such orbits at all. -/
theorem exists_not_eventually_mem_thickening_completeOrbitSet :
    ∃ f V γ : ℝ → ℝ, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 V ∧ (∀ x, fderiv ℝ V x (f x) < 0) ∧
      γ ∈ forwardSolutions f 0 ∧ ∀ ε,
        ¬∀ᶠ t in atTop, γ t ∈ thickening ε (completeOrbitSet f {x | fderiv ℝ V x (f x) = 0}) := by
  have hV (x : ℝ) : fderiv ℝ (fun y : ℝ ↦ -y) x 1 < 0 := by
    rw [fderiv_eq_smul_deriv, deriv_neg, one_smul]
    exact neg_one_lt_zero
  refine ⟨fun _ ↦ 1, fun x ↦ -x, fun t ↦ t, by fun_prop, by fun_prop, hV,
    mem_forwardSolutions_of_isIntegralCurve hasDerivAt_id' rfl, fun ε ↦ ?_⟩
  have hempty : completeOrbitSet (fun _ : ℝ ↦ (1 : ℝ))
      {x | fderiv ℝ (fun y : ℝ ↦ -y) x 1 = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ (hV x).ne (completeOrbitSet_subset _ _ hx)
  rw [hempty, thickening_empty]
  exact not_eventually.2 (.of_forall fun _ ↦ Set.notMem_empty _)

/-- **Positivity close to the equilibrium is needed in Chetaev's instability theorem.** There are a
`C¹` field `f` and a `C¹` function `V` on `ℝ`, positive somewhere in the ball of radius `2`
about `0` and with positive derivative along `f` wherever it is positive, for which `0` is
Lyapunov stable: `f x = -x + x ^ 2` and `V x = x - 1`. -/
theorem exists_fderiv_pos_isLyapunovStable :
    ∃ f V : ℝ → ℝ, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 V ∧ (∃ x ∈ ball 0 2, 0 < V x) ∧
      (∀ x, 0 < V x → 0 < fderiv ℝ V x (f x)) ∧ IsLyapunovStable f 0 := by
  refine ⟨fun x ↦ -x + x ^ 2, fun x ↦ x - 1, by fun_prop, by fun_prop,
    ⟨3 / 2, by rw [mem_ball, Real.dist_0_eq_abs]; norm_num, by norm_num⟩, fun x hx ↦ ?_,
    isExponentiallyStable_neg_add_sq.isLyapunovStable⟩
  rw [fderiv_eq_smul_deriv, ((hasDerivAt_id' x).sub_const 1).deriv, smul_eq_mul, mul_one]
  nlinarith

end TauCeti.LyapunovStabilityExample

/-- **The field has to vanish at the point in Lyapunov's indirect method.** Every square real matrix
`A` of positive size is the derivative at `0` of a `C¹` field for which `0` is not Lyapunov stable:
`f x = A *ᵥ x + 1`. When all eigenvalues of `A` have negative real part, `f 0 = 0` is the only
hypothesis of `TauCeti.isExponentiallyStable_of_re_neg` that fails. -/
theorem Matrix.exists_fderiv_eq_mulVec_not_isLyapunovStable {n : Type*} [Fintype n] [Nonempty n]
    (A : Matrix n n ℝ) :
    ∃ f : (n → ℝ) → n → ℝ, ContDiff ℝ 1 f ∧ (∀ v, fderiv ℝ f 0 v = A *ᵥ v) ∧
      ¬TauCeti.IsLyapunovStable f 0 := by
  have hA := A.mulVecLin.toContinuousLinearMap.hasFDerivAt (x := 0)
  refine ⟨fun x ↦ A.mulVecLin.toContinuousLinearMap x + 1, by fun_prop, fun v ↦ ?_,
    fun h ↦ by simpa using h.eq_zero⟩
  simpa only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] using
    congrArg (· v) (hA.add_const 1).fderiv
