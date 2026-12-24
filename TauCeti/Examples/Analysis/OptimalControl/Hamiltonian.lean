/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OptimalControl.Hamiltonian
public import TauCeti.Analysis.OptimalControl.ValueFunction
public import TauCeti.Analysis.PDE.HamiltonJacobi.Viscosity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Examples of Hamiltonians of control problems

Two one-dimensional control problems, in `ℝ¹ = EuclideanSpace ℝ (Fin 1)` with the unit vector
`e = EuclideanSpace.single 0 1`, which test the definition of
`TauCeti.ControlProblem.hamiltonian`, `H(x, p) = sup_{u ∈ U} (-p(f(x, u)) - L(x, u))`, and its
estimate in the state.

* *The sign of `-p(f)`.* For `y' = u` with `U = [0, 1]`, no running cost and the final cost
  `g(x) = x` (`forwardProblem`), every trajectory moves to the right, so the control `0` is
  optimal and the value function is `v(t, x) = x` for `t ≤ T` (`valueFunction_forwardProblem`).
  The Hamiltonian is `H(x, p) = max(0, -p(e))` (`hamiltonian_forwardProblem`), so
  `-∂ₜv + H(x, Dₓv) = max(0, -1) = 0` and `v` is a classical, hence a viscosity, solution of the
  Hamilton–Jacobi–Bellman equation (`isHamiltonJacobiViscositySolution_forwardProblem`). With
  `+p(f)` in place of `-p(f)` the left side would be `max(0, 1) = 1`, and `v` is not even a
  viscosity subsolution of that equation
  (`not_isHamiltonJacobiViscositySubsolution_forwardProblem`).
* *The factor `1 + ‖p‖`.* For `y' = u sin x` with `U = [-1, 1]`, no running cost and no final cost
  (`sinProblem`), the standing assumptions hold (`assumptions_sinProblem`) and
  `H(x, p) = |p(e)| |sin x|` (`hamiltonian_sinProblem`). The estimate in the state with the factor
  `1 + ‖p‖` holds (`abs_hamiltonian_sinProblem_sub_le`), but `|H(x, p) - H(0, p)| = |p(e)| |sin x|`
  is unbounded in `p` (`abs_hamiltonian_sinProblem_sub_zero`), so no bound
  `|H(x, p) - H(y, p)| ≤ ω(‖x - y‖)` uniform in `p` holds, for any function `ω`
  (`not_exists_abs_hamiltonian_sinProblem_sub_le`). So a hypothesis of the form
  `|H(x, p) - H(y, p)| ≤ ω(‖x - y‖)` would exclude Hamiltonians of control problems that satisfy
  the standing assumptions, which is why the comparison principle for the Hamilton–Jacobi–Bellman
  equation is stated with the factor `1 + ‖p‖`.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.1.3 and §5.3.3.
* J. Calder, *Lecture notes on viscosity solutions*, University of Minnesota, 2018, §6.
-/

public section

noncomputable section

namespace TauCeti.ControlHamiltonianExample

open Set ControlProblem

/-- For `a ≤ b`, the supremum of `r c` over `r ∈ [a, b]` is `max(a c, b c)`. -/
private theorem sSup_image_mul_const_Icc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    sSup ((· * c) '' Icc a b) = max (a * c) (b * c) := by
  rw [← uIcc_of_le hab, image_mul_const_uIcc, uIcc, csSup_Icc min_le_max]

/-! ### The sign of `-p(f)` in the Hamiltonian -/

/-- The control problem `y' = u` in `ℝ¹` with controls in `[0, 1]`, no running cost and the final
cost `g(x) = x`. -/
def forwardProblem (T : ℝ) : ControlProblem 1 1 where
  U := (fun r : ℝ ↦ r • EuclideanSpace.single 0 1) '' Icc 0 1
  f _ u := u
  L _ _ := 0
  g x := x 0
  T := T

variable {T t : ℝ} {x : EuclideanSpace ℝ (Fin 1)}

@[simp]
theorem forwardProblem_U :
    (forwardProblem T).U = (fun r : ℝ ↦ r • EuclideanSpace.single 0 1) '' Icc 0 1 := (rfl)

@[simp]
theorem forwardProblem_f (x u : EuclideanSpace ℝ (Fin 1)) : (forwardProblem T).f x u = u := (rfl)

@[simp]
theorem forwardProblem_L (x u : EuclideanSpace ℝ (Fin 1)) : (forwardProblem T).L x u = 0 := (rfl)

@[simp]
theorem forwardProblem_g (x : EuclideanSpace ℝ (Fin 1)) : (forwardProblem T).g x = x 0 := (rfl)

@[simp]
theorem forwardProblem_T : (forwardProblem T).T = T := (rfl)

/-- A control value of `forwardProblem` has its coordinate in `[0, 1]`. -/
private theorem mem_Icc_of_mem_U_forwardProblem {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ (forwardProblem T).U) : u 0 ∈ Icc 0 1 := by
  obtain ⟨r, hr, rfl⟩ := hu
  simpa using hr

/-- The constant control `0` keeps the state of `forwardProblem` at rest. -/
theorem isAdmissiblePair_forwardProblem_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (forwardProblem T).IsAdmissiblePair t x 0 fun _ ↦ x :=
  ⟨measurable_const, fun _ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, continuousOn_const,
    by simp, by simp, fun _ _ ↦ by simp⟩

/-- Every trajectory of `forwardProblem` moves to the right: its coordinate at a time of `[t, T]`
is at least its initial coordinate. -/
theorem le_apply_of_isAdmissiblePair_forwardProblem {α y : ℝ → EuclideanSpace ℝ (Fin 1)}
    (h : (forwardProblem T).IsAdmissiblePair t x α y) {s : ℝ} (hs : s ∈ Icc t T) :
    x 0 ≤ y s 0 := by
  rw [← forwardProblem_T (T := T)] at hs
  have hint := h.intervalIntegrable_f (left_mem_Icc.2 (hs.1.trans hs.2)) hs
  rw [h.eq_integral s hs, PiLp.add_apply, le_add_iff_nonneg_right]
  have hcomm := (EuclideanSpace.proj (0 : Fin 1)).intervalIntegral_comp_comm hint
  simp only [EuclideanSpace.proj, PiLp.proj_apply, forwardProblem_f] at hcomm ⊢
  rw [← hcomm]
  exact intervalIntegral.integral_nonneg hs.1 fun r _ ↦
    (mem_Icc_of_mem_U_forwardProblem (h.mem r)).1

/-- For `t ≤ T` the least cost of `forwardProblem` from `(t, x)` is `x`, attained by the control
`0`. -/
theorem isLeast_costs_forwardProblem (ht : t ≤ T) :
    IsLeast ((forwardProblem T).costs t x) (x 0) := by
  refine ⟨mem_costs.2 ⟨0, _, isAdmissiblePair_forwardProblem_zero t x, ?_⟩, ?_⟩
  · simp [cost_def]
  · intro c hc
    obtain ⟨α, y, h, rfl⟩ := mem_costs.1 hc
    simpa [cost_def] using
      le_apply_of_isAdmissiblePair_forwardProblem h (right_mem_Icc.2 ht)

/-- For `t ≤ T` the value function of `forwardProblem` is `v(t, x) = x`. -/
theorem valueFunction_forwardProblem (ht : t ≤ T) :
    (forwardProblem T).valueFunction t x = x 0 := by
  rw [valueFunction_def]
  exact (isLeast_costs_forwardProblem ht).csInf_eq

/-- The Hamiltonian of `forwardProblem` is `H(x, p) = max(0, -p(e))`. -/
theorem hamiltonian_forwardProblem (p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    (forwardProblem T).hamiltonian x p = max 0 (-p (EuclideanSpace.single 0 1)) := by
  simp only [hamiltonian_def, forwardProblem_U, forwardProblem_f, forwardProblem_L, image_image,
    map_smul, smul_eq_mul, sub_zero, ← mul_neg]
  simpa using sSup_image_mul_const_Icc zero_le_one (-p (EuclideanSpace.single 0 1))

/-- The supremum `sup_{u ∈ U} (p(f(x, u)) - L(x, u))` for `forwardProblem`, with the sign of `p`
reversed from the Hamiltonian, is `max(0, p(e))`. -/
theorem sSup_apply_f_sub_L_forwardProblem (p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    sSup ((fun u ↦ p ((forwardProblem T).f x u) - (forwardProblem T).L x u) ''
      (forwardProblem T).U) = max 0 (p (EuclideanSpace.single 0 1)) := by
  simp only [forwardProblem_U, forwardProblem_f, forwardProblem_L, image_image, map_smul,
    smul_eq_mul, sub_zero]
  simpa using sSup_image_mul_const_Icc zero_le_one (p (EuclideanSpace.single 0 1))

/-- The function `(t, x) ↦ x` on space-time is `C¹`. -/
private theorem contDiff_apply_snd :
    ContDiff ℝ 1 fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z.2 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd

/-- The space-time derivative of `(t, x) ↦ x` is the projection to the state coordinate. -/
private theorem fderiv_apply_snd (z : ℝ × EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z.2 0) z =
      (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ _) :=
  ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt.fderiv

/-- The function `(t, x) ↦ x` has time derivative `0`. -/
private theorem timeFDeriv_apply_snd (z : ℝ × EuclideanSpace ℝ (Fin 1)) :
    timeFDeriv (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z.2 0) z.1 z.2 = 0 := by
  simp [timeFDeriv_apply, fderiv_apply_snd]

/-- The function `(t, x) ↦ x` has spatial derivative the coordinate form `x ↦ x`. -/
private theorem spatialFDeriv_apply_snd (z : ℝ × EuclideanSpace ℝ (Fin 1)) :
    spatialFDeriv (𝕜 := ℝ) (fun z : ℝ × EuclideanSpace ℝ (Fin 1) ↦ z.2 0) z.2 z.1 =
      EuclideanSpace.proj 0 := by
  ext v
  simp [spatialFDeriv_apply, fderiv_apply_snd]

/-- On every open set, `(t, x) ↦ x`, which is the value function of `forwardProblem` for `t ≤ T`,
is a viscosity solution of the Hamilton–Jacobi–Bellman equation `-∂ₜv + H(x, Dₓv) = 0`: it is a
classical solution, since `-∂ₜv + H(x, Dₓv) = max(0, -1) = 0`. -/
theorem isHamiltonJacobiViscositySolution_forwardProblem {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) :
    IsHamiltonJacobiViscositySolution (forwardProblem T).hamiltonian Ω fun z ↦ z.2 0 := by
  refine (isHamiltonJacobiViscositySolution_iff_of_contDiff hΩ contDiff_apply_snd).2 fun z _ ↦ ?_
  rw [timeFDeriv_apply_snd, spatialFDeriv_apply_snd, hamiltonian_forwardProblem]
  simp

/-- With `+p(f)` in place of `-p(f)` in the Hamiltonian, the value function `(t, x) ↦ x` of
`forwardProblem` is not a viscosity subsolution of the resulting equation on any nonempty set:
there `-∂ₜv + sup_{u ∈ U} (Dₓv(f(x, u)) - L(x, u)) = max(0, 1) = 1 > 0`. -/
theorem not_isHamiltonJacobiViscositySubsolution_forwardProblem
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 1))} (hne : Ω.Nonempty) :
    ¬ IsHamiltonJacobiViscositySubsolution
      (fun x p ↦ sSup ((fun u ↦ p ((forwardProblem T).f x u) - (forwardProblem T).L x u) ''
        (forwardProblem T).U)) Ω fun z ↦ z.2 0 := by
  intro h
  obtain ⟨z, hz⟩ := hne
  have := h.neg_timeFDeriv_add_le_zero contDiff_apply_snd hz
  rw [timeFDeriv_apply_snd, spatialFDeriv_apply_snd, sSup_apply_f_sub_L_forwardProblem] at this
  norm_num at this

/-! ### The factor `1 + ‖p‖` in the estimate in the state -/

/-- The control problem `y' = u sin x` in `ℝ¹` with controls in `[-1, 1]` and no running or final
cost. -/
def sinProblem (T : ℝ) : ControlProblem 1 1 where
  U := (fun r : ℝ ↦ r • EuclideanSpace.single 0 1) '' Icc (-1) 1
  f x u := Real.sin (x 0) • u
  L _ _ := 0
  g _ := 0
  T := T

@[simp]
theorem sinProblem_U :
    (sinProblem T).U = (fun r : ℝ ↦ r • EuclideanSpace.single 0 1) '' Icc (-1) 1 := (rfl)

@[simp]
theorem sinProblem_f (x u : EuclideanSpace ℝ (Fin 1)) :
    (sinProblem T).f x u = Real.sin (x 0) • u := (rfl)

@[simp]
theorem sinProblem_L (x u : EuclideanSpace ℝ (Fin 1)) : (sinProblem T).L x u = 0 := (rfl)

@[simp]
theorem sinProblem_g (x : EuclideanSpace ℝ (Fin 1)) : (sinProblem T).g x = 0 := (rfl)

@[simp]
theorem sinProblem_T : (sinProblem T).T = T := (rfl)

/-- A control value of `sinProblem` has norm at most `1`. -/
private theorem norm_le_one_of_mem_U_sinProblem {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ (sinProblem T).U) : ‖u‖ ≤ 1 := by
  obtain ⟨r, hr, rfl⟩ := hu
  simpa [norm_smul, EuclideanSpace.single, PiLp.norm_single] using abs_le.2 hr

/-- For every control value `u` of `sinProblem`, the dynamics `x ↦ u sin x` are `1`-Lipschitz. -/
theorem lipschitzWith_f_sinProblem {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ (sinProblem T).U) :
    LipschitzWith 1 fun x ↦ (sinProblem T).f x u := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [sinProblem_f, dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_one, one_mul]
  calc ‖Real.sin (x 0) - Real.sin (y 0)‖ * ‖u‖ ≤ ‖x 0 - y 0‖ * 1 := by
        gcongr
        · simpa [dist_eq_norm] using Real.lipschitzWith_sin.dist_le_mul (x 0) (y 0)
        · exact norm_le_one_of_mem_U_sinProblem hu
    _ ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) 0

/-- `sinProblem` satisfies the standing assumptions. -/
theorem assumptions_sinProblem : (sinProblem T).Assumptions where
  isCompact_U := isCompact_Icc.image (continuous_id.smul continuous_const)
  nonempty_U := ⟨_, 0, ⟨by norm_num, zero_le_one⟩, rfl⟩
  continuousOn_f := by
    have : Function.uncurry (sinProblem T).f = fun z ↦ Real.sin (z.1 0) • z.2 := by
      ext1 z
      exact sinProblem_f z.1 z.2
    rw [this]
    exact Continuous.continuousOn (by fun_prop)
  continuousOn_L := continuousOn_const
  bounded_f := ⟨1, fun x u hu ↦ by
    simpa [norm_smul] using (mul_le_mul (Real.abs_sin_le_one _)
      (norm_le_one_of_mem_U_sinProblem hu) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
  bounded_L := ⟨0, fun _ _ _ ↦ by simp⟩
  bounded_g := ⟨0, fun _ ↦ by simp⟩
  lipschitz_f := ⟨1, fun _ hu ↦ lipschitzWith_f_sinProblem hu⟩
  lipschitz_L := ⟨0, fun _ _ ↦ LipschitzWith.const' 0⟩
  lipschitz_g := ⟨0, LipschitzWith.const' 0⟩

/-- The Hamiltonian of `sinProblem` is `H(x, p) = |p(e)| |sin x|`. -/
theorem hamiltonian_sinProblem (p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    (sinProblem T).hamiltonian x p = |p (EuclideanSpace.single 0 1)| * |Real.sin (x 0)| := by
  have hfun : (fun r : ℝ ↦ -p ((sinProblem T).f x (r • EuclideanSpace.single 0 1)) -
      (sinProblem T).L x (r • EuclideanSpace.single 0 1)) =
      (· * -(Real.sin (x 0) * p (EuclideanSpace.single 0 1))) := by
    ext r
    simp only [sinProblem_f, sinProblem_L, map_smul, smul_eq_mul]
    ring
  simp only [hamiltonian_def, sinProblem_U, image_image]
  rw [hfun, sSup_image_mul_const_Icc (by norm_num), mul_comm |_|, ← abs_mul, abs_eq_max_neg]
  simp only [neg_one_mul, neg_neg, one_mul]

/-- The Hamiltonian of `sinProblem` satisfies the estimate in the state with the factor
`1 + ‖p‖`: `|H(x, p) - H(y, p)| ≤ ‖x - y‖ (1 + ‖p‖)`. -/
theorem abs_hamiltonian_sinProblem_sub_le (p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    |(sinProblem T).hamiltonian x p - (sinProblem T).hamiltonian y p| ≤ ‖x - y‖ * (1 + ‖p‖) := by
  simpa using abs_hamiltonian_sub_hamiltonian_le_max_mul (Kf := 1) (KL := 0)
    (fun _ hu ↦ lipschitzWith_f_sinProblem hu) (fun _ _ ↦ LipschitzWith.const' 0) p x y

/-- For `sinProblem`, `|H(x, p) - H(0, p)| = |p(e)| |sin x|`, which is unbounded in `p` when
`sin x ≠ 0`. -/
theorem abs_hamiltonian_sinProblem_sub_zero (p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :
    |(sinProblem T).hamiltonian x p - (sinProblem T).hamiltonian 0 p| =
      |p (EuclideanSpace.single 0 1)| * |Real.sin (x 0)| := by
  simp [hamiltonian_sinProblem]

/-- The factor `1 + ‖p‖` cannot be dropped from the estimate in the state: for `sinProblem`, which
satisfies the standing assumptions, there is no function `ω` with
`|H(x, p) - H(y, p)| ≤ ω(‖x - y‖)` for all `x`, `y` and `p`. -/
theorem not_exists_abs_hamiltonian_sinProblem_sub_le :
    ¬ ∃ ω : ℝ → ℝ, ∀ x y p, |(sinProblem T).hamiltonian x p - (sinProblem T).hamiltonian y p| ≤
      ω ‖x - y‖ := by
  rintro ⟨ω, hω⟩
  set x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hsin : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_le_one one_pos le_rfl
  obtain ⟨k, hk⟩ := exists_gt (ω ‖x - 0‖ / Real.sin 1)
  have h := hω x 0 (k • EuclideanSpace.proj 0)
  rw [abs_hamiltonian_sinProblem_sub_zero] at h
  rw [div_lt_iff₀ hsin] at hk
  simp [x, abs_of_pos hsin] at h hk
  nlinarith [le_abs_self k]

end TauCeti.ControlHamiltonianExample
