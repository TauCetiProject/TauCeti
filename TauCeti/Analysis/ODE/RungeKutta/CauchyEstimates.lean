/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Parameter.FixedPoint
import TauCeti.Analysis.Complex.Parameter.IteratedDeriv
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Cauchy estimates for Runge–Kutta methods

Let `f` be holomorphic and bounded by `M` on the ball of radius `2R` about `y₀` in a complex Banach
space, and let a Runge–Kutta method have `∑ i, |b i| ≤ μ` and `∑ j, |a i j| ≤ κ` for every `i`. For
a complex step `h` with `|h| (2 κ M / R) < 1` and a point `y` of the ball of radius `R`, the stage
equations

  `g i = y + h • ∑ j, a i j • f (g j)`

have exactly one solution with every `g i` within `R / 2` of `y`. The step
`y + h • ∑ i, b i • f (g i)` is then the sum of the convergent series `y + ∑ j ≥ 1, h ^ j • d j y`,
whose coefficients `d j` are holomorphic in `y` and satisfy `‖d j y‖ ≤ μ M (2 κ M / R) ^ (j - 1)`
(`TauCeti.ButcherTableau.exists_rk_taylorCoeff_bound`). These bounds are the analytic input of
backward error analysis: they control the coefficients of the modified equation of the method.

The stages are written as internal stages `g i`, which stay in the domain of `f`, and not as the
slopes `k i = f (g i)` of `TauCeti.ButcherTableau.IsStage`; the step is complex, so that Cauchy's
estimate applies in `h`. So `TauCeti.ButcherTableau.existsUnique_isStage`, which has a real step
and a field that is Lipschitz on the whole space, does not apply.

## Main results

* `TauCeti.ButcherTableau.exists_rk_taylorCoeff_bound`: unique solvability of the stage equations,
  the convergent expansion of the step in powers of `h`, and the bounds of its coefficients.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer Series
  in Computational Mathematics 31, Springer, 2006, Theorem IX.7.2.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal Nat

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} {T : ButcherTableau s} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → E} {y₀ : E} {R M κ μ : ℝ}

/-- The stage equations for the displacements `x i = g i - y` of the internal stages. -/
private def displacementMap (T : ButcherTableau s) (f : E → E) (h : ℂ) (y : E) (x : Fin s → E) :
    Fin s → E :=
  fun i ↦ h • ∑ j, (T.A i j : ℂ) • f (y + x j)

omit [NormedSpace ℂ E] in
private theorem add_mem_ball {y : E} (hy : y ∈ closedBall y₀ R) {x : Fin s → E}
    (hx : x ∈ closedBall 0 (R / 2)) (i : Fin s) : y + x i ∈ closedBall y₀ (3 / 2 * R) := by
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_closedBall_iff_norm] at hy ⊢
  calc ‖y + x i - y₀‖ = ‖(y - y₀) + x i‖ := by congr 1; abel
    _ ≤ ‖y - y₀‖ + ‖x i‖ := norm_add_le _ _
    _ ≤ R + R / 2 := add_le_add hy ((norm_le_pi_norm x i).trans hx)
    _ = 3 / 2 * R := by ring

omit [NormedSpace ℂ E] in
private theorem closedBall_subset (hR : 0 < R) : closedBall y₀ (3 / 2 * R) ⊆ ball y₀ (2 * R) :=
  closedBall_subset_ball (by linarith)

/-- A field bounded by `M` on the ball of radius `2R` is Lipschitz with constant `2M / R` on the
ball of radius `3R / 2`. -/
private theorem norm_field_sub_le (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball y₀ (2 * R)))
    (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M) {u v : E} (hu : u ∈ closedBall y₀ (3 / 2 * R))
    (hv : v ∈ closedBall y₀ (3 / 2 * R)) : ‖f u - f v‖ ≤ 2 * M / R * ‖u - v‖ := by
  refine (convex_closedBall y₀ (3 / 2 * R)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun x hx ↦ hf.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset hR hx)))
    (fun x hx ↦ ?_) hv hu
  have hsub : ball x (R / 2) ⊆ ball y₀ (2 * R) :=
    ball_subset_ball' (by linarith [mem_closedBall.mp hx])
  exact (norm_fderiv_le_of_forall_mem_ball_norm_le (hf.mono hsub) (half_pos hR)
    fun y hy ↦ hfM y (hsub hy)).trans_eq (by field_simp)

private theorem norm_sum_ofReal_smul_le {a : Fin s → ℝ} {v : Fin s → E} {α C : ℝ}
    (ha : ∑ j, |a j| ≤ α) (hC : 0 ≤ C) (hv : ∀ j, ‖v j‖ ≤ C) :
    ‖∑ j, (a j : ℂ) • v j‖ ≤ α * C := by
  refine (norm_sum_smul_le_sum_norm_mul fun j _ ↦ hv j).trans ?_
  simpa only [Complex.norm_real, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right ha hC

private theorem mapsTo_displacementMap (hR : 0 < R) (hκ : ∀ i, ∑ j, |T.A i j| ≤ κ)
    (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M) (hM : 0 ≤ M) {h : ℂ}
    (hh : ‖h‖ * (2 * κ * M / R) < 1) {y : E} (hy : y ∈ closedBall y₀ R) :
    MapsTo (T.displacementMap f h y) (closedBall 0 (R / 2)) (closedBall 0 (R / 2)) := by
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖h • ∑ j, (T.A i j : ℂ) • f (y + x j)‖
      ≤ ‖h‖ * (κ * M) := by
        rw [norm_smul]
        gcongr
        exact norm_sum_ofReal_smul_le (hκ i) hM fun j ↦
          hfM _ (closedBall_subset hR (add_mem_ball hy hx j))
    _ = ‖h‖ * (2 * κ * M / R) * (R / 2) := by field_simp
    _ ≤ 1 * (R / 2) := by gcongr
    _ = R / 2 := one_mul _

private theorem lipschitzOnWith_displacementMap (hR : 0 < R) (hκ₀ : 0 ≤ κ)
    (hκ : ∀ i, ∑ j, |T.A i j| ≤ κ) (hf : DifferentiableOn ℂ f (ball y₀ (2 * R)))
    (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M) (hM : 0 ≤ M) {h : ℂ} {ρ : ℝ} (hh : ‖h‖ ≤ ρ)
    {y : E} (hy : y ∈ closedBall y₀ R) :
    LipschitzOnWith (ρ * (2 * κ * M / R)).toNNReal (T.displacementMap f h y)
      (closedBall 0 (R / 2)) := by
  refine LipschitzOnWith.of_dist_le' fun x hx x' hx' ↦ ?_
  have hρ : 0 ≤ ρ := (norm_nonneg h).trans hh
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc ‖h • ∑ j, (T.A i j : ℂ) • f (y + x j) - h • ∑ j, (T.A i j : ℂ) • f (y + x' j)‖
      = ‖h‖ * ‖∑ j, (T.A i j : ℂ) • (f (y + x j) - f (y + x' j))‖ := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← norm_smul]
    _ ≤ ρ * (κ * (2 * M / R * ‖x - x'‖)) := by
        gcongr
        refine norm_sum_ofReal_smul_le (hκ i) (by positivity) fun j ↦ ?_
        refine (norm_field_sub_le hR hf hfM (add_mem_ball hy hx j)
          (add_mem_ball hy hx' j)).trans ?_
        rw [add_sub_add_left_eq_sub]
        gcongr
        exact norm_le_pi_norm (x - x') j
    _ = ρ * (2 * κ * M / R) * ‖x - x'‖ := by ring

/-- The stage equations have exactly one solution whose displacements are at most `R / 2`. -/
private theorem existsUnique_isFixedPt [CompleteSpace E] (hR : 0 < R) (hκ₀ : 0 ≤ κ)
    (hκ : ∀ i, ∑ j, |T.A i j| ≤ κ) (hf : DifferentiableOn ℂ f (ball y₀ (2 * R)))
    (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M) (hM : 0 ≤ M) {h : ℂ}
    (hh : ‖h‖ * (2 * κ * M / R) < 1) {y : E} (hy : y ∈ closedBall y₀ R) :
    ∃! x, x ∈ closedBall (0 : Fin s → E) (R / 2) ∧ IsFixedPt (T.displacementMap f h y) x := by
  have hmaps := mapsTo_displacementMap hR hκ hfM hM hh hy
  have hcontr : ContractingWith (‖h‖ * (2 * κ * M / R)).toNNReal (hmaps.restrict _ _ _) :=
    ⟨Real.toNNReal_lt_one.mpr hh,
      (lipschitzOnWith_displacementMap hR hκ₀ hκ hf hfM hM le_rfl hy).mapsToRestrict hmaps⟩
  obtain ⟨x, hx, hfx, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  refine ⟨x, ⟨hx, hfx⟩, fun x' hx' ↦ ?_⟩
  exact congrArg Subtype.val (hcontr.fixedPoint_unique' (x := ⟨x', hx'.1⟩) (y := ⟨x, hx⟩)
    (Subtype.ext hx'.2) (Subtype.ext hfx))

/-- The increment of the method is holomorphic in any parameter on which the step and the point
depend holomorphically. -/
private theorem differentiableOn_increment [CompleteSpace E] (hR : 0 < R) (hκ₀ : 0 ≤ κ)
    (hκ : ∀ i, ∑ j, |T.A i j| ≤ κ) (hf : DifferentiableOn ℂ f (ball y₀ (2 * R)))
    (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M) (hM : 0 ≤ M) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {U : Set V} (hU : IsOpen U) {η : V → ℂ} {γ : V → E} {ρ : ℝ}
    (hρ : ρ * (2 * κ * M / R) < 1) (hη : DifferentiableOn ℂ η U) (hηρ : ∀ p ∈ U, ‖η p‖ ≤ ρ)
    (hγ : DifferentiableOn ℂ γ U) (hγR : MapsTo γ U (closedBall y₀ R)) {x : V → Fin s → E}
    (hx : ∀ p ∈ U, x p ∈ closedBall (0 : Fin s → E) (R / 2) ∧
      IsFixedPt (T.displacementMap f (η p) (γ p)) (x p)) :
    DifferentiableOn ℂ (fun p ↦ ∑ i, (T.b i : ℂ) • f (γ p + x p i)) U := by
  have hL : 0 ≤ 2 * κ * M / R := by positivity
  have hmaps (p : V) (hp : p ∈ U) := mapsTo_displacementMap hR hκ hfM hM
    ((mul_le_mul_of_nonneg_right (hηρ p hp) hL).trans_lt hρ) (hγR hp)
  have hxd : DifferentiableOn ℂ x U := by
    refine differentiableOn_of_forall_fixedPt (s := closedBall 0 (R / 2))
      (F := fun p ↦ T.displacementMap f (η p) (γ p)) hU hmaps
      (fun p hp ↦ ⟨Real.toNNReal_lt_one.mpr hρ, (lipschitzOnWith_displacementMap hR hκ₀ hκ hf hfM
        hM (hηρ p hp) (hγR hp)).mapsToRestrict (hmaps p hp)⟩)
      (differentiableOn_pi.mpr fun i ↦ ?_) hx
    refine (hη.comp (s := U ×ˢ closedBall 0 (R / 2)) differentiableOn_fst fun _ hq ↦ hq.1).smul
      (DifferentiableOn.fun_sum fun j _ ↦ DifferentiableOn.const_smul ?_ _)
    refine hf.comp (f := fun q : V × (Fin s → E) ↦ γ q.1 + q.2 j)
      ((hγ.comp (s := U ×ˢ closedBall 0 (R / 2)) differentiableOn_fst fun _ hq ↦ hq.1).add
        (differentiableOn_pi.mp differentiableOn_snd j)) fun q hq ↦
      closedBall_subset hR (add_mem_ball (hγR hq.1) hq.2 j)
  exact DifferentiableOn.fun_sum fun i _ ↦ (hf.comp (hγ.add (differentiableOn_pi.mp hxd i))
    fun p hp ↦ closedBall_subset hR (add_mem_ball (hγR hp) (hx p hp).1 i)).const_smul _

/-- The displacements of a solution of the stage equations are a fixed point of
`displacementMap`. -/
private theorem displacement_of_isSolution (hR : 0 < R) {h : ℂ} {y : E} {g : Fin s → E}
    (hg : ∀ i, ‖g i - y‖ ≤ R / 2 ∧ g i = y + h • ∑ j, (T.A i j : ℂ) • f (g j)) :
    (fun i ↦ g i - y) ∈ closedBall (0 : Fin s → E) (R / 2) ∧
      IsFixedPt (T.displacementMap f h y) fun i ↦ g i - y := by
  refine ⟨?_, funext fun i ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun i ↦ (hg i).1
  · rw [eq_sub_iff_add_eq', (hg i).2]
    simp [displacementMap]

/-- The stage equations have exactly one solution with every stage within `R / 2` of `y`. -/
private theorem existsUnique_stages [CompleteSpace E] (hR : 0 < R) (hκ₀ : 0 ≤ κ)
    (hκ : ∀ i, ∑ j, |T.A i j| ≤ κ) (hf : DifferentiableOn ℂ f (ball y₀ (2 * R)))
    (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M) (hM : 0 ≤ M) {h : ℂ}
    (hh : ‖h‖ * (2 * κ * M / R) < 1) {y : E} (hy : y ∈ closedBall y₀ R) :
    ∃! g : Fin s → E, ∀ i, ‖g i - y‖ ≤ R / 2 ∧ g i = y + h • ∑ j, (T.A i j : ℂ) • f (g j) := by
  obtain ⟨x, ⟨hx, hfx⟩, huniq⟩ := existsUnique_isFixedPt hR hκ₀ hκ hf hfM hM hh hy
  refine ⟨fun i ↦ y + x i, fun i ↦ ⟨?_, ?_⟩, fun g hg ↦ ?_⟩
  · rw [add_sub_cancel_left]
    exact (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx)
  · exact congrArg (y + ·) (congrFun hfx.eq i).symm
  · rw [← huniq _ (displacement_of_isSolution hR hg)]
    simp

/-- The increment `∑ i, b i • f (g i)` as a function of the step and the point: it is bounded by
`μ M`, holomorphic in the step, holomorphic in the point, and `(∑ i, b i) • f y` at step `0`. -/
private theorem exists_increment [CompleteSpace E] (hR : 0 < R) (hκ₀ : 0 ≤ κ)
    (hκ : ∀ i, ∑ j, |T.A i j| ≤ κ) (hμ : ∑ i, |T.b i| ≤ μ)
    (hf : DifferentiableOn ℂ f (ball y₀ (2 * R))) (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M)
    (hM : 0 ≤ M) :
    ∃ ψ : ℂ → E → E,
      (∀ h : ℂ, ‖h‖ * (2 * κ * M / R) < 1 → ∀ y ∈ closedBall y₀ R, ‖ψ h y‖ ≤ μ * M) ∧
      (∀ ρ : ℝ, ρ * (2 * κ * M / R) < 1 → ∀ y ∈ closedBall y₀ R,
        DifferentiableOn ℂ (fun h ↦ ψ h y) (ball 0 ρ)) ∧
      (∀ h : ℂ, ‖h‖ * (2 * κ * M / R) < 1 → DifferentiableOn ℂ (ψ h) (ball y₀ R)) ∧
      (∀ y ∈ closedBall y₀ R, ψ 0 y = (∑ i, (T.b i : ℂ)) • f y) ∧
      ∀ h : ℂ, ‖h‖ * (2 * κ * M / R) < 1 → ∀ y ∈ closedBall y₀ R, ∀ g : Fin s → E,
        (∀ i, ‖g i - y‖ ≤ R / 2 ∧ g i = y + h • ∑ j, (T.A i j : ℂ) • f (g j)) →
          ψ h y = ∑ i, (T.b i : ℂ) • f (g i) := by
  have hL : 0 ≤ 2 * κ * M / R := by positivity
  have hex (h : ℂ) (y : E) : ∃ x : Fin s → E, y ∈ closedBall y₀ R → ‖h‖ * (2 * κ * M / R) < 1 →
      x ∈ closedBall 0 (R / 2) ∧ IsFixedPt (T.displacementMap f h y) x := by
    by_cases hy : y ∈ closedBall y₀ R ∧ ‖h‖ * (2 * κ * M / R) < 1
    · obtain ⟨x, hx, -⟩ := existsUnique_isFixedPt hR hκ₀ hκ hf hfM hM hy.2 hy.1
      exact ⟨x, fun _ _ ↦ hx⟩
    · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hy⟩
  choose x hx using hex
  refine ⟨fun h y ↦ ∑ i, (T.b i : ℂ) • f (y + x h y i), fun h hh y hy ↦ ?_, fun ρ hρ y hy ↦ ?_,
    fun h hh ↦ ?_, fun y hy ↦ ?_, fun h hh y hy g hg ↦ ?_⟩
  · exact norm_sum_ofReal_smul_le hμ hM fun i ↦
      hfM _ (closedBall_subset hR (add_mem_ball hy (hx h y hy hh).1 i))
  · exact differentiableOn_increment (γ := fun _ ↦ y) hR hκ₀ hκ hf hfM hM isOpen_ball hρ
      differentiableOn_id (fun h hh ↦ (mem_ball_zero_iff.mp hh).le) (differentiableOn_const _)
      (fun _ _ ↦ hy) fun h hh ↦ hx h y hy
        ((mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hh).le hL).trans_lt hρ)
  · exact differentiableOn_increment (η := fun _ ↦ h) hR hκ₀ hκ hf hfM hM isOpen_ball hh
      (differentiableOn_const _) (fun _ _ ↦ le_rfl) differentiableOn_id
      (fun _ hy ↦ ball_subset_closedBall hy) fun y hy ↦ hx h y (ball_subset_closedBall hy) hh
  · have h0 : x 0 y = 0 := by
      rw [← (hx 0 y hy (by simp)).2.eq]
      ext i
      simp [displacementMap]
    simp [h0, Finset.sum_smul]
  · have hgx : (fun i ↦ g i - y) = x h y :=
      (existsUnique_isFixedPt hR hκ₀ hκ hf hfM hM hh hy).unique
        (displacement_of_isSolution hR hg) (hx h y hy hh)
    simp [← hgx]

/-- **Cauchy estimates for Runge–Kutta methods.** Let `f` be holomorphic and bounded by `M` on the
ball of radius `2R` about `y₀`, let `∑ i, |b i| ≤ μ` and `∑ j, |a i j| ≤ κ` for every `i`. Then
there are functions `d j`, holomorphic on the ball of radius `R`, with
`‖d j y‖ ≤ μ M (2 κ M / R) ^ (j - 1)` for `1 ≤ j` and `d 1 = (∑ i, b i) • f`, such that for every
`y` in the closed ball of radius `R` and every complex step `h` with `|h| (2 κ M / R) < 1`

* the stage equations `g i = y + h • ∑ j, a i j • f (g j)` have exactly one solution with every
  `g i` within `R / 2` of `y`, and
* for this solution `h • ∑ i, b i • f (g i)` is the sum of the series `∑ j ≥ 1, h ^ j • d j y`. -/
theorem exists_rk_taylorCoeff_bound [CompleteSpace E] (T : ButcherTableau s) (hR : 0 < R)
    (hκ₀ : 0 ≤ κ) (hκ : ∀ i, ∑ j, |T.A i j| ≤ κ) (hμ : ∑ i, |T.b i| ≤ μ)
    (hf : DifferentiableOn ℂ f (ball y₀ (2 * R))) (hfM : ∀ y ∈ ball y₀ (2 * R), ‖f y‖ ≤ M) :
    ∃ d : ℕ → E → E, (∀ j, DifferentiableOn ℂ (d j) (ball y₀ R)) ∧
      (∀ j, 1 ≤ j → ∀ y ∈ closedBall y₀ R, ‖d j y‖ ≤ μ * M * (2 * κ * M / R) ^ (j - 1)) ∧
      (∀ y ∈ closedBall y₀ R, d 1 y = (∑ i, (T.b i : ℂ)) • f y) ∧
      ∀ y ∈ closedBall y₀ R, ∀ h : ℂ, ‖h‖ * (2 * κ * M / R) < 1 →
        (∃! g : Fin s → E, ∀ i, ‖g i - y‖ ≤ R / 2 ∧ g i = y + h • ∑ j, (T.A i j : ℂ) • f (g j)) ∧
        ∀ g : Fin s → E, (∀ i, ‖g i - y‖ ≤ R / 2 ∧ g i = y + h • ∑ j, (T.A i j : ℂ) • f (g j)) →
          HasSum (fun j : ℕ ↦ h ^ (j + 1) • d (j + 1) y) (h • ∑ i, (T.b i : ℂ) • f (g i)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hfM y₀ (mem_ball_self (by positivity)))
  obtain ⟨ψ, hψM, hstep, hpoint, hψ₀, hψ⟩ := T.exists_increment hR hκ₀ hκ hμ hf hfM hM
  set L : ℝ := 2 * κ * M / R
  have hL : 0 ≤ L := by positivity
  have hball {ρ : ℝ} (hρ : ρ * L < 1) {h : ℂ} (hh : h ∈ ball 0 ρ) : ‖h‖ * L < 1 :=
    (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hh).le hL).trans_lt hρ
  -- `d j y` is the Taylor coefficient of degree `j - 1` of the increment `ψ · y`.
  refine ⟨fun j y ↦ ((j - 1)! : ℂ)⁻¹ • iteratedDeriv (j - 1) (fun h ↦ ψ h y) 0, fun j ↦ ?_,
    fun j _ y hy ↦ ?_, fun y hy ↦ by simp [hψ₀ y hy], fun y hy h hh ↦
      ⟨existsUnique_stages hR hκ₀ hκ hf hfM hM hh hy, fun g hg ↦ ?_⟩⟩
  · have hρ : (L + 1)⁻¹ * L < 1 := by rw [inv_mul_lt_one₀ (by positivity)]; exact lt_add_one L
    exact (differentiableOn_iteratedDeriv_of_eventually_norm_le isOpen_ball (by positivity)
      (fun y hy ↦ hstep _ hρ y (ball_subset_closedBall hy)) (fun h hh ↦ hpoint h (hball hρ hh))
      (fun _ hy₀ ↦ ⟨_, (isOpen_ball.eventually_mem hy₀).mono fun y hy h hh ↦
        hψM h (hball hρ hh) y (ball_subset_closedBall hy)⟩) _).const_smul _
  · -- Cauchy's estimate on the disc of radius `1 / L'`, for every `L' > L`.
    have hlim : Tendsto (fun L' : ℝ ↦ μ * M * L' ^ (j - 1)) (𝓝[>] L) (𝓝 (μ * M * L ^ (j - 1))) :=
      (Continuous.tendsto (by fun_prop) L).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun L' hL' ↦ ?_)
    have hL'₀ : 0 < L' := hL.trans_lt hL'
    have hρ : L'⁻¹ * L < 1 := by rwa [inv_mul_lt_one₀ hL'₀]
    have hest := (hstep _ hρ y hy).norm_iteratedDeriv_le_of_forall_mem_ball_norm_le
      (inv_pos.mpr hL'₀) (fun h hh ↦ hψM h (hball hρ hh) y hy) (j - 1)
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    refine hest.trans_eq ?_
    rw [inv_pow, div_inv_eq_mul, mul_assoc]
  · obtain ⟨ρ, hhρ, hρ⟩ : ∃ ρ, ‖h‖ < ρ ∧ ρ * L < 1 := by
      have hopen : ∀ᶠ ρ in 𝓝[>] ‖h‖, ρ * L < 1 :=
        nhdsWithin_le_nhds ((continuous_mul_const L).tendsto _ |>.eventually (gt_mem_nhds hh))
      exact (eventually_mem_nhdsWithin.and hopen).exists
    have hsum := (Complex.hasSum_taylorSeries_on_ball (hstep ρ hρ y hy)
      (mem_ball_zero_iff.mpr hhρ)).const_smul h
    simpa only [← hψ h hh y hy g hg, sub_zero, add_tsub_cancel_right, pow_succ', mul_smul,
      smul_comm (h ^ _)] using hsum

end ButcherTableau

end TauCeti
