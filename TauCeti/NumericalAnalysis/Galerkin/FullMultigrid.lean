/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.RitzError
import TauCeti.Analysis.Matrix.IterativeMethods.FullMultigrid

/-!
# Full multigrid for nested Galerkin spaces

`TauCeti.fullMultigrid` starts with a given vector on the coarsest level. At each finer level
it prolongs the previous approximation and applies `r` steps of the level solver. The level
types and prolongation maps are arbitrary.

For nested trial spaces with prolongation by inclusion, measure energy by `‖G x‖` for a linear
map `G` into an inner product space. Galerkin orthogonality bounds the initial solver error
on a finer level by the previous total error. Suppose each step reduces the error relative
to the discrete solution by a factor `ζ ≥ 0`, and write `ρ = ζ ^ r`. On dyadic grids with
`2 ρ < 1` and an exact coarse solve, a discretization error bound `D h` gives a solver error
bound `2 D ρ h / (1 - 2 ρ)`. For the Dirichlet Laplacian, we take `G` to be the gradient and
derive the rate for trial spaces of approximation order two and solutions in `H²`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Theorem 6.7.1, p. 170. We use the scalar recursion
  `TauCeti.fullMultigrid_dyadic_error_le` with Galerkin orthogonality in place of the triangle
  inequality between successive discrete solutions.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {V : ℕ → Type*} (P : ∀ k, V k → V (k + 1))
  (step : ∀ k, V (k + 1) → V (k + 1)) (r : ℕ) (x₀ : V 0)

/-- Full multigrid with initial vector `x₀` and prolongation maps `P k`. The map `step k`
performs one iteration on level `k + 1`, with the right-hand side built into the map. -/
def fullMultigrid : ∀ k, V k
  | 0 => x₀
  | k + 1 => (step k)^[r] (P k (fullMultigrid k))

/-- On level zero, full multigrid returns the initial vector `x₀`. -/
@[simp]
theorem fullMultigrid_zero : fullMultigrid P step r x₀ 0 = x₀ := by
  rw [fullMultigrid]

/-- Prolong the previous approximation and iterate `r` times on the new level. -/
theorem fullMultigrid_succ (k : ℕ) :
    fullMultigrid P step r x₀ (k + 1) = (step k)^[r] (P k (fullMultigrid P step r x₀ k)) := by
  rw [fullMultigrid]

end TauCeti

namespace LinearMap

open TauCeti

variable {𝕜 E H : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (G : E →ₗ[𝕜] H)
  {u : E} {W : Submodule 𝕜 E} {w : W} {ζ : ℝ}

/-- **Galerkin error splitting.** If `u - w` is orthogonal to the trial space in the
energy induced by `G`, the squared total error of a trial vector is the sum of the squared
discretization and solver errors. -/
theorem norm_map_sub_sq_eq_of_orthogonal (horth : ∀ v ∈ W, ⟪G (u - w.val), G v⟫_𝕜 = 0)
    (x : W) :
    ‖G (u - x.val)‖ ^ 2 = ‖G (u - w.val)‖ ^ 2 + ‖G (w.val - x.val)‖ ^ 2 := by
  simpa only [← map_add, sub_add_sub_cancel, sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (horth _ (W.sub_mem w.property x.property))

/-- Under Galerkin orthogonality, if each step contracts the solver error by `ζ ≥ 0`,
after `r` steps the squared solver error is at most `ζ^(2r)` times the difference between
the initial squared total error and the squared Galerkin error. -/
theorem norm_map_sub_iterate_sq_le (horth : ∀ v ∈ W, ⟪G (u - w.val), G v⟫_𝕜 = 0)
    (hζ : 0 ≤ ζ) {g : W → W}
    (hg : ∀ y : W, ‖G (w.val - (g y).val)‖ ≤ ζ * ‖G (w.val - y.val)‖) (r : ℕ) (x : W) :
    ‖G (w.val - (g^[r] x).val)‖ ^ 2 ≤
      (ζ ^ r) ^ 2 * (‖G (u - x.val)‖ ^ 2 - ‖G (u - w.val)‖ ^ 2) := by
  let e := fun y : W ↦ ‖G (w.val - y.val)‖
  have hm : Monotone (ζ * ·) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hζ
  have hi := hm.le_iterate_comp_of_le (g := g) (h := e) hg r x
  simp only [Function.comp_apply, mul_left_iterate] at hi
  rw [G.norm_map_sub_sq_eq_of_orthogonal horth x, add_sub_cancel_left, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hi 2

/-- **Full multigrid on nested trial spaces with dyadic mesh sizes.** Assume Galerkin
orthogonality, discretization error at most `D hₖ` and a uniform contraction factor `ζ ≥ 0`
per step. With an exact coarse solve and `r` steps per finer level such that `2 ζ^r < 1`,
the solver error is at most `2 D ζ^r hₖ / (1 - 2 ζ^r)`. -/
theorem norm_map_sub_fullMultigrid_le {V : ℕ → Submodule 𝕜 E} {U : ∀ k, V k}
    {step : ∀ k, V (k + 1) → V (k + 1)}
    (horth : ∀ k, ∀ v ∈ V k, ⟪G (u - (U k).val), G v⟫_𝕜 = 0)
    (hV : ∀ k, V k ≤ V (k + 1)) (hζ : 0 ≤ ζ)
    (hstep : ∀ k (x : V (k + 1)),
      ‖G ((U (k + 1)).val - (step k x).val)‖ ≤ ζ * ‖G ((U (k + 1)).val - x.val)‖)
    {r : ℕ} (hr : 2 * ζ ^ r < 1) {h : ℕ → ℝ} (hh : ∀ k, h k = 2 * h (k + 1)) {D : ℝ}
    (herr : ∀ k, ‖G (u - (U k).val)‖ ≤ D * h k) (k : ℕ) :
    ‖G ((U k).val - (fullMultigrid (fun j ↦ Submodule.inclusion (hV j)) step r (U 0) k).val)‖ ≤
      2 * D * ζ ^ r / (1 - 2 * ζ ^ r) * h k := by
  let x := fullMultigrid (fun j ↦ Submodule.inclusion (hV j)) step r (U 0)
  let e := fun j ↦ ‖G ((U j).val - (x j).val)‖
  -- Absorb D into the mesh scale so that only the sign of the product is needed.
  suffices e k ≤ 2 * ζ ^ r / (1 - 2 * ζ ^ r) * (D * h k) by
    exact this.trans_eq (by ring)
  refine fullMultigrid_dyadic_error_le (e := e) (h := fun j ↦ D * h j) two_pos.le
    (pow_nonneg hζ r) hr ((norm_nonneg _).trans (herr 0))
    (fun j ↦ by rw [hh j]; ring) (by simp [e, x]) (fun j ↦ ?_) k
  have hb := G.norm_map_sub_iterate_sq_le (horth (j + 1)) hζ (hstep j) r
    (Submodule.inclusion (hV j) (x j))
  rw [Submodule.coe_inclusion] at hb
  calc
    e (j + 1) ≤ ζ ^ r * ‖G (u - (x j).val)‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      simp only [mul_pow, e, x, fullMultigrid_succ]
      exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))
    _ ≤ ζ ^ r * (D * h j + e j) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hζ r)
      simp only [e, map_sub] at herr ⊢
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add_left (herr j) _)
    _ = _ := by rw [hh j]; ring

end LinearMap

namespace TauCeti

open MeasureTheory TopologicalSpace PDE

section Poisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)}
  {f : Lp ℝ 2 (μ.restrict Ω)} {u : W1p0 μ Ω 2} {ζ : ℝ}

variable {V : ℕ → Submodule ℝ (W1p0 μ Ω 2)}
  {U : ∀ k, V k} {step : ∀ k, V (k + 1) → V (k + 1)}
  (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
  (hU : ∀ k, IsGalerkinSolution (fun _ ↦ 1) 0 0 f (V k) (U k))
  (hV : ∀ k, V k ≤ V (k + 1)) (hζ : 0 ≤ ζ)
  (hstep : ∀ k (x : V (k + 1)),
    ‖W1p.gradient ((U (k + 1)).val - (step k x).val : W1p μ Ω 2)‖ ≤
      ζ * ‖W1p.gradient ((U (k + 1)).val - x.val : W1p μ Ω 2)‖)

include hu hU hζ hstep in
/-- **Full multigrid for Poisson on nested spaces with dyadic mesh sizes.** Suppose the
Galerkin energy error is at most `D hₖ` and each step contracts the solver error by `ζ ≥ 0`.
With an exact coarse solve and `r` steps per finer level such that `2 ζ^r < 1`, the solver
error is at most `2 D ζ^r hₖ / (1 - 2 ζ^r)`. -/
theorem norm_gradient_sub_fullMultigrid_le {r : ℕ} (hr : 2 * ζ ^ r < 1)
    {h : ℕ → ℝ} (hh : ∀ k, h k = 2 * h (k + 1)) {D : ℝ}
    (herr : ∀ k, ‖W1p.gradient (u - (U k).val : W1p μ Ω 2)‖ ≤ D * h k) (k : ℕ) :
    ‖W1p.gradient ((U k).val -
      (fullMultigrid (fun j ↦ Submodule.inclusion (hV j)) step r (U 0) k).val : W1p μ Ω 2)‖ ≤
      2 * D * ζ ^ r / (1 - 2 * ζ ^ r) * h k := by
  let G := W1p.gradient.toLinearMap.domRestrict (W1p0 μ Ω 2)
  refine G.norm_map_sub_fullMultigrid_le (u := u) (U := U) ?_ hV hζ hstep hr hh herr k
  intro j v hv
  have h := (hU j).energyFormH1_sub_eq_zero (memLp_energyIntegrand_const_zero_zero 1) hu hv
  rwa [energyFormH1_one_zero_zero_eq_inner] at h

end Poisson

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
  {u : W1p0 volume Ω 2} {V : ℕ → Submodule ℝ (W1p0 volume Ω 2)}
  {U : ∀ k, V k} {step : ∀ k, V (k + 1) → V (k + 1)} {ζ : ℝ}
  (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
  (hU : ∀ k, IsGalerkinSolution (fun _ ↦ 1) 0 0 f (V k) (U k))
  (hV : ∀ k, V k ≤ V (k + 1)) (hζ : 0 ≤ ζ)
  (hstep : ∀ k (x : V (k + 1)),
    ‖W1p.gradient ((U (k + 1)).val - (step k x).val : W1p volume Ω 2)‖ ≤
      ζ * ‖W1p.gradient ((U (k + 1)).val - x.val : W1p volume Ω 2)‖)

include hu hU hζ hstep in
/-- **Full multigrid for an H² solution** (Brenner–Scott, Theorem 6.7.1).
Suppose the nested trial spaces contain those of a family of approximation order two at
dyadic mesh sizes in `(0, 1)`. Start with an exact coarse solve and take `r` steps per finer
level with uniform contraction factor `ζ ≥ 0` per step and `2 ζ^r < 1`. The solver error is
bounded by a constant times the mesh size times the H² seminorm of the weak solution.
The constant depends only on the approximation constant and the contraction per level. -/
theorem HasApproximationOrder.norm_gradient_sub_fullMultigrid_le
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} {C : ℝ} (hS : HasApproximationOrder Ω 2 C S)
    {r : ℕ} (hr : 2 * ζ ^ r < 1) {h : ℕ → ℝ} (hh₀ : h 0 ∈ Set.Ioo (0 : ℝ) 1)
    (hh : ∀ k, h k = 2 * h (k + 1)) (hsub : ∀ k, S (h k) ≤ V k)
    (w : Wkp volume Ω 2 2) (hw : Wkp.value 2 w = W1p.value (u : W1p volume Ω 2)) (k : ℕ) :
    ‖W1p.gradient ((U k).val -
      (fullMultigrid (fun j ↦ Submodule.inclusion (hV j)) step r (U 0) k).val : W1p volume Ω 2)‖ ≤
      2 * C * ζ ^ r / (1 - 2 * ζ ^ r) * h k * Wkp.seminorm 2 2 le_rfl w := by
  have hmesh (j : ℕ) : h j ∈ Set.Ioo (0 : ℝ) 1 := by
    induction j with
    | zero => exact hh₀
    | succ j ih => constructor <;> linarith [ih.1, ih.2, hh j]
  refine (TauCeti.norm_gradient_sub_fullMultigrid_le hu hU hV hζ hstep hr hh
    (D := C * Wkp.seminorm 2 2 le_rfl w) (fun j ↦ ?_) k).trans_eq (by ring)
  obtain ⟨v, hv, hb⟩ := hS.exists_mul_norm_gradient_sub_le (hmesh j) 2 one_le_two le_rfl u w hw
  have hbest := norm_gradient_sub_le_div_mul_norm_gradient_sub
    (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const hu (hU j) (hsub j hv)
  rw [div_one, one_mul] at hbest
  exact hbest.trans (le_of_mul_le_mul_left (hb.trans_eq (by ring)) (hmesh j).1)

end TauCeti
