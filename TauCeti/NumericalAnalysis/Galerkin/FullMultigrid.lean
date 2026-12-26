/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.RitzError
import TauCeti.Analysis.Matrix.IterativeMethods.FullMultigrid

/-!
# Full multigrid for the Galerkin approximation of the Poisson problem

On a nested sequence of trial spaces, `TauCeti.fullMultigrid` starts with the coarsest
solution and applies `r` steps of a level solver to the previous approximation on each finer
level. The solver need only reduce the error relative to the discrete solution by a uniform
factor `ζ` per step.

For the Dirichlet Laplacian, Galerkin orthogonality gives a particularly simple estimate.
The initial solver error on a finer level is at most the previous *total* error. With
`ρ = ζ ^ r`, the squared total error after iteration is bounded by the convex combination
of the previous squared total error and the new squared Galerkin error with weights `ρ²`
and `1 - ρ²` when `ρ ≤ 1`. Consequently convergence of the discrete solutions suffices for
convergence of full multigrid when `ρ < 1`.

On dyadic grids with `2 ρ < 1`, a discretization error bound `D h` gives a solver error
bound `2 D ρ h / (1 - 2 ρ)`. The final theorem specializes this estimate to trial spaces
of approximation order two and solutions in `H²`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Theorem 6.7.1, p. 170. We use the scalar recursion
  `TauCeti.fullMultigrid_dyadic_error_le` with Galerkin orthogonality in place of the triangle
  inequality between successive discrete solutions.
-/

public section

open MeasureTheory TopologicalSpace Filter
open scoped Topology

namespace TauCeti

section Iteration

variable {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  {V : ℕ → Submodule R E} (hV : ∀ k, V k ≤ V (k + 1))
  (step : ∀ k, V (k + 1) → V (k + 1)) (r : ℕ) (x₀ : V 0)

/-- Full multigrid on nested trial spaces with initial vector `x₀`. The map `step k` performs
one iteration on level `k + 1`, with the right-hand side built into the map. -/
def fullMultigrid : ∀ k, V k
  | 0 => x₀
  | k + 1 => (step k)^[r] (Submodule.inclusion (hV k) (fullMultigrid k))

/-- The initial approximation is the supplied coarsest solution. -/
@[simp]
theorem fullMultigrid_zero : fullMultigrid hV step r x₀ 0 = x₀ := by
  rw [fullMultigrid]

/-- Prolong by inclusion and iterate `r` times on the new level. -/
theorem fullMultigrid_succ (k : ℕ) :
    fullMultigrid hV step r x₀ (k + 1) =
      (step k)^[r] (Submodule.inclusion (hV k) (fullMultigrid hV step r x₀ k)) := by
  rw [fullMultigrid]

end Iteration

open PDE

section Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)}
  {f : Lp ℝ 2 (μ.restrict Ω)} {u : W1p0 μ Ω 2} {ζ : ℝ}

/-- After `r` steps on a single level, the squared solver error is at most `ζ^(2r)` times
the difference between the initial squared total error and the squared Galerkin error. -/
theorem IsGalerkinSolution.norm_gradient_sub_iterate_sq_le {W : Submodule ℝ (W1p0 μ Ω 2)}
    {w : W1p0 μ Ω 2} (hw : IsGalerkinSolution (fun _ ↦ 1) 0 0 f W w)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) (hζ : 0 ≤ ζ) {g : W → W}
    (hg : ∀ y : W, ‖W1p.gradient (w - (g y).val : W1p μ Ω 2)‖ ≤
      ζ * ‖W1p.gradient (w - y.val : W1p μ Ω 2)‖) (r : ℕ) (x : W) :
    ‖W1p.gradient (w - (g^[r] x).val : W1p μ Ω 2)‖ ^ 2 ≤
      (ζ ^ r) ^ 2 * (‖W1p.gradient (u - x.val : W1p μ Ω 2)‖ ^ 2 -
        ‖W1p.gradient (u - w : W1p μ Ω 2)‖ ^ 2) := by
  let e := fun y : W ↦ ‖W1p.gradient (w - y.val : W1p μ Ω 2)‖
  have hm : Monotone (ζ * ·) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hζ
  have hi := hm.le_iterate_comp_of_le (g := g) (h := e) hg r x
  simp only [Function.comp_apply, mul_left_iterate] at hi
  rw [hw.norm_gradient_sub_sq_eq hu x.property, add_sub_cancel_left, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hi 2

variable {V : ℕ → Submodule ℝ (W1p0 μ Ω 2)}
  {U : ∀ k, V k} {step : ∀ k, V (k + 1) → V (k + 1)}
  (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
  (hU : ∀ k, IsGalerkinSolution (fun _ ↦ 1) 0 0 f (V k) (U k))
  (hV : ∀ k, V k ≤ V (k + 1)) (hζ : 0 ≤ ζ)
  (hstep : ∀ k (x : V (k + 1)),
    ‖W1p.gradient ((U (k + 1)).val - (step k x).val : W1p μ Ω 2)‖ ≤
      ζ * ‖W1p.gradient ((U (k + 1)).val - x.val : W1p μ Ω 2)‖)

include hu hU hζ hstep in
/-- **Full multigrid on dyadic grids.** Given discrete solutions with energy error at most
`D hₖ`, an exact solve on level zero and `r` iterations per finer level give a solver error
of at most `2 D ζ^r hₖ / (1 - 2 ζ^r)`, uniformly in the level. -/
theorem norm_gradient_sub_fullMultigrid_le {r : ℕ} (hr : 2 * ζ ^ r < 1)
    {h : ℕ → ℝ} (hh : ∀ k, h k = 2 * h (k + 1)) {D : ℝ}
    (herr : ∀ k, ‖W1p.gradient (u - (U k).val : W1p μ Ω 2)‖ ≤ D * h k) (k : ℕ) :
    ‖W1p.gradient ((U k).val - (fullMultigrid hV step r (U 0) k).val : W1p μ Ω 2)‖ ≤
      2 * D * ζ ^ r / (1 - 2 * ζ ^ r) * h k := by
  let x := fullMultigrid hV step r (U 0)
  let e := fun j ↦ ‖W1p.gradient ((U j).val - (x j).val : W1p μ Ω 2)‖
  -- Absorb D into the mesh scale so that only the sign of the product is needed.
  suffices e k ≤ 2 * ζ ^ r / (1 - 2 * ζ ^ r) * (D * h k) by
    exact this.trans_eq (by ring)
  refine fullMultigrid_dyadic_error_le (e := e) (h := fun j ↦ D * h j) two_pos.le
    (pow_nonneg hζ r) hr ((norm_nonneg _).trans (herr 0))
    (fun j ↦ by rw [hh j]; ring) (by simp [e, x]) (fun j ↦ ?_) k
  have hb := (hU (j + 1)).norm_gradient_sub_iterate_sq_le hu hζ (hstep j) r
    (Submodule.inclusion (hV j) (x j))
  rw [Submodule.coe_inclusion, ← fullMultigrid_succ] at hb
  calc
    e (j + 1) ≤ ζ ^ r * ‖W1p.gradient (u - (x j).val : W1p μ Ω 2)‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))
    _ ≤ ζ ^ r * (D * h j + e j) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hζ r)
      simp only [e, map_sub] at herr ⊢
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add_left (herr j) _)
    _ = _ := by rw [hh j]; ring

include hu hU hζ hstep in
/-- **Convergence of full multigrid.** If the Galerkin solutions converge in energy, so do
the iterates for any initial vector and any fixed number of steps giving a strict contraction.
No mesh size or regularity assumption on the weak solution is required. -/
theorem tendsto_norm_gradient_sub_fullMultigrid {r : ℕ} (hr : ζ ^ r < 1)
    (hlim : Tendsto (fun k ↦ ‖W1p.gradient (u - (U k).val : W1p μ Ω 2)‖)
      atTop (𝓝 0)) (x₀ : V 0) :
    Tendsto (fun k ↦ ‖W1p.gradient (u - (fullMultigrid hV step r x₀ k).val : W1p μ Ω 2)‖)
      atTop (𝓝 0) := by
  let x := fullMultigrid hV step r x₀
  let E := fun k ↦ ‖W1p.gradient (u - (x k).val : W1p μ Ω 2)‖
  let D := fun k ↦ ‖W1p.gradient (u - (U k).val : W1p μ Ω 2)‖
  have hρ : (ζ ^ r) ^ 2 < 1 := pow_lt_one₀ (pow_nonneg hζ r) hr (by decide)
  have bound (k : ℕ) : E (k + 1) ^ 2 ≤
      D (k + 1) ^ 2 + (ζ ^ r) ^ 2 * (E k ^ 2 - D (k + 1) ^ 2) := by
    have hb := (hU (k + 1)).norm_gradient_sub_iterate_sq_le hu hζ (hstep k) r
      (Submodule.inclusion (hV k) (x k))
    rw [Submodule.coe_inclusion, ← fullMultigrid_succ] at hb
    exact ((hU (k + 1)).norm_gradient_sub_sq_eq hu (x (k + 1)).property).trans_le
      (add_le_add_right hb _)
  have hanti : Antitone E := by
    refine antitone_nat_of_succ_le fun k ↦ le_of_sq_le_sq ((bound k).trans ?_) (norm_nonneg _)
    have hD : D (k + 1) ^ 2 ≤ E k ^ 2 :=
      (le_add_of_nonneg_right (sq_nonneg _)).trans_eq
        ((hU (k + 1)).norm_gradient_sub_sq_eq hu (hV k (x k).property)).symm
    exact (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr hD) hρ.le) _).trans_eq
      (add_sub_cancel _ _)
  have he := tendsto_atTop_ciInf hanti
    (show BddBelow (Set.range E) from ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩)
  -- The limiting squared error is at most a strict fraction of itself.
  have hd := (hlim.comp (tendsto_add_atTop_nat 1)).pow 2
  have hle := le_of_tendsto_of_tendsto' ((he.comp (tendsto_add_atTop_nat 1)).pow 2)
    (hd.add (tendsto_const_nhds.mul ((he.pow 2).sub hd))) bound
  norm_num at hle
  have hz : (⨅ k, E k) = 0 := by
    by_contra hn
    exact (mul_lt_of_lt_one_left (sq_pos_of_ne_zero hn) hρ).not_ge hle
  rwa [hz] at he

end Energy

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
If the trial spaces contain those of a family of approximation order two, the solver error
is bounded by a constant times the mesh size times the H² seminorm of the weak solution.
The constant depends only on the approximation constant and the contraction per level. -/
theorem HasApproximationOrder.norm_gradient_sub_fullMultigrid_le
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} {C : ℝ} (hS : HasApproximationOrder Ω 2 C S)
    {r : ℕ} (hr : 2 * ζ ^ r < 1) {h : ℕ → ℝ} (hh₀ : h 0 ∈ Set.Ioo (0 : ℝ) 1)
    (hh : ∀ k, h k = 2 * h (k + 1)) (hsub : ∀ k, S (h k) ≤ V k)
    (w : Wkp volume Ω 2 2) (hw : Wkp.value 2 w = W1p.value (u : W1p volume Ω 2)) (k : ℕ) :
    ‖W1p.gradient ((U k).val - (fullMultigrid hV step r (U 0) k).val : W1p volume Ω 2)‖ ≤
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
