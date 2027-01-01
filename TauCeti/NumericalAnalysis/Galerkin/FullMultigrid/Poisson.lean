/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.FullMultigrid.Basic
public import TauCeti.NumericalAnalysis.Parabolic.RitzError

/-!
# Full multigrid for the Dirichlet Laplacian

We apply `LinearMap.norm_map_sub_fullMultigrid_le` with `G` the gradient. Galerkin
orthogonality gives the energy error estimate for the solver on nested spaces. For an
`H²` solution and trial spaces of approximation order two, Céa's lemma supplies the
discretization error bound in terms of the mesh size and the `H²` seminorm.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Theorem 6.7.1, p. 170.
-/

public section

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
  have hmg := G.norm_map_sub_fullMultigrid_le (u := u) (U := U) (step := step)
    (ζ := ζ) (r := r) (h := h) (D := D)
  -- Express the restricted gradient on differences in the ambient Sobolev space.
  simp only [G, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, Submodule.coe_sub] at hmg
  refine hmg ?_ hV hζ hstep hr hh herr k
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
