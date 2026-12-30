/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ObstacleProblem
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.NumericalAnalysis.Galerkin.Falk

/-!
# Falk's estimate for the obstacle problem

Let `u` solve the variational inequality for `-Δ` with datum `f ∈ L²(Ω)` over a set
`K ⊆ H¹₀(Ω)`, and let `u_h` solve it over another set `K_h`, which need not be contained in `K`. If
`u ∈ H²(Ω)`, then for all `v ∈ K` and `v_h ∈ K_h`

`‖∇(u - u_h)‖² ≤ 2 (‖f‖ + n |u|_{2,2}) (‖u_h - v‖ + ‖u - v_h‖) + ‖∇(u - v_h)‖²`,

with norms of `L²(Ω)` and `n` the dimension
(`TauCeti.PDE.IsObstacleSolution.norm_gradient_sub_sq_le`). The regularity of `u` makes the residual
`-Δu - f` a function of `L²(Ω)`, so the consistency errors `u_h - v` and `u - v_h` are measured in
`L²(Ω)`, one order better than in the energy norm. The estimate is in the gradient seminorm, so no
Poincaré inequality enters and the constants do not depend on `Ω`.

## References

* S. Bartels, *Numerical Methods for Nonlinear Partial Differential Equations*, Springer Series
  in Computational Mathematics 47, Springer, 2015, Theorems 5.7 and 5.8, pp. 138–139.
* R. S. Falk, *Error estimates for the approximation of a class of variational inequalities*,
  Math. Comp. 28 (1974), 963–971.
-/

public section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **Falk's estimate for the obstacle problem.** Let `u` and `u_h` solve the variational
inequalities for `-Δ` with datum `f` over arbitrary subsets `K` and `K_h` of `H¹₀(Ω)`, and let `u`
be the first-order part of `w ∈ H²(Ω)`. Then for all `v ∈ K` and `v_h ∈ K_h`,
`‖∇(u - u_h)‖² ≤ 2 (‖f‖ + n |w|_{2,2}) (‖u_h - v‖ + ‖u - v_h‖) + ‖∇(u - v_h)‖²`. -/
theorem IsObstacleSolution.norm_gradient_sub_sq_le {K Kh : Set (W1p0 mu Omega 2)}
    {f : Lp ℝ 2 (mu.restrict Omega)} {u uh v vh : W1p0 mu Omega 2} {w : Wkp mu Omega 2 2}
    (hw : Wkp.firstOrder 1 w = (u : W1p mu Omega 2)) (hu : IsObstacleSolution K f u)
    (huh : IsObstacleSolution Kh f uh) (hv : v ∈ K) (hvh : vh ∈ Kh) :
    ‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ^ 2 ≤
      2 * (‖f‖ + Fintype.card ι * Wkp.seminorm 2 2 le_rfl w) *
          (‖W1p.value ((uh : W1p mu Omega 2) - (v : W1p mu Omega 2))‖ +
            ‖W1p.value ((u : W1p mu Omega 2) - (vh : W1p mu Omega 2))‖) +
        ‖W1p.gradient ((u : W1p mu Omega 2) - (vh : W1p mu Omega 2))‖ ^ 2 := by
  set L : Lp ℝ 2 (mu.restrict Omega) := Wkp.value 0 (Wkp.laplacianL 0 w)
  -- The residual of `u` is the function `-Δu - f` of `L²(Ω)`.
  have hres (z : W1p0 mu Omega 2) :
      ⟪W1p.gradient (u : W1p mu Omega 2), W1p.gradient (z : W1p mu Omega 2)⟫_ℝ -
        ⟪f, W1p.value (z : W1p mu Omega 2)⟫_ℝ = ⟪-L - f, W1p.value (z : W1p mu Omega 2)⟫_ℝ := by
    rw [← hw, inner_gradient_firstOrder_eq_neg_inner_laplacianL, inner_sub_left,
      inner_neg_left]
  have hnorm : ‖-L - f‖ ≤ ‖f‖ + Fintype.card ι * Wkp.seminorm 2 2 le_rfl w := by
    have h := Wkp.norm_value_laplacianL_zero_le w
    rw [finrank_euclideanSpace] at h
    rw [Wkp.seminorm_succ_self_apply]
    calc ‖-L - f‖ ≤ ‖-L‖ + ‖f‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_neg, add_comm]; exact add_le_add_right h _
  let G : W1p0 mu Omega 2 →ₗ[ℝ] Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega) :=
    W1p.gradient.toLinearMap ∘ₗ Submodule.subtype _
  have hG (z : W1p0 mu Omega 2) : G z = W1p.gradient (z : W1p mu Omega 2) := by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
  let J : W1p0 mu Omega 2 →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega) := W1p0.valueL.toLinearMap
  have hJ (z : W1p0 mu Omega 2) : J z = W1p.value (z : W1p mu Omega 2) := W1p0.valueL_apply z
  let F : W1p0 mu Omega 2 →ₗ[ℝ] ℝ := (dirichletForcing f).toLinearMap
  have hF (z : W1p0 mu Omega 2) : F z = ⟪f, W1p.value (z : W1p mu Omega 2)⟫_ℝ :=
    dirichletForcing_apply f z
  have h := G.falk_energy_error_le J F (u := u) (uh := uh) (v := v) (vh := vh) (g := -L - f)
    (fun z => by rw [hG, hG, hF, hJ]; exact hres z)
    (by rw [hG, hG, hF]; exact hu.inner_value_sub_le hv)
    (by rw [hG, hG, hF]; exact huh.inner_value_sub_le hvh)
  simp only [hG, hJ, Submodule.coe_sub] at h
  exact h.trans (by gcongr)

end TauCeti.PDE
