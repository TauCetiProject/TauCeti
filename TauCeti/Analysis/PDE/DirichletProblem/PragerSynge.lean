/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem

/-!
# The Prager–Synge identity

Let `u ∈ H¹₀(Ω)` be the weak solution of `-Δu = f` with `f ∈ L²(Ω)`. A flux `σ ∈ L²(Ω)ᵈ` is
*equilibrated* if `div σ = f` in the weak sense on `H¹₀(Ω)`:
`⟪σ, ∇v⟫ = -⟪f, v⟫` for every `v ∈ H¹₀(Ω)`. For every equilibrated flux `σ` and every
`u_h ∈ H¹₀(Ω)`, the Prager–Synge identity

`‖∇u - ∇u_h‖² + ‖∇u + σ‖² = ‖∇u_h + σ‖²`

holds, because `∇u + σ` is orthogonal to the gradients of `H¹₀(Ω)`. Hence `‖∇u_h + σ‖` is a
guaranteed upper bound for the energy error `‖∇u - ∇u_h‖`, and since `σ = -∇u` is equilibrated
by the weak equation, the energy error is the least of these bounds.

## Main results

* `TauCeti.PDE.norm_sub_sq_add_norm_add_sq_eq_of_equilibrated`: the Prager–Synge identity.
* `TauCeti.PDE.norm_gradient_sub_le_of_equilibrated`: the guaranteed upper bound
  `‖∇u - ∇u_h‖ ≤ ‖∇u_h + σ‖`.
* `TauCeti.PDE.isLeast_norm_gradient_add_of_equilibrated`: the energy error is the least value
  of `‖∇u_h + σ‖` over the equilibrated fluxes `σ`.

## References

* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, Proposition 1.40, p. 48.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Texts in Applied Mathematics 73, Springer, 2021, Exercise 52.6, p. 404.
-/

public section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **The Prager–Synge identity.** Let `u ∈ H¹₀(Ω)` be the weak solution of `-Δu = f` and let `σ`
be an `L²` flux with `div σ = f` in the weak sense, `⟪σ, ∇v⟫ = -⟪f, v⟫` for every `v ∈ H¹₀(Ω)`.
Then `‖∇u - ∇u_h‖² + ‖∇u + σ‖² = ‖∇u_h + σ‖²` for every `u_h ∈ H¹₀(Ω)`. -/
theorem norm_sub_sq_add_norm_add_sq_eq_of_equilibrated {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (uh : W1p0 mu Omega 2) (σ : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    (hdiv : ∀ v : W1p0 mu Omega 2,
      ⟪σ, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ = -⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ) :
    ‖W1p.gradient (u : W1p mu Omega 2) - W1p.gradient (uh : W1p mu Omega 2)‖ ^ 2 +
        ‖W1p.gradient (u : W1p mu Omega 2) + σ‖ ^ 2 =
      ‖W1p.gradient (uh : W1p mu Omega 2) + σ‖ ^ 2 := by
  set gu := W1p.gradient (u : W1p mu Omega 2)
  set guh := W1p.gradient (uh : W1p mu Omega 2)
  -- The weak equation and the equilibration give `⟪∇u + σ, ∇v⟫ = 0` for `v = u_h` and `v = u`.
  have hweak (v : W1p0 mu Omega 2) : ⟪gu + σ, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ = 0 := by
    have h := (isWeakSolutionDirichlet_iff_inner f u).mp hu v
    rw [energyFormH1_one_zero_zero_eq_inner] at h
    rw [inner_add_left, h, hdiv v, add_neg_cancel]
  have horth : ⟪gu + σ, guh - gu⟫_ℝ = 0 := by
    rw [inner_sub_right, hweak uh, hweak u, sub_zero]
  calc ‖gu - guh‖ ^ 2 + ‖gu + σ‖ ^ 2 = ‖gu + σ‖ ^ 2 + ‖guh - gu‖ ^ 2 := by
        rw [norm_sub_rev, add_comm]
    _ = ‖(gu + σ) + (guh - gu)‖ ^ 2 := by
        simpa only [pow_two] using (norm_add_sq_eq_norm_sq_add_norm_sq_real horth).symm
    _ = ‖guh + σ‖ ^ 2 := by rw [show gu + σ + (guh - gu) = guh + σ by abel]

/-- **Guaranteed upper bound.** For the weak solution `u` of `-Δu = f`, every equilibrated flux
`σ` and every `u_h ∈ H¹₀(Ω)`, the energy error is at most `‖∇u_h + σ‖`. -/
theorem norm_gradient_sub_le_of_equilibrated {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (uh : W1p0 mu Omega 2) (σ : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega))
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    (hdiv : ∀ v : W1p0 mu Omega 2,
      ⟪σ, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ = -⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ) :
    ‖W1p.gradient (u : W1p mu Omega 2) - W1p.gradient (uh : W1p mu Omega 2)‖ ≤
      ‖W1p.gradient (uh : W1p mu Omega 2) + σ‖ := by
  have h := norm_sub_sq_add_norm_add_sq_eq_of_equilibrated uh σ hu hdiv
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp
    (h ▸ le_add_of_nonneg_right (sq_nonneg _))

/-- **The energy error is the least equilibrated bound.** For the weak solution `u` of `-Δu = f`
and every `u_h ∈ H¹₀(Ω)`, the energy error `‖∇u - ∇u_h‖` is the least value of `‖∇u_h + σ‖` over
the fluxes `σ` with `div σ = f` in the weak sense; it is attained at `σ = -∇u`. -/
theorem isLeast_norm_gradient_add_of_equilibrated {f : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (uh : W1p0 mu Omega 2)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) :
    IsLeast {r | ∃ σ : Lp (EuclideanSpace ℝ ι) 2 (mu.restrict Omega),
        (∀ v : W1p0 mu Omega 2,
          ⟪σ, W1p.gradient (v : W1p mu Omega 2)⟫_ℝ = -⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ) ∧
        r = ‖W1p.gradient (uh : W1p mu Omega 2) + σ‖}
      ‖W1p.gradient (u : W1p mu Omega 2) - W1p.gradient (uh : W1p mu Omega 2)‖ := by
  refine ⟨⟨-W1p.gradient (u : W1p mu Omega 2), fun v ↦ ?_, ?_⟩, ?_⟩
  · have h := (isWeakSolutionDirichlet_iff_inner f u).mp hu v
    rw [energyFormH1_one_zero_zero_eq_inner] at h
    rw [inner_neg_left, h]
  · rw [norm_sub_rev, sub_eq_add_neg]
  · rintro _ ⟨σ, hσ, rfl⟩
    exact norm_gradient_sub_le_of_equilibrated uh σ hu hσ

end PDE

end TauCeti
