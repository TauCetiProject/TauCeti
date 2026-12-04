/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Galerkin approximation of the Dirichlet problem

For a divergence-form operator `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` with energy form
`a(u, v) = TauCeti.PDE.energyFormH1 a b c u v` and a right-hand side `f ∈ L²(Ω)`, the weak
Dirichlet problem asks for `u ∈ H¹₀(Ω)` with `a(u, v) = ∫_Ω f v` for all `v ∈ H¹₀(Ω)`
(`TauCeti.PDE.IsWeakSolutionDirichlet`). Its *Galerkin approximation* in a subspace
`V_h ⊆ H¹₀(Ω)` asks for `u_h ∈ V_h` with the same identity for the test functions `v ∈ V_h` only.
For a finite-dimensional `V_h`, such as a Lagrange finite element space, this is a square linear
system, and the conforming finite element method is the case where `V_h` is a space of continuous
piecewise polynomials.

This file proves that the discrete problem is well posed and that its solution is quasi-optimal in
the gradient seminorm:

* for a uniformly elliptic principal part with no drift and a bounded nonnegative mass coefficient,
  the Galerkin problem has exactly one solution in every finite-dimensional `V_h`, on any open
  set `Ω` in dimension at least one. Injectivity is the whole argument: a `u_h ∈ V_h` with
  `a(u_h, v) = 0` for all `v ∈ V_h` has `λ ‖∇u_h‖² ≤ a(u_h, u_h) = 0`, and an element of `H¹₀(Ω)`
  with zero gradient vanishes (`TauCeti.W1p0.eq_zero_of_gradient_eq_zero`). No Poincaré inequality,
  and hence no boundedness of `Ω`, is needed;
* **Céa's lemma**: for `-div(a ∇u) = f`, the error satisfies
  `‖∇(u - u_h)‖ ≤ (Λ / λ) ‖∇(u - v)‖` for every `v ∈ V_h`, where `λ` and `Λ` are the
  ellipticity and boundedness constants of `a`. The form is coercive with constant `λ` and bounded
  by `Λ` in the gradient seminorm, and the error is `a`-orthogonal to `V_h`.

## Main definitions and results

* `TauCeti.IsGalerkinSolution a b c f V_h u_h`: `u_h` solves the Galerkin problem in `V_h`.
* `TauCeti.isGalerkinSolution_top_iff`: in `V_h = H¹₀(Ω)` it is the weak Dirichlet problem.
* `TauCeti.PDE.IsWeakSolutionDirichlet.isGalerkinSolution`: a weak solution lying in `V_h` solves
  the Galerkin problem in `V_h`.
* `TauCeti.IsGalerkinSolution.energyFormH1_sub_eq_zero`: Galerkin orthogonality,
  `a(u - u_h, v) = 0` for `v ∈ V_h`.
* `TauCeti.existsUnique_isGalerkinSolution_of_separatingLeft`: unique solvability in a
  finite-dimensional `V_h` whenever the energy form separates `V_h` on the left, that is,
  `a(w, ·) = 0` on `V_h` forces `w = 0` for `w ∈ V_h`.
* `TauCeti.existsUnique_isGalerkinSolution`: unique solvability for a uniformly elliptic operator
  with no drift and a bounded nonnegative mass coefficient.
* `TauCeti.IsGalerkinSolution.eq_of_mem`: the Galerkin method reproduces a weak solution lying in
  any `V_h`.
* `TauCeti.norm_gradient_sub_le_div_mul_norm_gradient_sub`: Céa's lemma in the gradient
  seminorm.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Lemma 26.3 and Theorem 32.2.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008: (2.8.1).
* J. Céa, *Approximation variationnelle des problèmes aux limites*, Ann. Inst. Fourier 14 (1964),
  345–444.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace PDE

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {f : Lp ℝ 2 (mu.restrict Omega)}
  {Vh : Submodule ℝ (W1p0 mu Omega 2)} {u uh uh' : W1p0 mu Omega 2}

variable (a b c f Vh uh) in
/-- **The Galerkin approximation of the Dirichlet problem** in a subspace `V_h ⊆ H¹₀(Ω)`:
`u_h ∈ V_h` and `a(u_h, v) = ∫_Ω f v` for every `v ∈ V_h`, for the energy form `a` of the
divergence-form operator `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`. For `V_h = H¹₀(Ω)` this is the weak
Dirichlet problem `TauCeti.PDE.IsWeakSolutionDirichlet` (`TauCeti.isGalerkinSolution_top_iff`). -/
structure IsGalerkinSolution : Prop where
  /-- The Galerkin solution lies in the trial space. -/
  mem : uh ∈ Vh
  /-- The weak equation holds against every test function of the trial space. -/
  energyFormH1_eq : ∀ v ∈ Vh,
    energyFormH1 a b c (uh : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v

/-- Being a Galerkin solution, written as the conjunction of its two conditions. -/
theorem isGalerkinSolution_iff :
    IsGalerkinSolution a b c f Vh uh ↔
      uh ∈ Vh ∧ ∀ v ∈ Vh,
        energyFormH1 a b c (uh : W1p mu Omega 2) (v : W1p mu Omega 2) = dirichletForcing f v :=
  ⟨fun h => ⟨h.mem, h.energyFormH1_eq⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **The Galerkin problem in the whole space is the weak Dirichlet problem.** -/
@[simp]
theorem isGalerkinSolution_top_iff :
    IsGalerkinSolution a b c f ⊤ u ↔ IsWeakSolutionDirichlet a b c f u := by
  rw [isGalerkinSolution_iff, isWeakSolutionDirichlet_iff_inner]
  simp only [Submodule.mem_top, true_and, forall_const, dirichletForcing_apply]

/-- A weak solution of the Dirichlet problem that lies in `V_h` solves the Galerkin problem in
`V_h`. -/
theorem PDE.IsWeakSolutionDirichlet.isGalerkinSolution
    (hu : IsWeakSolutionDirichlet a b c f u) (hmem : u ∈ Vh) : IsGalerkinSolution a b c f Vh u :=
  ⟨hmem, fun v _ => hu.energyFormH1_eq_dirichletForcing v⟩

/-- **Galerkin orthogonality.** If `u` is the weak solution and `u_h` the Galerkin solution in
`V_h`, the error `u - u_h` is `a`-orthogonal to `V_h`: `a(u - u_h, v) = 0` for every `v ∈ V_h`. -/
theorem IsGalerkinSolution.energyFormH1_sub_eq_zero
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (huh : IsGalerkinSolution a b c f Vh uh) (hu : IsWeakSolutionDirichlet a b c f u)
    {v : W1p0 mu Omega 2} (hv : v ∈ Vh) :
    energyFormH1 a b c ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2)) (v : W1p mu Omega 2) = 0 := by
  rw [energyFormH1_sub_left hcoeff, hu.energyFormH1_eq_dirichletForcing v,
    huh.energyFormH1_eq v hv, sub_self]

/-- **Uniqueness of the Galerkin solution.** If `a(w, v) = 0` for all `v ∈ V_h` forces `w = 0`
for `w ∈ V_h`, the Galerkin problem in `V_h` has at most one solution. -/
theorem IsGalerkinSolution.unique
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hVh : ∀ w ∈ Vh, (∀ v ∈ Vh,
      energyFormH1 a b c (w : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) → w = 0)
    (huh : IsGalerkinSolution a b c f Vh uh) (huh' : IsGalerkinSolution a b c f Vh uh') :
    uh = uh' := by
  have hsub : uh - uh' = 0 := hVh _ (Vh.sub_mem huh.mem huh'.mem) fun v hv => by
    rw [Submodule.coe_sub, energyFormH1_sub_left hcoeff, huh.energyFormH1_eq v hv,
      huh'.energyFormH1_eq v hv, sub_self]
  exact sub_eq_zero.1 hsub

/-- **Existence and uniqueness of the Galerkin solution in a finite-dimensional space.** If `V_h`
is finite-dimensional and the energy form separates `V_h` on the left, that is, `a(w, v) = 0` for
all `v ∈ V_h` forces `w = 0` for `w ∈ V_h`, then for every `f ∈ L²(Ω)` the Galerkin problem in
`V_h` has exactly one solution. -/
theorem existsUnique_isGalerkinSolution_of_separatingLeft [FiniteDimensional ℝ Vh]
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hVh : ∀ w ∈ Vh, (∀ v ∈ Vh,
      energyFormH1 a b c (w : W1p mu Omega 2) (v : W1p mu Omega 2) = 0) → w = 0)
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! uh : W1p0 mu Omega 2, IsGalerkinSolution a b c f Vh uh := by
  -- The energy form restricted to `V_h × V_h` is left-separating, hence nondegenerate in finite
  -- dimension, and so identifies `V_h` with its dual.
  let B : LinearMap.BilinForm ℝ Vh := LinearMap.domRestrict₁₂
    (ContinuousLinearMap.toLinearMap₁₂ (energyFormH1L0 (mu := mu) (Omega := Omega) hcoeff)) Vh Vh
  have hB (w : Vh) {v : W1p0 mu Omega 2} (hv : v ∈ Vh) :
      B w ⟨v, hv⟩ = energyFormH1 a b c ((w : W1p0 mu Omega 2) : W1p mu Omega 2)
        (v : W1p mu Omega 2) := by
    rw [LinearMap.domRestrict₁₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      energyFormH1L0_apply]
  have hsep : B.SeparatingLeft := fun w hw =>
    Subtype.ext (hVh w w.property fun v hv => (hB w hv).symm.trans (hw ⟨v, hv⟩))
  -- Instance search and unification do not see through the `AddCommGroup` and `AddCommMonoid`
  -- structures of `V_h`, which come from the non-exposed `W1p0`, so the instance and the
  -- carrier `V_h` are supplied by hand.
  have : Module.Free ℝ Vh := Module.Free.of_divisionRing ℝ Vh
  have hnd := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (R₂ := ℝ) (M₂ := Vh) hsep
  obtain ⟨w, hw⟩ := (LinearMap.BilinForm.toDual (V := Vh) B hnd).surjective
    ((dirichletForcing f).toLinearMap.domRestrict Vh)
  have hsol : IsGalerkinSolution a b c f Vh w := ⟨w.property, fun v hv => by
    have hwv := (LinearMap.BilinForm.toDual_def hnd).symm.trans (LinearMap.congr_fun hw ⟨v, hv⟩)
    rwa [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, hB w hv] at hwv⟩
  exact ⟨w, hsol, fun uh huh => huh.unique hcoeff hVh hsol⟩

section Elliptic

variable [DecidableEq ι] {lam Lam gamma : ℝ}

/-- **Existence and uniqueness of the Galerkin solution.** Let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ` and `Λ`, let the drift vanish on `Ω` and let the mass
coefficient `c` be measurable, bounded and nonnegative on `Ω`. Then for every finite-dimensional
`V_h ⊆ H¹₀(Ω)` and every `f ∈ L²(Ω)` the Galerkin problem in `V_h` has exactly one solution. The
open set `Ω` is arbitrary, and the dimension is at least one: in dimension zero the gradient
vanishes identically and uniqueness fails. Ern–Guermond II, Lemma 26.3. -/
theorem existsUnique_isGalerkinSolution [Nonempty ι]
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (Vh : Submodule ℝ (W1p0 mu Omega 2)) [FiniteDimensional ℝ Vh]
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! uh : W1p0 mu Omega 2, IsGalerkinSolution a b c f Vh uh := by
  have hcoeff := h.memLp_energyIntegrand_of_drift_eq_zero_on ha hc hb_zero hc_bound
  exact existsUnique_isGalerkinSolution_of_separatingLeft hcoeff (fun w hw hw0 =>
    h.eq_zero_of_energyFormH1_self_eq_zero ha hc hb_zero hc_bound hc_nonneg (hw0 w hw)) f

/-- **The Galerkin method reproduces a weak solution lying in the trial space.** Under the
hypotheses of `TauCeti.existsUnique_isGalerkinSolution` on the coefficients, if the weak solution
`u` lies in `V_h` then the Galerkin solution in `V_h` is `u`. The subspace `V_h` need not be
finite-dimensional. -/
theorem IsGalerkinSolution.eq_of_mem [Nonempty ι]
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (huh : IsGalerkinSolution a b c f Vh uh) (hu : IsWeakSolutionDirichlet a b c f u)
    (hmem : u ∈ Vh) : uh = u := by
  have hcoeff := h.memLp_energyIntegrand_of_drift_eq_zero_on ha hc hb_zero hc_bound
  exact huh.unique hcoeff (fun w hw hw0 =>
    h.eq_zero_of_energyFormH1_self_eq_zero ha hc hb_zero hc_bound hc_nonneg (hw0 w hw))
    (hu.isGalerkinSolution hmem)

/-- **Céa's lemma in the gradient seminorm.** Let `a` be measurable and uniformly elliptic on `Ω`
with constants `λ` and `Λ`, let `u ∈ H¹₀(Ω)` be the weak solution of `-div(a ∇u) = f` and `u_h`
the Galerkin solution in a subspace `V_h`. Then for every `v ∈ V_h`,

`‖∇(u - u_h)‖ ≤ (Λ / λ) ‖∇(u - v)‖`.

Neither symmetry of `a` nor finite dimension of `V_h` is assumed. This is the abstract lemma
`LinearMap.norm_map_sub_le_div_mul_norm_map_sub` with the error measured through the gradient:
the form is coercive with constant `λ` in the gradient seminorm on any open `Ω`, bounded by `Λ`
in it, and the error is `a`-orthogonal to `V_h`. Brenner–Scott (2.8.1); Ern–Guermond II,
Theorem 32.2. -/
theorem norm_gradient_sub_le_div_mul_norm_gradient_sub
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh)
    {v : W1p0 mu Omega 2} (hv : v ∈ Vh) :
    ‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ≤
      Lam / lam * ‖W1p.gradient ((u : W1p mu Omega 2) - (v : W1p mu Omega 2))‖ := by
  have hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega) := h.memLp_energyIntegrand_zero_zero ha
  have hB (x y : W1p0 mu Omega 2) : (energyFormH1L0 hcoeff).toLinearMap₁₂ x y =
      energyFormH1 a 0 0 (x : W1p mu Omega 2) (y : W1p mu Omega 2) := by
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, energyFormH1L0_apply]
  simpa only [Submodule.coe_sub] using
    (energyFormH1L0 hcoeff).toLinearMap₁₂.norm_map_sub_le_div_mul_norm_map_sub
      (fun x : W1p0 mu Omega 2 => W1p.gradient (x : W1p mu Omega 2)) h.pos
      -- Coercivity in the gradient seminorm: `λ ‖∇x‖² ≤ a(x, x)`.
      (fun x => by
        rw [hB, mul_assoc, ← sq]
        exact h.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) ha
          aestronglyMeasurable_const (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => le_rfl) _)
      -- Boundedness in the gradient seminorm: `a(x, y) ≤ Λ ‖∇x‖ ‖∇y‖`.
      (fun x y => by
        rw [hB, mul_assoc]
        exact (le_abs_self _).trans (abs_energyFormH1_zero_zero_le_of_bounds h.upper_nonneg
          ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun _ hx => h.upper_bound hx) _ _))
      huh.mem hv
      -- Galerkin orthogonality: `a(u - u_h, y) = 0` for `y ∈ V_h`.
      (fun y hy => by
        rw [hB, Submodule.coe_sub]
        exact huh.energyFormH1_sub_eq_zero hcoeff hu hy)

end Elliptic

end Domain

end TauCeti
