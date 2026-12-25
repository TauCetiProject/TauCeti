/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.PDE.EnergyForm.Poincare
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents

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

This file proves that the discrete problem is well posed, that its solution is quasi-optimal in
the gradient seminorm, and that its error in `L²(Ω)` is controlled by duality:

* for a uniformly elliptic principal part with no drift and a bounded nonnegative mass coefficient,
  the Galerkin problem has exactly one solution in every finite-dimensional `V_h`, on any open
  set `Ω` in dimension at least one. Injectivity is the whole argument: a `u_h ∈ V_h` with
  `a(u_h, v) = 0` for all `v ∈ V_h` has `λ ‖∇u_h‖² ≤ a(u_h, u_h) = 0`, and an element of `H¹₀(Ω)`
  with zero gradient vanishes (`TauCeti.W1p0.eq_zero_of_gradient_eq_zero`). No Poincaré inequality,
  and hence no boundedness of `Ω`, is needed;
* **Céa's lemma**: for `-div(a ∇u) = f`, the error satisfies
  `‖∇(u - u_h)‖ ≤ (Λ / λ) ‖∇(u - v)‖` for every `v ∈ V_h`, where `λ` and `Λ` are the
  ellipticity and boundedness constants of `a`. The form is coercive with constant `λ` and bounded
  by `Λ` in the gradient seminorm, and the error is `a`-orthogonal to `V_h`;
* **the Aubin–Nitsche duality estimate**: for `-div(a ∇u) = f` with `a` bounded by `Λ`, the error
  in `L²(Ω)` is bounded by the error in the gradient seminorm times how well `V_h` approximates
  the solutions of the adjoint problem `-div(aᵀ ∇z) = g`. If for every `g ∈ L²(Ω)` such a
  solution `z` is within `δ ‖g‖` of `V_h` in the gradient seminorm, then
  `‖u - u_h‖_{L²} ≤ Λ δ ‖∇(u - u_h)‖`. Under `H²` regularity of the adjoint problem with constant
  `C_reg`, an approximation bound `ε |w|_{H²}` for the elements of `H²(Ω)` whose first-order part
  lies in `H¹₀(Ω)` gives `δ = ε C_reg`. For Lagrange finite elements on shape-regular meshes `ε`
  is of the order of the mesh size `h` (Brenner–Scott, Section 4.8), which is how the `L²` error
  gains a power of `h` over the energy error.

It also defines the Dirichlet form `∫_Ω ∇u · ∇v` on `H¹₀(Ω)`, the energy form of `-Δ`, and proves
that it is symmetric and, in dimension at least one, positive definite.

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
* `TauCeti.IsGalerkinSolution.energyFormH1_coe_sub_eq_zero`: Galerkin orthogonality of the error
  `u - u_h` as an element of `H¹₀(Ω)`.
* `TauCeti.PDE.IsWeakSolutionDirichlet.norm_value_sq_le_of_energyFormH1_eq_zero`: the duality
  step, `‖e‖²_{L²} ≤ Λ ‖∇e‖ ‖∇(z - w)‖` for a solution `z` of the adjoint problem with data `e`
  and every `w` with `a(e, w) = 0`.
* `TauCeti.IsGalerkinSolution.norm_value_sub_sq_le`: the duality bound behind the Aubin–Nitsche
  estimate, `‖u - u_h‖²_{L²} ≤ Λ ‖∇(u - u_h)‖ ‖∇(z - w)‖` for a solution `z` of the adjoint problem
  with data `u - u_h` and every `w ∈ V_h`.
* `TauCeti.norm_value_le_of_dualApproximation`: the Aubin–Nitsche estimate `‖e‖_{L²} ≤ Λ δ ‖∇e‖`
  for every `e ∈ H¹₀(Ω)` with `a(e, w) = 0` for `w ∈ V_h`.
* `TauCeti.IsGalerkinSolution.norm_value_sub_le_of_dualApproximation`: the Aubin–Nitsche estimate
  `‖u - u_h‖_{L²} ≤ Λ δ ‖∇(u - u_h)‖`.
* `TauCeti.HasAdjointH2Regularity`: `H²` regularity of the adjoint Dirichlet problem, with
  `TauCeti.hasAdjointH2Regularity_iff` and monotonicity in the constant
  (`TauCeti.HasAdjointH2Regularity.mono`).
* `TauCeti.HasAdjointH2Regularity.norm_value_le`: the estimate for such an `e` under `H²`
  regularity of the adjoint problem.
* `TauCeti.IsGalerkinSolution.norm_value_sub_le_of_hasAdjointH2Regularity`: the Aubin–Nitsche
  estimate under `H²` regularity of the adjoint problem.
* `TauCeti.dirichletFormH1L0 Ω`: the Dirichlet form on `H¹₀(Ω)`.
* `TauCeti.dirichletFormH1L0_apply`: the Dirichlet form is the energy form with coefficient matrix
  `1` and no lower-order terms.
* `TauCeti.dirichletFormH1L0_apply_eq_inner`: `a(u, v) = ⟪∇u, ∇v⟫`; hence `a` is symmetric
  (`TauCeti.dirichletFormH1L0_comm`, `TauCeti.isSymm_dirichletFormH1L0`), `a(u, u) = ‖∇u‖²`
  (`TauCeti.dirichletFormH1L0_self`) and `|a(u, v)| ≤ ‖∇u‖ ‖∇v‖`
  (`TauCeti.abs_dirichletFormH1L0_le`).
* `TauCeti.dirichletFormH1L0_self_nonneg`, `TauCeti.dirichletFormH1L0_self_eq_zero_iff`,
  `TauCeti.dirichletFormH1L0_self_pos`: `a(u, u) ≥ 0`, with equality only for `u = 0` when `d ≥ 1`;
  under `H²` regularity this holds in every dimension
  (`TauCeti.dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Lemma 26.3, Theorem 32.2, and Lemma 32.11 with the smoothing property
  (32.18) for the duality estimate.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008: (2.8.1), and (5.4.7)–(5.4.8) for the duality estimate.
* J. Céa, *Approximation variationnelle des problèmes aux limites*, Ann. Inst. Fourier 14 (1964),
  345–444.
* J.-P. Aubin, *Behavior of the error of the approximate solutions of boundary value problems
  for linear elliptic operators by Galerkin's and finite difference methods*, Ann. Scuola Norm.
  Sup. Pisa (3) 21 (1967), 599–637.
* J. Nitsche, *Ein Kriterium für die Quasi-Optimalität des Ritzschen Verfahrens*, Numer. Math. 11
  (1968), 346–348.
* Prior formalization of the abstract duality argument:
  [lean-NASC](https://github.com/bjbraams/lean-NASC), commit `8efdbf7`, `NASC/Galerkin.lean`,
  `NASC.norm_weak_galerkinError_le_of_dualApproximation`; in Tau Ceti it is
  `ContinuousLinearMap.norm_le_of_dualApproximation`. The proofs here were written independently
  from the textbook arguments above.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace PDE
open scoped Matrix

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

section Duality

variable {Lam delta : ℝ}

/-- **The duality step for an energy-orthogonal error.** Let the principal coefficient `a` satisfy
`|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` on `Ω`, let `e ∈ H¹₀(Ω)`, and let `z ∈ H¹₀(Ω)` be a weak solution of the
adjoint problem `-div(aᵀ ∇z) = e`. Then for every `w ∈ H¹₀(Ω)` with `a(e, w) = 0`,

`‖e‖²_{L²} ≤ Λ ‖∇e‖ ‖∇(z - w)‖`.

Here `e` is the error of a Galerkin method, and `a(e, w) = 0` for `w` in the trial space. -/
theorem PDE.IsWeakSolutionDirichlet.norm_value_sq_le_of_energyFormH1_eq_zero (hLam : 0 ≤ Lam)
    (hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    {e z w : W1p0 mu Omega 2}
    (hz : IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 (W1p.value (e : W1p mu Omega 2)) z)
    (hw : energyFormH1 a 0 0 (e : W1p mu Omega 2) (w : W1p mu Omega 2) = 0) :
    ‖W1p.value (e : W1p mu Omega 2)‖ ^ 2 ≤
      Lam * (‖W1p.gradient (e : W1p mu Omega 2)‖ *
        ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖) := by
  -- Testing the adjoint problem with `e` gives `‖e‖² = a(e, z)`.
  have hez := hz.energyFormH1_eq_dirichletForcing e
  rw [dirichletForcing_apply, real_inner_self_eq_norm_sq,
    energyFormH1_zero_drift_transpose_apply] at hez
  -- Orthogonality `a(e, w) = 0` turns this into `‖e‖² = a(e, z - w)`.
  rw [← hez, ← sub_zero (energyFormH1 a 0 0 _ _), ← hw, ← energyFormH1_sub_right hcoeff]
  exact (le_abs_self _).trans (abs_energyFormH1_zero_zero_le_of_bounds hLam
    (ae_restrict_of_forall_mem Omega.isOpen.measurableSet ha_bound) _ _)

/-- **Galerkin orthogonality of the error in `H¹₀(Ω)`.** Let the principal coefficient `a` be
measurable on `Ω` with `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` there, let `u ∈ H¹₀(Ω)` be a weak solution of
`-div(a ∇u) = f` and `u_h` a Galerkin solution in a subspace `V_h`. Then the error `u - u_h`, as
an element of `H¹₀(Ω)`, satisfies `a(u - u_h, w) = 0` for every `w ∈ V_h`. -/
theorem IsGalerkinSolution.energyFormH1_coe_sub_eq_zero
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh) :
    ∀ w ∈ Vh, energyFormH1 a 0 0 ((u - uh : W1p0 mu Omega 2) : W1p mu Omega 2)
      (w : W1p mu Omega 2) = 0 := fun _ hw ↦ by
  rw [Submodule.coe_sub]
  exact huh.energyFormH1_sub_eq_zero (memLp_energyIntegrand_zero_zero_of_abs_le ha ha_bound) hu hw

/-- **The duality bound behind the Aubin–Nitsche estimate.** Let the principal coefficient `a` be
measurable on `Ω` with `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` there, let `u ∈ H¹₀(Ω)` be a weak solution of
`-div(a ∇u) = f` and `u_h` a Galerkin solution in a subspace `V_h`. Let `z ∈ H¹₀(Ω)` be a weak
solution of the adjoint problem `-div(aᵀ ∇z) = u - u_h`. Then for every `w ∈ V_h`,

`‖u - u_h‖²_{L²} ≤ Λ ‖∇(u - u_h)‖ ‖∇(z - w)‖`.

Neither ellipticity nor symmetry of `a` nor finite dimension of `V_h` is assumed. -/
theorem IsGalerkinSolution.norm_value_sub_sq_le (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh)
    {z : W1p0 mu Omega 2}
    (hz : IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0
      (W1p.value ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))) z)
    {w : W1p0 mu Omega 2} (hw : w ∈ Vh) :
    ‖W1p.value ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ^ 2 ≤
      Lam * (‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ *
        ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖) := by
  rw [← Submodule.coe_sub _ u uh] at hz ⊢
  exact hz.norm_value_sq_le_of_energyFormH1_eq_zero hLam
    (memLp_energyIntegrand_zero_zero_of_abs_le ha ha_bound) ha_bound
    (huh.energyFormH1_coe_sub_eq_zero ha ha_bound hu w hw)

/-- **The Aubin–Nitsche estimate for an energy-orthogonal error.** Let the principal coefficient
`a` satisfy `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` on `Ω`, and let `e ∈ H¹₀(Ω)` satisfy `a(e, w) = 0` for every
`w` in a subspace `V_h`. Suppose that the adjoint problem `-div(aᵀ ∇z) = e` has a weak solution
`z ∈ H¹₀(Ω)` and some `w ∈ V_h` with `‖∇(z - w)‖ ≤ δ ‖e‖`. Then

`‖e‖_{L²} ≤ Λ δ ‖∇e‖`.

This is the duality argument of `ContinuousLinearMap.norm_le_of_dualApproximation` with the
error measured in the gradient seminorm, in which the energy form is bounded by `Λ`. -/
theorem norm_value_le_of_dualApproximation (hLam : 0 ≤ Lam)
    (hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    {e : W1p0 mu Omega 2}
    (he : ∀ w ∈ Vh, energyFormH1 a 0 0 (e : W1p mu Omega 2) (w : W1p mu Omega 2) = 0)
    (hdual : ∃ z : W1p0 mu Omega 2,
      IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 (W1p.value (e : W1p mu Omega 2)) z ∧
        ∃ w ∈ Vh, ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖ ≤
          delta * ‖W1p.value (e : W1p mu Omega 2)‖) :
    ‖W1p.value (e : W1p mu Omega 2)‖ ≤ Lam * delta * ‖W1p.gradient (e : W1p mu Omega 2)‖ := by
  obtain ⟨z, hz, w, hw, hzw⟩ := hdual
  have hsq := hz.norm_value_sq_le_of_energyFormH1_eq_zero hLam hcoeff ha_bound (he w hw)
  rcases (norm_nonneg (W1p.value (e : W1p mu Omega 2))).eq_or_lt with h0 | hpos
  · -- `‖e‖_{L²} = 0` forces `e = 0`, since a Sobolev function is determined by its value.
    have he0 : (e : W1p mu Omega 2) = 0 :=
      W1p.ext_value (by rw [map_zero]; exact norm_eq_zero.1 h0.symm)
    simp only [he0, map_zero, norm_zero, mul_zero, le_refl]
  · -- `‖e‖² ≤ Λ ‖∇e‖ δ ‖e‖` with `‖e‖ > 0`.
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← sq]
    refine hsq.trans ?_
    calc Lam * (‖W1p.gradient (e : W1p mu Omega 2)‖ *
          ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖)
        ≤ Lam * (‖W1p.gradient (e : W1p mu Omega 2)‖ *
          (delta * ‖W1p.value (e : W1p mu Omega 2)‖)) := by gcongr
      _ = _ := by ring

/-- **The Aubin–Nitsche estimate for the Dirichlet problem.** Let the principal coefficient `a`
be measurable on `Ω` with `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` there, let `u ∈ H¹₀(Ω)` be a weak solution of
`-div(a ∇u) = f` and `u_h` a Galerkin solution in a subspace `V_h`. Suppose that for every
`g ∈ L²(Ω)` the adjoint problem `-div(aᵀ ∇z) = g` has a weak solution
`z ∈ H¹₀(Ω)` and some `w ∈ V_h` with `‖∇(z - w)‖ ≤ δ ‖g‖`. Then

`‖u - u_h‖_{L²} ≤ Λ δ ‖∇(u - u_h)‖`.

This is `TauCeti.norm_value_le_of_dualApproximation` for the error `u - u_h`, which is orthogonal to
`V_h` in the energy form.
Brenner–Scott (5.4.8); Ern–Guermond II, Lemma 32.11. -/
theorem IsGalerkinSolution.norm_value_sub_le_of_dualApproximation (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh)
    (hdual : ∀ g : Lp ℝ 2 (mu.restrict Omega), ∃ z : W1p0 mu Omega 2,
      IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 g z ∧
        ∃ w ∈ Vh, ‖W1p.gradient ((z : W1p mu Omega 2) - (w : W1p mu Omega 2))‖ ≤ delta * ‖g‖) :
    ‖W1p.value ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ≤
      Lam * delta * ‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ := by
  rw [← Submodule.coe_sub _ u uh]
  exact norm_value_le_of_dualApproximation hLam
    (memLp_energyIntegrand_zero_zero_of_abs_le ha ha_bound) ha_bound
    (huh.energyFormH1_coe_sub_eq_zero ha ha_bound hu) (hdual _)

variable (mu Omega a) in
/-- **`H²` regularity of the adjoint Dirichlet problem** with constant `C_reg`: for every
`g ∈ L²(Ω)` the adjoint problem `-div(aᵀ ∇z) = g` has a weak solution `z ∈ H¹₀(Ω)` that is the
first-order part of some `w ∈ H²(Ω)` with `|w|_{H²(Ω)} ≤ C_reg ‖g‖_{L²(Ω)}`, where `|·|_{H²(Ω)}`
is the `L²` norm of the second weak derivative. For uniformly elliptic `a` with Lipschitz
coefficients on a convex bounded domain this is a theorem of elliptic regularity, not proved in
Tau Ceti; for the Laplacian it fails on nonconvex polygons such as the L-shaped domain. The
Galerkin error analysis takes it as a hypothesis
(`TauCeti.IsGalerkinSolution.norm_value_sub_le_of_hasAdjointH2Regularity`). -/
def HasAdjointH2Regularity (Creg : ℝ) : Prop :=
  ∀ g : Lp ℝ 2 (mu.restrict Omega), ∃ z : W1p0 mu Omega 2,
    IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 g z ∧
      ∃ w : Wkp mu Omega 2 2, Wkp.firstOrder 1 w = (z : W1p mu Omega 2) ∧
        Wkp.seminorm 2 2 le_rfl w ≤ Creg * ‖g‖

/-- `H²` regularity of the adjoint Dirichlet problem, written out. -/
theorem hasAdjointH2Regularity_iff {Creg : ℝ} :
    HasAdjointH2Regularity mu Omega a Creg ↔
      ∀ g : Lp ℝ 2 (mu.restrict Omega), ∃ z : W1p0 mu Omega 2,
        IsWeakSolutionDirichlet (fun x => (a x)ᵀ) 0 0 g z ∧
          ∃ w : Wkp mu Omega 2 2, Wkp.firstOrder 1 w = (z : W1p mu Omega 2) ∧
            Wkp.seminorm 2 2 le_rfl w ≤ Creg * ‖g‖ :=
  Iff.rfl

/-- `H²` regularity of the adjoint problem with constant `C_reg` holds with every larger
constant. -/
theorem HasAdjointH2Regularity.mono {Creg Creg' : ℝ} (h : HasAdjointH2Regularity mu Omega a Creg)
    (hle : Creg ≤ Creg') : HasAdjointH2Regularity mu Omega a Creg' :=
  hasAdjointH2Regularity_iff.2 fun g => by
    obtain ⟨z, hz, w, hwz, hw⟩ := hasAdjointH2Regularity_iff.1 h g
    exact ⟨z, hz, w, hwz, hw.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg g))⟩

/-- **The Aubin–Nitsche estimate for an energy-orthogonal error under `H²` regularity of the adjoint
problem.** Let the principal coefficient `a` satisfy `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` on `Ω`, let the
adjoint problem have `H²` regularity with constant `C_reg`, and let `e ∈ H¹₀(Ω)` satisfy
`a(e, w) = 0` for every `w` in a subspace `V_h`. Suppose that `ε ≥ 0` and that for every
`w ∈ H²(Ω)` whose first-order part `z` lies in `H¹₀(Ω)` some `v ∈ V_h` has
`‖∇(z - v)‖ ≤ ε |w|_{H²(Ω)}`. Then `‖e‖_{L²} ≤ Λ ε C_reg ‖∇e‖`. -/
theorem HasAdjointH2Regularity.norm_value_le {Creg eps : ℝ}
    (hreg : HasAdjointH2Regularity mu Omega a Creg) (hLam : 0 ≤ Lam)
    (hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    {e : W1p0 mu Omega 2}
    (he : ∀ w ∈ Vh, energyFormH1 a 0 0 (e : W1p mu Omega 2) (w : W1p mu Omega 2) = 0)
    (heps : 0 ≤ eps)
    (happrox : ∀ (w : Wkp mu Omega 2 2) (z : W1p0 mu Omega 2),
      Wkp.firstOrder 1 w = (z : W1p mu Omega 2) →
        ∃ v ∈ Vh, ‖W1p.gradient ((z : W1p mu Omega 2) - (v : W1p mu Omega 2))‖ ≤
          eps * Wkp.seminorm 2 2 le_rfl w) :
    ‖W1p.value (e : W1p mu Omega 2)‖ ≤
      Lam * (eps * Creg) * ‖W1p.gradient (e : W1p mu Omega 2)‖ := by
  refine norm_value_le_of_dualApproximation hLam hcoeff ha_bound he ?_
  obtain ⟨z, hz, w, hwz, hw⟩ := hasAdjointH2Regularity_iff.1 hreg (W1p.value (e : W1p mu Omega 2))
  obtain ⟨v, hv, hzv⟩ := happrox w z hwz
  refine ⟨z, hz, v, hv, hzv.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hw heps

/-- **The Aubin–Nitsche estimate under `H²` regularity of the adjoint problem.** Let the principal
coefficient `a` be measurable on `Ω` with `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` there, and let the adjoint
problem have `H²` regularity with constant `C_reg`. Let `u ∈ H¹₀(Ω)` be a weak solution of
`-div(a ∇u) = f` and `u_h` a Galerkin solution in a subspace `V_h`. Suppose that `ε ≥ 0` and that
for every `w ∈ H²(Ω)` whose first-order part `z` lies in `H¹₀(Ω)` some `v ∈ V_h` has
`‖∇(z - v)‖ ≤ ε |w|_{H²(Ω)}`. Then

`‖u - u_h‖_{L²} ≤ Λ ε C_reg ‖∇(u - u_h)‖`.

Brenner–Scott (5.4.7)–(5.4.8); Ern–Guermond II, Lemma 32.11 with (32.18). -/
theorem IsGalerkinSolution.norm_value_sub_le_of_hasAdjointH2Regularity (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (a x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    (hu : IsWeakSolutionDirichlet a 0 0 f u) (huh : IsGalerkinSolution a 0 0 f Vh uh)
    {Creg eps : ℝ} (heps : 0 ≤ eps)
    (hreg : HasAdjointH2Regularity mu Omega a Creg)
    (happrox : ∀ (w : Wkp mu Omega 2 2) (z : W1p0 mu Omega 2),
      Wkp.firstOrder 1 w = (z : W1p mu Omega 2) →
        ∃ v ∈ Vh, ‖W1p.gradient ((z : W1p mu Omega 2) - (v : W1p mu Omega 2))‖ ≤
          eps * Wkp.seminorm 2 2 le_rfl w) :
    ‖W1p.value ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ≤
      Lam * (eps * Creg) * ‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ := by
  rw [← Submodule.coe_sub _ u uh]
  exact hreg.norm_value_le hLam (memLp_energyIntegrand_zero_zero_of_abs_le ha ha_bound) ha_bound
    (huh.energyFormH1_coe_sub_eq_zero ha ha_bound hu) heps happrox

end Duality

end Domain

section DirichletForm

open scoped InnerProductSpace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

variable (Ω) in
/-- The **Dirichlet form** `a(u, v) = ∫_Ω ∇u · ∇v` on `H¹₀(Ω)`: the energy form with coefficient
matrix `1` and no lower-order terms, the weak form of `-Δ`. -/
noncomputable def dirichletFormH1L0 :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  energyFormH1L0 (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (b := 0) (c := 0)
    (memLp_top_const (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ)))

/-- The Dirichlet form is the energy form on `H¹₀(Ω)` with coefficient matrix `1`. -/
theorem dirichletFormH1L0_def :
    dirichletFormH1L0 Ω = energyFormH1L0 (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (b := 0)
      (c := 0) (memLp_top_const (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ))) :=
  (rfl)

/-- The Dirichlet form is the energy form of `-Δ` on the underlying Sobolev functions. -/
theorem dirichletFormH1L0_apply (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v = energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (u : W1p volume Ω 2) (v : W1p volume Ω 2) :=
  energyFormH1L0_apply _ u v

/-- The Dirichlet form is the `L²` inner product of the gradients: `a(u, v) = ⟪∇u, ∇v⟫`. -/
theorem dirichletFormH1L0_apply_eq_inner (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
  rw [dirichletFormH1L0_apply, energyFormH1_one_zero_zero_eq_inner]

/-- The Dirichlet form is symmetric. -/
theorem dirichletFormH1L0_comm (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v = dirichletFormH1L0 Ω v u := by
  rw [dirichletFormH1L0_apply, dirichletFormH1L0_apply, energyFormH1_one_zero_zero_comm]

/-- The Dirichlet form, as an algebraic bilinear form, is symmetric. -/
theorem isSymm_dirichletFormH1L0 :
    LinearMap.BilinForm.IsSymm (dirichletFormH1L0 Ω).toLinearMap₁₂ :=
  ⟨fun u v ↦ dirichletFormH1L0_comm u v⟩

/-- The Dirichlet form is bounded by the gradients: `|a(u, v)| ≤ ‖∇u‖ ‖∇v‖`. -/
theorem abs_dirichletFormH1L0_le (u v : W1p0 volume Ω 2) :
    |dirichletFormH1L0 Ω u v| ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ * ‖W1p.gradient (v : W1p volume Ω 2)‖ := by
  rw [dirichletFormH1L0_apply_eq_inner]
  exact abs_real_inner_le_norm _ _

/-- The Dirichlet form of `u` with itself is the squared `L²` norm of the gradient of `u`. -/
@[simp]
theorem dirichletFormH1L0_self (u : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u u = ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  rw [dirichletFormH1L0_apply_eq_inner, real_inner_self_eq_norm_sq]

/-- The Dirichlet form is nonnegative on the diagonal: `0 ≤ a(u, u)`. -/
theorem dirichletFormH1L0_self_nonneg (u : W1p0 volume Ω 2) : 0 ≤ dirichletFormH1L0 Ω u u := by
  rw [dirichletFormH1L0_self]
  positivity

/-- **The Dirichlet form is positive definite** on `H¹₀(Ω)` in dimension at least one:
`a(u, u) = 0` only for `u = 0`, since an element of `H¹₀(Ω)` with zero gradient vanishes. -/
theorem dirichletFormH1L0_self_eq_zero_iff [NeZero d] (u : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ W1p0.eq_zero_of_gradient_eq_zero ENNReal.ofNat_ne_top ?_, fun h ↦ by simp [h]⟩
  rwa [dirichletFormH1L0_self, sq_eq_zero_iff, norm_eq_zero] at h

/-- Under `H²` regularity of the Dirichlet problem **the Dirichlet form is positive definite** on
`H¹₀(Ω)`, in every dimension. Regularity includes solvability for every right side, and the weak
equation with right side `u`, tested with `u`, reads `⟪∇z, ∇u⟫ = ‖u‖²`; so `∇u = 0` forces
`u = 0`. -/
theorem dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    (u : W1p0 volume Ω 2) : dirichletFormH1L0 Ω u u = 0 ↔ u = 0 := by
  refine ⟨fun hgrad ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨z, hz, -⟩ := hasAdjointH2Regularity_iff.1 hreg (W1p0.valueL u)
  simp only [Matrix.transpose_one] at hz
  have hzu := hz.inner_gradient_eq u
  rw [dirichletFormH1L0_self, sq_eq_zero_iff, norm_eq_zero] at hgrad
  rw [hgrad, inner_zero_right, W1p0.valueL_apply, eq_comm, inner_self_eq_zero] at hzu
  exact W1p0.valueL_injective (by rw [W1p0.valueL_apply, hzu, map_zero])

/-- The Dirichlet form is positive on the nonzero elements of `H¹₀(Ω)`, in dimension at least
one. -/
theorem dirichletFormH1L0_self_pos [NeZero d] {u : W1p0 volume Ω 2} (hu : u ≠ 0) :
    0 < dirichletFormH1L0 Ω u u :=
  (dirichletFormH1L0_self_nonneg u).lt_of_ne' ((dirichletFormH1L0_self_eq_zero_iff u).not.2 hu)

end DirichletForm

end TauCeti
