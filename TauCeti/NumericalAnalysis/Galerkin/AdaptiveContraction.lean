/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Garding

/-!
# Contraction of adaptive Galerkin methods

An adaptive Galerkin method for the Dirichlet problem `-div(a ∇u) = f` computes Galerkin solutions
`u_n` in nested subspaces `V_0 ⊆ V_1 ⊆ ⋯` of `H¹₀(Ω)`, choosing `V_{n+1}` from an estimator `η_n²`
of the squared error of `u_n`. For a symmetric coefficient `a` the energy error
`a(u - u_n, u - u_n)` never increases, but it may stagnate, and the estimator may increase. This
file proves that a suitable combination of the two, the *quasi-error*
`a(u - u_n, u - u_n) + γ η_n²`, is reduced by a fixed factor `ρ < 1` in every step, given two
properties of the estimator:

* *reliability*, `‖∇(u - u_n)‖² ≤ R η_n²`;
* *estimator reduction*, `η_{n+1}² ≤ q η_n² + C ‖∇(u_{n+1} - u_n)‖²` with `q < 1`.

The third ingredient is the Pythagoras identity
`a(u - u_n, u - u_n) = a(u - u_{n+1}, u - u_{n+1}) + a(u_{n+1} - u_n, u_{n+1} - u_n)`, which follows
from Galerkin orthogonality and the symmetry of `a`. The energy lost in a step therefore pays for
the last term of the estimator reduction, and reliability turns part of the reduction of the
estimator into a reduction of the energy error.

The constants `γ` and `ρ` depend only on the ellipticity constants of `a` and on `R`, `q` and `C`,
and not on the domain, the trial spaces or the data. The estimator enters only through its
squared value, a real number, which the statements below denote by `η`.

## Main results

* `TauCeti.exists_adaptive_error_contraction`: the contraction argument for real numbers.
* `TauCeti.IsGalerkinSolution.energyFormH1_sub_self_eq_add`: the Pythagoras identity in the energy.
* `TauCeti.exists_energyFormH1_sub_self_add_mul_le`: contraction of the quasi-error in one step.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto and K. G. Siebert, *Quasi-optimal convergence rate for
  an adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550;
  Theorem 5.1, p. 18 of Preprint 009/2007, Institut für Mathematik, Universität Augsburg.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Section 34.4, (34.25).
-/

public section

namespace TauCeti

open MeasureTheory Set TopologicalSpace PDE

/-- **The contraction argument for adaptive methods.** Let `e` and `e'` be the squared errors
before and after a step, `η` and `η'` the squared estimators, and `s` the squared distance of the
two approximations. Reliability `e ≤ R η`, orthogonality `e' + s ≤ e` and estimator reduction
`η' ≤ q η + C s` with `q < 1` give `e' + γ η' ≤ ρ (e + γ η)`, where `γ > 0` and `ρ ∈ (0, 1)` depend
only on `R`, `q` and `C`. -/
theorem exists_adaptive_error_contraction {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (R C : K) {q : K} (hq : q < 1) :
    ∃ γ > (0 : K), ∃ ρ ∈ Ioo (0 : K) 1, ∀ {e e' η η' s : K}, 0 ≤ η → 0 ≤ s →
      e ≤ R * η → e' + s ≤ e → η' ≤ q * η + C * s → e' + γ * η' ≤ ρ * (e + γ * η) := by
  -- Since `η` and `s` are nonnegative, the constants may be increased to nonnegative ones.
  wlog h : 0 ≤ R ∧ 0 ≤ C ∧ 0 ≤ q generalizing R C q
  · obtain ⟨γ, hγ, ρ, hρ, H⟩ := this (max R 0) (max C 0) (max_lt hq one_pos)
      ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
    refine ⟨γ, hγ, ρ, hρ, fun hη hs hrel horth hred => H hη hs (hrel.trans ?_) horth
      (hred.trans ?_)⟩ <;> gcongr <;> exact le_max_left _ _
  obtain ⟨hR, hC, hq0⟩ := h
  -- Take `γ = 1 / (1 + C)`, so that `γ C ≤ 1`, and `ρ = 1 - δ` with `δ (R + γ) = γ (1 - q) / 2`.
  obtain ⟨γ, hγ, hγC⟩ : ∃ γ > (0 : K), γ * C ≤ 1 :=
    ⟨1 / (1 + C), by positivity, by rw [one_div_mul_eq_div, div_le_one] <;> linarith⟩
  have hq1 : 0 < 1 - q := sub_pos.2 hq
  obtain ⟨δ, hδ, hδeq⟩ : ∃ δ > (0 : K), δ * (R + γ) = γ * (1 - q) / 2 :=
    ⟨γ * (1 - q) / 2 / (R + γ), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have hδ1 : δ < 1 := by nlinarith [mul_nonneg hγ.le hq0]
  refine ⟨γ, hγ, 1 - δ, ⟨by linarith, by linarith⟩, fun {e e' η η' s} hη hs hrel horth hred => ?_⟩
  have hred' : γ * η' ≤ γ * q * η + s := by
    linarith [mul_le_mul_of_nonneg_left hred hγ.le, mul_le_mul_of_nonneg_right hγC hs]
  have hbudget : δ * (e + γ * η) ≤ γ * (1 - q) / 2 * η := by
    rw [← hδeq]
    linarith [mul_le_mul_of_nonneg_left hrel hδ.le]
  linarith [mul_nonneg (mul_pos hγ hq1).le hη]

variable {ι : Type*} [Fintype ι]

/-- **The Pythagoras identity for Galerkin solutions in the energy.** Let the principal
coefficient `a` be symmetric almost everywhere on `Ω`, let `u ∈ H¹₀(Ω)` be the weak solution of
`-div(a ∇u) + c u = f` and `u_h` the Galerkin solution in `V_h`. Then for every `v ∈ V_h`,

`a(u - v, u - v) = a(u - u_h, u - u_h) + a(u_h - v, u_h - v)`.

The mass coefficient `c` may have any sign, and no ellipticity is assumed. -/
theorem IsGalerkinSolution.energyFormH1_sub_self_eq_add {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι → ℝ}
    {f : Lp ℝ 2 (mu.restrict Omega)} {Vh : Submodule ℝ (W1p0 mu Omega 2)}
    {u uh v : W1p0 mu Omega 2}
    (hcoeff : MemLp (fun x => energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) (c x)) ⊤ (mu.restrict Omega))
    (hsymm : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    (huh : IsGalerkinSolution a 0 c f Vh uh) (hu : IsWeakSolutionDirichlet a 0 c f u)
    (hv : v ∈ Vh) :
    energyFormH1 a 0 c ((u : W1p mu Omega 2) - (v : W1p mu Omega 2))
        ((u : W1p mu Omega 2) - (v : W1p mu Omega 2)) =
      energyFormH1 a 0 c ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))
          ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2)) +
        energyFormH1 a 0 c ((uh : W1p mu Omega 2) - (v : W1p mu Omega 2))
          ((uh : W1p mu Omega 2) - (v : W1p mu Omega 2)) := by
  have horth := huh.energyFormH1_sub_eq_zero hcoeff hu (Vh.sub_mem huh.mem hv)
  rw [Submodule.coe_sub] at horth
  have horth' := (energyFormH1_comm_of_isSymm_ae hsymm _ _).trans horth
  rw [← sub_add_sub_cancel (u : W1p mu Omega 2) (uh : W1p mu Omega 2) (v : W1p mu Omega 2),
    energyFormH1_add_left hcoeff, energyFormH1_add_right hcoeff, energyFormH1_add_right hcoeff,
    horth, horth', add_zero, zero_add]

variable [DecidableEq ι]

/-- **Contraction of the quasi-error in one step of an adaptive Galerkin method.** Let `a` be
measurable, symmetric almost everywhere and uniformly elliptic on `Ω` with constants `λ` and `Λ`,
let `u ∈ H¹₀(Ω)` be the weak solution of `-div(a ∇u) = f`, let `u_h'` be the Galerkin solution in
`V_h'`, and let `u_h ∈ V_h'`, for example the Galerkin solution in a smaller space. Suppose that
the squared estimators `η` of `u_h` and `η'` of `u_h'` satisfy

`‖∇(u - u_h)‖² ≤ R η` and `η' ≤ q η + C ‖∇(u_h' - u_h)‖²`, with `q < 1`.

Then `a(u - u_h', u - u_h') + γ η' ≤ ρ (a(u - u_h, u - u_h) + γ η)`, where `γ > 0` and
`ρ ∈ (0, 1)` depend only on `λ`, `Λ`, `R`, `q` and `C`. -/
theorem exists_energyFormH1_sub_self_add_mul_le (lam Lam R C : ℝ) {q : ℝ} (hq : q < 1) :
    ∃ γ > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ {mu : Measure (EuclideanSpace ℝ ι)}
      [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : Lp ℝ 2 (mu.restrict Omega)}
      {Vh' : Submodule ℝ (W1p0 mu Omega 2)} {u uh uh' : W1p0 mu Omega 2} {η η' : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm) →
      IsWeakSolutionDirichlet a 0 0 f u → uh ∈ Vh' → IsGalerkinSolution a 0 0 f Vh' uh' →
      0 ≤ η →
      ‖W1p.gradient ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ^ 2 ≤ R * η →
      η' ≤ q * η + C * ‖W1p.gradient ((uh' : W1p mu Omega 2) - (uh : W1p mu Omega 2))‖ ^ 2 →
      energyFormH1 a 0 0 ((u : W1p mu Omega 2) - (uh' : W1p mu Omega 2))
          ((u : W1p mu Omega 2) - (uh' : W1p mu Omega 2)) + γ * η' ≤
        ρ * (energyFormH1 a 0 0 ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2))
          ((u : W1p mu Omega 2) - (uh : W1p mu Omega 2)) + γ * η) := by
  obtain ⟨γ, hγ, ρ, hρ, H⟩ := exists_adaptive_error_contraction (Lam * R) (max C 0 / lam) hq
  refine ⟨γ, hγ, ρ, hρ, fun {mu _ Omega a f Vh' u uh uh' η η'} h ha hsymm hu huh huh' hη hrel
    hred => ?_⟩
  -- Coercivity in the gradient seminorm: `λ ‖∇w‖² ≤ a(w, w)`.
  have hcoer (w : W1p mu Omega 2) : lam * ‖W1p.gradient w‖ ^ 2 ≤ energyFormH1 a 0 0 w w :=
    h.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) ha
      aestronglyMeasurable_const (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => le_rfl) w
  have hpyth := huh'.energyFormH1_sub_self_eq_add (h.memLp_energyIntegrand_zero_zero ha) hsymm hu
    huh
  refine H hη ((mul_nonneg h.pos.le (sq_nonneg _)).trans (hcoer (uh' - uh))) ?_ hpyth.ge
    (hred.trans (add_le_add le_rfl ?_))
  · -- Reliability in the energy: `a(e, e) ≤ Λ ‖∇e‖² ≤ Λ R η`.
    have hbound := ae_restrict_of_forall_mem (μ := mu) Omega.isOpen.measurableSet
      fun _ hx => h.upper_bound hx
    refine ((le_abs_self _).trans
      (abs_energyFormH1_zero_zero_le_of_bounds h.upper_nonneg hbound _ _)).trans ?_
    rw [← sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hrel h.upper_nonneg
  · -- The distance of the two solutions in the energy: `C ‖∇s‖² ≤ (C / λ) a(s, s)`.
    rw [div_mul_eq_mul_div, le_div_iff₀ h.pos, mul_assoc, mul_comm _ lam]
    gcongr
    · exact mul_nonneg h.pos.le (sq_nonneg _)
    · exact le_max_left _ _
    · exact hcoer _

end TauCeti
