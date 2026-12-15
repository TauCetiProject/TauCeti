/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Lifting
import TauCeti.Analysis.Variational.QuadraticEnergy

/-!
# Dirichlet's principle for the Dirichlet problem with boundary data

Let `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` be a divergence-form operator on an open set
`Ω ⊆ ℝⁿ` with energy form `B` (`TauCeti.PDE.energyFormH1`). For a boundary lifting `g ∈ H¹(Ω)`
and a forcing `ℓ ∈ H⁻¹(Ω) = (H¹₀(Ω))*`, the weak Dirichlet problem asks for `u ∈ H¹(Ω)` with
`u - g ∈ H¹₀(Ω)` and `B(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`; for a coercive form its solution is
`TauCeti.PDE.dirichletSolutionWithLiftingL`.

When `B` is symmetric and nonnegative on `H¹₀(Ω)` the problem is variational: writing
`u = g + w` with `w ∈ H¹₀(Ω)`, the weak solutions are exactly the minimizers over the affine
space `g + H¹₀(Ω)` (unique when `B` is moreover coercive) of the energy

`J(w) = B(g + w, g + w) / 2 - ℓ w`.

The forcing is evaluated on `u - g = w`, the part of `u` on which an element of `H⁻¹(Ω)` is
defined. When `ℓ` is the restriction of a functional on all of `H¹(Ω)`, such as
`v ↦ ∫_Ω f v` for `f ∈ L²(Ω)`, the energy differs from `B(u, u) / 2 - ℓ u` by the constant `ℓ g`,
so both have the same minimizers on `g + H¹₀(Ω)`. No boundedness or boundary regularity of `Ω`
is needed.

## Main declarations

All names below are relative to `TauCeti.PDE`.

* `isMinOn_w1p0_iff_forall_energyFormH1_eq`: for a symmetric form nonnegative on `H¹₀(Ω)`, the
  minimizers of `J` on `H¹₀(Ω)` are exactly the `w₀` for which `g + w₀` is a weak solution.
* `isMinOn_iff_dirichletSolutionWithLiftingL_eq` and `existsUnique_w1p0_isMinOn_energyFormH1`: for
  a symmetric coercive form, `J` has exactly one minimizer `w₀`, and `g + w₀` is the solution
  `dirichletSolutionWithLiftingL (g, ℓ)`.
* `UniformlyEllipticOn.existsUnique_w1p0_isMinOn_energyFormH1_of_measure_ne_top`: the same for a
  uniformly elliptic, almost everywhere symmetric principal coefficient, no drift and a bounded
  mass coefficient `c ≥ 0`, on a domain of finite measure, with the forcing `v ↦ ∫_Ω f v`.
* `isMinOn_w1p0_norm_gradient_sq_iff_forall_inner_gradient_eq` and
  `existsUnique_w1p0_isMinOn_norm_gradient_sq_of_measure_ne_top`: the classical Dirichlet principle
  for `-Δu = f` in `Ω`, `u = g` on `∂Ω`, whose energy is `‖∇(g + w)‖²_{L²} / 2 - ∫_Ω f w`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.2.5, Theorem 17 (Dirichlet's
  principle) and §6.2.1–§6.2.2 (the lifting of the boundary data).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §8.2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}
  (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))

include hcoeff in
/-- **Dirichlet's principle for the Dirichlet problem.** Let the energy form be symmetric on
`H¹(Ω)` and nonnegative on `H¹₀(Ω)`. For a boundary lifting `g ∈ H¹(Ω)` and a forcing
`ℓ ∈ H⁻¹(Ω)`, the energy `J(w) = B(g + w, g + w) / 2 - ℓ w` has a minimum on `H¹₀(Ω)` at `w₀`
exactly when `u = g + w₀` is a weak solution: `B(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`.

The functions `g + w` run over the affine space `g + H¹₀(Ω)` of functions with boundary values
`g`. With no drift and an almost everywhere symmetric principal coefficient the symmetry
hypothesis is `TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`. -/
theorem isMinOn_w1p0_iff_forall_energyFormH1_eq
    (hsymm : ∀ u v : W1p mu Omega 2, energyFormH1 a b c u v = energyFormH1 a b c v u)
    (hnonneg : ∀ w : W1p0 mu Omega 2,
      0 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) (w₀ : W1p0 mu Omega 2) :
    IsMinOn (fun w : W1p0 mu Omega 2 ↦
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
      univ w₀ ↔
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c (g + (w₀ : W1p mu Omega 2)) (v : W1p mu Omega 2) = ℓ v := by
  simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using
    (energyFormH1L hcoeff).isMinOn_iff_forall_apply_eq
      (w1p0Submodule mu Omega 2).toSubmodule.subtypeL
      (fun u v ↦ by simpa only [energyFormH1L_apply] using hsymm u v)
      (fun w ↦ by simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using hnonneg w)
      g ℓ w₀

/-- **The classical Dirichlet principle.** For a boundary lifting `g ∈ H¹(Ω)` and `f ∈ L²(Ω)`,
`w₀ ∈ H¹₀(Ω)` minimizes the Dirichlet energy

`J(w) = ‖∇(g + w)‖²_{L²(Ω)} / 2 - ∫_Ω f w`

on `H¹₀(Ω)` exactly when `u = g + w₀` is a weak solution of `-Δu = f` in `Ω`, `u = g` on `∂Ω`:
`∫_Ω ∇u · ∇v = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`. No boundedness of `Ω` is needed. -/
theorem isMinOn_w1p0_norm_gradient_sq_iff_forall_inner_gradient_eq (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega)) (w₀ : W1p0 mu Omega 2) :
    IsMinOn (fun w : W1p0 mu Omega 2 ↦
        ‖W1p.gradient (g + (w : W1p mu Omega 2))‖ ^ 2 / 2 -
          ⟪f, W1p.value (w : W1p mu Omega 2)⟫_ℝ) univ w₀ ↔
      ∀ v : W1p0 mu Omega 2,
        ⟪W1p.gradient (g + (w₀ : W1p mu Omega 2)), W1p.gradient (v : W1p mu Omega 2)⟫_ℝ =
          ⟪f, W1p.value (v : W1p mu Omega 2)⟫_ℝ := by
  classical
  simpa only [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    dirichletForcing_apply] using
    isMinOn_w1p0_iff_forall_energyFormH1_eq (memLp_energyIntegrand_const_zero_zero 1)
      energyFormH1_one_zero_zero_comm
      (fun w ↦ by rw [energyFormH1_one_zero_zero_eq_inner]; exact real_inner_self_nonneg)
      g (dirichletForcing f) w₀

variable (hcoercive : IsCoercive (energyFormH1L0 hcoeff))

/-- **Dirichlet's principle for a coercive symmetric form.** If the energy form is symmetric on
`H¹(Ω)` and coercive on `H¹₀(Ω)`, then `w₀ ∈ H¹₀(Ω)` minimizes the energy
`J(w) = B(g + w, g + w) / 2 - ℓ w` exactly when `g + w₀` is the solution of the Dirichlet problem
with boundary lifting `g` and forcing `ℓ`. -/
theorem isMinOn_iff_dirichletSolutionWithLiftingL_eq
    (hsymm : ∀ u v : W1p mu Omega 2, energyFormH1 a b c u v = energyFormH1 a b c v u)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) (w₀ : W1p0 mu Omega 2) :
    IsMinOn (fun w : W1p0 mu Omega 2 ↦
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
      univ w₀ ↔
      dirichletSolutionWithLiftingL hcoeff hcoercive (g, ℓ) = g + (w₀ : W1p mu Omega 2) := by
  rw [isMinOn_w1p0_iff_forall_energyFormH1_eq hcoeff hsymm
      (fun w ↦ by simpa only [energyFormH1L0_apply] using hcoercive.apply_self_nonneg w),
    dirichletSolutionWithLiftingL_eq_iff, add_sub_cancel_left]
  exact (and_iff_right w₀.property).symm

include hcoercive in
/-- **The energy of the Dirichlet problem has exactly one minimizer.** If the energy form is
symmetric on `H¹(Ω)` and coercive on `H¹₀(Ω)`, then for every boundary lifting `g ∈ H¹(Ω)` and
every forcing `ℓ ∈ H⁻¹(Ω)` the energy `J(w) = B(g + w, g + w) / 2 - ℓ w` has exactly one
minimizer `w₀` on `H¹₀(Ω)`, and `g + w₀` is the solution of the Dirichlet problem
(`TauCeti.PDE.isMinOn_iff_dirichletSolutionWithLiftingL_eq`). -/
theorem existsUnique_w1p0_isMinOn_energyFormH1
    (hsymm : ∀ u v : W1p mu Omega 2, energyFormH1 a b c u v = energyFormH1 a b c v u)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! w₀ : W1p0 mu Omega 2, IsMinOn (fun w : W1p0 mu Omega 2 ↦
      energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
        univ w₀ := by
  simp only [isMinOn_iff_dirichletSolutionWithLiftingL_eq hcoeff hcoercive hsymm]
  exact ⟨⟨_, dirichletSolutionWithLiftingL_sub_mem hcoeff hcoercive g ℓ⟩,
    (add_sub_cancel g _).symm, fun w hw ↦ Subtype.ext (eq_sub_of_add_eq' hw.symm)⟩

/-! ### Domains of finite measure -/

/-- **Dirichlet's principle on a domain of finite measure.** Let `Ω` have finite measure, let
`a` be uniformly elliptic and symmetric almost everywhere, and let `c` be bounded and nonnegative,
with no drift. For every boundary lifting `g ∈ H¹(Ω)` and every `f ∈ L²(Ω)` the energy

`J(w) = (∫_Ω ⟨a ∇(g + w), ∇(g + w)⟩ + c (g + w)²) / 2 - ∫_Ω f w`

has exactly one minimizer `w₀` on `H¹₀(Ω)`, and `g + w₀` is the weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f` in `Ω`, `u = g` on `∂Ω`
(`TauCeti.PDE.isMinOn_w1p0_iff_forall_energyFormH1_eq`). -/
theorem UniformlyEllipticOn.existsUnique_w1p0_isMinOn_energyFormH1_of_measure_ne_top
    [DecidableEq ι] [Nonempty ι] {lam Lam gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) (hOmega : mu Omega ≠ ∞)
    (g : W1p mu Omega 2) (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! w₀ : W1p0 mu Omega 2, IsMinOn (fun w : W1p0 mu Omega 2 ↦
      energyFormH1 a 0 c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 -
        ⟪f, W1p.value (w : W1p mu Omega 2)⟫_ℝ) univ w₀ := by
  have hcoeff := h.memLp_energyIntegrand_zero_drift ha hc hc_bound
  simpa only [dirichletForcing_apply] using existsUnique_w1p0_isMinOn_energyFormH1 hcoeff
    (h.isCoercive_energyFormH1L0_of_measure_ne_top ha hc (fun _ _ ↦ rfl) hc_bound hc_nonneg
      hOmega hcoeff)
    (energyFormH1_comm_of_isSymm_ae ha_symm) g (dirichletForcing f)

/-- **The Dirichlet energy has exactly one minimizer on a domain of finite measure.** For `Ω` of
finite measure, a boundary lifting `g ∈ H¹(Ω)` and `f ∈ L²(Ω)`, the energy
`J(w) = ‖∇(g + w)‖²_{L²(Ω)} / 2 - ∫_Ω f w` has exactly one minimizer `w₀` on `H¹₀(Ω)`, and
`g + w₀` is the weak solution of `-Δu = f` in `Ω`, `u = g` on `∂Ω`
(`TauCeti.PDE.isMinOn_w1p0_norm_gradient_sq_iff_forall_inner_gradient_eq`). -/
theorem existsUnique_w1p0_isMinOn_norm_gradient_sq_of_measure_ne_top
    [Nonempty ι] (hOmega : mu Omega ≠ ∞) (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! w₀ : W1p0 mu Omega 2, IsMinOn (fun w : W1p0 mu Omega 2 ↦
      ‖W1p.gradient (g + (w : W1p mu Omega 2))‖ ^ 2 / 2 -
        ⟪f, W1p.value (w : W1p mu Omega 2)⟫_ℝ) univ w₀ := by
  classical
  simpa only [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] using
    (uniformlyEllipticOn_const_one_one _).existsUnique_w1p0_isMinOn_energyFormH1_of_measure_ne_top
      aestronglyMeasurable_const (.of_forall fun _ ↦ Matrix.isSymm_one)
      aestronglyMeasurable_const (c := 0) (gamma := 0) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      hOmega g f

end Domain

end TauCeti.PDE
