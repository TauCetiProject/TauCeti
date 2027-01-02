/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FractionalNorm
public import TauCeti.Analysis.PDE.Parabolic.Semigroup
import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion.FractionalNorm
import TauCeti.Analysis.Semigroups.CauchyProblem.FractionalSmoothing

/-!
# Smoothing bounds for the Dirichlet semigroup

Let `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` be a divergence-form operator on an open set `Ω ⊆ ℝⁿ` whose
energy form `a(·, ·)` is bounded and coercive on `H¹₀(Ω)`, and let `E(t) = e^{-tL}` be its Dirichlet
semigroup on `L²(Ω)` (`TauCeti.PDE.dirichletSemigroup`), the solution operator of `∂ₜu + L u = 0`
with zero boundary values. Let `(φⱼ)` be an orthonormal basis of `L²(Ω)` of Dirichlet eigenfunctions
of `L`, with eigenvalues `κⱼ`, and let `|w|_s² = ∑ⱼ κⱼ ^ s ⟪φⱼ, w⟫²` be the fractional norms of this
basis (`HilbertBasis.fractionalENorm`). For arbitrary initial data `v ∈ L²(Ω)`,

`|∂ₜˡ E(t) v|_q ≤ (r / (e t)) ^ r * |v|_s`, `r = (q - s) / 2 + l`, for `t > 0` and `s ≤ q`.

The right-hand side is `C t ^ (-(q - s) / 2 - l) |v|_s` with `C = (r / e) ^ r`, which only depends
on `q - s` and `l`.

For a symmetric energy form `|w|₁² = a(w, w)` on `H¹₀(Ω)`, and on a bounded `Ω` a basis `(φⱼ)`
exists. So there the orbit `t ↦ E(t) v` is differentiable to every order at positive times, and the
time derivatives `∂ₜˡ E(t) v` lie in `H¹₀(Ω)` for `t > 0`, with
`a(∂ₜˡ E(t) v, ∂ₜˡ E(t) v) ≤ ((l + 1 / 2) / (e t)) ^ (2 l + 1) ‖v‖²`. For `L = -Δ` and `l = 0`
this is `‖∇E(t) v‖ ≤ (2 e t) ^ (-1 / 2) ‖v‖`.

## Main results

* `TauCeti.PDE.fractionalENorm_iteratedDeriv_dirichletSemigroup_le`: the smoothing bounds in
  fractional norms.
* `TauCeti.PDE.differentiableAt_iteratedDeriv_dirichletSemigroup`: time regularity at positive
  times, on a bounded open set.
* `TauCeti.PDE.exists_value_eq_iteratedDeriv_dirichletSemigroup_and_energyFormH1_le`: the energy
  bound for the time derivatives, on a bounded open set.
* `TauCeti.PDE.exists_value_eq_dirichletSemigroup_and_norm_gradient_le`: the gradient bound for the
  heat equation.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2.
-/

public section

namespace TauCeti

namespace PDE

open Bornology MeasureTheory TopologicalSpace TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section Eigenbasis

variable (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) {α : Type*}
  {basis : HilbertBasis α ℝ (Lp ℝ 2 (mu.restrict Omega))} {kappa : α → ℝ≥0}
  {u : α → W1p0 mu Omega 2}

/-- Values of Dirichlet eigenfunctions are eigenvectors of the generator of the Dirichlet
semigroup. -/
private theorem exists_generator_dirichletSemigroup_eq_smul
    (hvalue : ∀ i, W1p.value (u i : W1p mu Omega 2) = basis i)
    (hu : ∀ i (v : W1p0 mu Omega 2),
      energyFormH1 a b c (u i : W1p mu Omega 2) (v : W1p mu Omega 2) =
        kappa i * ⟪W1p.value (u i : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ) (i : α) :
    ∃ hi : basis i ∈
        (dirichletSemigroup hcoeff hcoercive).toStronglyContinuousSemigroup.generator.domain,
      (dirichletSemigroup hcoeff hcoercive).toStronglyContinuousSemigroup.generator ⟨basis i, hi⟩ =
        (-(kappa i : ℝ)) • basis i := by
  obtain ⟨hmem, heq⟩ := exists_dirichletOperator_apply_eq_smul hcoeff hcoercive (hu i)
  simp only [hvalue] at hmem heq
  rw [dirichletSemigroup_generator]
  exact ⟨hmem, by rw [LinearPMap.neg_apply, heq, neg_smul]⟩

/-- **The smoothing bounds for the Dirichlet semigroup.** Let `(φⱼ)` be an orthonormal basis of
`L²(Ω)` of values of Dirichlet eigenfunctions of `L` with eigenvalues `κⱼ`, and let
`|w|_s² = ∑ⱼ κⱼ ^ s ⟪φⱼ, w⟫²`. Then for `t > 0`, `l : ℕ`, real `s ≤ q` and every `v ∈ L²(Ω)`,

`|∂ₜˡ e^{-tL} v|_q ≤ (r / e) ^ r * t ^ (-r) * |v|_s`, `r = (q - s) / 2 + l`. -/
theorem fractionalENorm_iteratedDeriv_dirichletSemigroup_le
    (hvalue : ∀ i, W1p.value (u i : W1p mu Omega 2) = basis i)
    (hu : ∀ i (v : W1p0 mu Omega 2),
      energyFormH1 a b c (u i : W1p mu Omega 2) (v : W1p mu Omega 2) =
        kappa i * ⟪W1p.value (u i : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    {q s : ℝ} (hsq : s ≤ q) (l : ℕ) {t : ℝ} (ht : 0 < t) (v : Lp ℝ 2 (mu.restrict Omega)) :
    basis.fractionalENorm kappa q
        (iteratedDeriv l (fun r ↦ (dirichletSemigroup hcoeff hcoercive).realOperator r v) t) ≤
      ENNReal.ofReal ((((q - s) / 2 + l) / Real.exp 1) ^ ((q - s) / 2 + l) *
        t ^ (-((q - s) / 2 + l))) * basis.fractionalENorm kappa s v := by
  have : 0 ≤ (q - s) / 2 + l := by have := sub_nonneg.2 hsq; positivity
  have h := StronglyContinuousSemigroup.fractionalENorm_iteratedDeriv_realOperator_le
    (exists_generator_dirichletSemigroup_eq_smul hcoeff hcoercive hvalue hu) hsq l ht v
  rwa [← div_div, Real.div_rpow (by positivity) ht.le, div_eq_mul_inv _ (t ^ _),
    ← Real.rpow_neg ht.le] at h

end Eigenbasis

variable (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hcoercive : IsCoercive (energyFormH1L0 hcoeff))

/-- **Time regularity of the Dirichlet semigroup.** On a bounded open set `Ω`, let the energy form
of `L` be symmetric. Then for every `v ∈ L²(Ω)` the orbit `t ↦ e^{-tL} v` is differentiable to every
order at positive times. -/
theorem differentiableAt_iteratedDeriv_dirichletSemigroup
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (l : ℕ) {t : ℝ} (ht : 0 < t) (v : Lp ℝ 2 (mu.restrict Omega)) :
    DifferentiableAt ℝ
      (iteratedDeriv l fun r ↦ (dirichletSemigroup hcoeff hcoercive).realOperator r v) t := by
  obtain ⟨σ, basis, kappa, u, hbasis, hpos, -, hvalue, hu, -⟩ :=
    exists_hilbertBasis_forall_isDirichletEigenvalue hcoeff hcoercive hOmega hsymm
  lift kappa to σ → ℝ≥0 using fun i ↦ (hpos i).le
  exact
    StronglyContinuousSemigroup.differentiableAt_iteratedDeriv_realOperator_of_generator_eq_smul
      (exists_generator_dirichletSemigroup_eq_smul hcoeff hcoercive
        (fun i ↦ by rw [hvalue, hbasis]) hu) v l ht

/-- **The energy bound for the Dirichlet semigroup.** On a bounded open set `Ω`, let the energy form
`a(·, ·)` of `L` be symmetric. For `t > 0` and every `v ∈ L²(Ω)`, the `l`-th time derivative of
`t ↦ e^{-tL} v` is the value of some `w ∈ H¹₀(Ω)` with
`a(w, w) ≤ ((l + 1 / 2) / (e t)) ^ (2 l + 1) ‖v‖²`. -/
theorem exists_value_eq_iteratedDeriv_dirichletSemigroup_and_energyFormH1_le
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hsymm : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a b c (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (l : ℕ) {t : ℝ} (ht : 0 < t) (v : Lp ℝ 2 (mu.restrict Omega)) :
    ∃ w : W1p0 mu Omega 2, W1p.value (w : W1p mu Omega 2) =
        iteratedDeriv l (fun r ↦ (dirichletSemigroup hcoeff hcoercive).realOperator r v) t ∧
      energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2) ≤
        ((l + 1 / 2) / (Real.exp 1 * t)) ^ (2 * l + 1) * ‖v‖ ^ 2 := by
  obtain ⟨σ, basis, kappa, u, hbasis, hpos, -, hvalue, hu, -⟩ :=
    exists_hilbertBasis_forall_isDirichletEigenvalue hcoeff hcoercive hOmega hsymm
  lift kappa to σ → ℝ≥0 using fun i ↦ (hpos i).le
  have hvalue' (i : σ) : W1p.value (u i : W1p mu Omega 2) = basis i := by rw [hvalue, hbasis]
  have hJu (i : σ) : W1p0.valueL (u i) = basis i := by rw [W1p0.valueL_apply, hvalue']
  have hform (i : σ) (w : W1p0 mu Omega 2) : energyFormH1L0 hcoeff (u i) w =
      kappa i * ⟪W1p0.valueL (u i), W1p0.valueL w⟫_ℝ := by
    simpa only [energyFormH1L0_apply, W1p0.valueL_apply] using hu i w
  -- The smoothing bound with `q = 1` and `s = 0`.
  have h := StronglyContinuousSemigroup.fractionalENorm_iteratedDeriv_realOperator_le
    (exists_generator_dirichletSemigroup_eq_smul hcoeff hcoercive hvalue' hu)
    zero_le_one l ht v
  rw [HilbertBasis.fractionalENorm_order_zero] at h
  obtain ⟨w, hw⟩ := (hcoercive.mem_range_iff_fractionalENorm_one_ne_top hJu hform).2
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) h)
  refine ⟨w, by rw [← W1p0.valueL_apply, hw], ?_⟩
  have hsq := pow_le_pow_left h 2
  rw [← hw, hcoercive.fractionalENorm_one_sq W1p0.valueL_injective hJu hform,
    ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), energyFormH1L0_apply, mul_pow,
    ← Real.rpow_mul_natCast (by positivity)] at hsq
  convert hsq using 2
  rw [← Real.rpow_natCast]
  congr 1 <;> push_cast <;> ring

/-- **The gradient bound for the heat equation.** On a bounded open set `Ω`, let `E(t) = e^{tΔ}` be
the Dirichlet semigroup of `-Δ`. For `t > 0` and every `v ∈ L²(Ω)`, `E(t) v` is the value of some
`w ∈ H¹₀(Ω)` with `‖∇w‖ ≤ (2 e t) ^ (-1 / 2) ‖v‖`. -/
theorem exists_value_eq_dirichletSemigroup_and_norm_gradient_le [DecidableEq ι]
    (hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix ι ι ℝ)) x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff))
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {t : ℝ} (ht : 0 < t)
    (v : Lp ℝ 2 (mu.restrict Omega)) :
    ∃ w : W1p0 mu Omega 2, W1p.value (w : W1p mu Omega 2) =
        (dirichletSemigroup hcoeff hcoercive).realOperator t v ∧
      ‖W1p.gradient (w : W1p mu Omega 2)‖ ≤ (2 * Real.exp 1 * t) ^ (-(1 / 2) : ℝ) * ‖v‖ := by
  obtain ⟨w, hw, hle⟩ := exists_value_eq_iteratedDeriv_dirichletSemigroup_and_energyFormH1_le
    hcoeff hcoercive hOmega (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) 0 ht v
  refine ⟨w, by rw [hw, iteratedDeriv_zero], ?_⟩
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] at hle
  refine le_of_sq_le_sq (hle.trans_eq ?_) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num [Real.rpow_neg_one]
  left
  ring

end PDE

end TauCeti
