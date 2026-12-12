/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
public import TauCeti.Analysis.PDE.Incompressible.StokesSemigroup
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Renorming
import TauCeti.Analysis.InnerProductSpace.Variational.Forcing
import TauCeti.Analysis.ODE.Gronwall.Quadratic
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Commute
import TauCeti.Analysis.PDE.Parabolic.IntegrableForcing
import TauCeti.Analysis.PDE.Parabolic.TimeRegularity
import TauCeti.Analysis.Semigroups.CauchyProblem.Inhomogeneous
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.WeakLimit
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The linear Stokes system

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, for
example Lebesgue measure, and let `ν > 0`. The linear Stokes system

`∂ₜu - ν Δu + ∇p = f + div F`, `div u = 0`, `u(a) = u₀`

on `(a, b) × E` has a force `f ∈ L¹(a, b; L²(E; E))`, the divergence `(div F)ⱼ = ∂ₖFⱼₖ` of a matrix
field `F ∈ L²(a, b; L²)` and an initial value `u₀ ∈ L²_σ(E)`. This file proves that it has exactly
one weak solution, that the solution is continuous with values in `L²_σ(E)`, and that it satisfies
the energy equality. These are the linear estimates on which the existence theory of weak solutions
of the Navier–Stokes equations rests. For `F = 0` and Lebesgue measure, it also proves that the
weak solution is given by **Duhamel's formula** with the Stokes semigroup `S_ν`
(`TauCeti.stokesSemigroup`), for every `ν ≥ 0`, including `ν = 0`, where `S_0` is the identity,

`u(t) = S_ν(t - a) u₀ + ∫_{(a,t]} S_ν(t - s) ℙf(s) ds`.

Finally, it proves **maximal regularity in `L²`**: if `F = 0`, `f ∈ L²(a, b; L²(E; E))` and
`u₀ ∈ H¹_σ(E)`, then `∂ₜu ∈ L²(a, b; L²_σ(E))`, `u` is continuous with values in `H¹_σ(E)`, and, for
Lebesgue measure, `u(t)` lies in the domain of the weak Laplacian for almost every `t`, with
`Δu = ν⁻¹ (∂ₜu - ℙf)` a field in `L²(a, b; L²)`.

A weak solution (`TauCeti.IsLinearStokesSolution`) is a `u ∈ L²(a, b; H¹_σ(E))` such that, for every
`v ∈ H¹_σ(E)`,

`d/dt ∫ ⟪u, v⟫ = ∫ ⟪f, v⟫ - ∫ ⟪F, ∇v⟫ - ν ∫ ⟪∇u, ∇v⟫`

holds weakly on `(a, b)`, where matrices are paired by the Hilbert–Schmidt inner product. For the
Haar measure `μ`, the last two terms are the weak forms of `div F` and `ν Δu`. Since `v` is
solenoidal, the pressure does not appear. A gradient in `f` changes only the pressure, so the
solutions depend on `f` only through its Leray projection `ℙf`
(`TauCeti.IsLinearStokesSolution.congr_lerayProjection`). For instance, if `f` is the gradient of a
test function at every time, then the solutions are those for `f = 0`.

## Main declarations

* `TauCeti.SolenoidalW1p.gradientForm`: the form `(u, v) ↦ ∫ ⟪∇u, ∇v⟫` on `H¹_σ(E)`. On the diagonal
  it is `‖∇u‖²_{L²}`, with pointwise Hilbert–Schmidt norms
  (`TauCeti.SolenoidalW1p.gradientForm_apply_self`), and against a test field `φ` it is
  `∫ ⟪∇u, ∇φ⟫` (`TauCeti.SolenoidalW1p.gradientForm_eq_integral`). Against a field `v` whose
  weak derivative is the Leray projection of `D`, column by column, it is `∫ ⟪∇u, D⟫`
  (`TauCeti.SolenoidalW1p.gradientForm_eq_integral_of_compLpL_eq`).
* `TauCeti.SolenoidalW1p.divergenceL`: the functional `v ↦ -∫ ⟪F, ∇v⟫` on `H¹_σ(E)`, which
  represents `div F`: for a `C¹` compactly supported `F` it is `v ↦ ⟪div F, v⟫`
  (`TauCeti.SolenoidalW1p.divergenceL_apply_eq_inner_of_contDiff`).
* `TauCeti.SolenoidalW1p.gelfandDual_toLpL_solenoidalProjection_apply`: as a functional on
  `H¹_σ(E)`, the Leray projection `ℙf` is `v ↦ ⟪f, v⟫`.
* `TauCeti.IsLinearStokesSolution`: weak solutions of the linear Stokes system. The difference of
  two weak solutions is a weak solution for the difference of the data
  (`TauCeti.IsLinearStokesSolution.sub`).
* `TauCeti.IsLinearStokesSolution.mapL`: an operator on `H¹_σ(E)` induced by symmetric operators
  on `L²` (`TauCeti.SolenoidalW1p.mapL`) maps weak solutions to weak solutions.
* `TauCeti.exists_isLinearStokesSolution`: **existence** for every initial value `u₀ ∈ L²_σ(E)`.
* `TauCeti.IsLinearStokesSolution.exists_continuousOn_ae_eq`: every weak solution has a
  representative `w` continuous on `[a, b]` with values in `L²_σ(E)`.
* `TauCeti.IsLinearStokesSolution.eqOn_and_ae_eq`: **uniqueness**. Two weak solutions with the same
  initial value agree.
* `TauCeti.IsLinearStokesSolution.norm_sq_add_two_mul_integral_eq`: the **energy equality**
  `‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖w s‖² + 2 ∫ₛᵗ ⟪f, w⟫ - 2 ∫ₛᵗ ⟪F, ∇u⟫`. For `f = 0` and `F = 0` it says
  that the energy lost between two times is `2ν ∫ₛᵗ ‖∇u‖²`.
* `TauCeti.IsLinearStokesSolution.norm_add_sqrt_le`: the estimate
  `‖w t‖ + √ν ‖∇u‖_{L²(a, t; L²)} ≤ 3 (‖w a‖ + ‖f‖_{L¹(a, t; L²)} + ν^{-1/2} ‖F‖_{L²(a, t; L²)})`,
  in which the constant depends neither on `ν` nor on the dimension or the length of the interval.
* `TauCeti.norm_sq_add_two_mul_integral_le_sq_of_forall_le` and
  `TauCeti.norm_le_add_integral_of_forall_le`: the a priori bounds
  `‖w t‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ (‖w a‖ + ∫ₐᵗ ‖f‖)²` and `‖w t‖ ≤ ‖w a‖ + ∫ₐᵗ ‖f‖` from the energy
  inequality, whatever equation `u` solves. They give the energy bounds for Leray–Hopf solutions
  and for Leray's regularized solutions.
* `TauCeti.SolenoidalW1p.mem_graph_weakLaplacianLp_of_forall_gradientForm_eq`: the weak Stokes
  operator `-ℙΔ` is `-Δ`, so for `ν > 0` the generator `νΔ` of `S_ν` is `ν` times the Laplacian.
  If `u ∈ H¹_σ(E)` and `∫ ⟪∇u, ∇v⟫ = -∫ ⟪g, v⟫` for every `v ∈ H¹_σ(E)`, then
  `Δu = ℙg` in the sense of distributions. For `ν = 0` the semigroup `S_0` is the identity
  (`TauCeti.stokesSemigroup_zero`), whose generator is `0` on all of `L²_σ(E)`.
* `TauCeti.SolenoidalW1p.gradientForm_eq_neg_inner_of_mem_graph`: conversely, if `u ∈ H¹_σ(E)`
  has weak Laplacian `Δu = L ∈ L²`, then `∫ ⟪∇u, ∇v⟫ = -⟪L, v⟫` for every `v ∈ H¹_σ(E)`; `L` is
  solenoidal (`TauCeti.SolenoidalW1p.mem_solenoidalLp_of_mem_graph`).
* `TauCeti.IsLinearStokesSolution.mem_graph_generator_stokesSemigroup`: weak solutions with `F = 0`
  are mild solutions. For `t ∈ [a, b]`, the generator of `S_ν` sends `∫ₐᵗ w` to
  `w t - w a - ∫ₐᵗ ℙf`.
* `TauCeti.IsLinearStokesSolution.eqOn_stokesSemigroup_add_setIntegral`: **Duhamel's formula**
  `w t = S_ν(t - a) (w a) + ∫_{(a,t]} S_ν(t - s) ℙf(s) ds` for `F = 0` and every `ν ≥ 0`. Only `ℙf`
  needs to be integrable in time.
* `TauCeti.IsLinearStokesSolution.eqOn_stokesSemigroup_of_ae_lerayProjection_eq_zero`: if `F = 0`
  and `ℙf(t) = 0` for almost every `t`, for instance if `f` is a gradient, then
  `w t = S_ν(t - a) (w a)`.
* `TauCeti.IsLinearStokesSolution.exists_memLp_hasWeakLineDerivOn`: **maximal regularity**. For
  `F = 0`, `f ∈ L²(a, b; L²)` and `w a ∈ H¹_σ(E)`, the time derivative `d` of `u` lies in
  `L²(a, b; L²_σ(E))`, `u` has a representative `v` continuous with values in `H¹_σ(E)`, and
  `ν ‖∇v(t)‖² + ∫ₐᵗ ‖d‖² ≤ ν ‖∇v(a)‖² + ∫ₐᵗ ‖ℙf‖²`.
* `TauCeti.IsLinearStokesSolution.exists_hasWeakLineDerivOn_and_ae_mem_graph_weakLaplacianLp`: in
  the same setting, for Lebesgue measure, `u(t)` lies in the domain of the weak Laplacian with
  `Δu = ν⁻¹ (d - ℙf)` at almost every time, a field in `L²(a, b; L²)`.

## The argument

In the Gelfand triple `H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*`, the system is the abstract parabolic
equation `u' + ν A u = div F + ℙf`, where `A` is the gradient form. It satisfies Gårding's
inequality with the constants `ν` and `ν`. The forcing is the sum of `div F ∈ L²(a, b; (H¹_σ)*)` and
`ℙf ∈ L¹(a, b; L²_σ)`, so the theory of `TauCeti.Analysis.PDE.Parabolic.IntegrableForcing` applies.
The general estimate there grows exponentially with the length of the interval. The estimate here
follows from the energy equality, Young's inequality for `div F` and a quadratic Grönwall
inequality.

For Duhamel's formula, integrating the weak equation over `(a, t)` gives
`∫ ⟪ν ∇U, ∇v⟫ = -⟪G, v⟫` for every `v ∈ H¹_σ(E)`, where `U = ∫ₐᵗ u` and
`G = w t - w a - ∫ₐᵗ ℙf`. To identify `ν ΔU = G` in the sense of distributions, test against
`ψ = φ e` for a scalar test function `φ` and a vector `e`. The field `ψ` is not solenoidal, but
its Leray projection `ℙψ` lies in `H¹_σ(E)` with `∇ℙψ = ℙ∇ψ`, column by column. Since the columns
of `∇U` are solenoidal, `∫ ⟪∇U, ∇ℙψ⟫ = ∫ ⟪∇U, ∇ψ⟫`, and since `G` is solenoidal,
`⟪G, ℙψ⟫ = ⟪G, ψ⟫`. So for `ν > 0`, `∫ₐᵗ w` lies in the domain of the generator `νΔ` of the Stokes
semigroup, which sends it to `G`. For `ν = 0` the integrated equation gives `G = 0`, and the
generator of the identity semigroup `S_0` is `0`. In both cases `w` is a mild solution of
`w' = νΔw + ℙf`, and mild solutions on a bounded interval are given by Duhamel's formula, by
`StronglyContinuousSemigroup.eqOn_realOperator_sub_add_setIntegral_of_generator_setIntegral_eq`.
This adapts the weak-to-mild argument of `TauCeti.Analysis.PDE.Parabolic.Duhamel`
(`HasWeakLineDerivOn.mem_graph_formGenerator_of_gelfandDual` there), which treats the form
semigroup of a coercive form on a Hilbert space, to the Stokes semigroup and the weak Laplacian.

Maximal regularity is the abstract time regularity theorem
`TauCeti.HasWeakLineDerivOn.exists_memLp_hasWeakLineDerivOn_of_gelfandDual_of_symm` for the
symmetric operator `ν A`, which satisfies Gårding's inequality, and the forcing
`ℙf ∈ L²(a, b; L²_σ)`. It gives `∂ₜu = d ∈ L²(a, b; L²_σ)` with `ν A u = ℙf - d` tested against
`H¹_σ`, and, for Lebesgue measure, the weak Stokes operator is `-Δ`
(`TauCeti.SolenoidalW1p.mem_graph_weakLaplacianLp_of_forall_gradientForm_eq`), so `ν Δu = d - ℙf`.

## References

* R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001,
  Chapter III, §1 (the linear evolution equations, by the Gelfand triple).
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Lemma 2.1 and Theorem 2.5 (the energy equality and uniqueness in dimension three, for `f`
  continuous in time and `F = 0`).
* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, Exercise 27 (the
  estimate with both kinds of force, for the heat equation).
* J. M. Ball, *Strongly continuous semigroups, weak solutions, and the variation of constants
  formula*, Proc. Amer. Math. Soc. 63 (1977), 370–373 (weak solutions are given by Duhamel's
  formula).
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, Section 4.2 (mild solutions).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.3, Theorem 5 (the bounds on `∂ₜu`
  and `sup_t ‖∇u(t)‖` for second-order parabolic equations, obtained there by Galerkin
  approximation).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace ContinuousLinearMap Filter Real
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

namespace SolenoidalW1p

variable (μ) in
/-- The functional `v ↦ -∫ ⟪F, ∇v⟫ ∂μ` on `H¹_σ(E)`, for a matrix field `F ∈ L²(μ)`, where
matrices are paired by the Hilbert–Schmidt inner product. If `μ` is an additive Haar measure, it
represents `div F`. For other measures, integration by parts also differentiates `μ`. -/
def divergenceL : Lp (E →L[ℝ] E) 2 μ →L[ℝ] StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  -((precomp ℝ (weakFDerivL E 2 μ)).comp
    ((hilbertSchmidtInnerSL (W := E) (V := E)).lpPairing μ 2 2))

/-- `divergenceL` sends `v` to `-∫ ⟪F, ∇v⟫`. -/
@[simp]
theorem divergenceL_apply_apply (F : Lp (E →L[ℝ] E) 2 μ) (v : SolenoidalW1p E 2 μ) :
    divergenceL μ F v = -∫ x, (F x).hilbertSchmidtInner (weakFDerivL E 2 μ v x) ∂μ := by
  simp only [divergenceL, neg_apply, comp_apply, precomp_apply, lpPairing_eq_integral,
    hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply]

/-- **`divergenceL` of a `C¹` field is its divergence.** For a `C¹` compactly supported matrix
field `G`, an orthonormal basis `eᵢ`, and `L²` classes `Gₗ` of `G` and `g` of its divergence
`∑ᵢ ∂ᵢG eᵢ`, the functional `divergenceL μ Gₗ` on `H¹_σ(E)` is `v ↦ ⟪g, v⟫`. -/
theorem divergenceL_apply_eq_inner_of_contDiff {G : E → E →L[ℝ] E} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) {Gₗ : Lp (E →L[ℝ] E) 2 μ} (hGₗ : Gₗ =ᵐ[μ] G) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {g : Lp E 2 μ}
    (hg : g =ᵐ[μ] fun x ↦ ∑ i, fderiv ℝ G x (b i) (b i)) (v : SolenoidalW1p E 2 μ) :
    divergenceL μ Gₗ v = ⟪g, (toLpL E 2 μ v : Lp E 2 μ)⟫_ℝ := by
  have hG' : ∫ x, (Gₗ x).hilbertSchmidtInner (weakFDerivL E 2 μ v x) ∂μ =
      ∫ x, (G x).hilbertSchmidtInner (weakFDerivL E 2 μ v x) ∂μ :=
    integral_congr_ae (hGₗ.mono fun x hx ↦ by simp only [hx])
  rw [divergenceL_apply_apply, L2.inner_def, hG',
    (hasWeakFDerivOn v).integral_hilbertSchmidtInner_eq_neg_integral_inner_sum_fderiv hG hGc
      (by simp) b, neg_neg]
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])

variable (μ) in
/-- The **gradient form** `(u, v) ↦ ∫ ⟪∇u, ∇v⟫ ∂μ` on `H¹_σ(E)`, where matrices are paired by the
Hilbert–Schmidt inner product. If `μ` is an additive Haar measure, then as a map
`H¹_σ(E) → (H¹_σ(E))*` it is the Stokes operator, the weak form of `-Δ` tested with solenoidal
fields. -/
def gradientForm : SolenoidalW1p E 2 μ →L[ℝ] StrongDual ℝ (SolenoidalW1p E 2 μ) :=
  -(divergenceL μ).comp (weakFDerivL E 2 μ)

/-- The gradient form is `∫ ⟪∇u, ∇v⟫`. -/
@[simp]
theorem gradientForm_apply_apply (u v : SolenoidalW1p E 2 μ) :
    gradientForm μ u v = ∫ x, (weakFDerivL E 2 μ u x).hilbertSchmidtInner
      (weakFDerivL E 2 μ v x) ∂μ := by
  rw [gradientForm, neg_apply, neg_apply, comp_apply, divergenceL_apply_apply, neg_neg]

/-- On the diagonal, the gradient form is `‖∇u‖²_{L²}`, with pointwise Hilbert–Schmidt norms. -/
theorem gradientForm_apply_self (u : SolenoidalW1p E 2 μ) :
    gradientForm μ u u = ∫ x, (weakFDerivL E 2 μ u x).hilbertSchmidtNorm ^ 2 ∂μ := by
  simp only [gradientForm_apply_apply, hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]

/-- The gradient form is symmetric. -/
theorem gradientForm_comm (u v : SolenoidalW1p E 2 μ) :
    gradientForm μ u v = gradientForm μ v u := by
  simp only [gradientForm_apply_apply, hilbertSchmidtInner_comm]

/-- The gradient form is nonnegative on the diagonal. -/
theorem gradientForm_self_nonneg (u : SolenoidalW1p E 2 μ) : 0 ≤ gradientForm μ u u := by
  rw [gradientForm_apply_self]
  positivity

/-- For a path `u` in `L²(ν; H¹_σ(E))`, the energy `t ↦ ∫ ‖∇u t‖²` is integrable. -/
theorem _root_.MeasureTheory.MemLp.integrable_gradientForm_self {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {u : α → SolenoidalW1p E 2 μ} (hu : MemLp u 2 ν) :
    Integrable (fun t ↦ gradientForm μ (u t) (u t)) ν :=
  ((gradientForm μ).comp_memLp' hu).integrable_apply hu

open scoped Distributions in
/-- Against an element `φ'` of `H¹_σ(E)` whose weak derivative is the class of the derivative of a
test field `φ`, the gradient form is `∫ ⟪∇u, ∇φ⟫`. -/
theorem gradientForm_eq_integral {φ : 𝓓((⊤ : Opens E), E)} {φ' : SolenoidalW1p E 2 μ}
    (h : weakFDerivL E 2 μ φ' = TestFunction.ambientToLp ℝ 2 μ (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
    (u : SolenoidalW1p E 2 μ) :
    gradientForm μ u φ' =
      ∫ x, (weakFDerivL E 2 μ u x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) ∂μ := by
  rw [gradientForm_apply_apply, h]
  refine integral_congr_ae ?_
  filter_upwards [TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := μ) (k := ⊤) le_top φ]
    with x hx
  rw [hx]

/-- The gradient form dominates the squared `L²` norm of `∇v`: `‖∇v‖²_{L²} ≤ ∫ ‖∇v‖²_{HS}`, where
the norm of `TauCeti.SolenoidalW1p.weakFDerivL` measures `∇v` pointwise in operator norm, which is
at most the Hilbert–Schmidt norm. -/
theorem norm_weakFDerivL_sq_le_gradientForm (v : SolenoidalW1p E 2 μ) :
    ‖weakFDerivL E 2 μ v‖ ^ 2 ≤ gradientForm μ v v := by
  rw [gradientForm_apply_self, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    (Lp.memLp _).hilbertSchmidtNorm.integrable_sq (.of_forall fun x ↦ ?_)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ E
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_hilbertSchmidtNorm _ b (hilbertSchmidtEnergy_ne_top _ b)) 2

/-- The functional `v ↦ ∫ ⟪∇u, ∇v⟫` of the gradient form has norm at most `d ‖∇u‖_{L²}` on
`H¹_σ(E)`, where `d` is the dimension of `E` and `∇u` is measured with pointwise operator norms. -/
theorem norm_gradientForm_apply_le (u : SolenoidalW1p E 2 μ) :
    ‖gradientForm μ u‖ ≤ Module.finrank ℝ E * ‖weakFDerivL E 2 μ u‖ := by
  -- Instance search for the normed structure of this space of bilinear maps fails, so it is given
  -- here.
  let _ : NormedAddCommGroup ((E →L[ℝ] E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ ((E →L[ℝ] E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  -- Pointwise, `|⟪A, B⟫_HS| ≤ d ‖A‖ ‖B‖`, so Hölder's inequality gives the bound.
  have hB : ‖hilbertSchmidtInnerSL (W := E) (V := E)‖ ≤ Module.finrank ℝ E :=
    opNorm_le_bound₂ _ (Nat.cast_nonneg _) fun A B ↦ by
      simpa only [hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply, Real.norm_eq_abs] using
        abs_hilbertSchmidtInner_le_finrank_mul_norm_mul_norm A B
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h := (hilbertSchmidtInnerSL (W := E) (V := E)).norm_lpPairing_apply_apply_le (μ := μ)
    (p := 2) (q := 2) (weakFDerivL E 2 μ u) (weakFDerivL E 2 μ v)
  simp only [lpPairing_eq_integral, hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply] at h
  rw [gradientForm_apply_apply, mul_assoc]
  refine h.trans ?_
  rw [mul_assoc]
  gcongr
  exact norm_weakFDerivL_apply_le v

/-- **Gårding's inequality** for the gradient form: `ν ‖v‖²_{H¹} - ν ‖v‖²_{L²} ≤ ν ‖∇v‖²_{L²}`. The
norm of `H¹_σ(E)` measures `∇v` in operator norm, which is at most the Hilbert–Schmidt norm. -/
theorem mul_norm_sq_sub_le_smul_gradientForm {ν : ℝ} (hν : 0 ≤ ν) (v : SolenoidalW1p E 2 μ) :
    ν * ‖v‖ ^ 2 - ν * ‖toLpL E 2 μ v‖ ^ 2 ≤ (ν • gradientForm μ) v v := by
  have hle := norm_weakFDerivL_sq_le_gradientForm v
  rw [smul_apply, smul_apply, smul_eq_mul, norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq]
  nlinarith

/-- **Young's inequality** for the functional `divergenceL μ F`:
`-2 ∫ ⟪F, ∇u⟫ ≤ ν ‖∇u‖²_{L²} + ν⁻¹ ‖F‖²_{L²}`, with pointwise Hilbert–Schmidt norms. -/
theorem two_mul_divergenceL_le {ν : ℝ} (hν : 0 < ν) (F : Lp (E →L[ℝ] E) 2 μ)
    (u : SolenoidalW1p E 2 μ) :
    2 * divergenceL μ F u ≤
      ν * gradientForm μ u u + ν⁻¹ * ∫ x, (F x).hilbertSchmidtNorm ^ 2 ∂μ := by
  set Q := (hilbertSchmidtInnerSL (W := E) (V := E)).lpPairing μ 2 2 with hQ
  have hQa (A B : Lp (E →L[ℝ] E) 2 μ) : Q A B = ∫ x, (A x).hilbertSchmidtInner (B x) ∂μ := by
    simp only [hQ, lpPairing_eq_integral, hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply]
  set G := weakFDerivL E 2 μ u
  -- Expand the square `0 ≤ ‖F + ν ∇u‖²`.
  have hsq : 0 ≤ Q (F + ν • G) (F + ν • G) := by
    rw [hQa]
    exact integral_nonneg fun x ↦ hilbertSchmidtInner_self_nonneg _
  have hsymm : Q G F = Q F G := by simp only [hQa, hilbertSchmidtInner_comm]
  have hF : ∫ x, (F x).hilbertSchmidtNorm ^ 2 ∂μ = Q F F := by
    simp only [hQa, hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
  rw [divergenceL_apply_apply, gradientForm_apply_apply, hF, ← hQa, ← hQa]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm] at hsq
  have h := mul_nonneg (inv_nonneg.2 hν.le) hsq
  field_simp at h ⊢
  linarith

/-- The gradient form on the diagonal is the sum of the squared `L²` norms of the partial
derivatives `∂ᵢ v = (∇v) bᵢ`, for an orthonormal basis `(bᵢ)` of `E`. -/
theorem gradientForm_self_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : SolenoidalW1p E 2 μ) :
    gradientForm μ v v = ∑ i, ‖(apply ℝ E (b i)).compLp (weakFDerivL E 2 μ v)‖ ^ 2 := by
  rw [gradientForm_apply_self, Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq _ b]
  simp only [compLpL_apply]

/-- **Young's inequality for the force term**, by columns:
`2 ⟨div F, v⟩ ≤ ν ‖∇v‖² + ν⁻¹ ∑ᵢ ‖F bᵢ‖²` for `ν > 0`. This is
`TauCeti.SolenoidalW1p.two_mul_divergenceL_le` with the Hilbert–Schmidt energy of `F` written as
the sum of the energies of its columns. -/
theorem two_mul_divergenceL_le_sum {ν : ℝ} (hν : 0 < ν) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (F : Lp (E →L[ℝ] E) 2 μ) (v : SolenoidalW1p E 2 μ) :
    2 * divergenceL μ F v ≤
      ν * gradientForm μ v v + ν⁻¹ * ∑ i, ‖(apply ℝ E (b i)).compLp F‖ ^ 2 := by
  have h := two_mul_divergenceL_le hν F v
  rw [Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq F b] at h
  simpa only [compLpL_apply] using h

/-- In the Gelfand triple `H¹_σ(E) ↪ L²_σ(E) ↪ (H¹_σ(E))*`, the functional given by the Leray
projection `ℙf` of `f ∈ L²(μ; E)` is `v ↦ ⟪f, v⟫`, because `v` is solenoidal. -/
theorem gelfandDual_toLpL_solenoidalProjection_apply (f : Lp E 2 μ) (v : SolenoidalW1p E 2 μ) :
    (toLpL E 2 μ).gelfandDual (solenoidalProjection μ f) v = ⟪f, toLpL E 2 μ v⟫_ℝ := by
  rw [gelfandDual_apply, solenoidalProjection_def,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- The functional on `H¹_σ(E)` given by the Leray projection `ℙf` of `f ∈ L²(μ; E)` has norm at
most `‖f‖_{L²}`. -/
theorem norm_gelfandDual_toLpL_solenoidalProjection_le (f : Lp E 2 μ) :
    ‖(toLpL E 2 μ).gelfandDual (solenoidalProjection μ f)‖ ≤ ‖f‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    rw [gelfandDual_toLpL_solenoidalProjection_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa using (toLpL E 2 μ).le_of_opNorm_le norm_toLpL_le v) (norm_nonneg _))

section MapL

/-! ### Symmetric operators move across the weak form

An operator `TauCeti.SolenoidalW1p.mapL T D hT hD` on `H¹_σ(E)` induced by operators `T` on `L²`
and `D` on `L²` matrix fields moves to the other side of `⟪·, ·⟫`, `divergenceL` and
`gradientForm` when `T` is symmetric on `L²` and `D` is symmetric for the integrated
Hilbert–Schmidt pairing. Examples are the heat semigroup and convolution with an even kernel. -/

variable {T : Lp E 2 μ →L[ℝ] Lp E 2 μ} {D : Lp (E →L[ℝ] E) 2 μ →L[ℝ] Lp (E →L[ℝ] E) 2 μ}
  {hT : ∀ g ∈ solenoidalLp E 2 μ, T g ∈ solenoidalLp E 2 μ}
  {hD : ∀ (g : Lp E 2 μ) (G : Lp (E →L[ℝ] E) 2 μ),
    HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G)}

/-- If `T` is symmetric on `L²`, then so is the induced operator on `H¹_σ(E)`:
`⟪T u, v⟫ = ⟪u, T v⟫`. -/
theorem inner_mapL (hTs : ∀ f g, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ) (u v : SolenoidalW1p E 2 μ) :
    ⟪(toLpL E 2 μ (mapL T D hT hD u) : Lp E 2 μ), (toLpL E 2 μ v : Lp E 2 μ)⟫_ℝ =
      ⟪(toLpL E 2 μ u : Lp E 2 μ), (toLpL E 2 μ (mapL T D hT hD v) : Lp E 2 μ)⟫_ℝ := by
  rw [coe_toLpL_mapL, coe_toLpL_mapL]
  exact hTs _ _

/-- If `D` is symmetric for the integrated Hilbert–Schmidt pairing, then the induced operator on
`H¹_σ(E)` moves across `TauCeti.SolenoidalW1p.divergenceL`: `-∫ ⟪F, ∇(T v)⟫ = -∫ ⟪D F, ∇v⟫`. -/
theorem divergenceL_mapL (hDs : ∀ G₁ G₂ : Lp (E →L[ℝ] E) 2 μ,
      ∫ x, (D G₁ x).hilbertSchmidtInner (G₂ x) ∂μ = ∫ x, (G₁ x).hilbertSchmidtInner (D G₂ x) ∂μ)
    (F : Lp (E →L[ℝ] E) 2 μ) (v : SolenoidalW1p E 2 μ) :
    divergenceL μ F (mapL T D hT hD v) = divergenceL μ (D F) v := by
  rw [divergenceL_apply_apply, divergenceL_apply_apply, weakFDerivL_mapL, hDs]

/-- If `D` is symmetric for the integrated Hilbert–Schmidt pairing, then the induced operator on
`H¹_σ(E)` moves across the gradient form: `∫ ⟪∇(T u), ∇v⟫ = ∫ ⟪∇u, ∇(T v)⟫`. -/
theorem gradientForm_mapL (hDs : ∀ G₁ G₂ : Lp (E →L[ℝ] E) 2 μ,
      ∫ x, (D G₁ x).hilbertSchmidtInner (G₂ x) ∂μ = ∫ x, (G₁ x).hilbertSchmidtInner (D G₂ x) ∂μ)
    (u v : SolenoidalW1p E 2 μ) :
    gradientForm μ (mapL T D hT hD u) v = gradientForm μ u (mapL T D hT hD v) := by
  rw [gradientForm_apply_apply, gradientForm_apply_apply, weakFDerivL_mapL, weakFDerivL_mapL, hDs]

end MapL

end SolenoidalW1p

open SolenoidalW1p

/-! ### A priori bounds from the energy inequality -/

section EnergyInequality

variable {ν a b t : ℝ} {f : ℝ → Lp E 2 μ} {u : ℝ → SolenoidalW1p E 2 μ}
  {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}

/-- For `ν ≥ 0`, the dissipation `2ν ∫ₐᵗ ‖∇u‖²` is nonnegative. -/
private theorem two_mul_integral_gradientForm_nonneg (hν : 0 ≤ ν) (hat : a ≤ t) :
    0 ≤ 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) :=
  mul_nonneg (mul_nonneg zero_le_two hν)
    (intervalIntegral.integral_nonneg hat fun s _ ↦ gradientForm_self_nonneg (u s))

/-- **The a priori energy bound from the energy inequality.** Let `ν ≥ 0`, `f ∈ L¹(a, b; L²)`, and
let `w` agree almost everywhere on `(a, b)` with `u ∈ H¹_σ(E)` in `L²_σ(E)`, with `⟪f, u⟫`
integrable. If the energy inequality
`‖w s‖² + 2ν ∫ₐˢ ‖∇u‖² ≤ ‖w a‖² + 2 ∫ₐˢ ⟪f, u⟫` holds for every `s ∈ [a, t]`, then
`‖w t‖² + 2ν ∫ₐᵗ ‖∇u‖² ≤ (‖w a‖ + ∫ₐᵗ ‖f‖)²`, where `‖∇u‖²` is
`TauCeti.SolenoidalW1p.gradientForm` on the diagonal. Nothing else about the equation `u` solves
is used. -/
theorem norm_sq_add_two_mul_integral_le_sq_of_forall_le (hν : 0 ≤ ν)
    (hf : IntegrableOn f (Ioo a b))
    (hfu : IntegrableOn (fun s ↦ ⟪f s, (toLpL E 2 μ (u s) : Lp E 2 μ)⟫_ℝ) (Ioo a b))
    (hwu : (fun s ↦ toLpL E 2 μ (u s)) =ᵐ[volume.restrict (Ioo a b)] w) (ht : t ∈ Icc a b)
    (hE : ∀ s ∈ Icc a t, ‖w s‖ ^ 2 + 2 * ν * ∫ r in a..s, gradientForm μ (u r) (u r) ≤
      ‖w a‖ ^ 2 + 2 * ∫ r in a..s, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) ≤
      (‖w a‖ + ∫ s in a..t, ‖f s‖) ^ 2 := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have hwu' : (fun s ↦ toLpL E 2 μ (u s)) =ᵐ[volume.restrict (Ioc a t)] w := by
    refine ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) ?_
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  -- The force term is bounded by `‖f‖ ‖w‖`, so Ou-Iang's inequality applies to `‖w‖`.
  refine sq_add_le_add_integral_sq_of_sq_add_le (φ := fun s ↦ ‖w s‖)
    (ψ := fun s ↦ 2 * ν * ∫ r in a..s, gradientForm μ (u r) (u r)) ht.1 (norm_nonneg _)
    (fun s hs ↦ two_mul_integral_gradientForm_nonneg hν hs.1)
    (IntegrableOn.intervalIntegrable_of_mem_Icc hf.norm ha ht) (.of_forall fun _ ↦ norm_nonneg _)
    (hfu.intervalIntegrable_of_mem_Icc ha ht) ?_ hE
  filter_upwards [hwu'] with r hr
  rw [hr, ← Submodule.norm_coe]
  exact real_inner_le_norm _ _

/-- **The a priori bound from the energy inequality.** Under the hypotheses of
`TauCeti.norm_sq_add_two_mul_integral_le_sq_of_forall_le`, `‖w t‖ ≤ ‖w a‖ + ∫ₐᵗ ‖f‖`. -/
theorem norm_le_add_integral_of_forall_le (hν : 0 ≤ ν) (hf : IntegrableOn f (Ioo a b))
    (hfu : IntegrableOn (fun s ↦ ⟪f s, (toLpL E 2 μ (u s) : Lp E 2 μ)⟫_ℝ) (Ioo a b))
    (hwu : (fun s ↦ toLpL E 2 μ (u s)) =ᵐ[volume.restrict (Ioo a b)] w) (ht : t ∈ Icc a b)
    (hE : ∀ s ∈ Icc a t, ‖w s‖ ^ 2 + 2 * ν * ∫ r in a..s, gradientForm μ (u r) (u r) ≤
      ‖w a‖ ^ 2 + 2 * ∫ r in a..s, ⟪f r, (toLpL E 2 μ (u r) : Lp E 2 μ)⟫_ℝ) :
    ‖w t‖ ≤ ‖w a‖ + ∫ s in a..t, ‖f s‖ := by
  have hE' := norm_sq_add_two_mul_integral_le_sq_of_forall_le hν hf hfu hwu ht hE
  have hD := two_mul_integral_gradientForm_nonneg (μ := μ) (u := u) hν ht.1
  have hF : 0 ≤ ∫ s in a..t, ‖f s‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  exact (abs_le_of_sq_le_sq' (by linarith) (add_nonneg (norm_nonneg _) hF)).2

end EnergyInequality

section Haar

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Weak solutions of the linear Stokes system** `∂ₜu - ν Δu + ∇p = f + div F`, `div u = 0` on
`(a, b) × E`: functions `u ∈ L²(a, b; H¹_σ(E))` that satisfy the equation weakly in time when tested
against any `v ∈ H¹_σ(E)`. The pressure does not appear, because `v` is solenoidal. The measure `μ`
on `E` must be an additive Haar measure. For another measure, the same identities describe a
different equation, because the solenoidal constraint and the diffusion involve derivatives of `μ`.

The initial value is not part of the definition. It is the value at `a` of the continuous
representative of `TauCeti.IsLinearStokesSolution.exists_continuousOn_ae_eq`. -/
structure IsLinearStokesSolution (ν : ℝ) (f : ℝ → Lp E 2 μ) (F : ℝ → Lp (E →L[ℝ] E) 2 μ)
    (a b : ℝ) (u : ℝ → SolenoidalW1p E 2 μ) : Prop where
  /-- A weak solution lies in `L²(a, b; H¹_σ(E))`. -/
  memLp : MemLp u 2 (volume.restrict (Ioo a b))
  /-- For every `v ∈ H¹_σ(E)`, the function `∫ ⟪u, v⟫` of time has weak derivative
  `∫ ⟪f, v⟫ - ∫ ⟪F, ∇v⟫ - ν ∫ ⟪∇u, ∇v⟫` on `(a, b)`. -/
  hasWeakLineDerivOn (v : SolenoidalW1p E 2 μ) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ⟪(toLpL E 2 μ (u t) : Lp E 2 μ), toLpL E 2 μ v⟫_ℝ)
      (fun t ↦ ⟪f t, toLpL E 2 μ v⟫_ℝ + divergenceL μ (F t) v - ν * gradientForm μ (u t) v) 1

variable {ν a b : ℝ} {f g : ℝ → Lp E 2 μ} {F : ℝ → Lp (E →L[ℝ] E) 2 μ}
  {u u₁ u₂ : ℝ → SolenoidalW1p E 2 μ} {w w₁ w₂ : ℝ → (solenoidalLp E 2 μ).toSubmodule}

namespace IsLinearStokesSolution

/-- **Gradient forces change only the pressure.** A weak solution for the force `f` is also one for
every force `g` with the same Leray projection. This means that, at almost every time, `f - g` is
an `L²` limit of gradients of test functions. -/
theorem congr_lerayProjection (h : IsLinearStokesSolution ν f F a b u)
    (hfg : ∀ᵐ t ∂volume.restrict (Ioo a b), lerayProjection μ (f t) = lerayProjection μ (g t)) :
    IsLinearStokesSolution ν g F a b u where
  memLp := h.memLp
  hasWeakLineDerivOn v := by
    refine (h.hasWeakLineDerivOn v).congr_ae_deriv ?_
    have hv : lerayProjection μ (toLpL E 2 μ v : Lp E 2 μ) = toLpL E 2 μ v :=
      lerayProjection_eq_self_iff.2 (toLpL E 2 μ v).property
    filter_upwards [hfg] with t ht
    rw [← hv, ← inner_lerayProjection_left_eq_right, ht, inner_lerayProjection_left_eq_right]

/-- **The difference of two weak solutions is a weak solution.** The difference of weak solutions
for the data `(f₁, F₁)` and `(f₂, F₂)` is a weak solution for the data `(f₁ - f₂, F₁ - F₂)`. -/
theorem sub {f₁ f₂ : ℝ → Lp E 2 μ} {F₁ F₂ : ℝ → Lp (E →L[ℝ] E) 2 μ}
    (h₁ : IsLinearStokesSolution ν f₁ F₁ a b u₁) (h₂ : IsLinearStokesSolution ν f₂ F₂ a b u₂) :
    IsLinearStokesSolution ν (f₁ - f₂) (F₁ - F₂) a b (u₁ - u₂) where
  memLp := h₁.memLp.sub h₂.memLp
  hasWeakLineDerivOn v := by
    convert (h₁.hasWeakLineDerivOn v).sub (h₂.hasWeakLineDerivOn v) using 1 <;> ext t
    · simp [inner_sub_left]
    · simp only [Pi.sub_apply, inner_sub_left, map_sub, sub_apply]
      ring

/-- The part `div F - ν A u` of the time derivative of a weak solution is square integrable. -/
private theorem memLp_dual (h : IsLinearStokesSolution ν f F a b u)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ divergenceL μ (F t) - (ν • gradientForm μ) (u t)) 2
      (volume.restrict (Ioo a b)) :=
  ((divergenceL μ).comp_memLp' hF).sub ((ν • gradientForm μ).comp_memLp' h.memLp)

/-- In the Gelfand triple, a weak solution has the time derivative `div F - ν A u + ℙf`. -/
private theorem hasWeakLineDerivOn_gelfandDual (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLpL E 2 μ).gelfandDual (toLpL E 2 μ (u t)))
      (fun t ↦ divergenceL μ (F t) - (ν • gradientForm μ) (u t) +
        (toLpL E 2 μ).gelfandDual (solenoidalProjection μ (f t))) 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine hasWeakLineDerivOn_of_forall_clm_comp ?_ ?_
    (fun v : SolenoidalW1p E 2 μ ↦ apply ℝ ℝ v) (fun _ _ hyz ↦ ContinuousLinearMap.ext hyz)
    fun v ↦ ((h.hasWeakLineDerivOn v).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
      (.of_forall fun t ↦ ?_)
  · exact IntegrableOn.locallyIntegrableOn
      ((((toLpL E 2 μ).gelfandDual.comp (toLpL E 2 μ)).comp_memLp' h.memLp).integrable one_le_two)
  · exact IntegrableOn.locallyIntegrableOn
      ((h.memLp_dual hF).integrable one_le_two |>.add
        (((toLpL E 2 μ).gelfandDual.comp (solenoidalProjection μ)).integrable_comp hf))
  · simp
  · simp only [apply_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply]
    ring

omit [μ.IsAddHaarMeasure] [BorelSpace E] in
/-- The squared Hilbert–Schmidt norm of `F ∈ L²(a, b; L²)` is integrable in time. -/
private theorem integrableOn_integral_sq_hilbertSchmidtNorm
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun r ↦ ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ) (Ioo a b) := by
  set Q := (hilbertSchmidtInnerSL (W := E) (V := E)).lpPairing μ 2 2
  refine Integrable.congr (memLp_one_iff_integrable.1 (Q.memLp_of_bilin 1 hF hF))
    (.of_forall fun r ↦ ?_)
  simp only [Q, lpPairing_eq_integral, hilbertSchmidtInnerSL_apply, hilbertSchmidtInnerL_apply,
    hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]

/-- The pairing of the force with a continuous function of time is integrable. -/
private theorem integrableOn_inner (hf : IntegrableOn f (Ioo a b)) (hw : ContinuousOn w (Icc a b)) :
    IntegrableOn (fun r ↦ ⟪f r, w r⟫_ℝ) (Ioo a b) :=
  (innerSL ℝ (E := Lp E 2 μ)).integrableOn_of_bilin_of_continuousOn_of_ae_mem hf
    (continuous_subtypeVal.comp_continuousOn hw) isCompact_Icc
    (ae_restrict_of_forall_mem measurableSet_Ioo Ioo_subset_Icc_self)

/-- **A weak solution of the linear Stokes system is continuous in time.** If
`f ∈ L¹(a, b; L²)` and `F ∈ L²(a, b; L²)`, then a weak solution agrees almost everywhere on
`(a, b)` with a function continuous on `[a, b]` with values in `L²_σ(E)`. -/
theorem exists_continuousOn_ae_eq (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    ∃ w : ℝ → (solenoidalLp E 2 μ).toSubmodule, ContinuousOn w (Icc a b) ∧
      (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w := by
  have hPf : IntegrableOn (fun t ↦ solenoidalProjection μ (f t)) (Ioo a b) :=
    (solenoidalProjection μ).integrable_comp hf
  have hd := h.memLp_dual hF
  exact HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add
    (h.hasWeakLineDerivOn_gelfandDual hf hF) h.memLp hd hPf

/-- **The energy equality for the linear Stokes system.** The continuous representative `w` of a
weak solution `u` satisfies, for all `s, t ∈ [a, b]`,
`‖w t‖² + 2ν ∫ₛᵗ ‖∇u‖² = ‖w s‖² + 2 ∫ₛᵗ ⟪f, w⟫ - 2 ∫ₛᵗ ⟪F, ∇u⟫`, with `L²` norms and inner products
in space. Here `‖∇u‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal, and `-⟪F, ∇u⟫` is
`TauCeti.SolenoidalW1p.divergenceL`. -/
theorem norm_sq_add_two_mul_integral_eq (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ r in s..t, gradientForm μ (u r) (u r) =
      ‖w s‖ ^ 2 + 2 * (∫ r in s..t, ⟪f r, w r⟫_ℝ) + 2 * ∫ r in s..t, divergenceL μ (F r) (u r) := by
  have hPf : IntegrableOn (fun t ↦ solenoidalProjection μ (f t)) (Ioo a b) :=
    (solenoidalProjection μ).integrable_comp hf
  have hd := h.memLp_dual hF
  have hid := HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_add
    (h.hasWeakLineDerivOn_gelfandDual hf hF) h.memLp hd hPf hw hae hs ht
  have hD : IntegrableOn (fun r ↦ ν * gradientForm μ (u r) (u r)) (Ioo a b) :=
    h.memLp.integrable_gradientForm_self.const_mul ν
  have hFu : IntegrableOn (fun r ↦ divergenceL μ (F r) (u r)) (Ioo a b) :=
    ((divergenceL μ).comp_memLp' hF).integrable_apply h.memLp
  have hfw : IntegrableOn (fun r ↦ ⟪f r, w r⟫_ℝ) (Ioo a b) := integrableOn_inner hf hw
  have hFD : IntegrableOn (fun r ↦ divergenceL μ (F r) (u r) - ν * gradientForm μ (u r) (u r))
      (Ioo a b) := hFu.sub hD
  simp only [sub_apply, smul_apply, smul_eq_mul, solenoidalProjection_def,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at hid
  rw [intervalIntegral.integral_add (hFD.intervalIntegrable_of_mem_Icc hs ht)
    (hfw.intervalIntegrable_of_mem_Icc hs ht), intervalIntegral.integral_sub
    (hFu.intervalIntegrable_of_mem_Icc hs ht) (hD.intervalIntegrable_of_mem_Icc hs ht),
    intervalIntegral.integral_const_mul] at hid
  linarith

/-- The squared form of `TauCeti.IsLinearStokesSolution.norm_add_sqrt_le`. -/
private theorem norm_sq_add_mul_integral_le (hν : 0 < ν) (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + ν * ∫ r in a..t, gradientForm μ (u r) (u r) ≤
      2 * (‖w a‖ ^ 2 + ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ) +
        4 * (∫ r in a..t, ‖f r‖) ^ 2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have htb : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hD : IntegrableOn (fun r ↦ gradientForm μ (u r) (u r)) (Ioo a b) :=
    h.memLp.integrable_gradientForm_self
  have hdiv : IntegrableOn (fun r ↦ divergenceL μ (F r) (u r)) (Ioo a b) :=
    ((divergenceL μ).comp_memLp' hF).integrable_apply h.memLp
  have hK := integrableOn_integral_sq_hilbertSchmidtNorm hF
  have hfw : IntegrableOn (fun r ↦ ⟪f r, w r⟫_ℝ) (Ioo a b) := integrableOn_inner hf hw
  have hfn : IntegrableOn (fun r ↦ ‖f r‖) (Ioo a b) := hf.norm
  have key := sq_add_le_of_sq_add_le_add_integral (φ := fun s ↦ ‖w s‖) (G := fun r ↦ ‖f r‖)
    (ψ := fun s ↦ ν * ∫ r in a..s, gradientForm μ (u r) (u r)) (K := 0)
    (X := ‖w a‖ ^ 2 + ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ) ht.1
    (hw.norm.mono htb)
    (fun _ _ ↦ norm_nonneg _) (fun s hs ↦ mul_nonneg hν.le
      (intervalIntegral.integral_nonneg hs.1 fun r _ ↦ gradientForm_self_nonneg (u r)))
    (hfn.intervalIntegrable_of_mem_Icc ha ht) (fun _ _ ↦ norm_nonneg _) le_rfl fun s hs ↦ ?_
  · simpa using key
  have hs' := htb hs
  have henergy := h.norm_sq_add_two_mul_integral_eq hf hF hw hae ha hs'
  -- Young's inequality for the forcing `div F`, and Cauchy–Schwarz for `f`.
  have h₁ : 2 * ∫ r in a..s, divergenceL μ (F r) (u r) ≤
      ν * (∫ r in a..s, gradientForm μ (u r) (u r)) +
        ν⁻¹ * ∫ r in a..s, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ := by
    have hD' := (hD.intervalIntegrable_of_mem_Icc ha hs').const_mul ν
    have hK' := (hK.intervalIntegrable_of_mem_Icc ha hs').const_mul ν⁻¹
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hD' hK']
    exact intervalIntegral.integral_mono_on hs.1
      ((hdiv.intervalIntegrable_of_mem_Icc ha hs').const_mul 2) (hD'.add hK')
      fun r _ ↦ two_mul_divergenceL_le hν (F r) (u r)
  have h₂ : 2 * ∫ r in a..s, ⟪f r, w r⟫_ℝ ≤ ∫ r in a..s, 2 * (‖f r‖ * ‖w r‖) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs.1
      ((hfw.intervalIntegrable_of_mem_Icc ha hs').const_mul 2)
      (((hfn.intervalIntegrable_of_mem_Icc ha hs').mul_continuousOn ?_).const_mul 2) fun r _ ↦ ?_
    · rw [uIcc_of_le hs.1]
      exact hw.norm.mono (Icc_subset_Icc_right hs'.2)
    · rw [← Submodule.norm_coe]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two
  have h₃ : ∫ r in a..s, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ ≤
      ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (.of_forall fun r ↦ integral_nonneg fun x ↦ by positivity)
      (hK.intervalIntegrable_of_mem_Icc ha ht)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (inv_nonneg.2 hν.le)
  simp only [zero_mul, zero_add]
  linarith

/-- **The energy estimate for the linear Stokes system.** The continuous representative `w` of a
weak solution `u` satisfies, for every `t ∈ [a, b]`,
`‖w t‖ + √ν ‖∇u‖_{L²(a, t; L²)} ≤ 3 (‖w a‖ + ‖f‖_{L¹(a, t; L²)} + ν^{-1/2} ‖F‖_{L²(a, t; L²)})`.
The factors `√ν` and `ν^{-1/2}` are written inside the square roots. -/
theorem norm_add_sqrt_le (hν : 0 < ν) (h : IsLinearStokesSolution ν f F a b u)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ + √(ν * ∫ r in a..t, gradientForm μ (u r) (u r)) ≤
      3 * (‖w a‖ + (∫ r in a..t, ‖f r‖) +
        √(ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ)) := by
  have hsq := h.norm_sq_add_mul_integral_le hν hf hF hw hae ht
  have hD : 0 ≤ ν * ∫ r in a..t, gradientForm μ (u r) (u r) :=
    mul_nonneg hν.le
      (intervalIntegral.integral_nonneg ht.1 fun r _ ↦ gradientForm_self_nonneg (u r))
  have hK : 0 ≤ ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ :=
    mul_nonneg (inv_nonneg.2 hν.le) (intervalIntegral.integral_nonneg ht.1 fun r _ ↦
      integral_nonneg fun x ↦ by positivity)
  have hf₀ : 0 ≤ ∫ r in a..t, ‖f r‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  set D := ν * ∫ r in a..t, gradientForm μ (u r) (u r)
  set K := ν⁻¹ * ∫ r in a..t, ∫ x, (F r x).hilbertSchmidtNorm ^ 2 ∂μ
  set Y := ∫ r in a..t, ‖f r‖
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (‖w t‖ + √D) ^ 2 ≤ 2 * (‖w t‖ ^ 2 + √D ^ 2) := add_sq_le
    _ ≤ 2 * (2 * (‖w a‖ ^ 2 + √K ^ 2) + 4 * Y ^ 2) := by
        rw [sq_sqrt hD, sq_sqrt hK]
        gcongr
    _ ≤ 9 * (‖w a‖ ^ 2 + Y ^ 2 + √K ^ 2) := by
        linarith [sq_nonneg ‖w a‖, sq_nonneg Y, sq_nonneg √K]
    _ ≤ 9 * (‖w a‖ ^ 2 + Y ^ 2 + √K ^ 2) + 18 * (‖w a‖ * Y + Y * √K + ‖w a‖ * √K) :=
        le_add_of_nonneg_right (by positivity)
    _ = (3 * (‖w a‖ + Y + √K)) ^ 2 := by ring

/-- **Uniqueness for the linear Stokes system.** If the continuous representatives of two weak
solutions agree at `a`, then they agree on `[a, b]`, and the solutions agree almost everywhere on
`(a, b)`. -/
theorem eqOn_and_ae_eq (hν : 0 < ν) (h₁ : IsLinearStokesSolution ν f F a b u₁)
    (h₂ : IsLinearStokesSolution ν f F a b u₂)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hw₁ : ContinuousOn w₁ (Icc a b))
    (hae₁ : (fun t ↦ toLpL E 2 μ (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b))
    (hae₂ : (fun t ↦ toLpL E 2 μ (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) ∧ u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ :=
  HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_add (A := fun _ ↦ ν • gradientForm μ)
    (f := fun t ↦ divergenceL μ (F t)) (g := fun t ↦ solenoidalProjection μ (f t))
    (d₁ := fun t ↦ divergenceL μ (F t) - (ν • gradientForm μ) (u₁ t))
    (d₂ := fun t ↦ divergenceL μ (F t) - (ν • gradientForm μ) (u₂ t))
    (h₁.hasWeakLineDerivOn_gelfandDual hf hF)
    (h₂.hasWeakLineDerivOn_gelfandDual hf hF) h₁.memLp (h₁.memLp_dual hF) h₂.memLp
    (h₂.memLp_dual hF) hν hν.le (.of_forall fun _ ↦ mul_norm_sq_sub_le_smul_gradientForm hν.le)
    (.of_forall fun _ ↦ sub_add_cancel _ _) (.of_forall fun _ ↦ sub_add_cancel _ _) hw₁ hae₁ hw₂
    hae₂ h₀

/-- **Symmetric operators map weak solutions to weak solutions.** Let `T` be symmetric on `L²` and
`D` symmetric for the integrated Hilbert–Schmidt pairing, and let `T` induce an operator on
`H¹_σ(E)` that acts on weak derivatives by `D` (`TauCeti.SolenoidalW1p.mapL`). If `u` is a weak
solution on `(a, b)` with data `f` and `F`, then `T u` is a weak solution with data `T f` and
`D F`. -/
theorem mapL (h : IsLinearStokesSolution ν f F a b u) {T : Lp E 2 μ →L[ℝ] Lp E 2 μ}
    {D : Lp (E →L[ℝ] E) 2 μ →L[ℝ] Lp (E →L[ℝ] E) 2 μ}
    {hT : ∀ g ∈ solenoidalLp E 2 μ, T g ∈ solenoidalLp E 2 μ}
    {hD : ∀ (g : Lp E 2 μ) (G : Lp (E →L[ℝ] E) 2 μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G)}
    (hTs : ∀ f g, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ)
    (hDs : ∀ G₁ G₂ : Lp (E →L[ℝ] E) 2 μ,
      ∫ x, (D G₁ x).hilbertSchmidtInner (G₂ x) ∂μ = ∫ x, (G₁ x).hilbertSchmidtInner (D G₂ x) ∂μ) :
    IsLinearStokesSolution ν (fun r ↦ T (f r)) (fun r ↦ D (F r)) a b
      (fun r ↦ SolenoidalW1p.mapL T D hT hD (u r)) where
  memLp := (SolenoidalW1p.mapL T D hT hD).comp_memLp' h.memLp
  hasWeakLineDerivOn v := by
    refine ((h.hasWeakLineDerivOn (SolenoidalW1p.mapL T D hT hD v)).congr_ae
      (.of_forall fun r ↦ (inner_mapL hTs (u r) v).symm)).congr_ae_deriv (.of_forall fun r ↦ ?_)
    simp only
    rw [divergenceL_mapL hDs, gradientForm_mapL hDs, coe_toLpL_mapL, hTs]

end IsLinearStokesSolution

/-- **Existence for the linear Stokes system.** For `ν > 0`, `f ∈ L¹(a, b; L²(E; E))`,
`F ∈ L²(a, b; L²)` and `u₀ ∈ L²_σ(E)` there is a weak solution on `(a, b)` whose continuous
representative `w` starts at `w a = u₀`. It is unique by
`TauCeti.IsLinearStokesSolution.eqOn_and_ae_eq`. -/
theorem exists_isLinearStokesSolution (hν : 0 < ν) (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b)) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (u₀ : (solenoidalLp E 2 μ).toSubmodule) :
    ∃ (u : ℝ → SolenoidalW1p E 2 μ) (w : ℝ → (solenoidalLp E 2 μ).toSubmodule),
      IsLinearStokesSolution ν f F a b u ∧ ContinuousOn w (Icc a b) ∧
        (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧ w a = u₀ := by
  obtain ⟨u, w, hu, -, hd, hw, hae, hw₀⟩ := exists_hasWeakLineDerivOn_gelfandDual_add
    (A := fun _ ↦ ν • gradientForm μ) (denseRange_toLpL (p := 2) ENNReal.ofNat_ne_top) hab
    (fun _ _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ le_rfl) hν
    (.of_forall fun _ ↦ mul_norm_sq_sub_le_smul_gradientForm hν.le)
    (f := fun t ↦ divergenceL μ (F t)) (g := fun t ↦ solenoidalProjection μ (f t))
    ((divergenceL μ).comp_memLp' hF) ((solenoidalProjection μ).integrable_comp hf) u₀
  refine ⟨u, w, ⟨hu, fun v ↦ ?_⟩, hw, hae, hw₀⟩
  refine ((hd.clm_comp (apply ℝ ℝ v)).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
    (.of_forall fun t ↦ ?_)
  · simp
  · simp only [apply_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply]
    ring

end Haar

/-! ### The Stokes operator and Duhamel's formula -/

section Duhamel

open Semigroups
open scoped Laplacian Gradient NNReal Distributions

namespace SolenoidalW1p

/-- If the weak derivative of `v ∈ H¹_σ(E)` is the Leray projection of `D`, column by column, then
`∫ ⟪∇u, ∇v⟫ = ∫ ⟪∇u, D⟫` for every `u ∈ H¹_σ(E)`: the columns of `∇u` are solenoidal. -/
theorem gradientForm_eq_integral_of_compLpL_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    (u v : SolenoidalW1p E 2 μ) {D : Lp (E →L[ℝ] E) 2 μ}
    (hv : ∀ w, (apply ℝ E w).compLpL 2 μ (weakFDerivL E 2 μ v) =
      lerayProjection μ ((apply ℝ E w).compLpL 2 μ D)) :
    gradientForm μ u v = ∫ x, (weakFDerivL E 2 μ u x).hilbertSchmidtInner (D x) ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  -- The columns of `∇u` are weak derivatives of the solenoidal field `u`, so they are solenoidal.
  have hcol (i) : lerayProjection μ ((apply ℝ E (b i)).compLpL 2 μ (weakFDerivL E 2 μ u)) =
      (apply ℝ E (b i)).compLpL 2 μ (weakFDerivL E 2 μ u) := by
    refine lerayProjection_eq_self_iff.2 (HasWeakLineDerivOn.mem_solenoidalLp (v := b i) ?_
      (toLpL E 2 μ u).property)
    exact ((hasWeakFDerivOn u).hasWeakLineDerivOn (b i)).congr_ae_deriv
      (ae_restrict_of_ae ((apply ℝ E (b i)).coeFn_compLpL _).symm)
  rw [gradientForm_apply_apply, Lp.integral_hilbertSchmidtInner_eq_sum_inner _ _ b,
    Lp.integral_hilbertSchmidtInner_eq_sum_inner _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv, ← inner_lerayProjection_left_eq_right, hcol]

/-- **The weak Stokes operator is minus the Laplacian.** The weak Stokes operator `-ℙΔ`, given by
the form `v ↦ ∫ ⟪∇u, ∇v⟫` on solenoidal fields, agrees with `-Δ`, so for `ν > 0` the generator `νΔ`
of the Stokes semigroup is `ν` times the Laplacian; for `ν = 0` it is `0`. Let `u ∈ H¹_σ(E)` and
`g ∈ L²(E; E)`, for Lebesgue measure. If `∫ ⟪∇u, ∇v⟫ = -∫ ⟪g, v⟫` for every `v ∈ H¹_σ(E)`, that is,
if `Δu = g` when tested against solenoidal fields, then `Δu = ℙg` in the sense of distributions.
The solenoidal test fields do not see the gradient part `g - ℙg` of `g`. -/
theorem mem_graph_weakLaplacianLp_of_forall_gradientForm_eq
    {u : SolenoidalW1p E 2 (volume : Measure E)} {g : Lp E 2 (volume : Measure E)}
    (h : ∀ v, gradientForm volume u v = -⟪g, (toLpL E 2 volume v : Lp E 2 volume)⟫_ℝ) :
    ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), lerayProjection volume g) ∈
      (weakLaplacianLp E E 2).graph := by
  rw [mem_graph_weakLaplacianLp_iff]
  intro φ
  refine ext_inner_left ℝ fun e ↦ ?_
  have hu := hasWeakFDerivOn u
  -- The test field `ψ = φ e`, whose derivative at `x` is `y ↦ ⟪∇φ x, y⟫ e`.
  set ψ : E → E := fun x ↦ (φ : E → ℝ) x • e
  have hψ : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by exact_mod_cast le_top)).smul contDiff_const
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.smul_right
  have hψ₁ : MemLp ψ 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using φ.memLp_smul_const (μ := volume) e
  have hψ₂ : MemLp (fderiv ℝ ψ) 2 volume :=
    (hψ.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hψc.fderiv (𝕜 := ℝ))
  have hψD : HasWeakFDerivOn volume ⊤ (hψ₁.toLp ψ : E → E) (hψ₂.toLp (fderiv ℝ ψ)) :=
    (hψ.contDiffOn.hasWeakFDerivOn_fderiv.congr_ae (ae_restrict_of_ae hψ₁.coeFn_toLp.symm))
      |>.congr_ae_deriv (ae_restrict_of_ae hψ₂.coeFn_toLp.symm)
  have hfd (x) (y : E) : fderiv ℝ ψ x y = ⟪∇ (φ : E → ℝ) x, y⟫_ℝ • e := by
    rw [fderiv_smul_const ((φ.contDiff.differentiable (by simp)) x), smulRight_apply,
      ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  -- Its Leray projection lies in `H¹_σ(E)`.
  obtain ⟨D', hD', hD'w⟩ := hψD.exists_lerayProjection
  obtain ⟨v, hv, hvD⟩ := exists_toLpL_eq_and_weakFDerivL_eq
    (lerayProjection_apply_mem (hψ₁.toLp ψ)) hD'
  have hgrad : gradientForm volume u v =
      ∫ x, ⟪e, weakFDerivL E 2 volume u x (∇ (φ : E → ℝ) x)⟫_ℝ := by
    rw [gradientForm_eq_integral_of_compLpL_eq u v (D := hψ₂.toLp (fderiv ℝ ψ))
      (by simpa only [hvD] using hD'w)]
    refine integral_congr_ae ?_
    filter_upwards [hψ₂.coeFn_toLp] with x hx
    -- `∇ψ x` is the rank-one map `y ↦ ⟪∇φ x, y⟫ e`, so the pairing contracts `∇u x` against it.
    have hrank : (innerₗ E).compl₁₂ (weakFDerivL E 2 volume u x : E →ₗ[ℝ] E)
        (fderiv ℝ ψ x : E →ₗ[ℝ] E) =
          ((innerₗ E).comp (weakFDerivL E 2 volume u x : E →ₗ[ℝ] E)).compl₂
            ((innerₗ E (∇ (φ : E → ℝ) x)).smulRight e) :=
      LinearMap.ext₂ fun y z ↦ by simp [hfd]
    rw [hx, hilbertSchmidtInner_def, hrank, LinearMap.BilinMap.metricTrace_compl₂_innerₗ_smulRight]
    simp [real_inner_comm e]
  -- On the left, `Δu` tested against `ψ` is `-∫ ⟪e, ∇u (∇φ)⟫`.
  have hΔ : ⟪e, ∫ x, Δ (φ : E → ℝ) x • (toLpL E 2 volume u : Lp E 2 volume) x⟫_ℝ =
      -∫ x, ⟪e, weakFDerivL E 2 volume u x (∇ (φ : E → ℝ) x)⟫_ℝ := by
    have he := hu.clm_comp (innerSL ℝ e)
    rw [← integral_inner (TestFunction.integrable_laplacian_smul φ le_top hu.locallyIntegrableOn)]
    simpa only [real_inner_smul_right, smul_eq_mul, comp_apply, innerSL_apply_apply] using
      he.integral_laplacian_smul_eq_neg_integral_apply_gradient φ
  rw [hΔ, ← integral_inner (φ.integrable_smul
      (((Lp.memLp (lerayProjection volume g)).locallyIntegrable one_le_two).locallyIntegrableOn _)),
    ← hgrad, h, neg_neg, hv, real_inner_comm, inner_lerayProjection_left_eq_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ₁.coeFn_toLp] with x hx
  rw [hx, real_inner_smul_left, real_inner_smul_right]

/-- The Laplacian of a field of `W^{1,p}_σ(E)` is solenoidal: if `Δu = L ∈ Lᵖ` with `p ≠ ∞`, then
`L ∈ Lᵖ_σ(E)`. -/
theorem mem_solenoidalLp_of_mem_graph {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {u : SolenoidalW1p E p (volume : Measure E)} {L : Lp E p (volume : Measure E)}
    (hL : ((toLpL E p volume u : Lp E p (volume : Measure E)), L) ∈
      (weakLaplacianLp E E p).graph) :
    L ∈ solenoidalLp E p (volume : Measure E) :=
  mem_solenoidalLp_of_mem_graph_weakLaplacianLp hp hL (toLpL E p volume u).property

/-- Riesz representation for the coercive form `∫ ⟪∇x, ∇y⟫ + ⟪x, y⟫` on `H¹_σ(E)`: it represents
every `w ∈ L²_σ(E)`. -/
private theorem exists_gradientForm_add_inner_eq
    (w : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
    ∃ z : SolenoidalW1p E 2 (volume : Measure E), ∀ y, gradientForm volume z y +
      ⟪(toLpL E 2 volume z : Lp E 2 (volume : Measure E)), toLpL E 2 volume y⟫_ℝ =
        ⟪(w : Lp E 2 (volume : Measure E)), toLpL E 2 volume y⟫_ℝ := by
  -- The form `A₁ = A + ι* ι` is coercive and symmetric. `H¹_σ(E)` carries no inner product, so
  -- Lax–Milgram is the dual-forcing map of the Hermitian form of `A₁`.
  set A₁ := (1 : ℝ) • gradientForm (volume : Measure E) +
    (1 : ℝ) • (toLpL E 2 (volume : Measure E)).gelfandDual.comp (toLpL E 2 volume)
  have hA₁ (x y : SolenoidalW1p E 2 (volume : Measure E)) : A₁ x y = gradientForm volume x y +
      ⟪(toLpL E 2 volume x : Lp E 2 (volume : Measure E)), toLpL E 2 volume y⟫_ℝ := by
    simp [A₁, gelfandDual_apply, Submodule.coe_inner]
  have hsymm (x y : SolenoidalW1p E 2 (volume : Measure E)) : A₁ x y = A₁ y x := by
    rw [hA₁, hA₁, gradientForm_comm, real_inner_comm]
  have hcoer : IsCoercive A₁ :=
    (toLpL E 2 (volume : Measure E)).isCoercive_add_smul_gelfandDual_comp one_pos
      (mul_norm_sq_sub_le_smul_gradientForm zero_le_one)
  refine ⟨hcoer.coerciveHermitianForm.dualForcing ((toLpL E 2 volume).gelfandDual w), fun y ↦ ?_⟩
  have h1 := hcoer.coerciveHermitianForm.form_dualForcing_apply
    ((toLpL E 2 (volume : Measure E)).gelfandDual w) y
  rwa [IsCoercive.coerciveHermitianForm_form_apply, hsymm y, add_self_div_two, hA₁,
    gelfandDual_apply, Submodule.coe_inner] at h1

/-- **The Laplacian tested against `H¹_σ`.** Let `u ∈ H¹_σ(E)` have weak Laplacian `Δu = L ∈ L²`.
Then `∫ ⟪∇u, ∇v⟫ = -⟪L, v⟫` for every `v ∈ H¹_σ(E)`. This is the converse of
`TauCeti.SolenoidalW1p.mem_graph_weakLaplacianLp_of_forall_gradientForm_eq`: by Lax–Milgram there
is `z ∈ H¹_σ(E)` with `∫ ⟪∇z, ∇v⟫ + ⟪z, v⟫ = ⟪u - L, v⟫` for every `v`, so `Δz = z - u + L`, and
`Δ(z - u) = z - u` forces `z = u`. -/
theorem gradientForm_eq_neg_inner_of_mem_graph {u : SolenoidalW1p E 2 (volume : Measure E)}
    {L : Lp E 2 (volume : Measure E)}
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph)
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume u v = -⟪L, (toLpL E 2 volume v : Lp E 2 (volume : Measure E))⟫_ℝ := by
  -- There is `z` with `∫ ⟪∇z, ∇y⟫ + ⟪z, y⟫ = ⟪u - L, y⟫` for every `y`.
  set w : (solenoidalLp E 2 (volume : Measure E)).toSubmodule :=
    toLpL E 2 volume u - ⟨L, mem_solenoidalLp_of_mem_graph ENNReal.ofNat_ne_top hL⟩
  obtain ⟨z, hz⟩ := exists_gradientForm_add_inner_eq w
  -- So `Δz = z - u + L`, and `Δ(z - u) = z - u` forces `z = u`.
  have hgz (y : SolenoidalW1p E 2 (volume : Measure E)) : gradientForm volume z y =
      -⟪((toLpL E 2 volume z - w : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
        Lp E 2 (volume : Measure E)), toLpL E 2 volume y⟫_ℝ := by
    rw [Submodule.coe_sub, inner_sub_left]
    linarith [hz y]
  have hmem := mem_graph_weakLaplacianLp_of_forall_gradientForm_eq hgz
  rw [lerayProjection_eq_self_iff.2 (toLpL E 2 volume z - w).property] at hmem
  have hsub := (weakLaplacianLp E E 2).graph.sub_mem hmem hL
  have hzw : ((toLpL E 2 volume z - w : (solenoidalLp E 2 (volume : Measure E)).toSubmodule) :
      Lp E 2 (volume : Measure E)) - L =
      (toLpL E 2 volume z : Lp E 2 (volume : Measure E)) - toLpL E 2 volume u := by
    simp only [w, Submodule.coe_sub]
    abel
  rw [Prod.mk_sub_mk, hzw] at hsub
  have h0 := eq_zero_of_mem_graph_weakLaplacianLp_smul (c := 1)
    (f := (toLpL E 2 volume z : Lp E 2 (volume : Measure E)) -
      (toLpL E 2 volume u : Lp E 2 (volume : Measure E))) one_pos
    (by rwa [one_smul])
  have hzu : z = u := toLpL_injective (Subtype.ext (sub_eq_zero.1 h0))
  rw [← hzu, hgz v]
  congr 2
  simp only [w, hzu, Submodule.coe_mk, sub_sub_cancel]

end SolenoidalW1p

namespace IsLinearStokesSolution

variable {ν : ℝ≥0} {a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

/-- The integrated weak equation: for `t ∈ [a, b]` and `v ∈ H¹_σ(E)`,
`ν ∫ₐᵗ ⟪∇u, ∇v⟫ = -⟪w t - w a - ∫ₐᵗ ℙf, v⟫`. -/
private theorem gradientForm_integral_eq (h : IsLinearStokesSolution ν f 0 a b u)
    (hPf : IntegrableOn (fun s ↦ solenoidalProjection volume (f s)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    (ν : ℝ) * gradientForm volume (∫ s in Ioc a t, u s) v =
      -⟪w t - w a - ∫ s in Ioc a t, solenoidalProjection volume (f s), toLpL E 2 volume v⟫_ℝ := by
  set J := toLpL E 2 (volume : Measure E)
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hF : MemLp (0 : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)) 2
      (volume.restrict (Ioo a b)) := MemLp.zero
  have hu : IntegrableOn u (Ioo a b) := h.memLp.integrable one_le_two
  have hut := hu.mono_set hsub
  -- `u` also solves the system for the force `ℙf`, which is integrable.
  have h' := h.congr_lerayProjection (g := fun s ↦ lerayProjection volume (f s))
    (ae_of_all _ fun s ↦ (lerayProjection_lerayProjection _).symm)
  have hf' : Integrable (fun s ↦ lerayProjection volume (f s)) (volume.restrict (Ioo a b)) := by
    simpa only [Submodule.coe_subtypeL, Submodule.coe_subtype, Function.comp_def,
      coe_solenoidalProjection] using (Submodule.subtypeL _).integrable_comp hPf
  have hP (s : ℝ) : solenoidalProjection volume (lerayProjection volume (f s)) =
      solenoidalProjection volume (f s) :=
    Subtype.ext (by simp only [coe_solenoidalProjection, lerayProjection_lerayProjection])
  have hPf' : IntegrableOn (fun s ↦ solenoidalProjection volume (lerayProjection volume (f s)))
      (Ioo a b) := by
    simpa only [hP] using hPf
  have hd' := ((h.memLp_dual hF).integrable one_le_two).add (J.gelfandDual.integrable_comp hPf')
  have hftc := (h'.hasWeakLineDerivOn_gelfandDual hf' hF).integral_eq_sub hd'
    (J.gelfandDual.continuous.comp_continuousOn hw) (hae.fun_comp J.gelfandDual)
    (left_mem_Icc.2 (ht.1.trans ht.2)) ht
  simp only [Pi.zero_apply, map_zero, zero_sub, hP] at hftc
  have h₁ : IntegrableOn (fun r ↦ -((ν : ℝ) • gradientForm volume) (u r)) (Ioo a t) :=
    (((ν : ℝ) • gradientForm volume).integrable_comp hut).neg
  have h₂ : IntegrableOn (fun r ↦ J.gelfandDual (solenoidalProjection volume (f r))) (Ioo a t) :=
    J.gelfandDual.integrable_comp (hPf.mono_set hsub)
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    integral_add h₁ h₂, integral_neg,
    ((ν : ℝ) • gradientForm volume).integral_comp_comm hut,
    J.gelfandDual.integral_comp_comm (hPf.mono_set hsub)] at hftc
  have hv := congrArg (fun φ : StrongDual ℝ (SolenoidalW1p E 2 volume) ↦ φ v) hftc
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, sub_apply, Function.comp_apply,
    gelfandDual_apply] at hv
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, inner_sub_left, inner_sub_left]
  linarith

/-- **Weak solutions are mild solutions.** Let `ν ≥ 0` and let `f` have `ℙf ∈ L¹(a, b; L²_σ(E))`.
The continuous representative `w` of a weak solution of the linear Stokes system with `F = 0`
satisfies the integrated equation of `w' = ν Δw + ℙf`: for `t ∈ [a, b]`, the integral `∫ₐᵗ w` lies
in the domain of the generator of the Stokes semigroup, which sends it to `w t - w a - ∫ₐᵗ ℙf`. -/
theorem mem_graph_generator_stokesSemigroup
    (h : IsLinearStokesSolution ν f 0 a b u)
    (hPf : IntegrableOn (fun s ↦ solenoidalProjection volume (f s)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ((∫ s in Ioc a t, w s), w t - w a - ∫ s in Ioc a t, solenoidalProjection volume (f s)) ∈
      (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).generator.graph := by
  set G := w t - w a - ∫ s in Ioc a t, solenoidalProjection volume (f s)
  rcases eq_or_ne ν 0 with rfl | hν
  · -- Without viscosity, `G = 0` and the Stokes semigroup is the identity, with generator `0`.
    have hG : G = 0 := by
      refine gelfandDual_toLpL_injective (ContinuousLinearMap.ext fun v ↦ ?_)
      have key := h.gradientForm_integral_eq hPf hw hae ht v
      rw [NNReal.coe_zero, zero_mul] at key
      rw [gelfandDual_apply, map_zero, zero_apply]
      linarith
    rw [hG, stokesSemigroup_zero, ContractionSemigroup.id_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.id_generator_eq_zero]
    exact (LinearPMap.mem_graph_iff _).2 ⟨⟨_, Submodule.mem_top⟩, rfl, by simp⟩
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hu : IntegrableOn u (Ioo a b) := h.memLp.integrable one_le_two
  have hut := hu.mono_set hsub
  -- The field of `∫ₐᵗ u` is `∫ₐᵗ w`.
  have hU : toLpL E 2 volume (∫ s in Ioc a t, u s) = ∫ s in Ioc a t, w s := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      ← (toLpL E 2 volume).integral_comp_comm hut]
    exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
      (ae_restrict_of_ae_restrict_of_subset hsub hae))
  have hΔ := SolenoidalW1p.mem_graph_weakLaplacianLp_of_forall_gradientForm_eq
    (u := ∫ s in Ioc a t, u s) (g := ((ν : ℝ)⁻¹ • G : (solenoidalLp E 2 volume).toSubmodule))
    fun v ↦ by
      have hν' : (ν : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hν
      have key := h.gradientForm_integral_eq hPf hw hae ht v
      rw [Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]
      field_simp
      linarith
  rw [lerayProjection_eq_self_iff.2
      ((ν : ℝ)⁻¹ • G : (solenoidalLp E 2 volume).toSubmodule).property,
    hU] at hΔ
  rw [mem_graph_generator_stokesSemigroup_iff _ hν, LinearPMap.smul_graph]
  refine ⟨_, hΔ, ?_⟩
  simp only [LinearMap.prodMap_apply, LinearMap.id_coe, id, LinearMap.smul_apply,
    Submodule.coe_smul, smul_smul, mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hν), one_smul]

/-- **Duhamel's formula for the linear Stokes system.** Let `ν ≥ 0` and let `f` have
`ℙf ∈ L¹(a, b; L²_σ(E))`; the gradient part `f - ℙf`, which the weak equation does not see, need not
be integrable. The continuous representative `w` of a weak solution of `∂ₜu - νΔu + ∇p = f`,
`div u = 0` on `(a, b)` is given by the Stokes semigroup `S_ν`: for every `t ∈ [a, b]`,

`w t = S_ν(t - a) (w a) + ∫_{(a,t]} S_ν(t - s) ℙf(s) ds`. -/
theorem eqOn_stokesSemigroup_add_setIntegral
    (h : IsLinearStokesSolution ν f 0 a b u)
    (hPf : IntegrableOn (fun s ↦ solenoidalProjection volume (f s)) (Ioo a b))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    EqOn w (fun t ↦ (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a) +
      ∫ s in Ioc a t, (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - s)
        (solenoidalProjection volume (f s))) (Icc a b) := by
  refine (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).toStronglyContinuousSemigroup
    |>.eqOn_realOperator_sub_add_setIntegral_of_generator_setIntegral_eq ?_ hw fun t ht ↦ ?_
  · rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  · have hmem := h.mem_graph_generator_stokesSemigroup hPf hw hae ht
    exact ⟨LinearPMap.mem_domain_of_mem_graph hmem, ((LinearPMap.image_iff _).2 hmem).symm⟩

/-- **Forces with no solenoidal part leave the Stokes flow unchanged.** Let `ν ≥ 0` and let `f`
have `ℙf(t) = 0` for almost every `t ∈ (a, b)`, for instance a gradient at every time
(`TauCeti.HasWeakFDerivOn.lerayProjection_eq_zero`); no integrability of `f` is needed. Then the
continuous representative `w` of a weak solution of the linear Stokes system with force `f` and
`F = 0` is the Stokes flow of its initial value: `w t = S_ν(t - a) (w a)` for every `t ∈ [a, b]`.
This is the velocity part of the statement that such a force changes only the pressure; the
pressure is not treated here. -/
theorem eqOn_stokesSemigroup_of_ae_lerayProjection_eq_zero
    (h : IsLinearStokesSolution ν f 0 a b u)
    (hPf : ∀ᵐ t ∂volume.restrict (Ioo a b), lerayProjection volume (f t) = 0)
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    EqOn w (fun t ↦ (stokesSemigroup E (p := 2) ENNReal.ofNat_ne_top ν).realOperator (t - a) (w a))
      (Icc a b) := by
  -- `u` is also a weak solution for the zero force.
  have h0 := h.congr_lerayProjection (g := 0) (by
    filter_upwards [hPf] with t ht
    rw [ht, Pi.zero_apply, map_zero])
  have hP0 : IntegrableOn
      (fun s ↦ solenoidalProjection volume ((0 : ℝ → Lp E 2 (volume : Measure E)) s)) (Ioo a b) :=
    (solenoidalProjection (volume : Measure E)).integrable_comp (integrable_zero _ _ _)
  intro t ht
  rw [h0.eqOn_stokesSemigroup_add_setIntegral hP0 hw hae ht]
  simp only [Pi.zero_apply, map_zero, integral_zero, add_zero]

end IsLinearStokesSolution

end Duhamel

/-! ### Maximal regularity in `L²` -/

section MaximalRegularity

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {f : ℝ → Lp E 2 μ}
  {u : ℝ → SolenoidalW1p E 2 μ} {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}

namespace IsLinearStokesSolution

/-- **Maximal regularity for the linear Stokes system in `L²`.** Let `ν > 0`, let the force be
`f ∈ L²(a, b; L²(E; E))` and `F = 0`, and let the initial value lie in `H¹_σ(E)`: the continuous
representative `w` of a weak solution `u` has `w a = v₀` with `v₀ ∈ H¹_σ(E)`. Then

* the time derivative `d` of `u`, with values in `L²_σ(E)`, lies in `L²(a, b; L²_σ(E))`;
* `ν A u = ℙf - d` for almost every `t`, tested against every `v' ∈ H¹_σ(E)`, where `A` is the
  gradient form: this is the weak Stokes equation, which determines `Δu` only up to a gradient;
* `u` has a representative `v` continuous on `[a, b]` with values in `H¹_σ(E)`, with `v a = v₀`, so
  `u ∈ L^∞(a, b; H¹_σ(E))`;
* the second energy identity `ν ‖∇v(t)‖² - ν ‖∇v(s)‖² = 2 ∫ₛᵗ ⟪ℙf - d, d⟫` holds for all
  `s, t ∈ [a, b]`, and with it the estimate `ν ‖∇v(t)‖² + ∫ₐᵗ ‖d‖² ≤ ν ‖∇v₀‖² + ∫ₐᵗ ‖ℙf‖²`.

Here `‖∇v‖²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. For Lebesgue measure,
`TauCeti.IsLinearStokesSolution.exists_hasWeakLineDerivOn_and_ae_mem_graph_weakLaplacianLp`
identifies `Δu` with the field `ν⁻¹ (d - ℙf)` of `L²(a, b; L²)`. -/
theorem exists_memLp_hasWeakLineDerivOn (hν : 0 < ν) (h : IsLinearStokesSolution ν f 0 a b u)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {v₀ : SolenoidalW1p E 2 μ} (h₀ : w a = toLpL E 2 μ v₀) :
    ∃ (d : ℝ → (solenoidalLp E 2 μ).toSubmodule) (v : ℝ → SolenoidalW1p E 2 μ),
      MemLp d 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ toLpL E 2 μ (u t)) d 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v' : SolenoidalW1p E 2 μ,
        ν * gradientForm μ (u t) v' = ⟪solenoidalProjection μ (f t) - d t, toLpL E 2 μ v'⟫_ℝ) ∧
      ContinuousOn v (Icc a b) ∧ u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        ν * gradientForm μ (v t) (v t) - ν * gradientForm μ (v s) (v s) =
          2 * ∫ r in s..t, ⟪solenoidalProjection μ (f r) - d r, d r⟫_ℝ) ∧
      ∀ t ∈ Icc a b, ν * gradientForm μ (v t) (v t) + ∫ r in a..t, ‖d r‖ ^ 2 ≤
        ν * gradientForm μ v₀ v₀ + ∫ r in a..t, ‖solenoidalProjection μ (f r)‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : SeparableSpace (solenoidalLp E 2 μ).toSubmodule :=
    (denseRange_toLpL (p := 2) ENNReal.ofNat_ne_top).separableSpace (toLpL E 2 μ).continuous
  have hF : MemLp (0 : ℝ → Lp (E →L[ℝ] E) 2 μ) 2 (volume.restrict (Ioo a b)) := MemLp.zero
  have hPf : MemLp (fun t ↦ solenoidalProjection μ (f t)) 2 (volume.restrict (Ioo a b)) :=
    (solenoidalProjection μ).comp_memLp' hf
  have hd' := (h.memLp_dual hF).add ((toLpL E 2 μ).gelfandDual.comp_memLp' hPf)
  -- In the Gelfand triple, `u' + ν A u = ℙf`, and `ν A` satisfies Gårding's inequality.
  obtain ⟨d, v, hd, hdd, hu'd, hv, huv, hva, hid, hle⟩ :=
    HasWeakLineDerivOn.exists_memLp_hasWeakLineDerivOn_of_gelfandDual_of_symm
      (A := ν • gradientForm μ) (β := ν) toLpL_injective
      (fun x y ↦ by simp only [smul_apply, gradientForm_comm x y]) hν
      (mul_norm_sq_sub_le_smul_gradientForm hν.le) hPf
      (h.hasWeakLineDerivOn_gelfandDual (hf.integrable one_le_two) hF) h.memLp hd'
      (.of_forall fun t ↦ by simp only [Pi.zero_apply, map_zero]; abel) hw hae h₀
  refine ⟨d, v, hd, hdd, ?_, hv, huv, hva,
    fun s hs t ht ↦ by simpa only [smul_apply, smul_eq_mul] using hid s hs t ht,
    fun t ht ↦ by simpa only [smul_apply, smul_eq_mul] using hle t ht⟩
  filter_upwards [hu'd] with t ht v'
  have key := DFunLike.congr_fun ht v'
  simp only [Pi.zero_apply, map_zero, zero_sub, add_apply, neg_apply, smul_apply, smul_eq_mul,
    gelfandDual_apply] at key
  rw [inner_sub_left]
  linarith

end IsLinearStokesSolution

/-- **The Laplacian of the solution of the linear Stokes system.** For Lebesgue measure, `ν > 0`,
`f ∈ L²(a, b; L²(E; E))`, `F = 0` and an initial value in `H¹_σ(E)`, the time derivative `d` of a
weak solution `u` lies in `L²(a, b; L²_σ(E))`, and for almost every `t` the field `u(t)` lies in
the domain of the weak Laplacian `TauCeti.weakLaplacianLp`, with `Δu(t) = ν⁻¹ (d t - ℙf(t))`, a
field in `L²(a, b; L²)`. This is the equation `∂ₜu - ν Δu = ℙf` in `L²(a, b; L²)`. Informally, it
gives `u(t) ∈ H²(E)` for almost every `t`, through the identification of the weak Laplacian with
the generator of the heat semigroup (`TauCeti.generator_heatSemigroup_eq_weakLaplacianLp`) and of
the domain of that generator (`TauCeti.mem_domain_heatSemigroup_iff_forall_memSobolev`); this
statement does not prove it. -/
theorem IsLinearStokesSolution.exists_hasWeakLineDerivOn_and_ae_mem_graph_weakLaplacianLp
    {f : ℝ → Lp E 2 (volume : Measure E)} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hν : 0 < ν) (h : IsLinearStokesSolution ν f 0 a b u)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {v₀ : SolenoidalW1p E 2 (volume : Measure E)} (h₀ : w a = toLpL E 2 volume v₀) :
    ∃ d : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule,
      MemLp d 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ toLpL E 2 volume (u t)) d 1 ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)),
        ν⁻¹ • ((d t : Lp E 2 (volume : Measure E)) - lerayProjection volume (f t))) ∈
          (weakLaplacianLp E E 2).graph := by
  obtain ⟨d, -, hd, hdd, heq, -⟩ := h.exists_memLp_hasWeakLineDerivOn hν hf hw hae h₀
  refine ⟨d, hd, hdd, ?_⟩
  filter_upwards [heq] with t ht
  -- The field `ν⁻¹ (d - ℙf)` is solenoidal, so the Leray projection fixes it.
  have hΔ := SolenoidalW1p.mem_graph_weakLaplacianLp_of_forall_gradientForm_eq (u := u t)
    (g := ((ν⁻¹ • (d t - solenoidalProjection volume (f t)) :
      (solenoidalLp E 2 (volume : Measure E)).toSubmodule) : Lp E 2 (volume : Measure E)))
    fun v' ↦ by
      have key := ht v'
      rw [inner_sub_left] at key
      rw [← Submodule.coe_inner, real_inner_smul_left, inner_sub_left]
      field_simp
      linarith
  rwa [lerayProjection_eq_self_iff.2 (ν⁻¹ • (d t - solenoidalProjection volume (f t)) :
      (solenoidalLp E 2 (volume : Measure E)).toSubmodule).property, Submodule.coe_smul,
    Submodule.coe_sub, coe_solenoidalProjection] at hΔ

end MaximalRegularity

end TauCeti
