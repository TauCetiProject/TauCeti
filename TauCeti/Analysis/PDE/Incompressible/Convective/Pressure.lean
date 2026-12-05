/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.PressureOperator
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.SpaceTime
public import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Divergence
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Sobolev
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt

/-!
# The pressure of the convective term in the energy class

Let `E` be a real inner product space of dimension `d ≥ 2`. The pressure of an incompressible
flow with velocity `u` and no force solves `-Δp = ∂ⱼ∂ₖ(uⱼuₖ)`, and the pressure operator
`TauCeti.pressureOperator` gives its solution `p = Π(u ⊗ u) = ∑ⱼₖ RⱼRₖ(uⱼuₖ)`. This file shows that
for `u` in the energy class `L^∞(0, T; L²) ∩ L²(0, T; H¹)` of the Navier–Stokes equations, this
pressure lies in `L^r` of space-time for

`r = 1 + 2 / d`,

that is in `L²((0, T) × E)` for `d = 2` and in `L^{5/3}((0, T) × E)` for `d = 3`. These are the
pressure exponents in the distributional form `∂ₜu + div(u ⊗ u) + ∇p = νΔu + f` of the equations.

For `u ∈ H¹(E; E)` the pressure is `TauCeti.WeakDerivStep.convectivePressure`. Since `d ≥ 2`, the
field lies in `L^{2r}` with `2r = 2 + 4 / d` (`TauCeti.WeakDerivStep.toLpTwoAddFourDivL`), so
`u ⊗ u ∈ L^r` by Hölder's inequality, and `Π` is bounded on `L^r` because `1 < r < ∞`. The pressure
is characterized by its Poisson equation among functions in any Lebesgue space `Lˢ`, `1 ≤ s < ∞`
(`TauCeti.WeakDerivStep.ae_eq_convectivePressure_iff`). It satisfies

`‖Π(u ⊗ u)‖_r ≤ ‖Π‖ ‖u‖_{2r}² ≤ ‖Π‖ C(d)² ‖u‖₂ ^ (4 / (d + 2)) ‖∇u‖₂ ^ (2d / (d + 2))`,

where `‖Π‖` is the norm of the pressure operator on `L^r` and `C(d) = TauCeti.energyClassConst d`.
For a family `u(t)`, the `r`-th power of the pressure is controlled by `‖u(t)‖₂ ^ (4 / d)` times
`‖∇u(t)‖₂²`, so in time it is bounded by the energy norms:

`‖Π(u ⊗ u)‖_{L^r(L^r)} ≤ ‖Π‖ ‖u‖_{L^{2r}(L^{2r})}² ≤
  ‖Π‖ (C(d) ‖u‖_{L^∞(L²)} ^ (2 / (d + 2)) ‖∇u‖_{L²(L²)} ^ (d / (d + 2)))²`.

## The equations with pressure

The weak formulation `TauCeti.IsNavierStokesWeakSolution` is tested only against solenoidal
fields, which do not see the pressure. Tested against all test vector fields `φ`, the equations
`∂ₜu + div(u ⊗ u) + ∇p = νΔu + f` read

`d/dt ∫ ⟪u, φ⟫ = ∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫ + ∫ div φ · p`

weakly in time (`TauCeti.IsNavierStokesSolutionWithPressure`). In dimension `d ∈ {2, 3, 4}`,
every weak solution with a force `f ∈ L¹(a, b; L²)` solves them with the pressure
`p = Π(u ⊗ u) + q`, where `∇q = f - ℙf` is the gradient part of the force, and with
`p = Π(u ⊗ u)` once `f` is replaced by `ℙf`. The pressure `Π(u ⊗ u)` lies in
`L^{1 + 2/d}((a, b) × E)`, but the correction `q` is chosen separately at each time (it is fixed
only up to a constant `c(t)`), and no space-time measurable choice of `q` is constructed here.
Conversely, a family in the energy class that attains its initial value weakly and solves the
equations with `ℙf` and `Π(u ⊗ u)` is a weak solution, so the two formulations are equivalent.

The proof tests the time derivative of `u` in the dual of `H¹_σ(E)` against `v = ℙφ`, which lies
in `H¹_σ(E)`. The columns of `∇u` are solenoidal, so `∫ ⟪∇u, ∇ℙφ⟫ = ∫ ⟪∇u, ∇φ⟫`. For the
convective term, `ℙ div F = div F + ∇(ΠF)` in distributions
(`TauCeti.sum_integral_inner_lineDerivOp_lerayProjectionLp`), applied to `F = u ⊗ u ∈ L²`
(since `u ∈ L⁴`), produces the pressure term `∫ div φ · Π(u ⊗ u)`.

## Main declarations

* `TauCeti.WeakDerivStep.convectivePressure`: the pressure `Π(u ⊗ u) ∈ L^{1 + 2/d}` of
  `u ∈ H¹(E; E)`, `d ≥ 2`.
* `TauCeti.WeakDerivStep.integral_laplacian_mul_convectivePressure`,
  `TauCeti.WeakDerivStep.ae_eq_convectivePressure_iff`: the Poisson equation `-Δp = ∂ⱼ∂ₖ(uⱼuₖ)`,
  which characterizes the pressure.
* `TauCeti.WeakDerivStep.convectivePressure_ae_eq_pressureOperator`: the pressure computed in any
  other `Lᵖ`, `1 < p < ∞`, containing `u ⊗ u`.
* `TauCeti.WeakDerivStep.norm_convectivePressure_le`,
  `TauCeti.WeakDerivStep.norm_convectivePressure_le_mul_rpow`: the bounds by `‖u‖_{2 + 4/d}²` and
  by the norms of `u` and `∇u` in `L²`.
* `TauCeti.WeakDerivStep.eLpNorm_convectivePressure_comp_le`,
  `TauCeti.WeakDerivStep.memLp_convectivePressure_comp`: the energy class controls the pressure
  in `L^{1 + 2/d}(L^{1 + 2/d})`.
* `TauCeti.IsNavierStokesWeakSolution.memLp_convectivePressure`,
  `TauCeti.IsNavierStokesWeakSolution.exists_memLp_prod_ae_ae_eq_convectivePressure`: the pressure
  `Π(u ⊗ u)` of a weak solution on `(a, b)` lies in `L^{1 + 2/d}((a, b) × E)`.
* `TauCeti.IsNavierStokesSolutionWithPressure`: the Navier–Stokes equations with a pressure,
  tested against all test vector fields.
* `TauCeti.IsNavierStokesWeakSolution.isNavierStokesSolutionWithPressure_add` and
  `TauCeti.IsNavierStokesWeakSolution.exists_isNavierStokesSolutionWithPressure_add`: a weak
  solution solves the equations with the pressure `Π(u ⊗ u) + q`, `∇q = f - ℙf`.
* `TauCeti.IsNavierStokesWeakSolution.isNavierStokesSolutionWithPressure` and
  `TauCeti.isNavierStokesWeakSolution_iff_isNavierStokesSolutionWithPressure`: with `ℙf` in place
  of `f`, the pressure is `Π(u ⊗ u)`, and this formulation is equivalent to the weak one.

## References

* T. Tao, *254A, Notes 2: Weak solutions of the Navier–Stokes equations*, 2018.
* G. P. Galdi, *An introduction to the Navier–Stokes initial-boundary value problem*, in
  Fundamental Directions in Mathematical Fluid Mechanics, Birkhäuser, 2000, 1–70.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal Gradient RealInnerProductSpace

namespace TauCeti

namespace WeakDerivStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The pressure of the convective term**, `Π(u ⊗ u) = ∑ⱼₖ RⱼRₖ(uⱼuₖ)` for `u ∈ H¹(E; E)` in
dimension `d ≥ 2`. The tensor `u ⊗ u` lies in `L^{1 + 2/d}` because `u ∈ L^{2 + 4/d}`, and `Π` is
the pressure operator on `L^{1 + 2/d}`. -/
def convectivePressure (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    Lp ℝ (1 + 2 / finrank ℝ E) (volume : Measure E) :=
  pressureOperator (ENNReal.one_lt_one_add_two_div_natCast _)
    (ENNReal.one_add_two_div_natCast_ne_top (by omega))
    ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holder (1 + 2 / finrank ℝ E)
      (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u))

variable (hd : 2 ≤ finrank ℝ E)
  (u : WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))))

/-- The tensor `u ⊗ u` paired with the Hessian of a test function is `⟪u, D(∇φ) u⟫`. -/
private theorem integral_trace_holder_rankOne (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ (∇ (φ : E → ℝ)) x ∘L
        (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holder (1 + 2 / finrank ℝ E)
          (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u) x : E →L[ℝ] E) =
      ∫ x, ⟪prev _ u x, fderiv ℝ (∇ (φ : E → ℝ)) x (prev _ u x)⟫ := by
  refine integral_congr_ae ?_
  filter_upwards [(rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder (r := 1 + 2 / finrank ℝ E)
    (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u), coeFn_toLpTwoAddFourDivL hd u]
    with x h₁ h₂
  rw [h₁, h₂, comp_rankOne, trace_rankOne]

/-- **The Poisson equation for the pressure**, `-Δp = ∂ⱼ∂ₖ(uⱼuₖ)` in distributions:
`∫ Δφ p = -∫ ⟪u, D(∇φ) u⟫` for every test function `φ`. -/
theorem integral_laplacian_mul_convectivePressure (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x * convectivePressure hd u x =
      -∫ x, ⟪prev _ u x, fderiv ℝ (∇ (φ : E → ℝ)) x (prev _ u x)⟫ := by
  rw [convectivePressure, integral_laplacian_mul_pressureOperator,
    integral_trace_holder_rankOne]

/-- **The pressure is characterized by its Poisson equation.** The pressure `Π(u ⊗ u)` is the only
function in a Lebesgue space `Lˢ`, `1 ≤ s < ∞`, that solves `-Δp = ∂ⱼ∂ₖ(uⱼuₖ)` in distributions.
-/
theorem ae_eq_convectivePressure_iff {q : E → ℝ} {s : ℝ≥0∞} (hs₁ : 1 ≤ s) (hs : s ≠ ∞)
    (hq : MemLp q s volume) :
    q =ᵐ[volume] convectivePressure hd u ↔ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x * q x =
        -∫ x, ⟪prev _ u x, fderiv ℝ (∇ (φ : E → ℝ)) x (prev _ u x)⟫ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [convectivePressure, ae_eq_pressureOperator_iff _ _ _ hs₁ hs hq]
  simp only [integral_trace_holder_rankOne]

/-- **The pressure in other Lebesgue spaces.** If the tensor `u ⊗ u` is represented by `F ∈ Lᵖ`,
`1 < p < ∞`, then `Π(u ⊗ u)` is the pressure operator on `Lᵖ` applied to `F`. -/
theorem convectivePressure_ae_eq_pressureOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p)
    (hp : p ≠ ∞) {F : Lp (E →L[ℝ] E) p (volume : Measure E)}
    (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (prev _ u x) (prev _ u x)) :
    convectivePressure hd u =ᵐ[volume] pressureOperator hp₁ hp F := by
  refine pressureOperator_ae_eq _ _ _ _ ?_
  filter_upwards [(rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder (r := 1 + 2 / finrank ℝ E)
    (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u), coeFn_toLpTwoAddFourDivL hd u, hF]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- **Hölder's inequality for the pressure**: `‖Π(u ⊗ u)‖_r ≤ ‖Π‖ ‖u‖_{2r}²` for `r = 1 + 2/d`,
where `‖Π‖` is the norm of the pressure operator on `L^r`, which depends only on `E`. -/
theorem norm_convectivePressure_le :
    ‖convectivePressure hd u‖ ≤
      ‖pressureOperator (E := E) (ENNReal.one_lt_one_add_two_div_natCast (finrank ℝ E))
        (ENNReal.one_add_two_div_natCast_ne_top (by omega))‖ * ‖toLpTwoAddFourDivL hd u‖ ^ 2 := by
  rw [convectivePressure, sq]
  exact norm_pressureOperator_le_of_ae_eq_rankOne _ _ _ _
    ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder _ _)

/-- **The pressure in terms of the energy norms**:
`‖Π(u ⊗ u)‖_r ≤ ‖Π‖ (C(d) ‖u‖₂ ^ (2 / (d + 2)) ‖∇u‖₂ ^ (d / (d + 2)))²` for `r = 1 + 2/d`, with
`C(d) = TauCeti.energyClassConst d`. -/
theorem norm_convectivePressure_le_mul_rpow :
    ‖convectivePressure hd u‖ ≤
      ‖pressureOperator (E := E) (ENNReal.one_lt_one_add_two_div_natCast (finrank ℝ E))
        (ENNReal.one_add_two_div_natCast_ne_top (by omega))‖ *
        (energyClassConst (finrank ℝ E) * ‖prev _ u‖ ^ (2 / (finrank ℝ E + 2) : ℝ) *
          ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ)) ^ 2 := by
  refine (norm_convectivePressure_le hd u).trans ?_
  gcongr
  exact norm_toLpTwoAddFourDivL_apply_le hd u

/-- The pressure depends continuously on `u ∈ H¹(E; E)`. -/
theorem continuous_convectivePressure :
    Continuous (convectivePressure (E := E) hd) := by
  have h : convectivePressure (E := E) hd = fun u ↦ pressureOperator
      (ENNReal.one_lt_one_add_two_div_natCast _) (ENNReal.one_add_two_div_natCast_ne_top (by omega))
      ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holderL volume (2 + 4 / finrank ℝ E)
        (2 + 4 / finrank ℝ E) (1 + 2 / finrank ℝ E)
        (toLpTwoAddFourDivL hd u) (toLpTwoAddFourDivL hd u)) := by
    ext1 u
    rw [convectivePressure, ContinuousLinearMap.holderL_apply_apply]
  rw [h]
  exact (ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous₂ _).comp
    ((toLpTwoAddFourDivL hd).continuous.prodMk (toLpTwoAddFourDivL hd).continuous))

/-! ### The energy class -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- **The energy class controls the pressure in space-time.** An almost everywhere strongly
measurable family `u(t)` in `H¹(E; E)`, indexed by a measure space, satisfies
`‖Π(u ⊗ u)‖_{L^r(L^r)} ≤ ‖Π‖ (C(d) ‖u‖_{L^∞(L²)} ^ (2 / (d + 2)) ‖∇u‖_{L²(L²)} ^ (d / (d + 2)))²`
for `r = 1 + 2/d`, where `‖Π‖` is the norm of the pressure operator on `L^r` and
`C(d) = TauCeti.energyClassConst d`. -/
theorem eLpNorm_convectivePressure_comp_le (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun t ↦ convectivePressure hd (u t)) (1 + 2 / finrank ℝ E) μ ≤
      ENNReal.ofReal ‖pressureOperator (E := E)
        (ENNReal.one_lt_one_add_two_div_natCast (finrank ℝ E))
        (ENNReal.one_add_two_div_natCast_ne_top (by omega))‖ *
        (energyClassConst (finrank ℝ E) *
          eLpNorm (fun t ↦ prev _ (u t)) ∞ μ ^ (2 / (finrank ℝ E + 2) : ℝ) *
          eLpNorm (fun t ↦ weakFDeriv _ (u t)) 2 μ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ)) ^
          2 := by
  set P := pressureOperator (E := E) (ENNReal.one_lt_one_add_two_div_natCast (finrank ℝ E))
    (ENNReal.one_add_two_div_natCast_ne_top (by omega))
  have hι : AEStronglyMeasurable (fun t ↦ toLpTwoAddFourDivL hd (u t)) μ :=
    (toLpTwoAddFourDivL hd).continuous.comp_aestronglyMeasurable hu
  have hexp : (1 + 2 / finrank ℝ E : ℝ≥0∞) * ENNReal.ofReal 2 = 2 + 4 / finrank ℝ E := by
    rw [ENNReal.ofReal_ofNat, add_mul, one_mul, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    norm_num
  calc eLpNorm (fun t ↦ convectivePressure hd (u t)) (1 + 2 / finrank ℝ E) μ
      ≤ eLpNorm (fun t ↦ ‖P‖ * ‖toLpTwoAddFourDivL hd (u t)‖ ^ (2 : ℝ)) (1 + 2 / finrank ℝ E) μ :=
        eLpNorm_mono_ae_real ((continuous_convectivePressure hd).comp_aestronglyMeasurable hu)
          (.of_forall fun t ↦ by rw [Real.rpow_two]; exact norm_convectivePressure_le hd (u t))
    _ = ENNReal.ofReal ‖P‖ *
          eLpNorm (fun t ↦ toLpTwoAddFourDivL hd (u t)) (2 + 4 / finrank ℝ E) μ ^ 2 := by
        have hfun : (fun t ↦ ‖P‖ * ‖toLpTwoAddFourDivL hd (u t)‖ ^ (2 : ℝ)) =
            ‖P‖ • fun t ↦ ‖toLpTwoAddFourDivL hd (u t)‖ ^ (2 : ℝ) := rfl
        rw [hfun, eLpNorm_const_smul, eLpNorm_norm_rpow _ hι two_pos, hexp, ENNReal.rpow_two]
        congr 1
        exact Real.eNorm_eq_ofReal P.opNorm_nonneg
    _ ≤ _ := by
        gcongr
        exact eLpNorm_toLpTwoAddFourDivL_comp_le hd hu

/-- **The pressure of the energy class lies in `L^{1 + 2/d}(L^{1 + 2/d})`**: for an almost
everywhere strongly measurable family `u(t)` in `H¹(E; E)` with `u ∈ L^∞(L²)` and `∇u ∈ L²(L²)`, the
pressure `t ↦ Π(u(t) ⊗ u(t))` lies in `L^{1 + 2/d}(L^{1 + 2/d})`. -/
theorem memLp_convectivePressure_comp (hu : AEStronglyMeasurable u μ)
    (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ μ) (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 μ) :
    MemLp (fun t ↦ convectivePressure hd (u t)) (1 + 2 / finrank ℝ E) μ := by
  refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le le_self_add).ne').2
    ((eLpNorm_convectivePressure_comp_le hd hu).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_))))
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hu2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hU.eLpNorm_ne_top

end WeakDerivStep

/-! ### Weak solutions -/

section WeakSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

namespace IsNavierStokesWeakSolution

/-- **The pressure of a weak solution** of the Navier–Stokes equations on `(a, b)`, in dimension
`d ≥ 2`: `t ↦ Π(u(t) ⊗ u(t))` lies in `L^{1 + 2/d}(a, b; L^{1 + 2/d}(E))`, so in
`L²(a, b; L²(E))` for `d = 2` and in `L^{5/3}(a, b; L^{5/3}(E))` for `d = 3`. -/
theorem memLp_convectivePressure (hd : 2 ≤ finrank ℝ E)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) :
    MemLp (fun t ↦ WeakDerivStep.convectivePressure hd (SolenoidalW1p.subtypeₗᵢ E 2 volume (u t)))
      (1 + 2 / finrank ℝ E) (volume.restrict (Ioo a b)) := by
  have hu : AEStronglyMeasurable (fun t ↦ SolenoidalW1p.subtypeₗᵢ E 2 volume (u t))
      (volume.restrict (Ioo a b)) :=
    (SolenoidalW1p.subtypeₗᵢ E 2 volume).continuous.comp_aestronglyMeasurable
      h.memLp.aestronglyMeasurable
  refine WeakDerivStep.memLp_convectivePressure_comp hd hu ?_ ?_
  · refine h.memLp_top.of_le (by simpa only [WeakDerivStep.prevL_apply] using
      (WeakDerivStep.prevL _).continuous.comp_aestronglyMeasurable hu) (.of_forall fun t ↦ ?_)
    rw [SolenoidalW1p.coe_toLpL_apply, WeakDerivStep.norm_topBaseL,
      ContinuousLinearMap.id_apply]
  · refine h.memLp.of_le (by simpa only [WeakDerivStep.weakFDerivL_apply] using
      (WeakDerivStep.weakFDerivL _).continuous.comp_aestronglyMeasurable hu)
      (.of_forall fun t ↦ ?_)
    rw [← (SolenoidalW1p.subtypeₗᵢ E 2 volume).norm_map (u t)]
    exact WeakDerivStep.norm_weakFDeriv_le _ _

/-- **The pressure of a weak solution as a function of space-time.** In dimension `d ≥ 2`, the
pressure `Π(u(t) ⊗ u(t))` of a weak solution of the Navier–Stokes equations on `(a, b)` is
represented by a function `p ∈ L^{1 + 2/d}((a, b) × E)`: in `L²((a, b) × E)` for `d = 2` and in
`L^{5/3}((a, b) × E)` for `d = 3`. -/
theorem exists_memLp_prod_ae_ae_eq_convectivePressure (hd : 2 ≤ finrank ℝ E)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) :
    ∃ p : ℝ × E → ℝ, MemLp p (1 + 2 / finrank ℝ E) ((volume.restrict (Ioo a b)).prod volume) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), (fun x ↦ p (t, x)) =ᵐ[volume]
        WeakDerivStep.convectivePressure hd (SolenoidalW1p.subtypeₗᵢ E 2 volume (u t)) := by
  obtain ⟨p, hp, hpu, -⟩ := (h.memLp_convectivePressure hd).exists_memLp_prod_ae_ae_eq
    (ENNReal.one_add_two_div_natCast_ne_top (by omega)) (.of_forall fun _ ↦ .rfl)
  exact ⟨p, hp, hpu⟩

end IsNavierStokesWeakSolution

/-! ### The equations with pressure -/

section Pressure

open ContinuousLinearMap SolenoidalW1p
open scoped LineDeriv

/-- **`ℙ div (g ⊗ g)` tested against a test field.** Let `v ∈ H¹_σ(E)` be the Leray projection of a
test field `φ`, in the sense that its weak derivative is, column by column, the Leray projection of
`Dφ`, and let `F ∈ L²` be the class of `g ⊗ g`. Then
`∫ ⟪(g · ∇) v, g⟫ = ∫ ⟪g, (g · ∇) φ⟫ + ∫ div φ · ΠF`: this is `ℙ div F = div F + ∇(ΠF)`. -/
private theorem integral_inner_weakFDerivL_apply_eq (φ : 𝓓((⊤ : Opens E), E))
    {v : SolenoidalW1p E 2 (volume : Measure E)}
    (hv : ∀ w, (apply ℝ E w).compLpL 2 volume (weakFDerivL E 2 volume v) =
      lerayProjection volume ((apply ℝ E w).compLpL 2 volume
        (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))))
    {g : Lp E 2 (volume : Measure E)} {F : Lp (E →L[ℝ] E) 2 (volume : Measure E)}
    (hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (g x) (g x)) :
    ∫ x, ⟪weakFDerivL E 2 volume v x (g x), g x⟫ =
      (∫ x, ⟪g x, fderiv ℝ (φ : E → E) x (g x)⟫) +
        ∫ x, TestFunction.divergenceCLM φ x *
          pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top F x := by
  set b := stdOrthonormalBasis ℝ E
  -- Pairing a matrix field `A` with `F = g ⊗ g` contracts `A` against `g` on both sides, column by
  -- column: `∫ ⟪A g, g⟫ = ∑ₖ ⟪A eₖ, F eₖ⟫`.
  have hpair (A : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
      ∫ x, ⟪A x (g x), g x⟫ = ∑ k, ⟪(apply ℝ E (b k)).compLpL 2 volume A,
        (apply ℝ E (b k)).compLpL 2 volume F⟫ := by
    rw [← Lp.integral_hilbertSchmidtInner_eq_sum_inner _ _ b]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx, hilbertSchmidtInner_rankOne_right]
  have key := sum_integral_inner_lineDerivOp_lerayProjectionLp ENNReal.one_lt_two
    ENNReal.ofNat_ne_top b F φ
  rw [lerayProjectionLp_two] at key
  -- The left side is `∑ₖ ⟪ℙ ∂ₖφ, F eₖ⟫ = ∑ₖ ⟪∂ₖφ, ℙ(F eₖ)⟫`.
  have h₁ : ∫ x, ⟪weakFDerivL E 2 volume v x (g x), g x⟫ =
      ∑ k, ∫ x, ⟪(∂_{b k} φ) x, lerayProjection volume ((apply ℝ E (b k)).compLp F) x⟫ := by
    rw [hpair]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hv, inner_lerayProjection_left_eq_right, TestFunction.compLpL_ambientToLp_fderivCLM,
      TestFunction.inner_ambientToLp_left, compLpL_apply]
  -- The term `div F` is `∑ₖ ⟪∂ₖφ, F eₖ⟫ = ∫ ⟪(g · ∇) φ, g⟫`.
  have h₂ : ∑ k, ∫ x, ⟪(∂_{b k} φ) x, F x (b k)⟫ =
      ∫ x, ⟪g x, fderiv ℝ (φ : E → E) x (g x)⟫ := by
    have h := hpair (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
    simp only [TestFunction.compLpL_ambientToLp_fderivCLM, TestFunction.inner_ambientToLp_left]
      at h
    have hFk (k) : ∫ x, ⟪(∂_{b k} φ) x, F x (b k)⟫ =
        ∫ x, ⟪(∂_{b k} φ) x, (apply ℝ E (b k)).compLpL 2 volume F x⟫ :=
      integral_congr_ae (((apply ℝ E (b k)).coeFn_compLpL (p := 2) F).mono fun x hx ↦ by
        simp only [hx, apply_apply])
    rw [Finset.sum_congr rfl fun k _ ↦ hFk k, ← h]
    refine integral_congr_ae ?_
    filter_upwards [TestFunction.coeFn_ambientToLp_fderivCLM (p := 2) (ν := (volume : Measure E))
      (k := ⊤) le_top φ] with x hx
    rw [hx, real_inner_comm]
  rw [h₁, key, h₂]

/-- **The convective term against the Leray projection of a test field.** Let `v ∈ H¹_σ(E)` be the
Leray projection of a test field `φ`, in the sense that its weak derivative is, column by column,
the Leray projection of `Dφ`. Then
`B(u, u) v = -∫ ⟪u, (u · ∇) φ⟫ - ∫ div φ · Π(u ⊗ u)`:
the pressure `Π(u ⊗ u)` accounts for the gradient part of `φ`, which `ℙ` removes. -/
private theorem convectiveFormL_apply_eq_of_compLpL_eq (hd : finrank ℝ E ∈ Icc 2 4)
    (u v : SolenoidalW1p E 2 (volume : Measure E)) (φ : 𝓓((⊤ : Opens E), E))
    (hv : ∀ w, (apply ℝ E w).compLpL 2 volume (weakFDerivL E 2 volume v) =
      lerayProjection volume ((apply ℝ E w).compLpL 2 volume
        (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ)))) :
    convectiveFormL hd u u v = -(∫ x, ⟪(toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x,
        fderiv ℝ (φ : E → E) x ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x)⟫) -
      ∫ x, TestFunction.divergenceCLM φ x *
        WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume u) x := by
  set U := subtypeₗᵢ E 2 volume u
  set ū : Lp E 2 (volume : Measure E) := (toLpL E 2 volume u : Lp E 2 (volume : Measure E))
  -- The tensor `F = u ⊗ u` lies in `L²`, since `u ∈ L⁴`.
  set F : Lp (E →L[ℝ] E) 2 (volume : Measure E) :=
    (rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).holder 2 (WeakDerivStep.toLpFourL hd U)
      (WeakDerivStep.toLpFourL hd U)
  have hū : ⇑ū = ⇑(WeakDerivStep.prev _ U) := by
    simp only [ū, U, coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
  have hF : F =ᵐ[volume] fun x ↦ rankOne ℝ (ū x) (ū x) := by
    filter_upwards [(rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).coeFn_holder (r := 2)
      (WeakDerivStep.toLpFourL hd U) (WeakDerivStep.toLpFourL hd U),
      WeakDerivStep.coeFn_toLpFourL hd U] with x h₁ h₂
    rw [h₁, h₂, hū]
  have hP : ∫ x, TestFunction.divergenceCLM φ x *
      pressureOperator ENNReal.one_lt_two ENNReal.ofNat_ne_top F x =
      ∫ x, TestFunction.divergenceCLM φ x * WeakDerivStep.convectivePressure hd.1 U x := by
    refine integral_congr_ae ?_
    filter_upwards [WeakDerivStep.convectivePressure_ae_eq_pressureOperator hd.1 U
      ENNReal.one_lt_two ENNReal.ofNat_ne_top (hF.trans (by rw [hū]))] with x hx
    rw [hx]
  rw [convectiveFormL_apply_apply_eq_neg, convectiveFormL_apply_apply_apply,
    integral_inner_weakFDerivL_apply_eq φ hv hF, hP]
  ring

/-- **The Navier–Stokes equations with a pressure**, `∂ₜu + div(u ⊗ u) + ∇p = νΔu + f` on
`(a, b) × E`, tested against time-independent fields: for every test vector field `φ`, solenoidal
or not, the function `t ↦ ∫ ⟪u t, φ⟫` has the weak derivative

`∫ ⟪f, φ⟫ - ν ∫ ⟪∇u, ∇φ⟫ + ∫ ⟪u, (u·∇)φ⟫ + ∫ div φ · p`

on `(a, b)`. Matrices are paired by the Hilbert–Schmidt inner product, and
`∫ ⟪u, (u·∇)φ⟫ = ∫ ⟪u ⊗ u, ∇φ⟫` is the convective term in divergence form. That is, the
equation holds in distributions on `(a, b) × E` when tested against the products `ψ(t) φ(x)` of a
scalar test function `ψ` on `(a, b)` and a test vector field `φ`. The predicate itself places no
space-time integrability condition on `p`. Unlike the weak formulation
`TauCeti.IsNavierStokesWeakSolution`, which is tested only against solenoidal fields, this one sees
the pressure. -/
structure IsNavierStokesSolutionWithPressure (ν : ℝ) (f : ℝ → Lp E 2 (volume : Measure E))
    (p : ℝ → E → ℝ) (a b : ℝ) (u : ℝ → SolenoidalW1p E 2 (volume : Measure E)) : Prop where
  /-- The equation, tested against a test vector field `φ`. -/
  hasWeakLineDerivOn (φ : 𝓓((⊤ : Opens E), E)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x, φ x⟫)
      (fun t ↦ (∫ x, ⟪f t x, φ x⟫) -
        ν * (∫ x, (weakFDerivL E 2 volume (u t) x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x)) +
        (∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x,
          fderiv ℝ (φ : E → E) x ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)⟫) +
        ∫ x, TestFunction.divergenceCLM φ x * p t x) 1

namespace IsNavierStokesWeakSolution

/-- **Weak solutions solve the Navier–Stokes equations with the pressure `Π(u ⊗ u)`.** In
dimension `d ∈ {2, 3, 4}`, a weak solution `u` on `(a, b)` with force `f ∈ L¹(a, b; L²)` solves
`∂ₜu + div(u ⊗ u) + ∇Π(u ⊗ u) = νΔu + ℙf` against every test vector field, solenoidal or not,
where `Π(u ⊗ u)` is `TauCeti.WeakDerivStep.convectivePressure`. The gradient part `f - ℙf` of the
force is a further gradient term of the pressure
(`TauCeti.IsNavierStokesWeakSolution.isNavierStokesSolutionWithPressure_add`). -/
theorem isNavierStokesSolutionWithPressure (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    IsNavierStokesSolutionWithPressure ν (fun t ↦ lerayProjection volume (f t))
      (fun t ↦ WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t))) a b u := by
  refine ⟨fun φ ↦ ?_⟩
  -- Test the equation in the dual of `H¹_σ(E)` against `v = ℙφ`.
  set v := lerayProjectionL volume (WeakDerivStep.mkTop (TestFunction.ambientToLp ℝ 2 volume φ)
    (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))
    (TestFunction.hasWeakFDerivOn_ambientToLp le_top φ))
  have hv : (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =
      lerayProjection volume (TestFunction.ambientToLp ℝ 2 volume φ) := by
    rw [coe_toLpL_apply, topBaseL_subtypeₗᵢ_lerayProjectionL, WeakDerivStep.topBaseL_mkTop]
  have hvD (w : E) : (apply ℝ E w).compLpL 2 volume (weakFDerivL E 2 volume v) =
      lerayProjection volume ((apply ℝ E w).compLpL 2 volume
        (TestFunction.ambientToLp ℝ 2 volume (TestFunction.fderivCLM ℝ ⊤ ⊤ φ))) := by
    rw [apply_compLpL_weakFDerivL_lerayProjectionL, WeakDerivStep.topWeakFDerivL_mkTop]
  have hgrad (w : SolenoidalW1p E 2 (volume : Measure E)) : gradientForm volume w v =
      ∫ x, (weakFDerivL E 2 volume w x).hilbertSchmidtInner (fderiv ℝ (φ : E → E) x) := by
    rw [gradientForm_eq_integral_of_compLpL_eq w v hvD]
    refine integral_congr_ae ?_
    filter_upwards [TestFunction.coeFn_ambientToLp_fderivCLM (p := 2)
      (ν := (volume : Measure E)) (k := ⊤) le_top φ] with x hx
    rw [hx]
  have hpair (g : Lp E 2 (volume : Measure E)) :
      ⟪g, (toLpL E 2 volume v : Lp E 2 (volume : Measure E))⟫ =
        ∫ x, ⟪lerayProjection volume g x, φ x⟫ := by
    rw [hv, ← inner_lerayProjection_left_eq_right, TestFunction.inner_ambientToLp]
  refine (((h.hasWeakLineDerivOn_gelfandDual hd hf).clm_comp (apply ℝ ℝ v)).congr_ae
    (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
  · simp only [apply_apply, gelfandDual_apply, Submodule.coe_inner]
    rw [hpair, lerayProjection_eq_self_iff.2 (toLpL E 2 volume (u t)).property]
  · simp only [apply_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      gelfandDual_toLpL_solenoidalProjection_apply, hpair, hgrad,
      convectiveFormL_apply_eq_of_compLpL_eq hd (u t) v φ hvD]
    ring

/-- **Weak solutions solve the Navier–Stokes equations with the pressure `p = Π(u ⊗ u) + q`**,
where `∇q = f - ℙf`. In dimension `d ∈ {2, 3, 4}`, let `u` be a weak solution on `(a, b)` with
force `f ∈ L¹(a, b; L²)`, and let `q t` have the weak gradient `f t - ℙ(f t)` for `t ∈ (a, b)`, as
the Helmholtz–Weyl decomposition provides. Then `u` solves `∂ₜu + div(u ⊗ u) + ∇p = νΔu + f`
against every test vector field. -/
theorem isNavierStokesSolutionWithPressure_add (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b))
    {q : ℝ → E → ℝ} (hq : ∀ t ∈ Ioo a b, HasWeakFDerivOn volume ⊤ (q t)
      fun x ↦ innerSL ℝ ((f t - lerayProjection volume (f t)) x)) :
    IsNavierStokesSolutionWithPressure ν f
      (fun t x ↦ WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t)) x + q t x)
      a b u := by
  refine ⟨fun φ ↦ ((h.isNavierStokesSolutionWithPressure hd hf).hasWeakLineDerivOn φ).congr_ae_deriv
    ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  -- The gradient `∇q = f - ℙf` turns `∫ div φ · q` into `-∫ ⟪f - ℙf, φ⟫`.
  have hq' := (hq t ht).integral_divergenceCLM_smul_eq_neg_integral φ
  simp only [innerSL_apply_apply, smul_eq_mul] at hq'
  have hsub : ∫ x, ⟪(f t - lerayProjection volume (f t)) x, φ x⟫ =
      (∫ x, ⟪f t x, φ x⟫) - ∫ x, ⟪lerayProjection volume (f t) x, φ x⟫ := by
    rw [← TestFunction.inner_ambientToLp, ← TestFunction.inner_ambientToLp,
      ← TestFunction.inner_ambientToLp, inner_sub_left]
  have hP : Integrable fun x ↦ TestFunction.divergenceCLM φ x *
      WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t)) x :=
    TestFunction.integrable_smul_of_memLp _ (Lp.memLp _)
  have hQ : Integrable fun x ↦ TestFunction.divergenceCLM φ x * q t x :=
    (TestFunction.divergenceCLM φ).integrable_smul (hq t ht).locallyIntegrableOn
  simp only [mul_add, integral_add hP hQ, hq', hsub]
  ring

/-- **The pressure of a weak solution exists, time by time.** In dimension `d ∈ {2, 3, 4}`, a weak
solution `u` on `(a, b)` with force `f ∈ L¹(a, b; L²)` solves `∂ₜu + div(u ⊗ u) + ∇p = νΔu + f`
against every test vector field, with the pressure `p = Π(u ⊗ u) + q` for some `q` with
`∇q = f - ℙf` at every time. Each `q t` is chosen separately, and is fixed only up to an additive
constant, so this gives no space-time measurability or local integrability of `q` on
`(a, b) × E`; a jointly measurable choice is not constructed here. -/
theorem exists_isNavierStokesSolutionWithPressure_add (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesWeakSolution ν f u₀ a b u) (hf : IntegrableOn f (Ioo a b)) :
    ∃ q : ℝ → E → ℝ, (∀ t, HasWeakFDerivOn volume ⊤ (q t)
      fun x ↦ innerSL ℝ ((f t - lerayProjection volume (f t)) x)) ∧
      IsNavierStokesSolutionWithPressure ν f
        (fun t x ↦ WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t)) x + q t x)
        a b u := by
  choose q hq using fun t ↦ (lerayProjection_eq_iff_exists_hasWeakFDerivOn
    (lerayProjection_apply_mem (μ := (volume : Measure E)) (f t))).1 rfl
  exact ⟨q, hq, h.isNavierStokesSolutionWithPressure_add hd hf fun t _ ↦ hq t⟩

end IsNavierStokesWeakSolution

open Filter Topology in
/-- **The formulation with pressure is equivalent to the definition of weak solutions.** In
dimension `d ∈ {2, 3, 4}` and for a force `f ∈ L¹(a, b; L²)`, a family `u` in `H¹_σ(E)` is a weak
solution of the Navier–Stokes equations on `(a, b)` exactly when it lies in the energy class,
attains `u₀` weakly, and solves `∂ₜu + div(u ⊗ u) + ∇Π(u ⊗ u) = νΔu + ℙf` against every test
vector field, solenoidal or not. Against solenoidal test fields the pressure term vanishes and
`ℙf` pairs like `f`. -/
theorem isNavierStokesWeakSolution_iff_isNavierStokesSolutionWithPressure
    (hd : finrank ℝ E ∈ Icc 2 4) (hf : IntegrableOn f (Ioo a b)) :
    IsNavierStokesWeakSolution ν f u₀ a b u ↔
      MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞
        (volume.restrict (Ioo a b)) ∧
      IsNavierStokesSolutionWithPressure ν (fun t ↦ lerayProjection volume (f t))
        (fun t ↦ WeakDerivStep.convectivePressure hd.1 (subtypeₗᵢ E 2 volume (u t))) a b u ∧
      ∀ φ ∈ TestFunction.solenoidalSubmodule (⊤ : Opens E),
        Tendsto (fun t ↦ ∫ x, ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x, φ x⟫)
          (𝓝[>] a ⊓ ae volume) (𝓝 (∫ x, ⟪(u₀ : Lp E 2 (volume : Measure E)) x, φ x⟫)) := by
  refine ⟨fun h ↦ ⟨h.memLp, h.memLp_top, h.isNavierStokesSolutionWithPressure hd hf, h.tendsto⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, fun φ hφ ↦ ?_, h₄⟩⟩
  refine (h₃.hasWeakLineDerivOn φ).congr_ae_deriv (.of_forall fun t ↦ ?_)
  -- A solenoidal `φ` has no divergence, and it is its own Leray projection.
  have hPf : ∫ x, ⟪lerayProjection volume (f t) x, φ x⟫ = ∫ x, ⟪f t x, φ x⟫ := by
    rw [← TestFunction.inner_ambientToLp, inner_lerayProjection_left_eq_right,
      lerayProjection_eq_self_iff.2 (ambientToLp_mem_solenoidalLp_iff.2 hφ),
      TestFunction.inner_ambientToLp]
  simp only [TestFunction.mem_solenoidalSubmodule_iff.1 hφ, FunLike.coe_zero, Pi.zero_apply,
    zero_mul, integral_zero, add_zero, hPf]

end Pressure

end WeakSolution

end TauCeti
