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
import TauCeti.MeasureTheory.Function.Lp.Curry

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
  rw [convectivePressure]
  refine ContinuousLinearMap.le_opNorm_of_le _ ?_
  -- `u ⊗ u` is the Hölder product of `u` with itself under `rankOne`, of norm `≤ 1`. Instance
  -- search finds the norm on `E →L[ℝ] E →L[ℝ] (E →L[ℝ] E)` only once the normed structure of the
  -- codomain `E →L[ℝ] E` is a local instance.
  let : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  set B : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := rankOne ℝ
  have hB : ‖B‖ ≤ 1 :=
    B.opNorm_le_bound₂ zero_le_one fun x y ↦ by simpa only [one_mul] using (norm_rankOne x y).le
  refine (B.norm_holder_apply_apply_le _ _).trans ?_
  rw [sq, mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hB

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
  refine memLp_iff.2 ((eLpNorm_convectivePressure_comp_le hd hu).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_))))
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hu2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hU.eLpNorm_ne_top

end WeakDerivStep

/-! ### Weak solutions -/

namespace IsNavierStokesWeakSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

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

end TauCeti
