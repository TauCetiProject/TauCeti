/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.Incompressible.PressureOperator
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.EnergyClass
import TauCeti.MeasureTheory.Function.Lp.Curry

/-!
# The pressure of a velocity field in the energy class

Let `E` be a real inner product space of dimension `d ≥ 2` with its Lebesgue measure. The pressure
of an incompressible flow with velocity `u` and no force is `Π(u ⊗ u)`, where `Π` is the pressure
operator `TauCeti.pressureOperator` and `(u ⊗ u)(x) = rankOne ℝ (u x) (u x)`. This file shows that
for a family `u(t)` in the energy class `L^∞(L²) ∩ L²(H¹)`, indexed by a measure space, the
pressure `Π(u(t) ⊗ u(t))` lies in `L^p(L^p)` with `p = 1 + 2 / d`, so `p = 2` in dimension two and
`p = 5 / 3` in dimension three. For weak solutions of the Navier–Stokes equations on `(a, b) × E`
it lies in `L^p((a, b) × E)`.

The exponent comes from the space-time integrability of the velocity: the energy class lies in
`L^q(L^q)` with `q = 2 + 4 / d` (`TauCeti.WeakDerivStep.memLp_lpEmbeddingL_comp`), so `u ⊗ u` lies
in `L^{q/2}(L^{q/2})` by Hölder's inequality, and `Π` is bounded on `L^{q/2}` because `q / 2 > 1`.
This integrability is what gives a meaning to the pressure in the distributional form
`∂ₜu + div(u ⊗ u) + ∇p = νΔu + f` of the equations.

## Main declarations

* `TauCeti.memLp_pressureOperator_comp`: `Π(u ⊗ u) ∈ L^p(L^p)` for `u` in the energy class.
* `TauCeti.IsNavierStokesWeakSolution.exists_memLp_prod_ae_ae_eq_pressureOperator`: for a weak
  solution `u`, `Π(u ⊗ u)` is represented by a function in `L^p((a, b) × E)`.

## References

* T. Tao, *254A, Notes 2: Weak solutions of the Navier–Stokes equations*, 2018.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, §1.3.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

open WeakDerivStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The pressure of a velocity field in the energy class**, in dimension `d ≥ 2`. Let `u(t)` be an
almost everywhere strongly measurable family in `H¹(E, E)`, indexed by a measure space, with
`u ∈ L^∞(L²)` and `∇u ∈ L²(L²)`, and let `p = 1 + 2 / d`. If `F(t) ∈ L^p` is the class of the
tensor product `u(t) ⊗ u(t)` for almost every `t`, then the pressure `Π(F(t))` lies in `L^p(L^p)`.
Such classes exist: `F(t) = TauCeti.tensorLpL p v v` for the class `v` of `u(t)` in `L^{2p}`. In
dimension two `p = 2`, and in dimension three `p = 5 / 3`. -/
theorem memLp_pressureOperator_comp (hd : 2 ≤ finrank ℝ E)
    (hp : p = ENNReal.ofReal (1 + 2 / finrank ℝ E)) (hp₁ : 1 < p) (hp' : p ≠ ∞)
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}
    (hu : AEStronglyMeasurable u μ) (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ μ)
    (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 μ) {F : α → Lp (E →L[ℝ] E) p volume}
    (hF : ∀ᵐ t ∂μ, F t =ᵐ[volume] fun x ↦ rankOne ℝ (prev _ (u t) x) (prev _ (u t) x)) :
    MemLp (fun t ↦ pressureOperator hp₁ hp' (F t)) p μ := by
  -- The velocity lies in `L^q(L^q)` for `q = 2 + 4 / d = 2 p`.
  set q : ℝ≥0∞ := ENNReal.ofReal (2 + 4 / finrank ℝ E) with hq
  have : Fact (1 ≤ q) := by
    refine ⟨?_⟩
    rw [hq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ 4 / finrank ℝ E by positivity])
  have : q.HolderTriple q p := by
    refine ⟨?_⟩
    rw [hq, hp, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    congr 1
    field_simp
    ring
  have hv := memLp_lpEmbeddingL_comp hd hq hu hu2 hU
  set B : Lp E q volume →L[ℝ] Lp E q volume →L[ℝ] Lp ℝ p volume :=
    ContinuousLinearMap.compL ℝ (Lp E q volume) (Lp (E →L[ℝ] E) p volume) (Lp ℝ p volume)
      (pressureOperator hp₁ hp') ∘L tensorLpL p
  refine (B.memLp_of_bilin p hv hv).ae_eq ?_
  filter_upwards [hF] with t ht
  simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  refine congrArg (pressureOperator hp₁ hp') (Lp.ext ((coeFn_tensorLpL _ _).trans ?_))
  filter_upwards [ht, coeFn_lpEmbeddingL hd hq (u t)] with x hx hux
  rw [hx, hux]

/-- **The pressure of a weak solution is integrable in space-time**, in dimension `d ≥ 2`. Let `u`
be a weak solution of the Navier–Stokes equations on `(a, b) × E`, with velocity and force in `L²`
for the Lebesgue measure, and let `p = 1 + 2 / d`. If `F(t) ∈ L^p` is the class of the tensor
product `u(t) ⊗ u(t)` for almost every `t ∈ (a, b)`, then the pressure `Π(F(t))` is represented by
a function in `L^p((a, b) × E)`. In dimension two `p = 2`, and in dimension three `p = 5 / 3`. -/
theorem IsNavierStokesWeakSolution.exists_memLp_prod_ae_ae_eq_pressureOperator {ν a b : ℝ}
    {f : ℝ → Lp E 2 (volume : Measure E)} {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} (h : IsNavierStokesWeakSolution ν f u₀ a b u)
    (hd : 2 ≤ finrank ℝ E) (hp : p = ENNReal.ofReal (1 + 2 / finrank ℝ E)) (hp₁ : 1 < p)
    (hp' : p ≠ ∞) {F : ℝ → Lp (E →L[ℝ] E) p volume}
    (hF : ∀ᵐ t ∂volume.restrict (Ioo a b), F t =ᵐ[volume] fun x ↦
      rankOne ℝ ((SolenoidalW1p.toLpL E 2 volume (u t) : Lp E 2 volume) x)
        ((SolenoidalW1p.toLpL E 2 volume (u t) : Lp E 2 volume) x)) :
    ∃ P : ℝ × E → ℝ, MemLp P p ((volume.restrict (Ioo a b)).prod volume) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        (fun x ↦ P (t, x)) =ᵐ[volume] ⇑(pressureOperator hp₁ hp' (F t)) := by
  set v : ℝ → WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E)))) :=
    fun t ↦ SolenoidalW1p.subtypeₗᵢ E 2 volume (u t)
  -- The velocity of the weak solution, as a field in `H¹(E, E)`.
  have hv (t : ℝ) : ⇑(SolenoidalW1p.toLpL E 2 volume (u t) : Lp E 2 volume) = ⇑(prev _ (v t)) := by
    rw [SolenoidalW1p.coe_toLpL_apply, coeFn_topBaseL, ContinuousLinearMap.id_apply]
  have hvm : AEStronglyMeasurable v (volume.restrict (Ioo a b)) :=
    (SolenoidalW1p.subtypeₗᵢ E 2 volume).continuous.comp_aestronglyMeasurable
      h.memLp.aestronglyMeasurable
  have hv2 : MemLp (fun t ↦ prev _ (v t)) ∞ (volume.restrict (Ioo a b)) := by
    refine h.memLp_top.of_le (by simpa only [prevL_apply] using
      (prevL _).continuous.comp_aestronglyMeasurable hvm) (.of_forall fun t ↦ ?_)
    rw [SolenoidalW1p.coe_toLpL_apply, norm_topBaseL, ContinuousLinearMap.id_apply]
  have hV : MemLp (fun t ↦ weakFDeriv _ (v t)) 2 (volume.restrict (Ioo a b)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, weakFDerivL_apply] using
      ((weakFDerivL _).comp (SolenoidalW1p.subtypeₗᵢ E 2 volume).toContinuousLinearMap).comp_memLp'
        h.memLp
  have hP := memLp_pressureOperator_comp hd hp hp₁ hp' hvm hv2 hV
    (hF.mono fun t ht ↦ by simpa only [hv] using ht)
  obtain ⟨P, hPm, hPu, -⟩ := hP.exists_memLp_prod_ae_ae_eq hp' (.of_forall fun t ↦ .rfl)
  exact ⟨P, hPm, hPu⟩

end TauCeti
