/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.ODE.CenterEquation.LinearizedOperator
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.ODE.TrajectoryOperator.HalfLine
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.PointSpectrum.Kernel
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.ODE.CenterEquation.KernelCokernel
import TauCeti.Analysis.ODE.CenterEquation.SemiFredholm
import TauCeti.Analysis.ODE.CenterEquation.TailEstimateDirection
import TauCeti.Analysis.ODE.CenterEquation.Truncation
import TauCeti.Analysis.ODE.CompactlySupportedSolution
import TauCeti.Analysis.ODE.TrajectoryOperator.SolutionDecay
import TauCeti.Topology.Algebra.Module.FiniteDimension.DenseRange

/-!
# The index of the linearized operator at a degenerate end

Let `u` be a trajectory of a gradient flow on a finite-dimensional space `E`, with nonvanishing
velocity `v = u_s`, and let `B` be the smooth family of symmetric operators with `v' + B v = 0`
along it, the Hessians. Suppose that `B` tends to an injective operator `B₁` at `-∞`, a
nondegenerate end. Suppose that at `+∞` it tends to an operator `B₀` whose kernel is the line of the
limiting direction of the velocity, with `‖v‖ = Θ(s⁻²)` and `v' = O(s⁻³)`, a fold end. This file
proves that the linearized operator `D = ∂_s + B : W_u → L_u`, between the weighted spaces of
`TauCeti.Analysis.ODE.CenterEquation.WeightedSpace`, is Fredholm for every `1 < q < ∞`, of index

`ind D = n⁻(B₁) - n⁻(B₀)`,

where `n⁻` counts negative eigenvalues with multiplicity. The zero eigenvalue of `B₀` is not
counted. This is the difference of the Morse index of the nondegenerate critical point and of the
lower Morse index of the degenerate one. A trajectory with a fold end at `-∞` is treated in
`TauCeti.Analysis.ODE.CenterEquation.NegativeEnd`.

## The kernel and the range

Let `Φ` be the propagator of `x' + B x = 0` and `Ψ = Φ⁻¹`, and let `U` and `S` be the spaces of
initial values of the solutions square integrable on `(-∞, 0)` and on `(0, ∞)`
(`TauCeti.squareIntegrableSolutionsOn`).

* On the sections of the elements of `W_u`, the equation `D x = η` for a test function `η` is the
  differential equation `x' + B x = η`
  (`TauCeti.DegenerateEndWeight.apply_eq_toWeightedLp_iff`).
* A section of `W_u` that is a solution `Φ y` near `-∞` has `y ∈ U`, one that is `Φ y` near `+∞` has
  `y ∈ S`, and every smooth function that is a solution of these two kinds near the two ends is a
  section of `W_u`. For the first part, sections of `W_u` are bounded, and the bounded solutions are
  the square-integrable ones (`TauCeti.Analysis.ODE.TrajectoryOperator.SolutionDecay`). For the
  second, solutions in `U` decay exponentially, and solutions in `S` are multiples of the velocity
  up to exponentially decaying ones, so that they are `O(s⁻²)` with derivative `O(s⁻³)`
  (`TauCeti.isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Ioi_of_isTheta`). By truncation these
  rates suffice (`TauCeti.DegenerateEndWeight.exists_evalCLM_eq_ofVelocity`).
* So evaluation at `0` identifies the kernel of `D` with `U ⊓ S`, the square-integrable solutions
  on the line (`TauCeti.DegenerateEndWeight.injOn_evalCLM_ker`,
  `TauCeti.DegenerateEndWeight.map_evalCLM_ker_eq_inf`).
* If `x' + B x = η`, then `(Ψ x)' = Ψ η`, so `x` is `Φ y₋` near `-∞` and `Φ y₊` near `+∞` with
  `y₊ - y₋ = ∫ Ψ η` (`TauCeti.exists_eventuallyEq_dysonSeriesLeft`). Hence `η` is in the range of
  `D` exactly when `∫ Ψ η ∈ U ⊔ S`. The test functions are dense in `L_u` and the range of `D` is
  closed, so its codimension is that of `U ⊔ S` in `E`.

Therefore `ind D = dim (U ⊓ S) - dim E + dim (U ⊔ S) = dim U + dim S - dim E`. The formula for the
index follows from `dim U = n⁻(B₁)` and `dim S = n⁺(B₀) + 1`.

## Main results

* `TauCeti.DegenerateEndWeight.injOn_evalCLM_ker`,
  `TauCeti.DegenerateEndWeight.map_evalCLM_ker_eq_inf`,
  `TauCeti.DegenerateEndWeight.finrank_ker_eq_finrank_inf`,
  `TauCeti.DegenerateEndWeight.toWeightedLp_mem_range_iff_integral_mem_sup`,
  `TauCeti.DegenerateEndWeight.index_eq_finrank_add_finrank_sub_finrank`: the general criterion, for
  any weight and any spaces `U` and `S` of solutions met by the sections of `W_u` at the two ends:
  the kernel and its dimension and the test functions in the range of an operator that is
  `∂_s + B` in weak form, for `E` complete, and its index `dim U + dim S - dim E` when moreover `E`
  is finite-dimensional and the range of the operator is closed. The results below specialize it.
* `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocity`: the linearized operator is
  Fredholm.
* `TauCeti.DegenerateEndWeight.map_evalCLM_ker_linearizedCLM_ofVelocity`,
  `TauCeti.DegenerateEndWeight.finrank_ker_linearizedCLM_ofVelocity`: its kernel is identified with
  the space of square-integrable solutions, by evaluation at `0`.
* `TauCeti.DegenerateEndWeight.toWeightedLp_mem_range_linearizedCLM_ofVelocity_iff`: the test
  functions in its range.
* `TauCeti.DegenerateEndWeight.index_linearizedCLM_ofVelocity`: its index.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6 (the weighted spaces at a degenerate end and the Fredholm theory of
  the linearized operator on them).
* M. Schwarz, *Morse Homology*, Birkhäuser, 1993, Chapter 2 (the kernel and cokernel of the
  linearized trajectory operator through decaying solutions).
* K. J. Palmer, *Exponential dichotomies and transversal homoclinic points*, J. Differential
  Equations **55** (1984), 225--256, Lemma 4.2 (the range of `d/ds + A`).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv Set
open scoped ENNReal ContDiff Topology

namespace TauCeti

namespace DegenerateEndWeight

/-! ### The kernel and the range through solutions -/

section Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : DegenerateEndWeight E}
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {B : ℝ → E →L[ℝ] E}

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

section Complete

variable [CompleteSpace E] {D : w.weightedSobolev q →L[ℝ] w.weightedLp q}

/-- **The equation `D x = η` on sections.** Let `D : W_u → L_u` be `∂_s + B` in weak form, for a
continuous family `B` of operators. For a test function `η`, an element `x` of `W_u` solves
`D x = η` exactly when its section is differentiable with `x' + B x = η`. -/
theorem apply_eq_toWeightedLp_iff (hB : Continuous B)
    (hD : ∀ (x : w.weightedSobolev q) (a b : ℝ), ∫ s in a..b, (√(w.weight s))⁻¹ •
      (D x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x))
    {x : w.weightedSobolev q} {η : 𝓓ℝ} :
    D x = w.toWeightedLp q η ↔
      ∀ s, HasDerivAt (fun s ↦ w.evalCLM q s x) (-B s (w.evalCLM q s x) + η s) s := by
  have hBx : Continuous fun s ↦ B s (w.evalCLM q s x) :=
    hB.clm_apply (w.continuous_evalCLM_apply q x)
  -- `D x - η` is `x' + (B x - η)` in weak form
  have hweak (a b : ℝ) : ∫ s in a..b, (√(w.weight s))⁻¹ •
      ((D x - w.toWeightedLp q η : w.weightedLp q) :
        PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
      w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, (B s (w.evalCLM q s x) - η s) := by
    rw [intervalIntegral.integral_sub (hBx.intervalIntegrable a b)
      (η.continuous.intervalIntegrable a b), ← add_sub_assoc, ← hD x a b,
      ← intervalIntegral.integral_sub (w.intervalIntegrable_inv_sqrt_weight_smul q _ a b)
        (η.continuous.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        ((D x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0)
        ((w.toWeightedLp q η : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0),
      TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := q) (ν := volume)
        (w.sqrtWeightSMul η)] with s h₁ h₂ _
    rw [Submodule.coe_sub, PiLp.sub_apply, h₁, Pi.sub_apply, smul_sub, coe_toWeightedLp,
      weightedLpEmbedding_apply_zero, h₂, inv_sqrt_weight_smul_sqrtWeightSMul_apply]
  rw [← sub_eq_zero, w.eq_zero_iff_forall_hasDerivAt_evalCLM q (hBx.sub η.continuous) hweak]
  simp only [Pi.sub_apply, neg_sub', sub_neg_eq_add]

/-- A solution of `x' + B x = 0` is given by the propagator from its value at `0`. -/
private theorem eq_dysonSeriesLeft_neg_apply (hB : Continuous B) {x : ℝ → E}
    (hx : ∀ s, HasDerivAt x (-B s (x s)) s) (s : ℝ) : x s = dysonSeriesLeft (-B) s (x 0) :=
  eq_dysonSeriesLeft_apply hB.neg (fun τ ↦ by simpa using hx τ) s

private theorem dysonSeries_dysonSeriesLeft_neg_apply (hB : Continuous B) (s : ℝ) (y : E) :
    dysonSeries B s (dysonSeriesLeft (-B) s y) = y := by
  simpa using dysonSeries_neg_apply_dysonSeriesLeft_apply hB.neg s y

variable {U S : Submodule ℝ E}

/-- The section of an element of the kernel of `∂_s + B : W_u → L_u` is the solution of
`x' + B x = 0` with its value at `0`. -/
private theorem evalCLM_eq_dysonSeriesLeft_of_mem_ker (hB : Continuous B)
    (hD : ∀ (x : w.weightedSobolev q) (a b : ℝ), ∫ s in a..b, (√(w.weight s))⁻¹ •
      (D x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x))
    {x : w.weightedSobolev q} (hx : x ∈ D.ker) (s : ℝ) :
    w.evalCLM q s x = dysonSeriesLeft (-B) s (w.evalCLM q 0 x) := by
  refine eq_dysonSeriesLeft_neg_apply (x := fun s ↦ w.evalCLM q s x) hB (fun s ↦ ?_) s
  simpa using (apply_eq_toWeightedLp_iff (η := 0) hB hD).1 (by simpa using hx) s

/-- **An element of the kernel of `∂_s + B : W_u → L_u` is determined by its value at `0`.** Let
`D : W_u → L_u` be `∂_s + B` in weak form, for a continuous family `B`. Then evaluation at `0` is
injective on the kernel of `D`, since the sections of its elements solve `x' + B x = 0`. -/
theorem injOn_evalCLM_ker (hB : Continuous B)
    (hD : ∀ (x : w.weightedSobolev q) (a b : ℝ), ∫ s in a..b, (√(w.weight s))⁻¹ •
      (D x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x)) :
    InjOn (w.evalCLM q 0) D.ker := fun x hx y hy hxy ↦
  w.ext_evalCLM q fun s ↦ by
    rw [evalCLM_eq_dysonSeriesLeft_of_mem_ker hB hD hx,
      evalCLM_eq_dysonSeriesLeft_of_mem_ker hB hD hy, hxy]

/-- **The kernel of `∂_s + B : W_u → L_u` through its solutions.** Let `D : W_u → L_u` be `∂_s + B`
in weak form, for a smooth family `B`, and let `Φ` be the propagator of `x' + B x = 0`. Let `U` and
`S` be subspaces of `E` such that a section of `W_u` that is a solution `Φ c` near `-∞` has `c ∈ U`,
one that is `Φ c` near `+∞` has `c ∈ S`, and conversely every smooth function that is `Φ c` near
`-∞` and `Φ c'` near `+∞`, with `c ∈ U` and `c' ∈ S`, is a section of `W_u`. Then evaluation at `0`
maps the kernel of `D` onto `U ⊓ S`, injectively by
`TauCeti.DegenerateEndWeight.injOn_evalCLM_ker`. -/
theorem map_evalCLM_ker_eq_inf (hB : ContDiff ℝ ∞ B)
    (hD : ∀ (x : w.weightedSobolev q) (a b : ℝ), ∫ s in a..b, (√(w.weight s))⁻¹ •
      (D x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x))
    (hU : ∀ (x : w.weightedSobolev q) (c : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) → c ∈ U)
    (hS : ∀ (x : w.weightedSobolev q) (c : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c) → c ∈ S)
    (hUS : ∀ f : ℝ → E, ContDiff ℝ ∞ f → ∀ c ∈ U, ∀ c' ∈ S,
      f =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) →
      f =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c') →
      ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = f s) :
    D.ker.map (w.evalCLM q 0 : w.weightedSobolev q →ₗ[ℝ] E) = U ⊓ S := by
  ext c
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hsol := evalCLM_eq_dysonSeriesLeft_of_mem_ker hB.continuous hD hx
    exact ⟨hU x _ (.of_forall hsol), hS x _ (.of_forall hsol)⟩
  · have hΦ : ContDiff ℝ ∞ (dysonSeriesLeft (-B)) := by
      simpa using contDiff_dysonSeriesLeft (n := ⊤) (p := -B) hB.neg
    obtain ⟨x, hx⟩ := hUS _ (hΦ.clm_apply contDiff_const) c hc.1 c hc.2 .rfl .rfl
    have hiff := apply_eq_toWeightedLp_iff (x := x) (η := 0) hB.continuous hD
    simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero] at hiff
    refine ⟨x, LinearMap.mem_ker.2 (hiff.2 fun s ↦ ?_), by simp [hx]⟩
    simp only [hx]
    simpa using hasDerivAt_dysonSeriesLeft_apply hB.continuous.neg c s

/-- **The dimension of the kernel of `∂_s + B : W_u → L_u`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.map_evalCLM_ker_eq_inf`, the kernel of `D` has the dimension of
`U ⊓ S`. -/
theorem finrank_ker_eq_finrank_inf (hB : ContDiff ℝ ∞ B)
    (hD : ∀ (x : w.weightedSobolev q) (a b : ℝ), ∫ s in a..b, (√(w.weight s))⁻¹ •
      (D x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x))
    (hU : ∀ (x : w.weightedSobolev q) (c : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) → c ∈ U)
    (hS : ∀ (x : w.weightedSobolev q) (c : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c) → c ∈ S)
    (hUS : ∀ f : ℝ → E, ContDiff ℝ ∞ f → ∀ c ∈ U, ∀ c' ∈ S,
      f =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) →
      f =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c') →
      ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = f s) :
    Module.finrank ℝ D.ker = Module.finrank ℝ (U ⊓ S : Submodule ℝ E) := by
  let L : D.ker →ₗ[ℝ] E := (w.evalCLM q 0 : w.weightedSobolev q →ₗ[ℝ] E).domRestrict D.ker
  have hL : Function.Injective L := fun x y hxy ↦
    Subtype.ext (injOn_evalCLM_ker hB.continuous hD x.property y.property hxy)
  rw [← LinearMap.finrank_range_of_inj hL, LinearMap.range_domRestrict,
    map_evalCLM_ker_eq_inf hB hD hU hS hUS]

/-- **The test functions in the range of `∂_s + B : W_u → L_u`.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.finrank_ker_eq_finrank_inf`, a test function `η` is in the range of `D`
exactly when `∫ Ψ η` lies in `U ⊔ S`, for the Dyson series `Ψ = Φ⁻¹` of `B`. -/
theorem toWeightedLp_mem_range_iff_integral_mem_sup (hB : ContDiff ℝ ∞ B)
    (hD : ∀ (x : w.weightedSobolev q) (a b : ℝ), ∫ s in a..b, (√(w.weight s))⁻¹ •
      (D x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x))
    (hU : ∀ (x : w.weightedSobolev q) (c : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) → c ∈ U)
    (hS : ∀ (x : w.weightedSobolev q) (c : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c) → c ∈ S)
    (hUS : ∀ f : ℝ → E, ContDiff ℝ ∞ f → ∀ c ∈ U, ∀ c' ∈ S,
      f =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) →
      f =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c') →
      ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = f s) (η : 𝓓ℝ) :
    w.toWeightedLp q η ∈ D.range ↔ ∫ s, dysonSeries B s (η s) ∈ U ⊔ S := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨c, c', hc, hc', hcc'⟩ := exists_eventuallyEq_dysonSeriesLeft hB.continuous
      η.continuous η.hasCompactSupport ((apply_eq_toWeightedLp_iff hB.continuous hD).1 hx)
    rw [← hcc', sub_eq_neg_add]
    exact Submodule.add_mem_sup (neg_mem (hU x c hc)) (hS x c' hc')
  · intro h
    obtain ⟨c, hc, c', hc', hcc'⟩ := Submodule.mem_sup.1 h
    obtain ⟨f, hf, hfd, hfb⟩ :=
      exists_contDiff_hasDerivAt_eventuallyEq_dysonSeriesLeft_atBot hB η (-c)
    obtain ⟨c₁, c₂, h₁, h₂, h₁₂⟩ :=
      exists_eventuallyEq_dysonSeriesLeft hB.continuous η.continuous η.hasCompactSupport hfd
    -- the end of `f` at `-∞` determines `c₁`
    obtain ⟨s, hs, hs'⟩ := (hfb.and h₁).exists
    have hc₁ : c₁ = -c := by
      simpa only [dysonSeries_dysonSeriesLeft_neg_apply hB.continuous] using
        congrArg (fun y ↦ dysonSeries B s y) (hs'.symm.trans hs)
    have hc₂ : c₂ = c' := by
      rw [← hcc', hc₁, sub_neg_eq_add, add_comm c] at h₁₂
      exact add_right_cancel h₁₂
    obtain ⟨x, hx⟩ := hUS f hf (-c) (neg_mem hc) c' hc' hfb (hc₂ ▸ h₂)
    exact ⟨x, (apply_eq_toWeightedLp_iff hB.continuous hD).2 (by simpa only [hx] using hfd)⟩

end Complete

section FiniteDimensional

variable [FiniteDimensional ℝ E] {D : w.weightedSobolev q →L[ℝ] w.weightedLp q}
  {U S : Submodule ℝ E}

/-- **The index of `∂_s + B : W_u → L_u` through its solutions.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.finrank_ker_eq_finrank_inf`, if `E` is finite-dimensional and the
range of `D` is closed, then its index is `dim U + dim S - dim E`. -/
theorem index_eq_finrank_add_finrank_sub_finrank (hB : ContDiff ℝ ∞ B)
    (hD : ∀ (x : w.weightedSobolev q) (a b : ℝ), ∫ s in a..b, (√(w.weight s))⁻¹ •
      (D x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b x - w.evalCLM q a x + ∫ s in a..b, B s (w.evalCLM q s x))
    (hU : ∀ (x : w.weightedSobolev q) (c : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) → c ∈ U)
    (hS : ∀ (x : w.weightedSobolev q) (c : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c) → c ∈ S)
    (hUS : ∀ f : ℝ → E, ContDiff ℝ ∞ f → ∀ c ∈ U, ∀ c' ∈ S,
      f =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s c) →
      f =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s c') →
      ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = f s)
    (hclosed : IsClosed (D.range : Set (w.weightedLp q))) :
    D.index = (Module.finrank ℝ U : ℤ) + Module.finrank ℝ S - Module.finrank ℝ E := by
  -- the functional `η ↦ ∫ Ψ η` modulo `U ⊔ S` detects the range on test functions
  let I : 𝓓ℝ →ₗ[ℝ] E := (TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.apply ℝ E : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E) volume
    (dysonSeries B) : 𝓓ℝ →L[ℝ] E)
  have hI (η : 𝓓ℝ) : I η = ∫ s, dysonSeries B s (η s) :=
    TestFunction.integralAgainstBilinCLM_eq_integral
      ((continuous_dysonSeries hB.continuous).locallyIntegrable.locallyIntegrableOn _)
  have hIsurj : Function.Surjective I := fun c ↦ by
    have hΦ : ContDiff ℝ ∞ (dysonSeriesLeft (-B)) := by
      simpa using contDiff_dysonSeriesLeft (n := ⊤) (p := -B) hB.neg
    obtain ⟨φ, -, -, hφ⟩ := TestFunction.exists_nonneg_integral_eq_one (Ω := (⊤ : Opens ℝ))
      (n := ⊤) (μ := (volume : Measure ℝ)) isOpen_univ univ_nonempty (subset_univ _)
    refine ⟨⟨fun s ↦ φ s • dysonSeriesLeft (-B) s c,
      φ.contDiff.smul (hΦ.clm_apply contDiff_const), φ.hasCompactSupport.smul_right, by simp⟩, ?_⟩
    rw [hI]
    refine (integral_congr_ae (.of_forall fun s ↦ ?_)).trans
      ((integral_smul_const (μ := volume) φ c).trans (by rw [hφ, one_smul]))
    simp only [TestFunction.coe_mk]
    rw [map_smul, dysonSeries_dysonSeriesLeft_neg_apply hB.continuous]
  have hcodim := Submodule.finrank_quotient_eq_of_ker_eq_comap (T := w.toWeightedLp q)
    (R := D.range) (m := (U ⊔ S).mkQ ∘ₗ I) (w.denseRange_toWeightedLp q) hclosed
    ((U ⊔ S).mkQ_surjective.comp hIsurj) (Submodule.ext fun η ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, hI, Submodule.mem_comap,
        toWeightedLp_mem_range_iff_integral_mem_sup hB hD hU hS hUS])
  rw [ContinuousLinearMap.index_def, LinearMap.index_eq_finrank_sub]
  have h₁ := finrank_ker_eq_finrank_inf hB hD hU hS hUS
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq U S
  have h₃ := (U ⊔ S).finrank_quotient_add_finrank
  omega

end FiniteDimensional

end Solutions

/-! ### The index along a trajectory with a degenerate end -/

section OfVelocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {v : ℝ → E} {c a : ℝ} {e : E} {B : ℝ → E →L[ℝ] E}
  {B₀ B₁ : E →L[ℝ] E}

/-- **The two ends of the trajectory.** Along a trajectory with a nondegenerate end at `-∞` and a
fold end at `+∞`, both limits of `B` are symmetric, the kernel of the limit `B₀` at the fold end
is a line, and the velocity is a solution square integrable on `(0, ∞)` that does not decay
exponentially. -/
private theorem ends_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e) (hbot : Tendsto B atBot (𝓝 B₁)) :
    (B₀ : E →ₗ[ℝ] E).IsSymmetric ∧ (B₁ : E →ₗ[ℝ] E).IsSymmetric ∧
      Module.finrank ℝ (LinearMap.ker (B₀ : E →ₗ[ℝ] E)) = 1 ∧
      v 0 ∈ squareIntegrableSolutionsOn B (Ioi 0) ∧
      ∀ δ > 0, ¬(fun s ↦ dysonSeriesLeft (-B) s (v 0)) =O[atTop] fun s ↦ Real.exp (-δ * s) := by
  obtain ⟨-, hv0, hexp⟩ := mem_squareIntegrableSolutionsOn_Ioi_and_not_isBigO_exp_of_isTheta
    hB.continuous (hv.differentiable (by simp)) hBv hfold
  exact ⟨ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto htop (.of_forall hBsymm),
    ContinuousLinearMap.isClosed_setOf_isSymmetric.mem_of_tendsto hbot (.of_forall hBsymm),
    finrank_ker_eq_one_of_tendsto_inv_norm_smul (.of_forall hne)
      (.of_forall fun s ↦ by rw [hBv, neg_neg])
      ((isBigO_norm_div_norm_inv hfold.2 hfold').trans_tendsto tendsto_inv_atTop_zero) htop he hker,
    hv0, hexp⟩

/-- **The solutions met by `W_u` at its two ends.** Along a trajectory with a nondegenerate end at
`-∞` and a fold end at `+∞`, the linearized operator is `∂_s + B` in weak form, a section of `W_u`
that is a solution near an end is square integrable there, and conversely every smooth function that
is a square integrable solution near each end is a section of `W_u`. -/
private theorem sections_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (hbot : Tendsto B atBot (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    let w := ofVelocity v c a hv hne hc
    (∀ (x : w.weightedSobolev q) (b b' : ℝ), ∫ s in b..b', (√(w.weight s))⁻¹ •
      (w.linearizedCLM q hB x : PiLp 1 fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) 0 s =
        w.evalCLM q b' x - w.evalCLM q b x + ∫ s in b..b', B s (w.evalCLM q s x)) ∧
    (∀ (x : w.weightedSobolev q) (y : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s y) →
        y ∈ squareIntegrableSolutionsOn B (Iio 0)) ∧
    (∀ (x : w.weightedSobolev q) (y : E),
      (fun s ↦ w.evalCLM q s x) =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s y) →
        y ∈ squareIntegrableSolutionsOn B (Ioi 0)) ∧
    ∀ f : ℝ → E, ContDiff ℝ ∞ f → ∀ y ∈ squareIntegrableSolutionsOn B (Iio 0),
      ∀ y' ∈ squareIntegrableSolutionsOn B (Ioi 0),
      f =ᶠ[atBot] (fun s ↦ dysonSeriesLeft (-B) s y) →
      f =ᶠ[atTop] (fun s ↦ dysonSeriesLeft (-B) s y') →
      ∃ x : w.weightedSobolev q, ∀ s, w.evalCLM q s x = f s := by
  intro w
  obtain ⟨hB₀, hB₁, hk, hv0, hexp⟩ :=
    ends_ofVelocity hv hne hB hBsymm hBv hfold hfold' he htop hker hbot
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  obtain ⟨K, hBK⟩ := hB.continuous.exists_forall_norm_le_of_tendsto hbot htop
  have hlyap := ContinuousLinearMap.hasLyapunovForm_of_isSymmetric_of_injective hB₁ hinj
  have hv1 : v =O[atTop] fun _ ↦ (1 : ℝ) := hfold.1.of_norm_left.trans
    ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.isBigO_one ℝ)
  refine ⟨intervalIntegral_inv_sqrt_weight_smul_linearizedCLM_ofVelocity q hv hne hc hB hBK hBsymm
    hBv hfold.2 hfold', fun x y h ↦ ?_, fun x y h ↦ ?_, fun f hf y hy y' hy' h h' ↦ ?_⟩
  · exact (mem_squareIntegrableSolutionsOn_Iio_iff_isBigO_one hB.continuous hlyap hbot).2
      ((isBigO_evalCLM_one_atBot_ofVelocity hv hne hc x).congr' h .rfl)
  · exact (mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_not_isBigO_exp hB.continuous hB₀
      htop hk.le hv0 hexp).2 ((isBigO_evalCLM_one_atTop_ofVelocity hv hne hc hv1 x).congr' h .rfl)
  · obtain ⟨δ, hδ, hexp'⟩ := exists_pos_forall_isBigO_exp_of_mem_squareIntegrableSolutionsOn_Iio
      hB.continuous hlyap hbot
    have hinv : (fun s : ℝ ↦ Real.exp (δ * s)) =O[atBot] fun s : ℝ ↦ s⁻¹ := by
      simpa [Function.comp_def] using
        ((isLittleO_exp_neg_mul_inv_pow_atTop hδ 1).comp_tendsto tendsto_neg_atBot_atTop).isBigO
    obtain ⟨h₁, h₂⟩ := hexp' y hy
    obtain ⟨h₃, h₄⟩ :=
      isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Ioi_of_isTheta hB.continuous hB₀ hvd
        hBv hfold hfold' htop hk.le hy'
    exact exists_evalCLM_eq_ofVelocity q hq hq' hv hne hc hfold.2 hfold'
      (deriv_isBigO_of_apply_eq_neg_deriv (.of_forall hBK) (.of_forall hBv)) hf
      (h₃.congr' h'.symm .rfl) (h₄.congr' h'.deriv_atTop.symm .rfl)
      ((h₁.trans hinv).congr' h.symm .rfl)
      ((h₂.trans hinv).congr' h.deriv_atBot.symm .rfl)

/-- **The linearized operator at a fold end is Fredholm.** Let `u` be a trajectory in a
finite-dimensional space with nonvanishing velocity `v`, tending to a nondegenerate end at `-∞` and
to a fold end at `+∞`: the symmetric operators `B s` with `v' + B v = 0` have an injective limit
`B₁` at `-∞` and a limit `B₀` at `+∞` whose kernel is the line of the limiting direction `e` of `v`,
where `‖v‖ = Θ(s⁻²)` and `v' = O(s⁻³)`. Then `∂_s + B : W_u → L_u` is Fredholm for `1 < q < ∞`. -/
theorem isFredholm_linearizedCLM_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (hbot : Tendsto B atBot (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocity v c a hv hne hc).linearizedCLM q hB).IsFredholm := by
  obtain ⟨K, hBK⟩ := hB.continuous.exists_forall_norm_le_of_tendsto hbot htop
  exact (isFredholm_linearizedCLM_ofVelocity_iff_isClosed_range q hv hne hc hB hBK hBsymm hBv
    hfold.2 hfold').2 (finiteDimensional_ker_and_isClosed_range_linearizedCLM_ofVelocity q hv hne hc
      hB hBsymm hBv hfold hfold' he htop hker hbot hinj hq hq').2

/-- **The kernel of the linearized operator at a fold end.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocity`, evaluation at `0` maps the
kernel of `∂_s + B : W_u → L_u` onto the space of initial values of the square integrable solutions
of `x' + B x = 0` on the line, injectively by `TauCeti.DegenerateEndWeight.injOn_evalCLM_ker`. -/
theorem map_evalCLM_ker_linearizedCLM_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (hbot : Tendsto B atBot (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocity v c a hv hne hc).linearizedCLM q hB).ker.map
        ((ofVelocity v c a hv hne hc).evalCLM q 0 :
          (ofVelocity v c a hv hne hc).weightedSobolev q →ₗ[ℝ] E) =
      squareIntegrableSolutions B := by
  obtain ⟨hD, hU, hS, hUS⟩ := sections_ofVelocity (a := a) hv hne hc hB hBsymm hBv hfold hfold' he
    htop hker hbot hinj hq hq'
  rw [map_evalCLM_ker_eq_inf hB hD hU hS hUS,
    squareIntegrableSolutionsOn_Iio_inf_Ioi hB.continuous]

/-- **The dimension of the kernel of the linearized operator at a fold end.** Under the hypotheses
of `TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocity`, the kernel of
`∂_s + B : W_u → L_u` has the dimension of the space of square integrable solutions of
`x' + B x = 0` on the line. -/
theorem finrank_ker_linearizedCLM_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (hbot : Tendsto B atBot (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    Module.finrank ℝ ((ofVelocity v c a hv hne hc).linearizedCLM q hB).ker =
      Module.finrank ℝ (squareIntegrableSolutions B) := by
  obtain ⟨hD, hU, hS, hUS⟩ := sections_ofVelocity (a := a) hv hne hc hB hBsymm hBv hfold hfold' he
    htop hker hbot hinj hq hq'
  rw [finrank_ker_eq_finrank_inf hB hD hU hS hUS,
    squareIntegrableSolutionsOn_Iio_inf_Ioi hB.continuous]

/-- **The range of the linearized operator at a fold end.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocity`, a test function `η` lies in the
range of `∂_s + B : W_u → L_u` if and only if `∫ Ψ η`, for the inverse `Ψ` of the propagator of
`x' + B x = 0`, is the sum of an initial value of a solution square integrable on `(-∞, 0)` and of
one square integrable on `(0, ∞)`. -/
theorem toWeightedLp_mem_range_linearizedCLM_ofVelocity_iff
    (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (hbot : Tendsto B atBot (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤)
    (η : 𝓓((⊤ : Opens ℝ), E)) :
    haveI := FiniteDimensional.completeSpace ℝ E
    (ofVelocity v c a hv hne hc).toWeightedLp q η ∈
        ((ofVelocity v c a hv hne hc).linearizedCLM q hB).range ↔
      ∫ s, dysonSeries B s (η s) ∈
        squareIntegrableSolutionsOn B (Iio 0) ⊔ squareIntegrableSolutionsOn B (Ioi 0) := by
  obtain ⟨hD, hU, hS, hUS⟩ := sections_ofVelocity (a := a) hv hne hc hB hBsymm hBv hfold hfold' he
    htop hker hbot hinj hq hq'
  exact toWeightedLp_mem_range_iff_integral_mem_sup hB hD hU hS hUS η

/-- **The index of the linearized operator at a fold end.** Under the hypotheses of
`TauCeti.DegenerateEndWeight.isFredholm_linearizedCLM_ofVelocity`, the index of
`∂_s + B : W_u → L_u` is the number of negative eigenvalues of the limit `B₁` at the nondegenerate
end minus the number of negative eigenvalues of the limit `B₀` at the fold end, both counted with
multiplicity. The zero eigenvalue of `B₀` is not counted: this is the index of a path of operators
from `B₁` to `B₀ + ε`, for small `ε > 0`. -/
theorem index_linearizedCLM_ofVelocity (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hBsymm : ∀ s, (B s : E →ₗ[ℝ] E).IsSymmetric)
    (hBv : ∀ s, B s (v s) = -deriv v s)
    (hfold : (fun s ↦ ‖v s‖) =Θ[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (he : Tendsto (fun s ↦ ‖v s‖⁻¹ • v s) atTop (𝓝 e))
    (htop : Tendsto B atTop (𝓝 B₀)) (hker : B₀.ker ≤ ℝ ∙ e)
    (hbot : Tendsto B atBot (𝓝 B₁)) (hinj : Function.Injective B₁)
    (hq : 1 < q) (hq' : q ≠ ⊤) :
    haveI := FiniteDimensional.completeSpace ℝ E
    ((ofVelocity v c a hv hne hc).linearizedCLM q hB).index =
      (Module.finrank ℝ (Module.End.pointSpectralSubspace (B₁ : E →ₗ[ℝ] E) (Iio 0)) : ℤ) -
        Module.finrank ℝ (Module.End.pointSpectralSubspace (B₀ : E →ₗ[ℝ] E) (Iio 0)) := by
  obtain ⟨hD, hU, hS, hUS⟩ := sections_ofVelocity (a := a) hv hne hc hB hBsymm hBv hfold hfold' he
    htop hker hbot hinj hq hq'
  obtain ⟨hB₀, hB₁, hk, hv0, hexp⟩ :=
    ends_ofVelocity hv hne hB hBsymm hBv hfold hfold' he htop hker hbot
  -- the dimension of the unstable space at the nondegenerate end
  obtain ⟨M, -, hM⟩ := LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨α, hα, hα'⟩ := antilipschitzWith_iff_exists_mul_le_norm.1 ⟨M, hM⟩
  have hdimU := finrank_squareIntegrableSolutionsOn_Iio hB.continuous hB₁ hα hα' hbot
  -- the dimension of the stable space at the fold end, and the count of eigenvalues there
  have hdimS := finrank_squareIntegrableSolutionsOn_Ioi_of_not_isBigO_exp hB.continuous hB₀ htop
    hk.le hv0 hexp
  have hcount := hB₀.finrank_pointSpectralSubspace_add_finrank_pointSpectralSubspace_compl (Iio 0)
  rw [compl_Iio, ← insert_Ioi, Module.End.finrank_pointSpectralSubspace_insert_zero (lt_irrefl 0),
    hk] at hcount
  rw [index_eq_finrank_add_finrank_sub_finrank hB hD hU hS hUS
    (finiteDimensional_ker_and_isClosed_range_linearizedCLM_ofVelocity q hv hne hc hB
      hBsymm hBv hfold hfold' he htop hker hbot hinj hq hq').2]
  omega

end OfVelocity

end DegenerateEndWeight

end TauCeti
