/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Forcing
public import TauCeti.Analysis.Semigroups.CauchyProblem.DuhamelLp
public import TauCeti.MeasureTheory.Function.Lp.SequenceValued.FixedPoint
import TauCeti.Topology.MetricSpace.Contracting

/-!
# Nonlinear diagonal heat evolution

A contraction on a closed forcing ball yields a zero-initial-data nonlinear Duhamel solution
with time-square-integrable derivative and generator. For finite spatial and time exponents,
the coordinate-projected fixed points converge in the forcing `Lp` space to a fixed point
of the full forcing map. Their Duhamel responses converge uniformly to that fixed point's response.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology lp

namespace TauCeti.Semigroups

variable {ι : Type*} {T r : ℝ} {K : ℝ≥0}


local notation "𝓕" => Lp ℓ²(ι, ℝ) 2 (volume.restrict (Ioc 0 T))
local notation "𝓢" m => ContractionSemigroup.toStronglyContinuousSemigroup
  (ContractionSemigroup.ofLpMultiplication (p := 2) (ENNReal.ofNat_ne_top (n := 2)) m)

/-- A contracting nonlinear diagonal heat residual yields a continuous Duhamel solution `u`
on `[0, T]` with `u 0 = 0` and `u' + m · u = N(u)` almost everywhere on `(0, T]`.
The derivative and generator term are square-integrable with combined energy at most `r²`,
and the forcing `F = N(u)` separately satisfies `‖F‖ ≤ r`. -/
theorem ContractionSemigroup.ofLpMultiplication_exists_nonlinear_solution
    (m : ι → ℝ≥0) (N : (ℝ → ℓ²(ι, ℝ)) → 𝓕) (hK : K < 1)
    (hzero : ‖N ((𝓢 m).duhamel (0 : 𝓕))‖ ≤ (1 - (K : ℝ)) * r)
    (hLip : ∀ F G : 𝓕, ‖F‖ ≤ r → ‖G‖ ≤ r →
      ‖N ((𝓢 m).duhamel F) - N ((𝓢 m).duhamel G)‖ ≤ (K : ℝ) * ‖F - G‖) :
    ∃ (F : 𝓕) (D G : ℝ → ℓ²(ι, ℝ)), ‖F‖ ≤ r ∧ N ((𝓢 m).duhamel F) = F ∧
      (𝓢 m).duhamel F 0 = 0 ∧ ContinuousOn ((𝓢 m).duhamel F) (Icc 0 T) ∧
      MemLp D 2 (volume.restrict (Ioc 0 T)) ∧ MemLp G 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt ((𝓢 m).duhamel F) (D t) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), D t + G t = (N ((𝓢 m).duhamel F)) t ∧
        ∀ i, G t i = (m i : ℝ) * (𝓢 m).duhamel F t i) ∧
      (∫ t in Ioc 0 T, ‖D t‖ ^ 2) + (∫ t in Ioc 0 T, ‖G t‖ ^ 2) ≤ r ^ 2 := by
  classical
  let S := 𝓢 m
  let R (F : 𝓕) := N (S.duhamel F)
  have hz : ‖R 0‖ ≤ (1 - (K : ℝ)) * r := by
    simpa only [R] using hzero
  obtain ⟨F, hFn, hfix, _⟩ := TauCeti.exists_fixedPoint_norm_le R hK hz hLip
  obtain ⟨D, G, hD, hG, _, hderiv, heq, henergy⟩ :=
    ofLpMultiplication_duhamel_exists_maximalRegularity m (Lp.memLp F)
  refine ⟨F, D, G, hFn, hfix, S.duhamel_of_nonpos le_rfl,
    (S.continuousOn_duhamel_Iic ((Lp.memLp F).integrable (by norm_num))).mono
      (fun t ht ↦ ht.2), hD, hG, hderiv, ?_, ?_⟩
  · filter_upwards [heq] with t ht
    obtain ⟨hmem, hgen, hsum⟩ := ht
    have hsource : N (S.duhamel F) = F := hfix
    refine ⟨by rw [hsource, hsum], fun i ↦ ?_⟩
    have h := congrArg (fun x : ℓ²(ι, ℝ) ↦ x i) hgen
    rw [ofLpMultiplication_generator_apply_apply] at h
    simpa only [FunLike.coe_neg, Pi.neg_apply, neg_mul, neg_inj] using h.symm
  · exact henergy.trans ((Lp.integral_norm_sq_eq_norm_sq F).trans_le
      ((sq_le_sq₀ (norm_nonneg F) ((norm_nonneg F).trans hFn)).mpr hFn))

section Projected

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

local notation "𝓕ₚ" => Lp ℓ^p(ι, ℝ) q (volume.restrict (Ioc 0 T))
local notation "𝓢ₚ[" hp ", " m "]" => ContractionSemigroup.toStronglyContinuousSemigroup
  (ContractionSemigroup.ofLpMultiplication hp m)

/-- For finite exponents, finite-mode nonlinear Duhamel solutions converge uniformly to a full
nonlinear response.
Each projected force is self-consistent with the nonlinearity projected onto the retained
coordinates, and the associated path has no other spatial coordinates. -/
theorem ContractionSemigroup.ofLpMultiplication_exists_projected_nonlinear_solutions
    [DecidableEq ι] {J : Type*} {l : Filter J} (hp : p ≠ ∞) (hq : q ≠ ∞)
    (m : ι → ℝ≥0) (N : (ℝ → ℓ^p(ι, ℝ)) → 𝓕ₚ)
    (hK : K < 1) (hzero : ‖N (𝓢ₚ[hp, m].duhamel (0 : 𝓕ₚ))‖ ≤ (1 - (K : ℝ)) * r)
    (hLip : ∀ F G : 𝓕ₚ, ‖F‖ ≤ r → ‖G‖ ≤ r →
      ‖N (𝓢ₚ[hp, m].duhamel F) - N (𝓢ₚ[hp, m].duhamel G)‖ ≤ (K : ℝ) * ‖F - G‖)
    (s : J → Finset ι) (hs : Tendsto s l atTop) :
    ∃ (F : 𝓕ₚ) (G : J → 𝓕ₚ), ‖F‖ ≤ r ∧ N (𝓢ₚ[hp, m].duhamel F) = F ∧
      (∀ n, ‖G n‖ ≤ r ∧ Lp.coordinateTruncation (s n) (N (𝓢ₚ[hp, m].duhamel (G n))) = G n ∧
        ∀ t ∈ Icc 0 T, ∀ i ∉ s n, 𝓢ₚ[hp, m].duhamel (G n) t i = 0) ∧
      Tendsto G l (𝓝 F) ∧
      TendstoUniformlyOn (fun n ↦ 𝓢ₚ[hp, m].duhamel (G n)) (𝓢ₚ[hp, m].duhamel F) l (Icc 0 T) := by
  obtain ⟨F, G, hF, hfix, hG, _, hconv⟩ :=
    Lp.exists_projected_fixedPoints hp hq (fun F ↦ N (𝓢ₚ[hp, m].duhamel F)) hK hzero hLip s hs
  refine ⟨F, G, hF, hfix, fun n ↦ ⟨(hG n).1, (hG n).2.1, fun t ht i hi ↦ ?_⟩, hconv, ?_⟩
  · exact DiagonalHeat.duhamel_apply_eq_zero_of_coordinateTruncation_eq_self hp m (s n)
      (G n) (hG n).2.2 ht hi
  · exact 𝓢ₚ[hp, m].tendstoUniformlyOn_duhamel_of_tendsto
      (fun τ _ ↦ (ofLpMultiplication hp m).contracting_real τ) hconv

end Projected

end TauCeti.Semigroups
