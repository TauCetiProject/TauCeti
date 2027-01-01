/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import TauCeti.Analysis.Complex.PowerSeries.Holonomic.Span
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Analytic.Polynomial.Basic
import TauCeti.Analysis.Complex.PowerSeries.Holonomic.Uniformization
import TauCeti.Analysis.Complex.PowerSeries.RankBound
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# The holonomic rank bound of Calegari, Dimitrov and Tang

Let `U ⊆ ℂ`, let `χ = X + O(X²)` be a power series over `ℚ`, and let `p` be a nonconstant rational
function over `ℚ` without poles on `U` such that `p ∘ χ` has integral coefficients. The ring
`H(U, χ, ℤ)` consists of the power series over `ℚ` that are holonomic on `U` and have integral
pullback along `χ` (`TauCeti.integralHolonomicSeries`), and `W(U, χ, p)` is its span over the
subfield `ℚ(p)` of `ℚ⸨X⸩` (`TauCeti.integralHolonomicSpan`). Let `φ` be holomorphic on the open disc
of radius `R` and continuous on the closed disc, with values in `U` and `φ 0 = 0`. If
`1 < R |φ'(0)|`, then `W(U, χ, p)` is finite-dimensional over `ℚ(p)`, and

`dim W(U, χ, p) ≤ e * J / log (R |φ'(0)|)`, where `J` is the mean of `log⁺ |p ∘ φ|` over the circle
`|z| = R`.

The arithmetic rank bound `TauCeti.card_le_exp_one_mul_proximity_div_log` applies to series that are
uniformized along `φ` by holomorphic functions, whereas the elements of `H(U, χ, ℤ)` may have poles
in `U`. By `TauCeti.exists_forall_uniformizes_of_mem_integralHolonomicSeries` a common factor
`q(p)`, with `q ≠ 0` a polynomial over `ℤ`, clears the poles of a finite family without destroying
integrality. As `q(p)` is a nonzero element of `ℚ(p)`, it does not affect linear independence.

The bound is for the span over `ℚ(p)`. The source states it for the dimension over `ℚ(p)` of the
span over `ℚ(X)`, which can be larger if `X ∉ W(U, χ, p)`; the two spans agree if `χ` has integral
coefficients (`TauCeti.toSubring_integralHolonomicSpan_adjoin_eq`).

## Main results

* `TauCeti.card_le_of_mem_integralHolonomicSeries`: the bound for the number of elements of
  `H(U, χ, ℤ)` that are linearly independent over `ℚ(p)`.
* `TauCeti.finite_integralHolonomicSpan_adjoin`: `W(U, χ, p)` is finite-dimensional. Here `φ` only
  needs to be defined on the open disc.
* `TauCeti.finrank_integralHolonomicSpan_adjoin_le`: the bound for the dimension of `W(U, χ, p)`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Corollary 2.0.5 and its proof, p. 636.
-/

public section

open Metric PowerSeries Set
open scoped IntermediateField LaurentSeries Polynomial RatFunc

namespace TauCeti

variable {U : Set ℂ} {χ : ℚ⟦X⟧} {hχ : HasSubst χ} {p : RatFunc ℚ} {pSeries : ℚ⟦X⟧} {φ : ℂ → ℂ}
  {R : ℝ}

/-- **The rank bound for holonomic series with integral pullback.** Let `p` be a nonconstant
rational function over `ℚ` without poles on `U` such that `p ∘ χ` is integral, where
`χ = X + O(X²)`. Let `φ` be holomorphic on the open disc of radius `R` and continuous on the closed
disc, with values in `U`, `φ 0 = 0` and `1 < R |φ'(0)|`. Then at most `e * J / log (R |φ'(0)|)`
elements of `H(U, χ, ℤ)` are linearly independent over `ℚ(p)`, where `J` is the mean of
`log⁺ |p ∘ φ|` over the circle of radius `R`. -/
theorem card_le_of_mem_integralHolonomicSeries {ι : Type*} [Fintype ι]
    (hp : ¬∃ c, p = RatFunc.C c) (hreg : (pSeries : ℚ⸨X⸩) = p)
    (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0) (hpχ : IntegralSeries ℤ (pSeries.subst χ))
    (hχ₁ : coeff 1 χ = 1) (hφ : DiffContOnCl ℂ φ (ball 0 R)) (hφU : MapsTo φ (closedBall 0 R) U)
    (hφ0 : φ 0 = 0) (hRφ : 1 < R * ‖deriv φ 0‖) {f : ι → ℚ⟦X⟧}
    (hf : ∀ i, f i ∈ integralHolonomicSeries U hχ)
    (hli : LinearIndependent ℚ⟮(p : ℚ⸨X⸩)⟯ fun i ↦ (f i : ℚ⸨X⸩)) :
    (Fintype.card ι : ℝ) ≤ Real.exp 1 *
      ValueDistribution.proximity (fun z ↦ p.eval (algebraMap ℚ ℂ) (φ z)) ⊤ R /
        Real.log (R * ‖deriv φ 0‖) := by
  have hR : 0 < R := pos_of_mul_pos_left (zero_lt_one.trans hRφ) (norm_nonneg _)
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hφa : AnalyticOnNhd ℂ φ (ball 0 R) := hφ.differentiableOn.analyticOnNhd isOpen_ball
  obtain ⟨q, hq, hqf, hu⟩ := exists_forall_uniformizes_of_mem_integralHolonomicSeries hf hpU
    hreg hpχ
  choose u hu hfu using hu isOpen_ball ((convex_ball (0 : ℂ) R).isSimplyConnected ⟨0, h0⟩) h0 hφa
    (hφU.mono_left ball_subset_closedBall) hφ0
  -- As `p` has no poles on `U`, the function `p ∘ φ` is as regular as `φ`.
  have hg : DiffContOnCl ℂ (fun z ↦ p.eval (algebraMap ℚ ℂ) (φ z)) (ball 0 R) := by
    refine ⟨fun z hz ↦ ((hφa z hz).ratFunc_eval
      (hpU _ (hφU (ball_subset_closedBall hz)))).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball _ hR.ne']
    exact fun z hz ↦ ContinuousAt.comp_continuousWithinAt (g := fun w ↦ p.eval (algebraMap ℚ ℂ) w)
      (analyticAt_id.ratFunc_eval (hpU _ (hφU hz))).continuousAt (hφ.continuousOn_ball z hz)
  -- Multiplication by `q(p)`, a nonzero element of `ℚ(p)`, preserves independence.
  have hq' : ((Polynomial.aeval pSeries q : ℚ⟦X⟧) : ℚ⸨X⸩) = Polynomial.aeval (p : ℚ⸨X⸩) q := by
    simpa [← hreg] using Polynomial.map_aeval_eq_aeval_map (φ := .id ℤ)
      (ψ := HahnSeries.ofPowerSeries ℤ ℚ) (RingHom.ext_int _ _) q pSeries
  have hli' := (((TauCeti.RatFunc.transcendental_coe hp).restrictScalars
    (algebraMap ℤ ℚ).injective_int).linearIndependent_aeval_mul_iff hq).2 hli
  refine card_le_exp_one_mul_proximity_div_log hp hreg ?_ hχ₁ hpχ
    (fun i ↦ (mem_integralHolonomicSeries.1 (hqf i)).2)
    (by simpa only [PowerSeries.coe_mul, hq'] using hli') (hφa 0 h0) hφ0 hRφ hg
    (uniformizes_ratFunc_eval φ hreg) (fun i ↦ (hu i).differentiableOn) hfu
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq]
  exact IsNilpotent.eq_zero hχ

/-- Finite-dimensionality of `W(U, χ, p)` and the bound for its dimension, for a map `φ` on a closed
disc. -/
private theorem finite_and_finrank_le (hp : ¬∃ c, p = RatFunc.C c) (hreg : (pSeries : ℚ⸨X⸩) = p)
    (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0) (hpχ : IntegralSeries ℤ (pSeries.subst χ))
    (hχ₁ : coeff 1 χ = 1) (hφ : DiffContOnCl ℂ φ (ball 0 R)) (hφU : MapsTo φ (closedBall 0 R) U)
    (hφ0 : φ 0 = 0) (hRφ : 1 < R * ‖deriv φ 0‖) :
    Module.Finite ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ) ∧
      (Module.finrank ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ) : ℝ) ≤
        Real.exp 1 * ValueDistribution.proximity (fun z ↦ p.eval (algebraMap ℚ ℂ) (φ z)) ⊤ R /
          Real.log (R * ‖deriv φ 0‖) := by
  have key {ι : Type} [Fintype ι] {f : ι → ℚ⟦X⟧} (hf : ∀ i, f i ∈ integralHolonomicSeries U hχ) :=
    card_le_of_mem_integralHolonomicSeries hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ hf
  set B := Real.exp 1 * ValueDistribution.proximity (fun z ↦ p.eval (algebraMap ℚ ℂ) (φ z)) ⊤ R /
    Real.log (R * ‖deriv φ 0‖)
  have hB : 0 ≤ B := by
    simpa using key (f := Empty.elim) (fun i ↦ i.elim) linearIndependent_empty_type
  -- `W(U, χ, p)` is spanned by `H(U, χ, ℤ)`, so independent families in `H(U, χ, ℤ)` suffice.
  have h := finite_span_and_finrank_span_le (K := ℚ⟮(p : ℚ⸨X⸩)⟯) (n := ⌊B⌋₊)
    (s := (fun f : ℚ⟦X⟧ ↦ (f : ℚ⸨X⸩)) '' integralHolonomicSeries U hχ) fun t ht hli ↦ by
      choose f hf hfx using fun x : t ↦ ht x.property
      refine Nat.le_floor ?_
      simpa using card_le_of_mem_integralHolonomicSeries hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ hf
        (by simpa only [hfx] using hli)
  rw [← toSubmodule_integralHolonomicSpan] at h
  exact ⟨h.1, (Nat.cast_le.2 h.2).trans (Nat.floor_le hB)⟩

/-- **Finiteness of `W(U, χ, p)`.** Let `p` be a nonconstant rational function over `ℚ` without
poles on `U` such that `p ∘ χ` is integral, where `χ = X + O(X²)`. If there is a holomorphic map `φ`
from the open disc of radius `R` to `U` with `φ 0 = 0` and `1 < R |φ'(0)|`, then the span of
`H(U, χ, ℤ)` over `ℚ(p)` is finite-dimensional. -/
theorem finite_integralHolonomicSpan_adjoin (hp : ¬∃ c, p = RatFunc.C c)
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0)
    (hpχ : IntegralSeries ℤ (pSeries.subst χ)) (hχ₁ : coeff 1 χ = 1)
    (hφ : DifferentiableOn ℂ φ (ball 0 R)) (hφU : MapsTo φ (ball 0 R) U) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) :
    Module.Finite ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ) := by
  have hd : 0 < ‖deriv φ 0‖ := (norm_nonneg _).lt_of_ne' fun h ↦ by simp [h] at hRφ; linarith
  -- A slightly smaller closed disc still satisfies the hypotheses of the bound.
  obtain ⟨r, hr, hrR⟩ := exists_between ((div_lt_iff₀ hd).2 hRφ)
  have hsub := closedBall_subset_ball (x := (0 : ℂ)) hrR
  exact (finite_and_finrank_le hp hreg hpU hpχ hχ₁ (hφ.diffContOnCl_ball hsub)
    (hφU.mono_left hsub) hφ0 ((div_lt_iff₀ hd).1 hr)).1

/-- **The holonomic rank bound.** Let `p` be a nonconstant rational function over `ℚ` without poles
on `U` such that `p ∘ χ` is integral, where `χ = X + O(X²)`. Let `φ` be holomorphic on the open disc
of radius `R` and continuous on the closed disc, with values in `U`, `φ 0 = 0` and
`1 < R |φ'(0)|`. Then the span of `H(U, χ, ℤ)` over `ℚ(p)` has dimension at most
`e * J / log (R |φ'(0)|)`, where `J` is the mean of `log⁺ |p ∘ φ|` over the circle of radius `R`.
The span is finite-dimensional by `TauCeti.finite_integralHolonomicSpan_adjoin`. -/
theorem finrank_integralHolonomicSpan_adjoin_le (hp : ¬∃ c, p = RatFunc.C c)
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpU : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0)
    (hpχ : IntegralSeries ℤ (pSeries.subst χ)) (hχ₁ : coeff 1 χ = 1)
    (hφ : DiffContOnCl ℂ φ (ball 0 R)) (hφU : MapsTo φ (closedBall 0 R) U) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) :
    (Module.finrank ℚ⟮(p : ℚ⸨X⸩)⟯ (integralHolonomicSpan ℚ⟮(p : ℚ⸨X⸩)⟯ U hχ) : ℝ) ≤
      Real.exp 1 * ValueDistribution.proximity (fun z ↦ p.eval (algebraMap ℚ ℂ) (φ z)) ⊤ R /
        Real.log (R * ‖deriv φ 0‖) :=
  (finite_and_finrank_le hp hreg hpU hpχ hχ₁ hφ hφU hφ0 hRφ).2

/-- For `U = ℂ`, `p = X`, `χ = X` and `φ z = 2 z` on the unit disc the bound is `e`, so the
dimension is at most `2`. -/
example : Module.finrank ℚ⟮((RatFunc.X : RatFunc ℚ) : ℚ⸨X⸩)⟯
    (integralHolonomicSpan ℚ⟮((RatFunc.X : RatFunc ℚ) : ℚ⸨X⸩)⟯ univ
      (HasSubst.X' : HasSubst (X : ℚ⟦X⟧))) ≤ 2 := by
  have hX : IntegralSeries ℤ ((X : ℚ⟦X⟧).subst (X : ℚ⟦X⟧)) := by
    rw [subst_X HasSubst.X']
    exact integralSeries_int_iff.2 fun n ↦ ⟨if n = 1 then 1 else 0, by simp [coeff_X]⟩
  have hC : ¬∃ c : ℚ, RatFunc.X = RatFunc.C c := fun ⟨c, hc⟩ ↦ Polynomial.X_ne_C c <| by
    simpa only [RatFunc.num_X, RatFunc.num_C] using congrArg RatFunc.num hc
  have hJ : ValueDistribution.proximity (fun z : ℂ ↦ (2 : ℂ) * z) ⊤ 1 = Real.log 2 := by
    rw [ValueDistribution.proximity_top]
    refine Real.circleAverage_const_on_circle fun z hz ↦ ?_
    have hz : ‖z‖ = 1 := by simpa using hz
    simp [hz, Real.posLog_eq_log]
  have h := finrank_integralHolonomicSpan_adjoin_le (U := univ) (hχ := HasSubst.X')
    (φ := fun z ↦ 2 * z) (R := 1) hC (by rw [coe_X, RatFunc.coe_X]) (by simp) hX (by simp)
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ 2 * z).diffContOnCl (mapsTo_univ _ _) (by simp)
    (by simp)
  have hd : deriv (fun z : ℂ ↦ 2 * z) 0 = 2 := by simp
  simp only [RatFunc.eval_X, hJ, hd, Complex.norm_ofNat, one_mul,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] at h
  have h3 := h.trans_lt Real.exp_one_lt_three
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h3)

end TauCeti
