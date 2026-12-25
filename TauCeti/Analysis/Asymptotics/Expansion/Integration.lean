/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Integration
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import TauCeti.Analysis.Asymptotics.Expansion.Poincare
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Termwise integration of Poincaré expansions

`Asymptotics.HasAsymptoticExpansion.integral_Ioi` integrates an inverse-power expansion at
positive infinity with vanishing constant and inverse-linear coefficients. The coefficient
of index `n` of the resulting expansion is `n⁻¹ • a (n + 1)` (DLMF §2.1(ii)).
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Asymptotics

/-! ### Termwise integration of a Poincaré expansion -/

/-- The tail integral of the remainder of an inverse-power sum with `a 0 = a 1 = 0`, computed
term by term. -/
private theorem integral_Ioi_sub_sum_inv_pow_smul [CompleteSpace E] {f : ℝ → E} {a : ℕ → E}
    (h0 : a 0 = 0) (h1 : a 1 = 0) {x : ℝ} (hx : 0 < x) (hf : IntegrableOn f (Ioi x)) (N : ℕ) :
    ∫ t in Ioi x, (f t - ∑ n ∈ range (N + 2), (t ^ n)⁻¹ • a n) =
      (∫ t in Ioi x, f t) - ∑ n ∈ range (N + 1), (x ^ n)⁻¹ • ((n : ℝ)⁻¹ • a (n + 1)) := by
  have hsum (t : ℝ) : ∑ n ∈ range (N + 2), (t ^ n)⁻¹ • a n =
      ∑ m ∈ range N, (t ^ (m + 2))⁻¹ • a (m + 2) := by
    rw [sum_range_succ', sum_range_succ']
    simp [h0, h1]
  have hint : IntegrableOn (fun t : ℝ ↦ ∑ m ∈ range N, (t ^ (m + 2))⁻¹ • a (m + 2)) (Ioi x) :=
    TauCeti.integrableOn_Ioi_sum_inv_pow_add_two_smul_iff.2 (Or.inl hx)
  simp only [hsum]
  rw [integral_sub hf hint, TauCeti.integral_Ioi_sum_inv_pow_add_two_smul _ _ hx.le,
    sum_range_succ' _ N]
  simp [smul_smul, mul_comm]

/-- **Termwise integration of a Poincaré expansion** (DLMF §2.1(ii)): let `E` be a complete real
normed space and let `f : ℝ → E` be a.e. strongly measurable on some tail `(c, ∞)` (for instance
continuous on `[c, ∞)`). If `f(x) ∼ ∑ aₛ x⁻ˢ` at `+∞` with `a₀ = a₁ = 0`, then
`∫ t in Ioi x, f t ∼ ∑_{s ≥ 1} (aₛ₊₁ / s) x⁻ˢ`. The coefficient of index `0` of the integrated
expansion is `0`. -/
theorem HasAsymptoticExpansion.integral_Ioi [CompleteSpace E] {f : ℝ → E} {a : ℕ → E} {c : ℝ}
    (hf : HasAsymptoticExpansion atTop (fun n (x : ℝ) ↦ (x ^ n)⁻¹) a f)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi c))) (h0 : a 0 = 0) (h1 : a 1 = 0) :
    HasAsymptoticExpansion atTop (fun n (x : ℝ) ↦ (x ^ n)⁻¹) (fun n ↦ (n : ℝ)⁻¹ • a (n + 1))
      fun x ↦ ∫ t in Ioi x, f t := by
  -- `f = O(t⁻²)`, so that `f` is integrable on tails
  have hf2 : f =O[atTop] fun t : ℝ ↦ (t ^ (1 + 1))⁻¹ := by
    refine (hf.isBigO 2).congr_left fun t ↦ ?_
    rw [sum_range_succ, sum_range_one]
    simp [h0, h1]
  have hfi := hasAntitoneBasis_atTop.tendsto_smallSets.eventually
    (hf2.integrableAtFilter ⟨Ioi c, Ioi_mem_atTop c, hfm⟩
    ⟨Ioi 1, Ioi_mem_atTop 1,
      TauCeti.integrableOn_Ioi_inv_pow_iff.2 ⟨by decide, zero_lt_one⟩⟩).eventually
  refine .of_isLittleO fun N ↦ ?_
  -- the remainder after `N + 2` terms is `O(t ^ (-(N + 2)))`; integrate it over the tail
  have hpow : (fun t : ℝ ↦ (t ^ (N + 2))⁻¹) =ᶠ[atTop] fun t : ℝ ↦ t ^ (-((N + 2 : ℕ) : ℝ)) :=
    (eventually_ge_atTop 0).mono fun t ht ↦ by
      dsimp only
      rw [Real.rpow_neg ht, Real.rpow_natCast]
  have he : -((N + 2 : ℕ) : ℝ) + 1 = -((N + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  have hpow' : (fun x : ℝ ↦ x ^ (-((N + 2 : ℕ) : ℝ) + 1)) =ᶠ[atTop]
      fun x : ℝ ↦ (x ^ (N + 1))⁻¹ :=
    (eventually_ge_atTop 0).mono fun x hx ↦ by
      dsimp only
      rw [he, Real.rpow_neg hx, Real.rpow_natCast]
  refine (((hf.isBigO (N + 2)).congr' EventuallyEq.rfl hpow).integral_Ioi_rpow.congr' ?_
    hpow').trans_isLittleO (isAsymptoticScale_inv_pow_atTop.isLittleO N)
  filter_upwards [hfi, eventually_gt_atTop 0] with x hfx hx
  exact integral_Ioi_sub_sum_inv_pow_smul h0 h1 hx (hfx.mono_set Ioi_subset_Ici_self) N

end Asymptotics
