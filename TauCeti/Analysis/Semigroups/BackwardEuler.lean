/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.LaxEquivalence.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Orbit.Algebra
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds

/-!
# The backward Euler scheme and the exponential formula

Let `S` be a strongly continuous semigroup on a Banach space `X`, with generator `A`. The *backward
Euler scheme* for `u' = A u` replaces the exact step `S τ` by `(1 - τ A)⁻¹ = τ⁻¹ R(τ⁻¹, A)`, with
`R` the resolvent. It is stable, by the Hille–Yosida bounds on the powers of the resolvent, and
consistent, since `τ⁻¹ ((1 - τ A)⁻¹ x - x)` and `τ⁻¹ (S τ x - x)` both tend to `A x` for `x` in the
domain of `A`. By the Lax equivalence theorem it converges, which is the **exponential formula**

`S t x = lim (1 - (t / n) A)⁻ⁿ x` as `n → ∞`, for `t > 0`.

It transfers properties of the resolvent to the semigroup. For instance, a closed set that is
mapped into itself by `λ R(λ, A)` for all large `λ` is invariant under the semigroup
(`TauCeti.Semigroups.StronglyContinuousSemigroup.mapsTo_of_eventually_mapsTo_smul_resolvent`);
taking the cone of nonnegative functions, a semigroup with positive resolvent is positive.

## Main statements

* `TauCeti.Semigroups.StronglyContinuousSemigroup.isStableScheme_smul_resolvent`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.isConsistentScheme_smul_resolvent`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.isConvergentScheme_smul_resolvent`: the backward
  Euler scheme is stable, consistent and convergent.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.tendsto_smul_resolvent_pow_apply`: the
  exponential formula.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.mapsTo_of_eventually_mapsTo_smul_resolvent`:
  closed sets invariant under the scaled resolvents are invariant under the semigroup.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983: Chapter 1, Theorem 8.3 (the exponential formula).
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000: Corollary III.5.5 (the Post–Widder inversion formula).
-/

public section

open Filter Set Topology
open scoped NNReal

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (S : StronglyContinuousSemigroup X)

/-- **The backward Euler scheme is stable** on every finite time horizon. -/
@[simp]
theorem isStableScheme_smul_resolvent (T : ℝ≥0) :
    IsStableScheme (fun τ : ℝ≥0 ↦ (τ : ℝ)⁻¹ • S.generator.resolvent (τ : ℝ)⁻¹) T := by
  obtain ⟨ω, M, hω, hb⟩ := S.existsGrowthBound_ge_omega 0
  lift ω to ℝ≥0 using hω
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  refine isStableScheme_iff.2 ⟨(2 * ω + 1)⁻¹, by positivity, M * Real.exp (2 * ω * T),
    fun τ hτ hτω n hn ↦ ?_⟩
  rw [← one_div, le_div_iff₀ (by positivity)] at hτω
  have hτω' : (τ : ℝ) * (2 * ω + 1) ≤ 1 := by exact_mod_cast hτω
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hω0 : (0 : ℝ) ≤ ω := ω.coe_nonneg
  have hlt : (ω : ℝ) < (τ : ℝ)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hτ']
    nlinarith [mul_nonneg hω0 hτ'.le]
  -- One step costs a factor `(1 - ω τ)⁻¹ ≤ 1 + 2 ω τ ≤ e ^ (2 ω τ)`.
  have hstep : (τ : ℝ)⁻¹ / ((τ : ℝ)⁻¹ - ω) ≤ Real.exp (2 * ω * τ) := by
    rw [div_le_iff₀ (sub_pos.2 hlt)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sub_pos.2 hlt).le)
    have h : (τ : ℝ) * (τ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hτ'.ne'
    nlinarith [mul_nonneg hω0 (by nlinarith : 0 ≤ 1 - 2 * ω * (τ : ℝ))]
  calc ‖((τ : ℝ)⁻¹ • S.generator.resolvent (τ : ℝ)⁻¹) ^ n‖
      = (τ : ℝ)⁻¹ ^ n * ‖S.generator.resolvent (τ : ℝ)⁻¹ ^ n‖ := by
        rw [smul_pow, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (τ : ℝ)⁻¹ ^ n * (M / ((τ : ℝ)⁻¹ - ω) ^ n) := by
        gcongr
        exact S.norm_generator_resolvent_pow_le hb hlt n
    _ = M * ((τ : ℝ)⁻¹ / ((τ : ℝ)⁻¹ - ω)) ^ n := by rw [div_pow]; ring
    _ ≤ M * Real.exp (2 * ω * τ) ^ n := by gcongr
    _ = M * Real.exp (2 * ω * (n * τ)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ M * Real.exp (2 * ω * T) := by
        gcongr
        exact_mod_cast hn

/-- **The backward Euler scheme is consistent** with the semigroup on every finite time horizon: on
the domain of the generator, the one-step error along an orbit is `o(τ)`. -/
@[simp]
theorem isConsistentScheme_smul_resolvent (T : ℝ≥0) :
    IsConsistentScheme S (fun τ : ℝ≥0 ↦ (τ : ℝ)⁻¹ • S.generator.resolvent (τ : ℝ)⁻¹) T := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  obtain ⟨K, hK0, hK⟩ := S.exists_norm_realOperator_le T
  refine isConsistentScheme_iff.2 ⟨S.domain, S.dense_domain, fun x hx ε hε ↦ ?_⟩
  have hx' : x ∈ S.generator.domain := S.generator_domain ▸ hx
  have hlim := ((S.tendsto_smul_resolventFun_apply hb (S.generator ⟨x, hx'⟩)).comp
    tendsto_inv_nhdsGT_zero).sub (S.generator_tendsto ⟨x, hx⟩)
  rw [sub_self] at hlim
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0, ω < τ⁻¹ ∧
      ‖τ⁻¹ • S.generator.resolvent τ⁻¹ x - S.realOperator τ x‖ ≤ ε / (K + 1) * τ := by
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop ω),
      hlim.norm.eventually_le_const (by simpa using (by positivity : 0 < ε / (K + 1))),
      self_mem_nhdsWithin] with τ hτω hτ hτ0
    refine ⟨hτω, ?_⟩
    have hτ0' : (0 : ℝ) < τ := hτ0
    have hres := S.mem_continuousResolventSet_generator hb hτω
    -- The difference of the two quotients is `τ⁻¹` times the one-step error at `x`.
    have hquot : τ⁻¹ • S.resolventFun hb τ⁻¹ (S.generator ⟨x, hx'⟩) -
        (1 / τ) • (S.realOperator τ x - x) =
          τ⁻¹ • (τ⁻¹ • S.generator.resolvent τ⁻¹ x - S.realOperator τ x) := by
      rw [S.resolventFun_of_lt hb hτω, ← S.generator_resolvent_eq hb hτω,
        LinearPMap.resolvent_apply_comm hres ⟨x, hx'⟩, LinearPMap.apply_resolvent hres x]
      module
    rw [Function.comp_apply, hquot, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hτ0'] at hτ
    linarith
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨δ.toNNReal, Real.toNNReal_pos.2 hδ, fun τ hτ hτδ t ht ↦ ?_⟩
  obtain ⟨hτω, herr⟩ := hδ' ⟨NNReal.coe_pos.2 hτ, Real.lt_toNNReal_iff_coe_lt.1 hτδ⟩
  -- The one-step error at `S t x` is `S t` applied to the one-step error at `x`.
  have hcomm : ((τ : ℝ)⁻¹ • S.generator.resolvent (τ : ℝ)⁻¹) (S t x) - S τ (S t x) =
      S t ((τ : ℝ)⁻¹ • S.generator.resolvent (τ : ℝ)⁻¹ x - S.realOperator τ x) := by
    have hR := S.resolvent_realOperator_comm hb _ hτω t x
    rw [← S.generator_resolvent_eq hb hτω, S.realOperator_coe] at hR
    rw [smul_apply, hR, map_sub, map_smul, S.realOperator_coe, S.apply_comm]
  rw [hcomm]
  have hKt : ‖S t‖ ≤ K := by simpa using hK t (by exact_mod_cast ht)
  calc _ ≤ K * (ε / (K + 1) * τ) := (S t).le_of_opNorm_le_of_le hKt herr
    _ = ε * (K / (K + 1)) * τ := by ring
    _ ≤ ε * 1 * τ := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
    _ = ε * τ := by rw [mul_one]

/-- **The backward Euler scheme converges** to the semigroup on every finite time horizon. -/
@[simp]
theorem isConvergentScheme_smul_resolvent (T : ℝ≥0) :
    IsConvergentScheme S (fun τ : ℝ≥0 ↦ (τ : ℝ)⁻¹ • S.generator.resolvent (τ : ℝ)⁻¹) T :=
  (S.isStableScheme_smul_resolvent T).isConvergentScheme (S.isConsistentScheme_smul_resolvent T)

/-- **The exponential formula**: `S t x` is the limit of `((n / t) R(n / t, A)) ^ n x`, that is of
`(1 - (t / n) A)⁻ⁿ x`, for `t > 0`. -/
theorem tendsto_smul_resolvent_pow_apply {t : ℝ≥0} (ht : 0 < t) (x : X) :
    Tendsto (fun n : ℕ ↦ (((n / t : ℝ) • S.generator.resolvent (n / t : ℝ)) ^ n) x) atTop
      (𝓝 (S t x)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hmul (j : ℕ) : ((j + 1 : ℕ) : ℝ≥0) * (t / (j + 1 : ℕ)) = t :=
    mul_div_cancel₀ t (by positivity)
  have h := isConvergentScheme_iff.1 (S.isConvergentScheme_smul_resolvent t) x
    (fun j ↦ t / (j + 1 : ℕ)) (fun j ↦ j + 1) (t := t) (fun j ↦ by positivity)
    ((tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1))
    (fun j ↦ (hmul j).le) (by simpa only [hmul] using tendsto_const_nhds)
  simpa only [NNReal.coe_div, NNReal.coe_natCast, inv_div] using h

/-- **Closed sets invariant under the resolvent are invariant under the semigroup.** If
`λ R(λ, A)` maps a closed set `C` into itself for all large `λ`, then so does every `S t`. -/
theorem mapsTo_of_eventually_mapsTo_smul_resolvent {C : Set X} (hC : IsClosed C)
    (h : ∀ᶠ lambda : ℝ in atTop, MapsTo (lambda • S.generator.resolvent lambda) C C) (t : ℝ≥0) :
    MapsTo (S t) C C := by
  intro x hx
  rcases eq_zero_or_pos t with rfl | ht
  · simpa using hx
  refine hC.mem_of_tendsto (S.tendsto_smul_resolvent_pow_apply ht x) ?_
  have ht' : Tendsto (fun n : ℕ ↦ (n / t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (NNReal.coe_pos.2 ht)
  filter_upwards [ht'.eventually h] with n hn
  rw [pow_apply_eq_iterate]
  exact hn.iterate n hx

end TauCeti.Semigroups.StronglyContinuousSemigroup
