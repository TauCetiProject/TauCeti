/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.CStarAlgebra.Multiplier.ZeroAtInfty.Strict
public import TauCeti.Topology.Order.Interval.LocallyCompact

/-!
# Multipliers of `C₀((0, 1])`

Concrete checks of `ZeroAtInftyContinuousMap.multiplierStarAlgEquiv` and of the strict topology
for the half-open interval `(0, 1]`, whose multiplier algebra is `C_b((0, 1])`:

1. `t ↦ sin (1 / t)` is bounded and continuous on `(0, 1]` but has no limit as `t → 0⁺`, so its
   multiplier does not lie in `C₀((0, 1], ℂ)` (`sinInv_multiplier_notMem_range_coe`).
2. The functions `t ↦ (1 - t) ^ n` are bounded by `1` and converge strictly to `0`
   (`tendsto_strict_oneSubPow`), but not in norm, since each has norm at least `1 / 2`
   (`not_tendsto_oneSubPow`).
3. The functions `t ↦ t ^ n` converge pointwise to `0` on `(0, 1)` and to `1` at `t = 1`. This
   pointwise limit is not continuous, so they have no strict limit (`not_tendsto_strict_coordPow`).
4. The functions `t ↦ sin (n * t)` have no strict limit: at `t = π / 4` they take the value `0`
   for `n = 8 * k` and the value `1` for `n = 8 * k + 2` (`not_tendsto_strict_sinNatMul`).
-/

public section

noncomputable section

open Filter Topology ZeroAtInftyContinuousMap TauCeti.DoubleCentralizerStrict
open scoped BoundedContinuousFunction MultiplierAlgebra ZeroAtInfty

namespace TauCeti.MultiplierZeroAtInftyExample

/-- A continuous real function on `(0, 1]` bounded by `1` in absolute value, as a bounded
continuous complex function. -/
private def ofRealBounded (f : Set.Ioc (0 : ℝ) 1 → ℝ) (hf : Continuous f) (h : ∀ t, |f t| ≤ 1) :
    Set.Ioc (0 : ℝ) 1 →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun t => (f t : ℂ)) (Complex.continuous_ofReal.comp hf) 1 fun t => by
    simpa using h t

private theorem ofRealBounded_apply (f : Set.Ioc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (h : ∀ t, |f t| ≤ 1) (t : Set.Ioc (0 : ℝ) 1) : ofRealBounded f hf h t = f t := by
  rw [ofRealBounded, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

private theorem norm_ofRealBounded_le (f : Set.Ioc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (h : ∀ t, |f t| ≤ 1) : ‖ofRealBounded f hf h‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _

/-! ### 1. A multiplier outside `C₀((0, 1])` -/

/-- The bounded continuous function `t ↦ sin (1 / t)` on `(0, 1]`. -/
def sinInv : Set.Ioc (0 : ℝ) 1 →ᵇ ℂ :=
  ofRealBounded (fun t => Real.sin (1 / (t : ℝ)))
    (Real.continuous_sin.comp
      (continuous_const.div continuous_subtypeVal fun t => t.property.1.ne'))
    fun _ => Real.abs_sin_le_one _

@[simp]
theorem sinInv_apply (t : Set.Ioc (0 : ℝ) 1) : sinInv t = Real.sin (1 / (t : ℝ)) :=
  ofRealBounded_apply _ _ _ t

/-- `t ↦ sin (1 / t)` does not tend to `0` as `t → 0⁺`, the point at infinity of `(0, 1]`: it
takes the value `1` at `t = 1 / (π / 2 + 2 π n)` for every natural `n`. -/
theorem not_tendsto_sinInv : ¬ Tendsto sinInv (cocompact (Set.Ioc (0 : ℝ) 1)) (𝓝 0) := by
  intro h
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (h.eventually (Metric.ball_mem_nhds 0 one_pos))
  have h0 : (0 : ℝ) ∉ ((↑) '' K : Set ℝ) := fun ⟨t, _, ht⟩ => t.property.1.ne' ht
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 (hK.image continuous_subtypeVal).isClosed.isOpen_compl 0 h0
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hπ : 1 ≤ Real.pi / 2 + n * (2 * Real.pi) := by
    nlinarith [Real.two_le_pi, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpos : 0 < 1 / (Real.pi / 2 + n * (2 * Real.pi)) := by positivity
  have hlt : 1 / (Real.pi / 2 + n * (2 * Real.pi)) < δ := by
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hδ] at hn
    nlinarith [Real.two_le_pi, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let t : Set.Ioc (0 : ℝ) 1 := ⟨_, hpos, (div_le_one (by linarith)).2 hπ⟩
  have hmem : (t : ℝ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg t.property.1.le]
    simpa [t] using hlt
  have htK : t ∉ K := fun ht => hball hmem ⟨t, ht, rfl⟩
  have hsin : Real.sin (1 / (t : ℝ)) = 1 := by
    simp only [t, one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have h1 : dist (sinInv t) 0 < 1 := hKs htK
  rw [sinInv_apply, hsin, Complex.ofReal_one, dist_zero_right, norm_one] at h1
  exact lt_irrefl _ h1

/-- **A multiplier of `C₀((0, 1])` outside `C₀((0, 1])`.** The multiplier of `t ↦ sin (1 / t)`
does not come from `C₀((0, 1], ℂ)`. -/
theorem sinInv_multiplier_notMem_range_coe :
    (multiplierStarAlgEquiv _).symm sinInv ∉ Set.range (DoubleCentralizer.coe ℂ) := by
  rw [multiplierStarAlgEquiv_symm_mem_range_coe_iff]
  exact not_tendsto_sinInv

/-! ### 2. Strict convergence without norm convergence -/

/-- The bounded continuous function `t ↦ (1 - t) ^ n` on `(0, 1]`. -/
def oneSubPow (n : ℕ) : Set.Ioc (0 : ℝ) 1 →ᵇ ℂ :=
  ofRealBounded (fun t => (1 - (t : ℝ)) ^ n) (by fun_prop) fun t => by
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.2 t.property.2) n)]
    exact pow_le_one₀ (sub_nonneg.2 t.property.2) (by linarith [t.property.1])

@[simp]
theorem oneSubPow_apply (n : ℕ) (t : Set.Ioc (0 : ℝ) 1) :
    oneSubPow n t = (((1 - (t : ℝ)) ^ n : ℝ) : ℂ) :=
  ofRealBounded_apply _ _ _ t

/-- **Strict convergence.** The multipliers `t ↦ (1 - t) ^ n` of `C₀((0, 1])` converge strictly to
`0`: they are bounded by `1` and converge to `0` uniformly on each compact subset of `(0, 1]`. -/
theorem tendsto_strict_oneSubPow :
    Tendsto (fun n => ofDoubleCentralizer ((multiplierStarAlgEquiv _).symm (oneSubPow n))) atTop
      (𝓝 0) := by
  refine (tendsto_strict_iff_forall_isCompact_tendstoUniformlyOn
    ⟨1, Eventually.of_forall fun n => ?_⟩).2 fun K hK => ?_
  · rw [toDoubleCentralizer_ofDoubleCentralizer]
    calc _ = ‖oneSubPow n‖ :=
          StarAlgEquiv.norm_map (multiplierStarAlgEquiv (Set.Ioc (0 : ℝ) 1)).symm (oneSubPow n)
      _ ≤ 1 := norm_ofRealBounded_le _ _ _
  simp only [StarAlgEquiv.apply_symm_apply, toDoubleCentralizer_zero, map_zero]
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨t₀, -, ht₀⟩ := hK.exists_isMinOn hne continuous_subtypeVal.continuousOn
  have hlim : Tendsto (fun n => (1 - (t₀ : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 t₀.property.2) (by linarith [t₀.property.1])
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  have ht₀t : (t₀ : ℝ) ≤ t := isMinOn_iff.1 ht₀ t ht
  rw [FunLike.coe_zero, Pi.zero_apply, dist_zero_left, oneSubPow_apply,
    Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.2 t.property.2) n)]
  exact (pow_le_pow_left₀ (sub_nonneg.2 t.property.2) (by linarith) n).trans_lt hn

/-- Each `t ↦ (1 - t) ^ n` has norm at least `1 / 2`, by Bernoulli's inequality at
`t = 1 / (2 n + 2)`. -/
theorem one_half_le_norm_oneSubPow (n : ℕ) : 1 / 2 ≤ ‖oneSubPow n‖ := by
  have hpos : (0 : ℝ) < 1 / (2 * n + 2) := by positivity
  have hle : 1 / (2 * (n : ℝ) + 2) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg' (α := ℝ)])
  let t : Set.Ioc (0 : ℝ) 1 := ⟨_, hpos, hle⟩
  have hbern := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ) + 2))) (by linarith) n
  have hn : (n : ℝ) * (1 / (2 * n + 2)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  calc 1 / 2 ≤ (1 - 1 / (2 * (n : ℝ) + 2)) ^ n := by
        rw [sub_eq_add_neg]
        linarith
    _ = ‖oneSubPow n t‖ := by
        rw [oneSubPow_apply, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith) n)]
    _ ≤ ‖oneSubPow n‖ := (oneSubPow n).norm_coe_le_norm t

/-- **No norm convergence.** The multipliers `t ↦ (1 - t) ^ n` do not converge to `0` in the norm
of the multiplier algebra. -/
theorem not_tendsto_oneSubPow :
    ¬ Tendsto (fun n => (multiplierStarAlgEquiv _).symm (oneSubPow n)) atTop (𝓝 0) := by
  intro h
  obtain ⟨n, hn⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 h).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hnorm : ‖(multiplierStarAlgEquiv (Set.Ioc (0 : ℝ) 1)).symm (oneSubPow n)‖ =
      ‖oneSubPow n‖ :=
    StarAlgEquiv.norm_map (multiplierStarAlgEquiv (Set.Ioc (0 : ℝ) 1)).symm (oneSubPow n)
  linarith [one_half_le_norm_oneSubPow n]

/-! ### 3. A bounded pointwise convergent sequence without strict limit -/

/-- The bounded continuous function `t ↦ t ^ n` on `(0, 1]`. -/
def coordPow (n : ℕ) : Set.Ioc (0 : ℝ) 1 →ᵇ ℂ :=
  ofRealBounded (fun t => (t : ℝ) ^ n) (by fun_prop) fun t => by
    rw [abs_of_nonneg (pow_nonneg t.property.1.le n)]
    exact pow_le_one₀ t.property.1.le t.property.2

@[simp]
theorem coordPow_apply (n : ℕ) (t : Set.Ioc (0 : ℝ) 1) : coordPow n t = (((t : ℝ) ^ n : ℝ) : ℂ) :=
  ofRealBounded_apply _ _ _ t

/-- **No strict limit.** The multipliers `t ↦ t ^ n` of `C₀((0, 1])` have no strict limit: a strict
limit would be a continuous function equal to `0` on `(0, 1)` and to `1` at `1`. -/
theorem not_tendsto_strict_coordPow (m₀ : 𝓜ₛ(ℂ, C₀(Set.Ioc (0 : ℝ) 1, ℂ))) :
    ¬ Tendsto (fun n => ofDoubleCentralizer ((multiplierStarAlgEquiv _).symm (coordPow n))) atTop
      (𝓝 m₀) := by
  intro h
  set g₀ := multiplierStarAlgEquiv _ m₀.toDoubleCentralizer
  have hpt (t : Set.Ioc (0 : ℝ) 1) : Tendsto (fun n => coordPow n t) atTop (𝓝 (g₀ t)) := by
    simpa using tendsto_multiplierStarAlgEquiv_apply_of_tendsto h t
  have hone : g₀ ⟨1, one_pos, le_rfl⟩ = 1 := tendsto_nhds_unique (hpt _) (by simp)
  have hzero (t : Set.Ioc (0 : ℝ) 1) (ht : (t : ℝ) < 1) : g₀ t = 0 := by
    refine tendsto_nhds_unique (hpt t) ?_
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one t.property.1.le ht)
  have hs (k : ℕ) : 0 < 1 - 1 / (2 * ((k : ℝ) + 1)) ∧ 1 - 1 / (2 * ((k : ℝ) + 1)) < 1 := by
    have h₁ : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [k.cast_nonneg' (α := ℝ)])
    have h₂ : 0 < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    constructor <;> linarith
  let s (k : ℕ) : Set.Ioc (0 : ℝ) 1 := ⟨_, (hs k).1, (hs k).2.le⟩
  have hlim : Tendsto s atTop (𝓝 ⟨1, one_pos, le_rfl⟩) := by
    refine tendsto_subtype_rng.2 ?_
    simpa [s, mul_comm, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2).const_sub (1 : ℝ)
  have h₁ := (g₀.continuous.tendsto _).comp hlim
  rw [hone] at h₁
  have h₀ : Tendsto (g₀ ∘ s) atTop (𝓝 0) := by
    simp [Function.comp_def, hzero (s _) (hs _).2]
  exact one_ne_zero (tendsto_nhds_unique h₁ h₀)

/-! ### 4. An oscillating sequence without strict limit -/

/-- The bounded continuous function `t ↦ sin (n * t)` on `(0, 1]`. -/
def sinNatMul (n : ℕ) : Set.Ioc (0 : ℝ) 1 →ᵇ ℂ :=
  ofRealBounded (fun t => Real.sin (n * t)) (by fun_prop) fun _ => Real.abs_sin_le_one _

@[simp]
theorem sinNatMul_apply (n : ℕ) (t : Set.Ioc (0 : ℝ) 1) :
    sinNatMul n t = Real.sin (n * (t : ℝ)) :=
  ofRealBounded_apply _ _ _ t

/-- **No strict limit.** The multipliers `t ↦ sin (n * t)` of `C₀((0, 1])` have no strict limit:
at `t = π / 4` they take the value `0` for `n = 8 * k` and the value `1` for `n = 8 * k + 2`, so
they do not even converge pointwise. -/
theorem not_tendsto_strict_sinNatMul (m₀ : 𝓜ₛ(ℂ, C₀(Set.Ioc (0 : ℝ) 1, ℂ))) :
    ¬ Tendsto (fun n => ofDoubleCentralizer ((multiplierStarAlgEquiv _).symm (sinNatMul n)))
      atTop (𝓝 m₀) := by
  intro h
  let t : Set.Ioc (0 : ℝ) 1 := ⟨Real.pi / 4, by positivity, by linarith [Real.pi_le_four]⟩
  have hpt : Tendsto (fun n => sinNatMul n t) atTop
      (𝓝 (multiplierStarAlgEquiv _ m₀.toDoubleCentralizer t)) := by
    simpa using tendsto_multiplierStarAlgEquiv_apply_of_tendsto h t
  have h₀ (k : ℕ) : sinNatMul (8 * k) t = 0 := by
    rw [sinNatMul_apply, show ((8 * k : ℕ) : ℝ) * (Real.pi / 4) = ((2 * k : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  have h₁ (k : ℕ) : sinNatMul (8 * k + 2) t = 1 := by
    rw [sinNatMul_apply, show ((8 * k + 2 : ℕ) : ℝ) * (Real.pi / 4) =
      Real.pi / 2 + k * (2 * Real.pi) by push_cast; ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_pi_div_two, Complex.ofReal_one]
  have hmono₀ : StrictMono fun k : ℕ => 8 * k := fun a b hab => by dsimp only; omega
  have hmono₁ : StrictMono fun k : ℕ => 8 * k + 2 := fun a b hab => by dsimp only; omega
  have e₀ := tendsto_nhds_unique (hpt.comp hmono₀.tendsto_atTop) <| by
    simp only [Function.comp_def, h₀]
    exact tendsto_const_nhds
  have e₁ := tendsto_nhds_unique (hpt.comp hmono₁.tendsto_atTop) <| by
    simp only [Function.comp_def, h₁]
    exact tendsto_const_nhds
  exact zero_ne_one (e₀.symm.trans e₁)

end TauCeti.MultiplierZeroAtInftyExample
