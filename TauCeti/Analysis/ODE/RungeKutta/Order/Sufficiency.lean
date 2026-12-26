/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Order.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Order.Conditions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Module
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.ODE.RungeKutta.Order.Necessity
import TauCeti.Analysis.ODE.Regularity

/-!
# Sufficiency of the order conditions through order four

Let a Butcher tableau, explicit or implicit, satisfy the row-sum condition `c = A 𝟙` and the order
conditions through `p ≤ 4`. This file proves that one step of the method from a point of a solution
`u` of `u' = f(t, u)` reproduces `u` up to `O(h ^ (p + 1))`, for a field `f` on any real normed
space that is `C^p` at that point. Together with the necessity of the tree conditions this
characterises the methods of order `p ≤ 4`.

## The proof

The condition `c = A 𝟙` reduces the statement to an autonomous equation `u' = F(u)`. The step is
compared with the quadrature formula with weights `b` and nodes `c` for `u' = F ∘ u`. The error of
the formula is `O(h ^ (p + 1))`, since `∑ b i (c i) ^ q = 1 / (q + 1)` for `q < p`. The remaining
error is `h ∑ b i ρ i`, where `ρ i = k i - F (u (c i h))` is the error of the slope of stage `i`.

The error `δ i` of the internal value of stage `i` is the error of the quadrature formula with
weights `A i ·`, plus `h ∑ j, A i j ρ j`, and `ρ i = DF(u (c i h)) δ i + O(δ i ²)`. With
`α i = (A c) i - (c i)² / 2`, `β i = (A c²) i / 2 - (c i)³ / 6` and `v = F ∘ u`, two rounds of
substitution give

* `ρ i = O(h²)`,
* `ρ i = h² α i DF v' + O(h³)`,
* `ρ i = h² α i DF v' + h³ (β i DF v'' + (A α) i DF DF v' + c i α i (DF ∘ u)' v') + O(h⁴)`,

with all derivatives at `0`. The order conditions of order three and four say that the weights `b`
annihilate `α`, `β`, `A α` and `c α`.

## Main results

* `TauCeti.ButcherTableau.OrderConditions.isBigO`: the local error is `O(h ^ (p + 1))`.
* `TauCeti.ButcherTableau.OrderConditions.hasLocalOrder`: the order conditions give local order `p`.
* `TauCeti.ButcherTableau.hasLocalOrder_iff_orderConditions`: under `c = A 𝟙` they are equivalent
  to local order `p`, for `p ≤ 4`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Sections II.1 and II.2, for the order conditions.
-/

public section

open Asymptotics Filter Finset Function
open scoped ContDiff Nat Topology

namespace TauCeti

namespace ButcherTableau

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Quadrature along the solution -/

/-- **The error of a quadrature formula.** For a curve `u` with `u' = v`, the error of the formula
`u 0 + h • ∑ j, β j • v (c j * h)` as an approximation of `u (θ * h)` has the Taylor coefficients
`θ ^ (m + 1) / (m + 1)! - ∑ j, β j * c j ^ m / m!`. -/
private theorem isBigO_quadrature {s : ℕ} {u v : ℝ → X} {p : ℕ}
    (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (v t) t) (hv : ContDiffAt ℝ p v 0) (β c : Fin s → ℝ) (θ : ℝ) :
    (fun h ↦ u (θ * h) - (u 0 + h • ∑ j, β j • v (c j * h)) - ∑ m ∈ range p,
      h ^ (m + 1) • (θ ^ (m + 1) / (m + 1)! - (∑ j, β j * c j ^ m) / (m ! : ℝ)) •
        iteratedDeriv m v 0)
      =O[𝓝 0] fun h ↦ h ^ (p + 1) := by
  have hmul (r : ℝ) : Tendsto (fun h : ℝ ↦ r * h) (𝓝 0) (𝓝 0) :=
    (continuous_const_mul r).tendsto' 0 0 (mul_zero r)
  have hpow (r : ℝ) (n : ℕ) : (fun h : ℝ ↦ (r * h) ^ n) =O[𝓝 0] fun h ↦ h ^ n := by
    simpa only [mul_pow] using isBigO_const_mul_self (r ^ n) _ _
  have hT := hv.isBigO_sub_sum_iteratedDeriv
  have hT' := hv.isBigO_sub_sub_sum_iteratedDeriv_of_hasDerivAt hu
  simp only [sub_zero] at hT hT'
  have h1 := (hT'.comp_tendsto (hmul θ)).trans (hpow θ _)
  have h2 (j : Fin s) := ((hT.comp_tendsto (hmul (c j))).trans (hpow (c j) _)).const_smul_left (β j)
  have h3 := (isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul (IsBigO.fun_sum (s := univ) fun j _ ↦ h2 j)
  refine (h1.sub (h3.congr_right fun h ↦ (pow_succ' h p).symm)).congr_left fun h ↦ ?_
  have hswap : h • ∑ j, β j • ∑ m ∈ range p, (c j * h) ^ m • (m ! : ℝ)⁻¹ • iteratedDeriv m v 0 =
      ∑ m ∈ range p, h ^ (m + 1) • ((∑ j, β j * c j ^ m) / (m ! : ℝ)) • iteratedDeriv m v 0 := by
    simp only [smul_sum, sum_div, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [smul_smul]
    congr 1
    ring
  have hθ : ∑ m ∈ range p, (θ * h) ^ (m + 1) • ((m + 1)! : ℝ)⁻¹ • iteratedDeriv m v 0 =
      ∑ m ∈ range p, h ^ (m + 1) • (θ ^ (m + 1) / (m + 1)!) • iteratedDeriv m v 0 := by
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [smul_smul]
    congr 1
    ring
  simp only [comp_apply, Pi.smul_apply, smul_sub, sum_sub_distrib, sub_smul, hswap, hθ]
  abel

/-! ### The errors of the stages -/

section Stages

variable {s : ℕ} {T : ButcherTableau s} {F : X → X} {u : ℝ → X} {k : ℝ → Fin s → X}

variable (T u k) in
/-- The error of the internal value of stage `i` at step `h`. -/
private def pointError (i : Fin s) (h : ℝ) : X :=
  u 0 + h • ∑ j, T.A i j • k h j - u (T.c i * h)

variable (T F u k) in
/-- The error of the slope of stage `i` at step `h`. -/
private def slopeError (i : Fin s) (h : ℝ) : X := k h i - F (u (T.c i * h))

/-- The error of the internal value of a stage is a quadrature error plus the contribution of the
errors of the slopes. -/
private theorem isBigO_pointError_sub {p : ℕ} (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (F (u t)) t)
    (hv : ContDiffAt ℝ p (F ∘ u) 0) (i : Fin s) :
    (fun h ↦ pointError T u k i h - h • ∑ j, T.A i j • slopeError T F u k j h -
      ∑ m ∈ range p, h ^ (m + 1) • ((∑ j, T.A i j * T.c j ^ m) / (m ! : ℝ) -
        T.c i ^ (m + 1) / (m + 1)!) • iteratedDeriv m (F ∘ u) 0) =O[𝓝 0] fun h ↦ h ^ (p + 1) := by
  refine (isBigO_quadrature (v := F ∘ u) hu hv (T.A i) T.c (T.c i)).neg_left.congr_left fun h ↦ ?_
  simp only [pointError, slopeError, comp_apply, sub_smul, smul_sub, sum_sub_distrib]
  abel

/-- Weighted sums of stage quantities, multiplied by the step, gain one order. -/
private theorem isBigO_smul_sum {w : Fin s → ℝ → X} {n : ℕ} (a : Fin s → ℝ)
    (hw : ∀ i, w i =O[𝓝 0] fun h ↦ h ^ n) :
    (fun h ↦ h • ∑ i, a i • w i h) =O[𝓝 0] fun h ↦ h ^ (n + 1) :=
  ((isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul (IsBigO.fun_sum (s := univ) fun i _ ↦
    (hw i).const_smul_left (a i))).congr_right fun h ↦ (pow_succ' h n).symm

variable (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (F (u t)) t) (hk : ContinuousAt k 0)
  (hstage : ∀ᶠ h in 𝓝 0, T.IsStage (fun _ ↦ F) 0 (u 0) h (k h))

include hu in
/-- The solution at the node of stage `i` tends to its initial value. -/
private theorem tendsto_comp_node (i : Fin s) :
    Tendsto (fun h ↦ u (T.c i * h)) (𝓝 0) (𝓝 (u 0)) :=
  hu.self_of_nhds.continuousAt.tendsto.comp
    ((continuous_const_mul (T.c i)).tendsto' 0 0 (mul_zero _))

include hu hk in
/-- The slope errors are bounded. -/
private theorem isBigO_slopeError_pow_zero (hF : ContinuousAt F (u 0)) (i : Fin s) :
    slopeError T F u k i =O[𝓝 0] fun h ↦ h ^ 0 := by
  simp only [pow_zero]
  exact ((continuousAt_pi.1 hk i).tendsto.sub
    (hF.tendsto.comp (tendsto_comp_node hu i))).isBigO_one ℝ

include hk in
/-- The internal value of stage `i` tends to the initial value. -/
private theorem tendsto_point (i : Fin s) :
    Tendsto (fun h ↦ u 0 + h • ∑ j, T.A i j • k h j) (𝓝 0) (𝓝 (u 0)) := by
  have : ContinuousAt (fun h ↦ u 0 + h • ∑ j, T.A i j • k h j) 0 :=
    continuousAt_const.add (continuousAt_id.smul (tendsto_finsetSum _ fun j _ ↦
      (continuousAt_pi.1 hk j).tendsto.const_smul (T.A i j)))
  simpa using this.tendsto

include hstage in
/-- Near `0` the slope error is the increment of `F` over the error of the internal value. -/
private theorem slopeError_eventuallyEq (i : Fin s) : slopeError T F u k i =ᶠ[𝓝 0]
    fun h ↦ F (u 0 + h • ∑ j, T.A i j • k h j) - F (u (T.c i * h)) := by
  filter_upwards [hstage] with h hh
  rw [slopeError, isStage_iff.1 hh i]

include hu hk hstage in
/-- The slope error is of the order of the error of the internal value. -/
private theorem isBigO_slopeError (hF : ContDiffAt ℝ 1 F (u 0)) {n : ℕ} {i : Fin s}
    (h : pointError T u k i =O[𝓝 0] fun h ↦ h ^ n) :
    slopeError T F u k i =O[𝓝 0] fun h ↦ h ^ n :=
  (((hF.hasStrictFDerivAt_fderiv one_ne_zero).isBigO_sub.comp_tendsto
    ((tendsto_point hk i).prodMk_nhds (tendsto_comp_node hu i))).trans h).congr'
      (slopeError_eventuallyEq hstage i).symm .rfl

include hu hk hstage in
/-- Under the row-sum condition the errors of the internal values and of the slopes are `O(h²)`. -/
private theorem isBigO_errors (hc : ∀ i, T.c i = ∑ j, T.A i j) (hF : ContDiffAt ℝ 1 F (u 0)) :
    (∀ i, pointError T u k i =O[𝓝 0] fun h ↦ h ^ 2) ∧
      ∀ i, slopeError T F u k i =O[𝓝 0] fun h ↦ h ^ 2 := by
  have hv : ContDiffAt ℝ 1 (F ∘ u) 0 :=
    hF.comp 0 ((contDiffAt_succ_of_hasDerivAt_comp (n := 1) hF hu).of_le le_self_add)
  have key {n : ℕ} (hn : n ≤ 1) (hρ : ∀ i, slopeError T F u k i =O[𝓝 0] fun h ↦ h ^ n) (i : Fin s) :
      pointError T u k i =O[𝓝 0] fun h ↦ h ^ (n + 1) := by
    have h1 := isBigO_pointError_sub (T := T) (k := k) (p := 1) hu (by exact_mod_cast hv) i
    refine ((h1.trans (isBigO_pow_pow_nhds_zero_of_le (by omega : n + 1 ≤ 1 + 1))).add
      (isBigO_smul_sum (T.A i) hρ)).congr_left fun h ↦ ?_
    simp [hc i]
  have h1 (i : Fin s) := isBigO_slopeError hu hk hstage hF
    (key zero_le_one (isBigO_slopeError_pow_zero hu hk hF.continuousAt) i)
  exact ⟨key le_rfl h1, fun i ↦ isBigO_slopeError hu hk hstage hF (key le_rfl h1 i)⟩

/-- The derivative of the field along the solution at the node of stage `i`, expanded in `h`. -/
private theorem isBigO_fderiv_sub (hu : ∀ᶠ t in 𝓝 0, HasDerivAt u (F (u t)) t) {n : ℕ}
    (hF : ContDiffAt ℝ (n + 1 : ℕ) F (u 0)) (i : Fin s) :
    (fun h ↦ fderiv ℝ F (u (T.c i * h)) - ∑ m ∈ range n, (T.c i * h) ^ m • (m ! : ℝ)⁻¹ •
      iteratedDeriv m (fun t ↦ fderiv ℝ F (u t)) 0) =O[𝓝 0] fun h ↦ h ^ n := by
  have hd : ContDiffAt ℝ n (fun t ↦ fderiv ℝ F (u t)) 0 :=
    (hF.fderiv_right (m := n) (by simp)).comp 0
      ((contDiffAt_succ_of_hasDerivAt_comp (n := n)
        (hF.of_le (by exact_mod_cast n.le_succ)) hu).of_le le_self_add)
  have hT := hd.isBigO_sub_sum_iteratedDeriv
  simp only [sub_zero] at hT
  refine (hT.comp_tendsto
    ((continuous_const_mul (T.c i)).tendsto' 0 0 (mul_zero _))).trans ?_
  simpa only [comp_def, mul_pow] using isBigO_const_mul_self (T.c i ^ n) _ _

include hu hk hstage in
/-- The slope error is the derivative of the field, along the solution, applied to the error of
the internal value, up to `O(h⁴)`. -/
private theorem isBigO_slopeError_sub_fderiv (hc : ∀ i, T.c i = ∑ j, T.A i j)
    (hF : ContDiffAt ℝ 2 F (u 0)) (i : Fin s) :
    (fun h ↦ slopeError T F u k i h - fderiv ℝ F (u (T.c i * h)) (pointError T u k i h)) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
  have hδ := (isBigO_errors hu hk hstage hc (hF.of_le (by norm_num))).1 i
  refine ((hF.isBigO_sub_sub_fderiv.comp_tendsto
    ((tendsto_point hk i).prodMk_nhds (tendsto_comp_node hu i))).trans
      ((hδ.norm_left.pow 2).congr_right fun h ↦ (pow_mul h 2 2).symm)).congr' ?_ .rfl
  filter_upwards [slopeError_eventuallyEq hstage i] with h hh
  rw [hh, pointError, comp_apply]

variable (T) in
/-- The coefficient of `h² D(F ∘ u)(0)` in the error of the internal value of stage `i`. -/
private noncomputable def coeffTwo (i : Fin s) : ℝ := ∑ j, T.A i j * T.c j - T.c i ^ 2 / 2

variable (T) in
/-- The coefficient of `h³ D²(F ∘ u)(0)` in the error of the internal value of stage `i`. -/
private noncomputable def coeffThree (i : Fin s) : ℝ :=
  (∑ j, T.A i j * T.c j ^ 2) / 2 - T.c i ^ 3 / 6

include hu hk hstage in
/-- The errors of the stages up to `O(h³)`. -/
private theorem isBigO_errors_two (hc : ∀ i, T.c i = ∑ j, T.A i j) (hF : ContDiffAt ℝ 2 F (u 0)) :
    (∀ i, (fun h ↦ pointError T u k i h - h ^ 2 • coeffTwo T i • deriv (F ∘ u) 0) =O[𝓝 0]
      fun h ↦ h ^ 3) ∧
    ∀ i, (fun h ↦ slopeError T F u k i h - h ^ 2 • coeffTwo T i •
      fderiv ℝ F (u 0) (deriv (F ∘ u) 0)) =O[𝓝 0] fun h ↦ h ^ 3 := by
  have hF' : ContDiffAt ℝ (2 : ℕ) F (u 0) := by exact_mod_cast hF
  have hv : ContDiffAt ℝ (2 : ℕ) (F ∘ u) 0 :=
    hF'.comp 0 ((contDiffAt_succ_of_hasDerivAt_comp (n := 2) hF' hu).of_le le_self_add)
  obtain ⟨hδ, hρ⟩ := isBigO_errors hu hk hstage hc (hF.of_le (by norm_num))
  have hP (i : Fin s) : (fun h ↦ pointError T u k i h - h ^ 2 • coeffTwo T i • deriv (F ∘ u) 0)
      =O[𝓝 0] fun h ↦ h ^ 3 := by
    refine ((isBigO_pointError_sub (T := T) (k := k) hu hv i).add
      (isBigO_smul_sum (T.A i) hρ)).congr_left fun h ↦ ?_
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, mul_one, ← hc i,
      coeffTwo, iteratedDeriv_one, Nat.factorial, Nat.cast_one, div_one, sub_self, zero_smul,
      smul_zero]
    module
  refine ⟨hP, fun i ↦ ?_⟩
  have h1 := (isBigO_slopeError_sub_fderiv hu hk hstage hc hF i).trans
    (isBigO_pow_pow_nhds_zero_of_le (by norm_num : 3 ≤ 4))
  have h2 := (isBigO_fderiv_sub (T := T) hu (n := 1) hF' i).clm_apply (hδ i)
  have h3 := ((fderiv ℝ F (u 0)).isBigO_comp _ _).trans (hP i)
  refine ((h1.add (h2.congr_right fun h ↦ (pow_add h 1 2).symm)).add h3).congr_left fun h ↦ ?_
  simp

include hu hk hstage in
/-- The errors of the slopes up to `O(h⁴)`. -/
private theorem isBigO_errors_three (hc : ∀ i, T.c i = ∑ j, T.A i j)
    (hF : ContDiffAt ℝ 3 F (u 0)) (i : Fin s) :
    (fun h ↦ slopeError T F u k i h - h ^ 2 • coeffTwo T i • fderiv ℝ F (u 0) (deriv (F ∘ u) 0) -
      h ^ 3 • (coeffThree T i • fderiv ℝ F (u 0) (iteratedDeriv 2 (F ∘ u) 0) +
        (∑ j, T.A i j * coeffTwo T j) •
          fderiv ℝ F (u 0) (fderiv ℝ F (u 0) (deriv (F ∘ u) 0)) +
        (T.c i * coeffTwo T i) • deriv (fun t ↦ fderiv ℝ F (u t)) 0 (deriv (F ∘ u) 0)))
      =O[𝓝 0] fun h ↦ h ^ 4 := by
  have hF' : ContDiffAt ℝ (3 : ℕ) F (u 0) := by exact_mod_cast hF
  have hF₂ : ContDiffAt ℝ 2 F (u 0) := hF.of_le (by norm_num)
  have hv : ContDiffAt ℝ (3 : ℕ) (F ∘ u) 0 :=
    hF'.comp 0 ((contDiffAt_succ_of_hasDerivAt_comp (n := 3) hF' hu).of_le le_self_add)
  have hδ := (isBigO_errors hu hk hstage hc (hF.of_le (by norm_num))).1 i
  obtain ⟨hP, hS⟩ := isBigO_errors_two hu hk hstage hc hF₂
  have hP₃ : (fun h ↦ pointError T u k i h - h ^ 2 • coeffTwo T i • deriv (F ∘ u) 0 -
      h ^ 3 • (coeffThree T i • iteratedDeriv 2 (F ∘ u) 0 +
        (∑ j, T.A i j * coeffTwo T j) • fderiv ℝ F (u 0) (deriv (F ∘ u) 0))) =O[𝓝 0]
      fun h ↦ h ^ 4 := by
    refine ((isBigO_pointError_sub (T := T) (k := k) hu hv i).add
      (isBigO_smul_sum (T.A i) hS)).congr_left fun h ↦ ?_
    have : h • ∑ j, T.A i j • h ^ 2 • coeffTwo T j • fderiv ℝ F (u 0) (deriv (F ∘ u) 0) =
        h ^ 3 • (∑ j, T.A i j * coeffTwo T j) • fderiv ℝ F (u 0) (deriv (F ∘ u) 0) := by
      simp only [sum_smul, smul_sum, smul_smul]
      exact sum_congr rfl fun j _ ↦ by congr 1; ring
    simp only [smul_sub, sum_sub_distrib, this]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, mul_one, ← hc i,
      coeffTwo, coeffThree, iteratedDeriv_one, Nat.factorial, Nat.cast_mul, Nat.cast_one, div_one,
      sub_self, zero_smul, smul_zero]
    module
  have h1 := isBigO_slopeError_sub_fderiv hu hk hstage hc hF₂ i
  have h2 := (isBigO_fderiv_sub (T := T) hu (n := 2) hF' i).clm_apply hδ
  have h3 := ((fderiv ℝ F (u 0)).isBigO_comp _ _).trans hP₃
  have h4 := ((isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).smul
    (((deriv (fun t ↦ fderiv ℝ F (u t)) 0).isBigO_comp _ _).trans (hP i))).const_smul_left (T.c i)
  refine (((h1.add (h2.congr_right fun h ↦ (pow_add h 2 2).symm)).add h3).add
    (h4.congr_right fun h ↦ (pow_succ' h 3).symm)).congr_left fun h ↦ ?_
  simp only [sum_range_succ, range_zero, sum_empty, iteratedDeriv_zero, iteratedDeriv_one,
    map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    Nat.factorial, Nat.cast_one, inv_one, pow_zero, pow_one, one_smul, zero_add, mul_one,
    Pi.smul_apply]
  module

include hu hk hstage in
/-- Under the order conditions through `p ≤ 4`, the errors of the slopes contribute `O(h ^ (p + 1))`
to the step. -/
private theorem isBigO_sum_slopeError (hc : ∀ i, T.c i = ∑ j, T.A i j) {p : ℕ} (hp : p ≤ 4)
    (hT : T.OrderConditions p) (hF : ContDiffAt ℝ p F (u 0)) :
    (fun h ↦ h • ∑ i, T.b i • slopeError T F u k i h) =O[𝓝 0] fun h ↦ h ^ (p + 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · exact isBigO_smul_sum T.b (isBigO_slopeError_pow_zero hu hk hF.continuousAt)
  rcases Nat.lt_or_ge 2 p with hp2 | hp2
  swap
  · exact (isBigO_smul_sum T.b (isBigO_errors hu hk hstage hc
      (hF.of_le (by exact_mod_cast hp1))).2).trans (isBigO_pow_pow_nhds_zero_of_le (by omega))
  have h3 := orderConditions_three_iff.1 (hT.mono hp2)
  have hα : ∑ i, T.b i * coeffTwo T i = 0 := by
    have h1 := h3.2.2.1
    have h2 : ∑ i, T.b i * ∑ j, T.A i j * T.c j = 1 / 6 := by
      simpa only [Matrix.mulVec, dotProduct] using h3.2.2.2
    simp only [coeffTwo, mul_sub, sum_sub_distrib, h2, ← mul_div_assoc, ← sum_div, h1]
    norm_num
  obtain rfl | rfl : p = 3 ∨ p = 4 := by omega
  · refine (isBigO_smul_sum T.b (isBigO_errors_two hu hk hstage hc
      (hF.of_le (by norm_num))).2).congr_left fun h ↦ ?_
    simp only [smul_sub, sum_sub_distrib, smul_smul, mul_left_comm _ (h ^ 2), ← mul_sum,
      ← sum_smul, hα, mul_zero, zero_smul, sub_zero]
  obtain ⟨h4, h5, h6, h7⟩ := (orderConditions_four_iff.1 hT).2.2.2
  have hβ : ∑ i, T.b i * coeffThree T i = 0 := by
    have h2 : ∑ i, T.b i * ∑ j, T.A i j * T.c j ^ 2 = 1 / 12 := by
      simpa only [Matrix.mulVec, dotProduct] using h6
    simp only [coeffThree, mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div, h2, h4]
    norm_num
  have hγ : ∑ i, T.b i * (T.c i * coeffTwo T i) = 0 := by
    have h2 : ∑ i, T.b i * (T.c i * ∑ j, T.A i j * T.c j) = 1 / 8 := by
      rw [← h5]
      exact sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
    simp only [coeffTwo, mul_sub, sum_sub_distrib, h2, ← mul_div_assoc, ← sum_div, ← pow_succ', h4]
    norm_num
  have hA : ∑ i, T.b i * ∑ j, T.A i j * coeffTwo T j = 0 := by
    have h2 : ∑ i, T.b i * ∑ j, T.A i j * ∑ l, T.A j l * T.c l = 1 / 24 := by
      simpa only [Matrix.mulVec, dotProduct] using h7
    have h3 : ∑ i, T.b i * ∑ j, T.A i j * T.c j ^ 2 = 1 / 12 := by
      simpa only [Matrix.mulVec, dotProduct] using h6
    simp only [coeffTwo, mul_sub, sum_sub_distrib, h2, ← mul_div_assoc, ← sum_div, h3]
    norm_num
  refine (isBigO_smul_sum T.b (isBigO_errors_three hu hk hstage hc
    (hF.of_le (by norm_num)))).congr_left fun h ↦ ?_
  simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, smul_smul,
    mul_left_comm _ (h ^ 2), mul_left_comm _ (h ^ 3), ← mul_sum, ← sum_smul, hα, hβ, hγ, hA,
    mul_zero, zero_smul, sub_zero, add_zero]

include hu hk hstage in
/-- Sufficiency of the order conditions for an autonomous equation. -/
private theorem isBigO_of_orderConditions_autonomous (hc : ∀ i, T.c i = ∑ j, T.A i j) {p : ℕ}
    (hp : p ≤ 4) (hT : T.OrderConditions p) (hF : ContDiffAt ℝ p F (u 0)) :
    (fun h ↦ u h - (u 0 + h • ∑ i, T.b i • k h i)) =O[𝓝 0] fun h ↦ h ^ (p + 1) := by
  have hv : ContDiffAt ℝ p (F ∘ u) 0 :=
    hF.comp 0 ((contDiffAt_succ_of_hasDerivAt_comp (n := p) hF hu).of_le le_self_add)
  have hB := simplifyingB_iff.1 (hT.simplifyingB hp)
  refine ((isBigO_quadrature (v := F ∘ u) hu hv T.b T.c 1).sub
    (isBigO_sum_slopeError hu hk hstage hc hp hT hF)).congr_left fun h ↦ ?_
  have h0 : ∑ m ∈ range p, h ^ (m + 1) • ((1 : ℝ) ^ (m + 1) / (m + 1)! -
      (∑ j, T.b j * T.c j ^ m) / (m ! : ℝ)) • iteratedDeriv m (F ∘ u) 0 = 0 := by
    refine sum_eq_zero fun m hm ↦ ?_
    rw [hB m (mem_range.1 hm), Nat.factorial_succ, one_pow]
    push_cast
    rw [div_div, sub_self, zero_smul, smul_zero]
  simp only [h0, slopeError, comp_apply, smul_sub, sum_sub_distrib, one_mul]
  abel

end Stages

/-! ### Sufficiency -/

variable {s : ℕ} {T : ButcherTableau s} {p : ℕ}

/-- **Sufficiency of the order conditions.** Let the tableau satisfy the row-sum condition
`c = A 𝟙` and the order conditions through `p ≤ 4`, and let the field `f` on a real normed space be
`C^p` at `(t₀, u t₀)`. For every solution `u` of `u' = f(t, u)` near `t₀` and every stage branch `k`
that is continuous at `h = 0`, the local error is `O(h ^ (p + 1))`. The tableau may be implicit. -/
theorem OrderConditions.isBigO (hT : T.OrderConditions p) (hp : p ≤ 4)
    (hc : ∀ i, T.c i = ∑ j, T.A i j) {f : ℝ → X → X} {u : ℝ → X} {k : ℝ → Fin s → X} {t₀ : ℝ}
    (hf : ContDiffAt ℝ p (uncurry f) (t₀, u t₀)) (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hk : ContinuousAt k 0) (hstage : ∀ᶠ h in 𝓝 0, T.IsStage f t₀ (u t₀) h (k h)) :
    (fun h ↦ u (t₀ + h) - (u t₀ + h • ∑ i, T.b i • k h i)) =O[𝓝 0] fun h ↦ h ^ (p + 1) := by
  have H := isBigO_of_orderConditions_autonomous (T := T)
    (F := fun z : ℝ × X ↦ ((1 : ℝ), uncurry f z)) (u := fun τ ↦ (t₀ + τ, u (t₀ + τ)))
    (k := fun h i ↦ ((1 : ℝ), k h i)) (eventually_hasDerivAt_autonomous hu)
    (continuousAt_pi.2 fun i ↦ continuousAt_const.prodMk (continuousAt_pi.1 hk i))
    (hstage.mono fun h hh ↦ (isStage_autonomous_iff hc).2 (by simpa using hh)) hc hp hT
    (by simpa using contDiffAt_const.prodMk hf)
  simpa [Prod.snd_sum] using (ContinuousLinearMap.snd ℝ ℝ X).isBigO_comp _ _ |>.trans H

/-- Under the row-sum condition the order conditions through `p ≤ 4` give local order `p`. -/
theorem OrderConditions.hasLocalOrder (hT : T.OrderConditions p) (hp : p ≤ 4)
    (hc : ∀ i, T.c i = ∑ j, T.A i j) : T.HasLocalOrder p :=
  hasLocalOrder_iff.2 fun _ _ _ _ _ hf hu hk hstage ↦
    hT.isBigO hp hc (hf.of_le (by exact_mod_cast le_top)).contDiffAt hu hk hstage

/-- **The order conditions characterise the order.** Under the row-sum condition `c = A 𝟙`, a
tableau has local order `p ≤ 4` exactly when it satisfies the order conditions through `p`. -/
theorem hasLocalOrder_iff_orderConditions (hc : ∀ i, T.c i = ∑ j, T.A i j) (hp : p ≤ 4) :
    T.HasLocalOrder p ↔ T.OrderConditions p :=
  ⟨fun hT ↦ hT.hasAutonomousOrder.treeConditions.orderConditions hc,
    fun hT ↦ hT.hasLocalOrder hp hc⟩

end ButcherTableau

end TauCeti
