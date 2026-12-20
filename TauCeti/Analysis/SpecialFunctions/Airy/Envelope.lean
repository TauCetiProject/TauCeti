/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase
import TauCeti.Analysis.SpecialFunctions.Airy.ModulusPhase.Identities

/-!
# Olver's weight, modulus and envelope functions of the Airy functions

On the positive axis `Ai` decays and `Bi` grows, so the unweighted modulus `(Ai² + Bi²)^{1/2}`
does not measure the size of `Ai` there. Olver's auxiliary functions repair this by a weight. Let
`c` be the largest real solution of `Ai(x) = Bi(x)`; it is negative. The weight function is
`E = (Bi/Ai)^{1/2}` on `[c, ∞)` and `E = 1` on `(−∞, c)`, and the modulus functions are

`M = (E² Ai² + E⁻² Bi²)^{1/2}`,  `N = (E² Ai′² + E⁻² Bi′²)^{1/2}`.

The envelopes are `env Ai = M/E` and `env Bi = E M`; they bound `|Ai|` and `|Bi|` on the whole
real line.

With the phase `θ = Real.airyPhase`, for which `Ai = (Ai² + Bi²)^{1/2} sin θ` and
`Bi = (Ai² + Bi²)^{1/2} cos θ`, the point `c` is the one where `θ(c) = π/4`.

## Main definitions

* `TauCeti.airyCrossing`: the point `c`.
* `TauCeti.airyWeight`: the weight function `E`.
* `TauCeti.airyEnvModulus`, `TauCeti.airyEnvDerivModulus`: the modulus functions `M` and `N`.
* `TauCeti.envAi`, `TauCeti.envBi`: the envelopes of `Ai` and `Bi`.

## Main results

* `TauCeti.airyPhase_airyCrossing`: `θ(c) = π/4`; `TauCeti.airyCrossing_neg`: `c < 0`.
* `TauCeti.airyAi_airyCrossing`, `TauCeti.isGreatest_airyCrossing`: `Ai(c) = Bi(c)`, and `c` is
  the largest real number with this property.
* `TauCeti.airyAi_pos_of_airyCrossing_le`, `TauCeti.airyAi_le_airyBi`,
  `TauCeti.airyAi_lt_airyBi`: `0 < Ai ≤ Bi` on `[c, ∞)`, and `Ai < Bi` on `(c, ∞)`.
* `TauCeti.strictMonoOn_airyBi_div_airyAi`: `Bi/Ai` is strictly increasing on `[c, ∞)`.
* `TauCeti.airyWeight_of_le`, `TauCeti.airyWeight_of_ge`, `TauCeti.airyWeight_sq`,
  `TauCeti.airyWeight_airyCrossing`: the values of `E`.
* `TauCeti.continuous_airyWeight`, `TauCeti.monotone_airyWeight`, `TauCeti.one_le_airyWeight`,
  `TauCeti.airyWeight_pos`: `E` is continuous and nondecreasing, and `E ≥ 1`. The first three are
  collected in `TauCeti.airyWeight_spec`.
* `TauCeti.airyEnvModulus_sq`, `TauCeti.airyEnvDerivModulus_sq`: the squares of `M` and `N`.
* `TauCeti.continuous_airyEnvModulus`, `TauCeti.continuous_airyEnvDerivModulus`,
  `TauCeti.airyEnvModulus_pos`, `TauCeti.airyEnvDerivModulus_pos`: `M` and `N` are continuous and
  positive. With `TauCeti.airyEnvModulus_of_ge`, `M = (2 Ai Bi)^{1/2}` on `[c, ∞)`, these are
  collected in `TauCeti.airyEnvModulus_spec`.
* `TauCeti.airyEnvModulus_of_le`, `TauCeti.airyEnvDerivModulus_of_le`: on `(−∞, c]`, `M` and `N`
  are the unweighted moduli `Real.airyModulus` and `Real.airyDerivModulus`.
* `TauCeti.envAi_of_le`, `TauCeti.envBi_of_le`, `TauCeti.envAi_of_ge`, `TauCeti.envBi_of_ge`: both
  envelopes are `(Ai² + Bi²)^{1/2}` on `(−∞, c]`, and they are `√2 Ai` and `√2 Bi` on `[c, ∞)`.
* `TauCeti.abs_airyAi_le_envAi`, `TauCeti.abs_airyBi_le_envBi`, `TauCeti.abs_deriv_airyAi_le`,
  `TauCeti.abs_deriv_airyBi_le`: `|Ai| ≤ env Ai`, `|Bi| ≤ env Bi`, `|Ai′| ≤ N/E` and
  `|Bi′| ≤ E N` on `ℝ`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 11, §2.
* NIST Digital Library of Mathematical Functions, §2.8(iii), <https://dlmf.nist.gov/2.8.iii>.

The description of `c` by the phase level `π/4` and the properties of the weight and the moduli
follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/AsymptoticApproximations/ODE/AiryEnvelopeData.lean` (`exists_negative_airyAi_eq_airyBi`,
`transition_properties`, `weight_properties`, `modulus_properties`) and
`DLMF/AsymptoticApproximations/ODE/AiryEnvelopes.lean` (`modulus_envelope`,
`modulus_sq_of_gt`). The proofs that `θ` reaches the level `π/4` and that `Bi/Ai` increases
are different from the ones there.
-/

public section

noncomputable section

open Set
open scoped Real

namespace TauCeti

variable {x : ℝ}

/-! ### The crossing point -/

/-- The point `c`: the negative root of `Ai(x) = Bi(x)` of smallest absolute value (Olver,
Chapter 11, §2.2). -/
def airyCrossing : ℝ := sSup {x : ℝ | x < 0 ∧ Real.airyAi x = Real.airyBi x}

/-- The defining supremum of the crossing point. -/
theorem airyCrossing_def :
    airyCrossing = sSup {x : ℝ | x < 0 ∧ Real.airyAi x = Real.airyBi x} := (rfl)

/-- Where the phase is below `π/4`, `Ai < Bi`. -/
private theorem airyAi_lt_airyBi_of_airyPhase_lt (h : Real.airyPhase x < π / 4) :
    Real.airyAi x < Real.airyBi x := by
  have h0 := airyPhase_pos x
  rw [real_airyAi_eq_modulus_mul_sin, real_airyBi_eq_modulus_mul_cos]
  refine mul_lt_mul_of_pos_left ?_ (Real.airyModulus_pos x)
  calc Real.sin (Real.airyPhase x) < Real.sin (π / 4) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h
    _ = Real.cos (π / 4) := by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    _ < Real.cos (Real.airyPhase x) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith) h

/-- The phase reaches the level `π/4` on `(−∞, 0]`. -/
private theorem exists_pi_div_four_le_airyPhase : ∃ x ≤ 0, π / 4 ≤ Real.airyPhase x := by
  -- Otherwise `u = Bi − Ai` is positive on `(−∞, 0]`, so `u′′ = x u ≤ 0` there, `u′ ≥ u′(0) > 0`,
  -- and `u(x) ≤ u(0) + u′(0) x`, which vanishes at `x = −u(0)/u′(0)`.
  by_contra! h
  have hu {y : ℝ} (hy : y ≤ 0) : 0 < Real.airyBi y - Real.airyAi y :=
    sub_pos.mpr (airyAi_lt_airyBi_of_airyPhase_lt (h y hy))
  have hd (y : ℝ) : HasDerivAt (fun t => Real.airyBi t - Real.airyAi t)
      (deriv Real.airyBi y - deriv Real.airyAi y) y :=
    (Real.differentiable_airyBi y).hasDerivAt.sub (Real.differentiable_airyAi y).hasDerivAt
  have hd' (y : ℝ) : HasDerivAt (fun t => deriv Real.airyBi t - deriv Real.airyAi t)
      (y * (Real.airyBi y - Real.airyAi y)) y :=
    ((Real.hasDerivAt_deriv_airyBi y).sub (Real.hasDerivAt_deriv_airyAi y)).congr_deriv
      (mul_sub _ _ _).symm
  have hanti : AntitoneOn (fun t => deriv Real.airyBi t - deriv Real.airyAi t) (Iic 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
      (fun y _ => (hd' y).continuousAt.continuousWithinAt) (fun y _ => (hd' y).hasDerivWithinAt)
      fun y hy => mul_nonpos_of_nonpos_of_nonneg (interior_subset hy)
        (hu (interior_subset hy)).le
  set s := deriv Real.airyBi 0 - deriv Real.airyAi 0
  have hs : 0 < s := sub_pos.mpr (deriv_realAiryAi_zero_neg.trans (Real.deriv_airyBi_pos le_rfl))
  set v := Real.airyBi 0 - Real.airyAi 0
  have hv : 0 < v := hu le_rfl
  have hx : -(v / s) ≤ 0 := by rw [neg_nonpos]; positivity
  have key : s * (0 - -(v / s)) ≤ v - (Real.airyBi (-(v / s)) - Real.airyAi (-(v / s))) :=
    (convex_Iic (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy => (hanti (interior_subset hy) self_mem_Iic (interior_subset hy)).trans_eq
      (hd y).deriv.symm) _ hx 0 self_mem_Iic hx
  have hval : s * (0 - -(v / s)) = v := by field_simp; ring
  rw [hval] at key
  linarith [hu hx]

/-- `c` is the greatest negative root of `Ai = Bi`, and the phase there is `π/4`. -/
private theorem airyPhase_airyCrossing_and_isGreatest :
    Real.airyPhase airyCrossing = π / 4 ∧
      IsGreatest {x : ℝ | x < 0 ∧ Real.airyAi x = Real.airyBi x} airyCrossing := by
  obtain ⟨a, ha, haθ⟩ := exists_pi_div_four_le_airyPhase
  have h0 : Real.airyPhase 0 < π / 4 := by rw [airyPhase_zero]; linarith [Real.pi_pos]
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' ha
    differentiable_airyPhase.continuous.continuousOn ⟨h0.le, haθ⟩
  have hgr : IsGreatest {x : ℝ | x < 0 ∧ Real.airyAi x = Real.airyBi x} c := by
    refine ⟨⟨strictAnti_airyPhase.lt_iff_gt.mp (h0.trans_eq hc.symm), ?_⟩, fun y hy => ?_⟩
    · rw [real_airyAi_eq_modulus_mul_sin, real_airyBi_eq_modulus_mul_cos, hc,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
    · by_contra! hcy
      exact (airyAi_lt_airyBi_of_airyPhase_lt ((strictAnti_airyPhase hcy).trans_eq hc)).ne hy.2
  rw [airyCrossing_def, hgr.csSup_eq]
  exact ⟨hc, hgr⟩

/-- The phase at the crossing point is `θ(c) = π/4`. -/
@[simp]
theorem airyPhase_airyCrossing : Real.airyPhase airyCrossing = π / 4 :=
  airyPhase_airyCrossing_and_isGreatest.1

/-- The crossing point is negative. -/
theorem airyCrossing_neg : airyCrossing < 0 := airyPhase_airyCrossing_and_isGreatest.2.1.1

/-- `Ai(c) = Bi(c)` at the crossing point `c`. -/
theorem airyAi_airyCrossing : Real.airyAi airyCrossing = Real.airyBi airyCrossing :=
  airyPhase_airyCrossing_and_isGreatest.2.1.2

/-- To the right of the crossing point, `Ai < Bi`. -/
theorem airyAi_lt_airyBi (hx : airyCrossing < x) : Real.airyAi x < Real.airyBi x :=
  airyAi_lt_airyBi_of_airyPhase_lt <|
    (strictAnti_airyPhase hx).trans_eq airyPhase_airyCrossing

/-- From the crossing point on, `Ai ≤ Bi`. -/
theorem airyAi_le_airyBi (hx : airyCrossing ≤ x) : Real.airyAi x ≤ Real.airyBi x := by
  rcases hx.eq_or_lt with rfl | hx
  exacts [airyAi_airyCrossing.le, (airyAi_lt_airyBi hx).le]

/-- The crossing point is the largest real number `x` with `Ai(x) = Bi(x)`. -/
theorem isGreatest_airyCrossing :
    IsGreatest {x : ℝ | Real.airyAi x = Real.airyBi x} airyCrossing :=
  ⟨airyAi_airyCrossing, fun _ hy => not_lt.mp fun h => (airyAi_lt_airyBi h).ne hy⟩

/-- From the crossing point on, the phase is at most `π/4`. -/
private theorem airyPhase_le_pi_div_four (hx : airyCrossing ≤ x) : Real.airyPhase x ≤ π / 4 :=
  (strictAnti_airyPhase.antitone hx).trans_eq airyPhase_airyCrossing

/-- From the crossing point on, `Ai > 0`. -/
theorem airyAi_pos_of_airyCrossing_le (hx : airyCrossing ≤ x) : 0 < Real.airyAi x := by
  rw [real_airyAi_eq_modulus_mul_sin]
  exact mul_pos (Real.airyModulus_pos x) (Real.sin_pos_of_pos_of_lt_pi (airyPhase_pos x)
    (by linarith [airyPhase_le_pi_div_four hx, Real.pi_pos]))

/-- The quotient `Bi/Ai` is strictly increasing on `[c, ∞)`. -/
theorem strictMonoOn_airyBi_div_airyAi :
    StrictMonoOn (fun x => Real.airyBi x / Real.airyAi x) (Ici airyCrossing) := by
  -- `Ai/Bi = tan θ`, and `θ` decreases from `π/4` and stays positive.
  intro x hx y _ hxy
  have hy := airyPhase_pos y
  have hlt := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [airyPhase_le_pi_div_four hx, Real.pi_pos]) (strictAnti_airyPhase hxy)
  have hpos := Real.tan_pos_of_pos_of_lt_pi_div_two hy
    (by linarith [airyPhase_le_pi_div_four (le_trans hx hxy.le), Real.pi_pos])
  rw [tan_airyPhase, tan_airyPhase] at hlt
  rw [tan_airyPhase] at hpos
  simpa only [inv_div] using inv_strictAnti₀ hpos hlt

/-! ### The weight function -/

/-- Olver's weight function `E(x)`: `(Bi(x)/Ai(x))^{1/2}` for `x ≥ c` and `1` for `x < c`
(Olver, Chapter 11, (2.03)). -/
def airyWeight (x : ℝ) : ℝ :=
  if airyCrossing ≤ x then √(Real.airyBi x / Real.airyAi x) else 1

/-- The two defining branches of the weight function. -/
theorem airyWeight_def (x : ℝ) : airyWeight x =
    if airyCrossing ≤ x then √(Real.airyBi x / Real.airyAi x) else 1 := (rfl)

/-- `E(x) = (Bi(x)/Ai(x))^{1/2}` for `x ≥ c`. -/
theorem airyWeight_of_ge (hx : airyCrossing ≤ x) :
    airyWeight x = √(Real.airyBi x / Real.airyAi x) := by
  rw [airyWeight_def, ite_eq_left hx]

/-- `E(c) = 1`. -/
@[simp]
theorem airyWeight_airyCrossing : airyWeight airyCrossing = 1 := by
  rw [airyWeight_of_ge le_rfl, ← airyAi_airyCrossing,
    div_self (airyAi_pos_of_airyCrossing_le le_rfl).ne', Real.sqrt_one]

/-- `E(x) = 1` for `x ≤ c`. -/
theorem airyWeight_of_le (hx : x ≤ airyCrossing) : airyWeight x = 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · exact airyWeight_airyCrossing
  · rw [airyWeight_def, ite_eq_right hx.not_ge]

/-- `E(x)² = Bi(x)/Ai(x)` for `x ≥ c`. -/
theorem airyWeight_sq (hx : airyCrossing ≤ x) :
    airyWeight x ^ 2 = Real.airyBi x / Real.airyAi x := by
  have hA := airyAi_pos_of_airyCrossing_le hx
  rw [airyWeight_of_ge hx, Real.sq_sqrt (div_nonneg (hA.le.trans (airyAi_le_airyBi hx)) hA.le)]

/-- `E` is constant up to `c`: `E(x) = E(max c x)`. -/
private theorem airyWeight_max (x : ℝ) : airyWeight (max airyCrossing x) = airyWeight x := by
  rcases le_total x airyCrossing with hx | hx
  · rw [max_eq_left hx, airyWeight_airyCrossing, airyWeight_of_le hx]
  · rw [max_eq_right hx]

/-- The weight function `E` is continuous. -/
@[fun_prop]
theorem continuous_airyWeight : Continuous airyWeight := by
  have hE : ContinuousOn airyWeight (Ici airyCrossing) :=
    ((Real.differentiable_airyBi.continuous.continuousOn.div
      Real.differentiable_airyAi.continuous.continuousOn
      fun _ hx => (airyAi_pos_of_airyCrossing_le hx).ne').sqrt).congr fun _ hx =>
        airyWeight_of_ge hx
  rw [← funext airyWeight_max]
  exact hE.comp_continuous (by fun_prop) fun x => le_max_left _ x

/-- The weight function `E` is nondecreasing. -/
theorem monotone_airyWeight : Monotone airyWeight := by
  intro x y hxy
  rw [← airyWeight_max x, ← airyWeight_max y, airyWeight_of_ge (le_max_left _ _),
    airyWeight_of_ge (le_max_left _ _)]
  exact Real.sqrt_le_sqrt (strictMonoOn_airyBi_div_airyAi.monotoneOn (le_max_left _ _)
    (le_max_left _ _) (max_le_max_left _ hxy))

/-- The weight function satisfies `E ≥ 1`. -/
theorem one_le_airyWeight (x : ℝ) : 1 ≤ airyWeight x := by
  rw [← airyWeight_max, ← airyWeight_airyCrossing]
  exact monotone_airyWeight (le_max_left _ _)

/-- The weight function is positive. -/
theorem airyWeight_pos (x : ℝ) : 0 < airyWeight x := one_pos.trans_le (one_le_airyWeight x)

/-- The weight function `E` is continuous, nondecreasing and at least `1` (Olver, Chapter 11,
§2.2). -/
theorem airyWeight_spec :
    Continuous airyWeight ∧ Monotone airyWeight ∧ ∀ x, 1 ≤ airyWeight x :=
  ⟨continuous_airyWeight, monotone_airyWeight, one_le_airyWeight⟩

/-! ### The modulus functions -/

/-- Olver's modulus function `M(x) = (E² Ai² + E⁻² Bi²)^{1/2}` (Olver, Chapter 11, (2.02)). -/
def airyEnvModulus (x : ℝ) : ℝ :=
  √(airyWeight x ^ 2 * Real.airyAi x ^ 2 + Real.airyBi x ^ 2 / airyWeight x ^ 2)

/-- The defining expression of the modulus function `M`. -/
theorem airyEnvModulus_def (x : ℝ) : airyEnvModulus x =
    √(airyWeight x ^ 2 * Real.airyAi x ^ 2 + Real.airyBi x ^ 2 / airyWeight x ^ 2) := (rfl)

/-- Olver's modulus function `N(x) = (E² Ai′² + E⁻² Bi′²)^{1/2}` of the derivatives (Olver,
Chapter 11, (2.08)). -/
def airyEnvDerivModulus (x : ℝ) : ℝ :=
  √(airyWeight x ^ 2 * deriv Real.airyAi x ^ 2 + deriv Real.airyBi x ^ 2 / airyWeight x ^ 2)

/-- The defining expression of the modulus function `N`. -/
theorem airyEnvDerivModulus_def (x : ℝ) : airyEnvDerivModulus x =
    √(airyWeight x ^ 2 * deriv Real.airyAi x ^ 2 + deriv Real.airyBi x ^ 2 / airyWeight x ^ 2) :=
  (rfl)

/-- `M² = E² Ai² + E⁻² Bi²`. -/
theorem airyEnvModulus_sq (x : ℝ) : airyEnvModulus x ^ 2 =
    airyWeight x ^ 2 * Real.airyAi x ^ 2 + Real.airyBi x ^ 2 / airyWeight x ^ 2 := by
  rw [airyEnvModulus_def, Real.sq_sqrt (by positivity)]

/-- `N² = E² Ai′² + E⁻² Bi′²`. -/
theorem airyEnvDerivModulus_sq (x : ℝ) : airyEnvDerivModulus x ^ 2 =
    airyWeight x ^ 2 * deriv Real.airyAi x ^ 2 + deriv Real.airyBi x ^ 2 / airyWeight x ^ 2 := by
  rw [airyEnvDerivModulus_def, Real.sq_sqrt (by positivity)]

/-- The modulus of two continuous functions weighted by `E` is continuous. -/
private theorem continuous_weighted_modulus {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun x => √(airyWeight x ^ 2 * f x ^ 2 + g x ^ 2 / airyWeight x ^ 2) :=
  (((continuous_airyWeight.pow 2).mul (hf.pow 2)).add ((hg.pow 2).div₀
    (continuous_airyWeight.pow 2) fun x => (pow_pos (airyWeight_pos x) 2).ne')).sqrt

/-- The modulus function `M` is continuous. -/
@[fun_prop]
theorem continuous_airyEnvModulus : Continuous airyEnvModulus := by
  rw [funext airyEnvModulus_def]
  exact continuous_weighted_modulus Real.differentiable_airyAi.continuous
    Real.differentiable_airyBi.continuous

/-- The modulus function `N` is continuous. -/
@[fun_prop]
theorem continuous_airyEnvDerivModulus : Continuous airyEnvDerivModulus := by
  rw [funext airyEnvDerivModulus_def]
  exact continuous_weighted_modulus Real.differentiable_deriv_airyAi.continuous
    Real.differentiable_deriv_airyBi.continuous

/-- For a nonzero weight, the weighted modulus of two numbers is positive if their unweighted
modulus is. -/
private theorem sqrt_weighted_pos {a p q : ℝ} (ha : a ≠ 0) (h : 0 < √(p ^ 2 + q ^ 2)) :
    0 < √(a ^ 2 * p ^ 2 + q ^ 2 / a ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  rcases eq_or_ne p 0 with rfl | hp
  · have hq : 0 < q ^ 2 := by simpa using h
    positivity
  · positivity

/-- The modulus function `M` is positive. -/
theorem airyEnvModulus_pos (x : ℝ) : 0 < airyEnvModulus x := by
  rw [airyEnvModulus_def]
  exact sqrt_weighted_pos (airyWeight_pos x).ne' (Real.airyModulus_def x ▸ Real.airyModulus_pos x)

/-- The modulus function `N` is positive. -/
theorem airyEnvDerivModulus_pos (x : ℝ) : 0 < airyEnvDerivModulus x := by
  rw [airyEnvDerivModulus_def]
  exact sqrt_weighted_pos (airyWeight_pos x).ne'
    (Real.airyDerivModulus_def x ▸ Real.airyDerivModulus_pos x)

/-- For `x ≤ c`, `M` is the unweighted modulus `(Ai² + Bi²)^{1/2}`. -/
theorem airyEnvModulus_of_le (hx : x ≤ airyCrossing) :
    airyEnvModulus x = Real.airyModulus x := by
  rw [airyEnvModulus_def, airyWeight_of_le hx, one_pow, one_mul, div_one, Real.airyModulus_def]

/-- For `x ≤ c`, `N` is the unweighted modulus `(Ai′² + Bi′²)^{1/2}`. -/
theorem airyEnvDerivModulus_of_le (hx : x ≤ airyCrossing) :
    airyEnvDerivModulus x = Real.airyDerivModulus x := by
  rw [airyEnvDerivModulus_def, airyWeight_of_le hx, one_pow, one_mul, div_one,
    Real.airyDerivModulus_def]

/-- `M(x) = (2 Ai(x) Bi(x))^{1/2}` for `x ≥ c` (Olver, Chapter 11, (2.05)). -/
theorem airyEnvModulus_of_ge (hx : airyCrossing ≤ x) :
    airyEnvModulus x = √(2 * Real.airyAi x * Real.airyBi x) := by
  have hA := airyAi_pos_of_airyCrossing_le hx
  have hB := hA.trans_le (airyAi_le_airyBi hx)
  rw [airyEnvModulus_def, airyWeight_sq hx]
  congr 1
  field_simp
  ring

/-- The modulus functions `M` and `N` are continuous and positive, and `M = (2 Ai Bi)^{1/2}` on
`[c, ∞)` (Olver, Chapter 11, §2.2). -/
theorem airyEnvModulus_spec :
    Continuous airyEnvModulus ∧ Continuous airyEnvDerivModulus ∧
      (∀ x, 0 < airyEnvModulus x ∧ 0 < airyEnvDerivModulus x) ∧
      ∀ x, airyCrossing ≤ x → airyEnvModulus x = √(2 * Real.airyAi x * Real.airyBi x) :=
  ⟨continuous_airyEnvModulus, continuous_airyEnvDerivModulus,
    fun x => ⟨airyEnvModulus_pos x, airyEnvDerivModulus_pos x⟩, fun _ => airyEnvModulus_of_ge⟩

/-! ### The envelopes -/

/-- The envelope `env Ai = M/E` of `Ai` (DLMF 2.8.20, 2.8.21). -/
def envAi (x : ℝ) : ℝ := airyEnvModulus x / airyWeight x

/-- The defining expression of the envelope of `Ai`. -/
theorem envAi_def (x : ℝ) : envAi x = airyEnvModulus x / airyWeight x := (rfl)

/-- The envelope `env Bi = E M` of `Bi` (DLMF 2.8.20, 2.8.21). -/
def envBi (x : ℝ) : ℝ := airyWeight x * airyEnvModulus x

/-- The defining expression of the envelope of `Bi`. -/
theorem envBi_def (x : ℝ) : envBi x = airyWeight x * airyEnvModulus x := (rfl)

/-- `env Ai = (Ai² + Bi²)^{1/2}` for `x ≤ c`. -/
theorem envAi_of_le (hx : x ≤ airyCrossing) : envAi x = Real.airyModulus x := by
  rw [envAi_def, airyWeight_of_le hx, div_one, airyEnvModulus_of_le hx]

/-- `env Bi = (Ai² + Bi²)^{1/2}` for `x ≤ c`. -/
theorem envBi_of_le (hx : x ≤ airyCrossing) : envBi x = Real.airyModulus x := by
  rw [envBi_def, airyWeight_of_le hx, one_mul, airyEnvModulus_of_le hx]

/-- `env Ai = √2 Ai` for `x ≥ c`. -/
theorem envAi_of_ge (hx : airyCrossing ≤ x) : envAi x = √2 * Real.airyAi x := by
  have hA := airyAi_pos_of_airyCrossing_le hx
  have hB := hA.trans_le (airyAi_le_airyBi hx)
  rw [envAi_def, airyEnvModulus_of_ge hx, airyWeight_of_ge hx, ← Real.sqrt_div (by positivity),
    ← Real.sqrt_sq hA.le, ← Real.sqrt_mul zero_le_two, Real.sqrt_sq hA.le]
  congr 1
  field_simp

/-- `env Bi = √2 Bi` for `x ≥ c`. -/
theorem envBi_of_ge (hx : airyCrossing ≤ x) : envBi x = √2 * Real.airyBi x := by
  have hA := airyAi_pos_of_airyCrossing_le hx
  have hE : airyWeight x ^ 2 * Real.airyAi x = Real.airyBi x := by
    rw [airyWeight_sq hx, div_mul_cancel₀ _ hA.ne']
  have h := envAi_of_ge hx
  rw [envAi_def, div_eq_iff (airyWeight_pos x).ne'] at h
  rw [envBi_def, h]
  linear_combination √2 * hE

/-- Each of two numbers is at most their weighted modulus, up to the weight. -/
private theorem abs_le_sqrt_weighted {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    |p| ≤ √(a ^ 2 * p ^ 2 + q ^ 2 / a ^ 2) / a ∧ |q| ≤ a * √(a ^ 2 * p ^ 2 + q ^ 2 / a ^ 2) := by
  constructor
  · rw [le_div_iff₀' ha, ← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
    exact Real.abs_le_sqrt (by rw [mul_pow]; exact le_add_of_nonneg_right (by positivity))
  · rw [← div_le_iff₀' ha, ← abs_of_pos ha, ← abs_div, abs_of_pos ha]
    exact Real.abs_le_sqrt (by rw [div_pow]; exact le_add_of_nonneg_left (by positivity))

/-- `|Ai| ≤ env Ai` on the real line. -/
theorem abs_airyAi_le_envAi (x : ℝ) : |Real.airyAi x| ≤ envAi x := by
  rw [envAi_def, airyEnvModulus_def]
  exact (abs_le_sqrt_weighted (airyWeight_pos x) _ _).1

/-- `|Bi| ≤ env Bi` on the real line. -/
theorem abs_airyBi_le_envBi (x : ℝ) : |Real.airyBi x| ≤ envBi x := by
  rw [envBi_def, airyEnvModulus_def]
  exact (abs_le_sqrt_weighted (airyWeight_pos x) _ _).2

/-- `|Ai′| ≤ N/E` on the real line. -/
theorem abs_deriv_airyAi_le (x : ℝ) :
    |deriv Real.airyAi x| ≤ airyEnvDerivModulus x / airyWeight x := by
  rw [airyEnvDerivModulus_def]
  exact (abs_le_sqrt_weighted (airyWeight_pos x) _ _).1

/-- `|Bi′| ≤ E N` on the real line. -/
theorem abs_deriv_airyBi_le (x : ℝ) :
    |deriv Real.airyBi x| ≤ airyWeight x * airyEnvDerivModulus x := by
  rw [airyEnvDerivModulus_def]
  exact (abs_le_sqrt_weighted (airyWeight_pos x) _ _).2

end TauCeti
