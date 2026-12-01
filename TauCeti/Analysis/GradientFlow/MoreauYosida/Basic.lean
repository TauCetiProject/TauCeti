/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.GradientFlow.Slope
import TauCeti.Algebra.Order.Ring.LinearPenalty
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Data.EReal.Operations

/-!
# The Moreau–Yosida approximation and the resolvent of an energy

For an energy `φ : X → EReal` on an extended metric space and a time step `τ ≥ 0`, the
*Moreau–Yosida approximation* of `φ` is

`φ_τ(x) = inf_y (φ y + d(x, y)² / (2τ))`,

and the *resolvent* `J_τ x` is the set of points `y` at which this infimum is attained. A point of
`J_τ x` is one step of the implicit Euler scheme for the gradient flow of `φ` started at `x`, and
iterating resolvent steps gives the *minimizing movement* scheme of De Giorgi. The estimates proved
here are the discrete counterparts of the energy-dissipation inequality on which the convergence of
that scheme rests.

The infimum and the minimization run only over the points at finite distance from `x`, so both
depend only on the finite-distance component of `x`, and a resolvent step stays at finite distance
from its starting point (`TauCeti.edist_ne_top_of_mem_moreauYosidaResolvent`). Ambrosio–Gigli–Savaré
take energies with values in `(-∞, ∞]`; here `φ` may take the value `⊥`, and the results assume
`φ ≠ ⊥` at the points where they need it.

## Main definitions

* `TauCeti.moreauYosida φ τ x`: the Moreau–Yosida approximation `φ_τ(x)`.
* `TauCeti.moreauYosidaResolvent φ τ x`: the resolvent `J_τ x`, the set of minimizers of
  `y ↦ φ y + d(x, y)² / (2τ)` over the points at finite distance from `x`.

## Main results

* `TauCeti.moreauYosida_ne_top_of_ne_top`: `φ_τ(x) ≠ ⊤` whenever `τ > 0` and `φ y ≠ ⊤` at some
  point `y` at finite distance from `x`.
* `TauCeti.moreauYosida_eq_top_of_forall_eq_top` and
  `TauCeti.self_mem_moreauYosidaResolvent_of_eq_top`: when `φ = ⊤` at finite distance from `x`,
  `φ_τ(x) = ⊤` and `x ∈ J_τ x`.
* `TauCeti.apply_add_le_of_mem_moreauYosidaResolvent`: the one-step energy estimate
  `φ y + d(x, y)² / (2τ) ≤ φ x` for `y ∈ J_τ x`.
* `TauCeti.edist_ne_top_of_mem_moreauYosidaResolvent`: a resolvent step has finite length.
* `TauCeti.edist_le_edist_of_mem_moreauYosidaResolvent` and
  `TauCeti.apply_le_apply_of_mem_moreauYosidaResolvent`: for `τ < σ`, a resolvent step of time `σ`
  goes at least as far as one of time `τ`, and reaches energy at most as large.
* `TauCeti.toENNReal_sub_le_of_mem_moreauYosidaResolvent`: the local decrease estimate
  `(φ y - φ z)⁺ ≤ (d(x, y) / τ + d(y, z) / (2τ)) d(y, z)` for `y ∈ J_τ x`.
* `TauCeti.descendingSlope_le_of_mem_moreauYosidaResolvent`: the slope estimate
  `|∂φ|(y) ≤ d(x, y) / τ` for `y ∈ J_τ x`.
* `TauCeti.apply_add_sum_le_of_forall_mem_moreauYosidaResolvent`: the discrete energy estimate
  `φ (u N) + ∑_{n < N} d(u n, u (n + 1))² / (2τ) ≤ φ (u 0)` along a minimizing movement sequence.
* `TauCeti.antitone_comp_of_forall_mem_moreauYosidaResolvent` and
  `TauCeti.antitone_of_forall_mem_moreauYosidaResolvent`: energies along a minimizing movement
  sequence are nonincreasing.
* `TauCeti.moreauYosida_eq_iInf` and `TauCeti.mem_moreauYosidaResolvent_iff_isMinOn`: on a
  pseudometric space, `φ_τ(x)` is the infimum of the penalized energy over all points and `J_τ x`
  is its set of global minimizers; `TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent`
  is the minimality of a resolvent step with the real penalty `dist x z ^ 2 / (2τ)`.
* `TauCeti.moreauYosida_half_norm_sq`: on a seminormed real inner product space, the Moreau–Yosida
  approximation of `‖·‖² / 2` is `‖x‖² / (2 (1 + τ))`.
* `TauCeti.moreauYosidaResolvent_half_norm_sq`: on a normed real inner product space, the resolvent
  of `‖·‖² / 2` is the single point `x / (1 + τ)`.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, Chapter 2 and Chapter 3, Section 3.1.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] {φ ψ : X → EReal} {τ σ : ℝ≥0} {x y : X}

/-- The *Moreau–Yosida approximation* `φ_τ(x) = inf_y (φ y + d(x, y)² / (2τ))` of an energy `φ`
with time step `τ`. The infimum runs over the points `y` at finite distance from `x`, so points
at infinite distance from `x` do not contribute, even where `φ y = ⊥`. -/
def moreauYosida (φ : X → EReal) (τ : ℝ≥0) (x : X) : EReal :=
  ⨅ (y) (_ : edist x y ≠ ⊤), φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞)

/-- The defining formula of the Moreau–Yosida approximation, as an infimum. -/
theorem moreauYosida_def (φ : X → EReal) (τ : ℝ≥0) (x : X) :
    moreauYosida φ τ x = ⨅ (y) (_ : edist x y ≠ ⊤), φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) :=
  (rfl)

/-- The Moreau–Yosida approximation at `x` is at most the penalized energy at any point `y` at
finite distance from `x`. -/
theorem moreauYosida_le (φ : X → EReal) (τ : ℝ≥0) {x y : X} (h : edist x y ≠ ⊤) :
    moreauYosida φ τ x ≤ φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) :=
  iInf₂_le (f := fun y (_ : edist x y ≠ ⊤) ↦ φ y + ((edist x y ^ 2 / (2 * τ) : ℝ≥0∞) : EReal)) y h

/-- If the Moreau–Yosida approximation at `x` is not `⊥`, then neither is the energy at any point
at finite distance from `x`: a coercive energy never takes the value `⊥` there. -/
theorem apply_ne_bot_of_moreauYosida_ne_bot (h : edist x y ≠ ⊤) (h₀ : moreauYosida φ τ x ≠ ⊥) :
    φ y ≠ ⊥ := fun hy ↦ h₀ (le_bot_iff.1 (by simpa [hy] using moreauYosida_le φ τ h))

/-- If `φ y ≠ ⊤` at some point `y` at finite distance from `x` and `τ > 0`, then `φ_τ(x) ≠ ⊤`. -/
theorem moreauYosida_ne_top_of_ne_top (hτ : 0 < τ) (h : edist x y ≠ ⊤) (hy : φ y ≠ ⊤) :
    moreauYosida φ τ x ≠ ⊤ :=
  ne_top_of_le_ne_top
    (EReal.add_ne_top hy (EReal.coe_ennreal_eq_top_iff.not.2
      (ENNReal.div_ne_top (ENNReal.pow_ne_top h) (by simp [hτ.ne']))))
    (moreauYosida_le φ τ h)

/-- A lower bound for the Moreau–Yosida approximation is a lower bound for the penalized energy
at every point at finite distance from `x`. -/
theorem le_moreauYosida_iff {c : EReal} :
    c ≤ moreauYosida φ τ x ↔
      ∀ y, edist x y ≠ ⊤ → c ≤ φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) :=
  le_iInf₂_iff

/-- The Moreau–Yosida approximation lies below the energy. -/
theorem moreauYosida_le_self (φ : X → EReal) (τ : ℝ≥0) (x : X) : moreauYosida φ τ x ≤ φ x := by
  simpa using moreauYosida_le φ τ (x := x) (y := x) (by simp)

/-- The Moreau–Yosida approximation is monotone in the energy. -/
theorem moreauYosida_mono (h : φ ≤ ψ) (τ : ℝ≥0) (x : X) :
    moreauYosida φ τ x ≤ moreauYosida ψ τ x :=
  iInf₂_mono fun y _ ↦ add_le_add_left (h y) _

/-- The Moreau–Yosida approximation decreases as the time step grows. -/
theorem antitone_moreauYosida (φ : X → EReal) (x : X) : Antitone (moreauYosida φ · x) :=
  fun _ _ h ↦ iInf₂_mono fun _ _ ↦ add_le_add_right (EReal.coe_ennreal_le_coe_ennreal_iff.2 <|
    ENNReal.div_le_div_left (mul_le_mul_right (ENNReal.coe_le_coe.2 h) _) _) _

/-- The *resolvent* `J_τ x` of an energy `φ`: the set of points `y` at finite distance from `x`
minimizing `y ↦ φ y + d(x, y)² / (2τ)` among the points at finite distance from `x`, that is,
attaining the Moreau–Yosida approximation `φ_τ(x)`
(`TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida`). It may be empty or contain several
points. -/
def moreauYosidaResolvent (φ : X → EReal) (τ : ℝ≥0) (x : X) : Set X :=
  {y | edist x y ≠ ⊤ ∧ ∀ z, edist x z ≠ ⊤ →
    φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) ≤ φ z + (edist x z ^ 2 / (2 * τ) : ℝ≥0∞)}

/-- The defining property of the resolvent: `y` is at finite distance from `x` and minimizes the
penalized energy among the points at finite distance from `x`. -/
theorem mem_moreauYosidaResolvent_iff :
    y ∈ moreauYosidaResolvent φ τ x ↔ edist x y ≠ ⊤ ∧ ∀ z, edist x z ≠ ⊤ →
      φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) ≤ φ z + (edist x z ^ 2 / (2 * τ) : ℝ≥0∞) :=
  Iff.rfl

/-- A point lies in the resolvent exactly when it is at finite distance from `x` and attains the
Moreau–Yosida approximation. -/
theorem mem_moreauYosidaResolvent_iff_eq_moreauYosida :
    y ∈ moreauYosidaResolvent φ τ x ↔
      edist x y ≠ ⊤ ∧ φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) = moreauYosida φ τ x :=
  ⟨fun h ↦ ⟨h.1, le_antisymm (le_iInf₂ h.2) (moreauYosida_le φ τ h.1)⟩,
    fun h ↦ ⟨h.1, fun _ hz ↦ h.2.le.trans (moreauYosida_le φ τ hz)⟩⟩

/-- The Moreau–Yosida approximation at `x` is `⊤` whenever `φ` is `⊤` at every point at finite
distance from `x`. -/
theorem moreauYosida_eq_top_of_forall_eq_top (h : ∀ y, edist x y ≠ ⊤ → φ y = ⊤) :
    moreauYosida φ τ x = ⊤ :=
  top_unique <| le_moreauYosida_iff.2 fun y hy ↦ by
    rw [h y hy, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]

/-- When `φ_τ(x) = ⊤`, `x` itself lies in the resolvent `J_τ x`. -/
theorem self_mem_moreauYosidaResolvent_of_eq_top (h : moreauYosida φ τ x = ⊤) :
    x ∈ moreauYosidaResolvent φ τ x :=
  mem_moreauYosidaResolvent_iff.2 ⟨by simp, fun _ hz ↦
    le_top.trans (by rw [← h]; exact moreauYosida_le φ τ hz)⟩

/-- **One-step energy estimate.** A resolvent step `y ∈ J_τ x` lowers the energy by at least the
penalty `d(x, y)² / (2τ)`. -/
theorem apply_add_le_of_mem_moreauYosidaResolvent (hy : y ∈ moreauYosidaResolvent φ τ x) :
    φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) ≤ φ x := by
  simpa using hy.2 x (by simp)

/-- A resolvent step does not increase the energy. -/
theorem apply_le_of_mem_moreauYosidaResolvent (hy : y ∈ moreauYosidaResolvent φ τ x) :
    φ y ≤ φ x :=
  (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans
    (apply_add_le_of_mem_moreauYosidaResolvent hy)

/-- A resolvent step from a point where the Moreau–Yosida approximation is finite has finite
energy. -/
theorem apply_ne_top_of_mem_moreauYosidaResolvent (hy : y ∈ moreauYosidaResolvent φ τ x)
    (hx : moreauYosida φ τ x ≠ ⊤) : φ y ≠ ⊤ := by
  rintro h
  rw [← (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hy).2, h, EReal.top_add_of_ne_bot
    (EReal.coe_ennreal_ne_bot _)] at hx
  exact hx rfl

/-- A resolvent step `y ∈ J_τ x` with time step `τ > 0` has energy strictly below `⊤` (`φ y ≠ ⊤`;
energy `⊥` is allowed) whenever some point `v` at finite distance from `x` has `φ v ≠ ⊤`. -/
theorem apply_ne_top_of_mem_moreauYosidaResolvent_of_ne_top (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ τ x) {v : X} (hxv : edist x v ≠ ⊤) (hv : φ v ≠ ⊤) :
    φ y ≠ ⊤ :=
  apply_ne_top_of_mem_moreauYosidaResolvent hy (moreauYosida_ne_top_of_ne_top hτ hxv hv)

/-- Converts `φ y` to `((φ y).toReal : EReal)` for a resolvent step `y ∈ J_τ x` with time step
`τ > 0` when `φ y ≠ ⊥` and some point `v` at finite distance from `x` has `φ v ≠ ⊤`. -/
theorem apply_eq_toReal_of_mem_moreauYosidaResolvent (hτ : 0 < τ) (hy_bot : φ y ≠ ⊥)
    (hy : y ∈ moreauYosidaResolvent φ τ x) {v : X} (hxv : edist x v ≠ ⊤) (hv : φ v ≠ ⊤) :
    φ y = ((φ y).toReal : EReal) :=
  (EReal.coe_toReal (apply_ne_top_of_mem_moreauYosidaResolvent_of_ne_top hτ hy hxv hv) hy_bot).symm

/-- **Resolvent steps stay in the finite-distance component.** A resolvent step `y ∈ J_τ x` has
finite length. -/
theorem edist_ne_top_of_mem_moreauYosidaResolvent (hy : y ∈ moreauYosidaResolvent φ τ x) :
    edist x y ≠ ⊤ :=
  hy.1

/-- A resolvent step `y ∈ J_τ x` with `φ y ≠ ⊥` forces `φ ≠ ⊥` at every point at finite distance
from `x`: otherwise that point would have penalized energy `⊥`, below that of `y`. -/
theorem apply_ne_bot_of_mem_moreauYosidaResolvent (hy : y ∈ moreauYosidaResolvent φ τ x)
    (hφy : φ y ≠ ⊥) {z : X} (hz : edist x z ≠ ⊤) : φ z ≠ ⊥ := by
  intro h
  have := hy.2 z hz
  rw [h, EReal.bot_add, le_bot_iff, EReal.add_eq_bot_iff] at this
  exact this.elim hφy (EReal.coe_ennreal_ne_bot _)

/-- **Minimality of a resolvent step, in real numbers.** For a resolvent step `y ∈ J_τ x` with
`τ > 0`, a point `z` at finite distance from `x`, and real energies `φ y = a` and `φ z = b`, the
minimality of `y` against `z` is the real inequality
`a + d(x, y)² / (2τ) ≤ b + d(x, z)² / (2τ)`. -/
theorem add_toReal_sq_div_le_of_mem_moreauYosidaResolvent (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ τ x) {z : X} (hz : edist x z ≠ ⊤) {a b : ℝ}
    (ha : φ y = a) (hb : φ z = b) :
    a + (edist x y).toReal ^ 2 / (2 * τ) ≤ b + (edist x z).toReal ^ 2 / (2 * τ) := by
  have hd := edist_ne_top_of_mem_moreauYosidaResolvent hy
  have h := hy.2 z hz
  rw [ha, hb, EReal.coe_add_coe_ennreal_le_coe_add_coe_ennreal_iff (by finiteness)
    (by finiteness)] at h
  simpa [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul] using h

/-- The distances and energies of two resolvent steps from `x`, with time steps `0 < τ < σ`,
satisfy `d(x, y₀) ≤ d(x, y₁)` and `φ y₁ ≤ φ y₀`, provided the energy `φ y₀` is real. -/
private theorem edist_le_edist_and_apply_le_apply (hτ : 0 < τ) (hτσ : τ < σ)
    (hy₀ : y ∈ moreauYosidaResolvent φ τ x) {y₁ : X} (hy₁ : y₁ ∈ moreauYosidaResolvent φ σ x)
    (hφy₀ : φ y ≠ ⊥) (hφy₀' : φ y ≠ ⊤) :
    edist x y ≤ edist x y₁ ∧ φ y₁ ≤ φ y := by
  have hσ : 0 < σ := hτ.trans hτσ
  have hd₀ := edist_ne_top_of_mem_moreauYosidaResolvent hy₀
  have hd₁ := edist_ne_top_of_mem_moreauYosidaResolvent hy₁
  have hφy₁ := apply_ne_bot_of_mem_moreauYosidaResolvent hy₀ hφy₀ hd₁
  have h₁ := hy₁.2 y hd₀
  obtain ⟨a₀, ha₀⟩ : ∃ a : ℝ, φ y = a := ⟨_, (EReal.coe_toReal hφy₀' hφy₀).symm⟩
  rw [ha₀] at h₁ ⊢
  -- `φ y₁ = ⊤` would make the left side of `h₁` infinite and its right side finite.
  have hφy₁' : φ y₁ ≠ ⊤ := by
    rintro h
    rw [h, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), top_le_iff] at h₁
    exact (EReal.add_lt_top (EReal.coe_ne_top a₀)
      (EReal.coe_ennreal_eq_top_iff.not.2 (by finiteness))).ne h₁
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℝ, φ y₁ = a := ⟨_, (EReal.coe_toReal hφy₁' hφy₁).symm⟩
  rw [ha₁]
  have hτ' := NNReal.coe_pos.2 hτ
  have hτσ' := NNReal.coe_lt_coe.2 hτσ
  obtain ⟨hd, ha⟩ := le_and_le_of_add_mul_le_add_mul (s := (2 * τ : ℝ)⁻¹) (t := (2 * σ : ℝ)⁻¹)
    (by positivity) ((inv_lt_inv₀ (by linarith) (by positivity)).2 (by linarith))
    (by simpa only [div_eq_inv_mul] using
      add_toReal_sq_div_le_of_mem_moreauYosidaResolvent hτ hy₀ hd₁ ha₀ ha₁)
    (by simpa only [div_eq_inv_mul] using
      add_toReal_sq_div_le_of_mem_moreauYosidaResolvent hσ hy₁ hd₀ ha₁ ha₀)
  refine ⟨(ENNReal.toReal_le_toReal hd₀ hd₁).1 ?_, EReal.coe_le_coe_iff.2 ha⟩
  exact (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg two_ne_zero).1 hd

/-- **Monotonicity of resolvent steps in the time step.** For time steps `τ < σ`, a resolvent
step of time `σ` from `x` goes at least as far as a resolvent step `y` of time `τ`, provided the
Moreau–Yosida approximation `φ_τ(x)` is finite and `φ y ≠ ⊥`. -/
theorem edist_le_edist_of_mem_moreauYosidaResolvent (hτσ : τ < σ)
    (hy₀ : y ∈ moreauYosidaResolvent φ τ x) {y₁ : X} (hy₁ : y₁ ∈ moreauYosidaResolvent φ σ x)
    (hφy₀ : φ y ≠ ⊥) (hx : moreauYosida φ τ x ≠ ⊤) :
    edist x y ≤ edist x y₁ := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · -- With `τ = 0` the penalty is `⊤` away from `x`, so `y` is at distance `0` from `x`.
    refine le_of_eq_of_le ?_ bot_le
    by_contra h0
    have h := (mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hy₀).2
    rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 h0), EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot hφy₀] at h
    exact hx h.symm
  · exact (edist_le_edist_and_apply_le_apply (pos_iff_ne_zero.2 hτ) hτσ hy₀ hy₁ hφy₀
      (apply_ne_top_of_mem_moreauYosidaResolvent hy₀ hx)).1

/-- **Monotonicity of resolvent steps in the time step.** For time steps `0 < τ < σ`, a resolvent
step of time `σ` from `x` reaches energy at most that of a resolvent step of time `τ`. -/
theorem apply_le_apply_of_mem_moreauYosidaResolvent (hτ : 0 < τ) (hτσ : τ < σ)
    (hy₀ : y ∈ moreauYosidaResolvent φ τ x) {y₁ : X} (hy₁ : y₁ ∈ moreauYosidaResolvent φ σ x) :
    φ y₁ ≤ φ y := by
  -- If `φ y = ⊥`, then `φ y₁ = ⊥`: a step `y₁` with `φ y₁ ≠ ⊥` forces `φ y ≠ ⊥`.
  by_cases hbot : φ y = ⊥
  · by_contra h
    exact apply_ne_bot_of_mem_moreauYosidaResolvent hy₁ (fun h' ↦ h (h' ▸ bot_le))
      (edist_ne_top_of_mem_moreauYosidaResolvent hy₀) hbot
  by_cases htop : φ y = ⊤
  · exact htop ▸ le_top
  exact (edist_le_edist_and_apply_le_apply hτ hτσ hy₀ hy₁ hbot htop).2

/-- **Discrete energy estimate.** Along a minimizing movement sequence, in which each `u (n + 1)`
is a resolvent step from `u n`, the energy at time `N` plus the accumulated penalties
`∑_{n < N} d(u n, u (n + 1))² / (2τ)` is at most the initial energy. -/
theorem apply_add_sum_le_of_forall_mem_moreauYosidaResolvent {u : ℕ → X}
    (hu : ∀ n, u (n + 1) ∈ moreauYosidaResolvent φ τ (u n)) (N : ℕ) :
    φ (u N) + (∑ n ∈ Finset.range N, edist (u n) (u (n + 1)) ^ 2 / (2 * τ) : ℝ≥0∞) ≤
      φ (u 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc φ (u (N + 1)) + ((∑ n ∈ Finset.range (N + 1),
            edist (u n) (u (n + 1)) ^ 2 / (2 * τ) : ℝ≥0∞) : EReal)
        = φ (u (N + 1)) + (edist (u N) (u (N + 1)) ^ 2 / (2 * τ) : ℝ≥0∞) +
            (∑ n ∈ Finset.range N, edist (u n) (u (n + 1)) ^ 2 / (2 * τ) : ℝ≥0∞) := by
          rw [Finset.sum_range_succ, EReal.coe_ennreal_add]
          ac_rfl
      _ ≤ φ (u N) + (∑ n ∈ Finset.range N, edist (u n) (u (n + 1)) ^ 2 / (2 * τ) : ℝ≥0∞) :=
          add_le_add_left (apply_add_le_of_mem_moreauYosidaResolvent (hu N)) _
      _ ≤ φ (u 0) := ih

/-- Along a minimizing movement sequence the energy is nonincreasing. -/
theorem antitone_comp_of_forall_mem_moreauYosidaResolvent {u : ℕ → X}
    (hu : ∀ n, u (n + 1) ∈ moreauYosidaResolvent φ τ (u n)) : Antitone (φ ∘ u) :=
  antitone_nat_of_succ_le fun n ↦ (apply_le_of_mem_moreauYosidaResolvent (hu n) :)

/-- Along a minimizing movement sequence with real energies, the real energy sequence is
nonincreasing. -/
theorem antitone_of_forall_mem_moreauYosidaResolvent {u : ℕ → X}
    (hu : ∀ n, u (n + 1) ∈ moreauYosidaResolvent φ τ (u n)) {e : ℕ → ℝ}
    (he : ∀ n, φ (u n) = e n) : Antitone e := fun i j hij ↦
  EReal.coe_le_coe_iff.1 (he j ▸ he i ▸ antitone_comp_of_forall_mem_moreauYosidaResolvent hu hij)

/-- **Local decrease estimate for resolvent steps.** If `y ∈ J_τ x` is a resolvent step with time
step `τ > 0`, then for every `z` the decrease `(φ y - φ z)⁺` is at most
`(d(x, y) / τ + d(y, z) / (2τ)) d(y, z)`. With `d = d(x, y)`, `e = d(x, z)` and `r = d(y, z)`,
minimality of `y` gives `2τ (φ y - φ z) ≤ e² - d² ≤ (d + r)² - d² = 2dr + r²`. -/
theorem toENNReal_sub_le_of_mem_moreauYosidaResolvent (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ τ x) {z : X} :
    (φ y - φ z).toENNReal ≤ (edist x y / τ + edist y z / (2 * τ)) * edist y z := by
  have hd := edist_ne_top_of_mem_moreauYosidaResolvent hy
  -- If `d(y, z) = ⊤` the right side is `⊤`.
  by_cases hyz : edist y z = ⊤
  · rw [hyz, ENNReal.top_div_of_ne_top (by finiteness)]
    simp
  have hxz : edist x z ≤ edist x y + edist y z := edist_triangle x y z
  have hxz' : edist x z ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hd, hyz⟩) hxz
  -- If `φ y = ⊥` or `φ z = ⊤` there is no decrease.
  by_cases hbot : φ y = ⊥
  · simp [hbot]
  by_cases htop : φ z = ⊤
  · simp [htop]
  -- If `φ y = ⊤`, minimality of `y` forces `φ z = ⊤`.
  have hφy : φ y ≠ ⊤ := fun h ↦ htop <| by
    by_contra hz
    have h₁ := hy.2 z hxz'
    rw [h, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), top_le_iff] at h₁
    exact (EReal.add_lt_top hz (EReal.coe_ennreal_eq_top_iff.not.2 (by finiteness))).ne h₁
  obtain ⟨a, ha⟩ : ∃ a : ℝ, φ y = a := ⟨_, (EReal.coe_toReal hφy hbot).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, φ z = b :=
    ⟨_, (EReal.coe_toReal htop (apply_ne_bot_of_mem_moreauYosidaResolvent hy hbot hxz')).symm⟩
  have h := add_toReal_sq_div_le_of_mem_moreauYosidaResolvent hτ hy hxz' ha hb
  have he := ENNReal.toReal_le_add hxz hd hyz
  rw [ha, hb, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofNat]
  calc a - b ≤ ((edist x z).toReal ^ 2 - (edist x y).toReal ^ 2) / (2 * τ) := by
        rw [sub_div]; linarith
    _ ≤ (((edist x y).toReal + (edist y z).toReal) ^ 2 - (edist x y).toReal ^ 2) / (2 * τ) := by
        gcongr
    _ = ((edist x y).toReal / τ + (edist y z).toReal / (2 * τ)) * (edist y z).toReal := by
        field_simp
        ring

end PseudoEMetricSpace

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {τ : ℝ≥0} {x y : X}

/-- On a pseudometric space with a time step `τ > 0`, the penalty `d(x, y)² / (2τ)` is the real
number `dist x y ^ 2 / (2τ)`. -/
theorem coe_edist_sq_div_eq_coe_dist_sq_div (hτ : 0 < τ) (x y : X) :
    ((edist x y ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) = ((dist x y ^ 2 / (2 * τ) : ℝ) : EReal) := by
  rw [← EReal.coe_ennreal_toReal (ENNReal.div_ne_top (by finiteness) (by simp [hτ.ne'])),
    EReal.coe_eq_coe_iff]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul, ← dist_edist,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal]

/-- On a pseudometric space every point is at finite distance from `x`, so the Moreau–Yosida
approximation is the infimum of the penalized energy over all points. -/
theorem moreauYosida_eq_iInf (φ : X → EReal) (τ : ℝ≥0) (x : X) :
    moreauYosida φ τ x = ⨅ y, φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) := by
  simp only [moreauYosida_def, ne_eq, edist_ne_top, not_false_eq_true, iInf_pos]

/-- On a pseudometric space, the resolvent `J_τ x` is the set of global minimizers of the
penalized energy `y ↦ φ y + d(x, y)² / (2τ)`. -/
theorem mem_moreauYosidaResolvent_iff_isMinOn :
    y ∈ moreauYosidaResolvent φ τ x ↔
      IsMinOn (fun z ↦ φ z + (edist x z ^ 2 / (2 * τ) : ℝ≥0∞)) univ y := by
  simp only [mem_moreauYosidaResolvent_iff, ne_eq, edist_ne_top, not_false_eq_true,
    forall_const, true_and, isMinOn_univ_iff]

/-- On a pseudometric space with a time step `τ > 0`, a resolvent step `y ∈ J_τ x` minimizes the
penalized energy `z ↦ φ z + d(x, z)² / (2τ)`, written with the real penalty. -/
theorem apply_add_le_apply_add_of_mem_moreauYosidaResolvent (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ τ x) (z : X) :
    φ y + ((dist x y ^ 2 / (2 * τ) : ℝ) : EReal) ≤
      φ z + ((dist x z ^ 2 / (2 * τ) : ℝ) : EReal) := by
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hy
  simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hτ] using hy z

/-- One-step energy comparison in real numbers for a resolvent step `y ∈ J_τ x` (`τ > 0`) with
`φ y ≠ ⊥` against any point `v` with finite real energy (`φ v ≠ ⊥` and `φ v ≠ ⊤`). -/
theorem toReal_apply_add_le_of_mem_moreauYosidaResolvent (hτ : 0 < τ) (hy_bot : φ y ≠ ⊥)
    {v : X} (hv_bot : φ v ≠ ⊥) (hy : y ∈ moreauYosidaResolvent φ τ x) (hv : φ v ≠ ⊤) :
    (φ y).toReal + dist x y ^ 2 / (2 * τ) ≤ (φ v).toReal + dist x v ^ 2 / (2 * τ) := by
  simpa only [dist_edist] using add_toReal_sq_div_le_of_mem_moreauYosidaResolvent hτ hy
    (edist_ne_top x v) (apply_eq_toReal_of_mem_moreauYosidaResolvent hτ hy_bot hy
      (edist_ne_top x v) hv) (EReal.coe_toReal hv hv_bot).symm

/-- One-step distance comparison for a resolvent step `y ∈ J_τ x` (`τ > 0`) against any point `v`
with `φ v ≠ ⊤`, under a coercive reference step `φ_{τ₀}(x₁) = A₀` with `4 * τ ≤ τ₀`. -/
theorem dist_sq_le_of_mem_moreauYosidaResolvent {τ₀ : ℝ≥0} (hτ : 0 < τ) (h4 : 4 * τ ≤ τ₀)
    {x₁ : X} {A₀ : ℝ} (hA₀ : moreauYosida φ τ₀ x₁ = A₀) {v : X}
    (hy : y ∈ moreauYosidaResolvent φ τ x) (hv : φ v ≠ ⊤) :
    dist x y ^ 2 ≤ 4 * τ * ((φ v).toReal - A₀ + dist x₁ x ^ 2 / τ₀) + 2 * dist x v ^ 2 := by
  have hτ₀ : 0 < τ₀ := (mul_pos four_pos hτ).trans_le h4
  have hbot : ∀ z, φ z ≠ ⊥ := fun z ↦
    apply_ne_bot_of_moreauYosida_ne_bot (edist_ne_top x₁ z) (hA₀ ▸ EReal.coe_ne_bot A₀)
  have hy_eq := apply_eq_toReal_of_mem_moreauYosidaResolvent hτ (hbot y) hy (edist_ne_top x v) hv
  have hmin := toReal_apply_add_le_of_mem_moreauYosidaResolvent hτ (hbot y) (hbot v) hy hv
  have hlow := (moreauYosida_le φ τ₀ (edist_ne_top x₁ y)).trans_eq
    (congr_arg (φ y + ·) (coe_edist_sq_div_eq_coe_dist_sq_div hτ₀ x₁ y))
  rw [hA₀, hy_eq] at hlow; norm_cast at hlow; push_cast at hlow
  have htri : dist x₁ y ^ 2 ≤ 2 * dist x₁ x ^ 2 + 2 * dist x y ^ 2 := by
    nlinarith [dist_triangle x₁ x y, dist_nonneg (x := x₁) (y := y),
      sq_nonneg (dist x₁ x - dist x y)]
  have hsplit : (2 * dist x₁ x ^ 2 + 2 * dist x y ^ 2) / (2 * (τ₀ : ℝ)) =
      dist x₁ x ^ 2 / τ₀ + dist x y ^ 2 / τ₀ := by ring
  have hlow' : A₀ - dist x₁ x ^ 2 / τ₀ ≤ (φ y).toReal + dist x y ^ 2 / τ₀ := by
    linarith [div_le_div_of_nonneg_right htri (by positivity : (0 : ℝ) ≤ 2 * τ₀)]
  have hinv_eq : (2 * (τ : ℝ))⁻¹ = 2 * (4 * (τ : ℝ))⁻¹ := by ring
  have hinv : (4 * (τ : ℝ))⁻¹ ≤ (2 * (τ : ℝ))⁻¹ - (τ₀ : ℝ)⁻¹ := by
    linarith [inv_anti₀ (by positivity : (0 : ℝ) < 4 * τ) (by exact_mod_cast h4 : (4 : ℝ) * τ ≤ τ₀)]
  have hres : dist x y ^ 2 / (4 * τ) ≤
      (φ v).toReal - A₀ + dist x₁ x ^ 2 / τ₀ + dist x v ^ 2 / (2 * τ) := by
    have := mul_le_mul_of_nonneg_left hinv (sq_nonneg (dist x y))
    rw [← div_eq_mul_inv, mul_sub, ← div_eq_mul_inv, ← div_eq_mul_inv] at this; linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * τ)] at hres
  have hne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
  have hmul_eq : dist x v ^ 2 / (2 * (τ : ℝ)) * (4 * τ) = 2 * dist x v ^ 2 := by field_simp; ring
  linarith

end PseudoMetricSpace

section EMetricSpace

variable {X : Type*} [EMetricSpace X] {φ : X → EReal} {τ : ℝ≥0} {x y : X}

/-- **Slope estimate for resolvent steps.** If `y ∈ J_τ x` is a resolvent step with time step
`τ > 0`, then the descending slope of `φ` at `y` is at most `d(x, y) / τ`. -/
theorem descendingSlope_le_of_mem_moreauYosidaResolvent (hτ : 0 < τ)
    (hy : y ∈ moreauYosidaResolvent φ τ x) :
    descendingSlope φ y ≤ edist x y / τ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ descendingSlope_le_of_eventually_le ?_
  have hδ : (0 : ℝ≥0∞) < 2 * τ * ε := by simp [hτ, hε]
  filter_upwards [nhdsWithin_le_nhds (Metric.eball_mem_nhds y hδ)] with z hz
  rw [Metric.mem_eball, edist_comm] at hz
  refine (toENNReal_sub_le_of_mem_moreauYosidaResolvent hτ hy).trans ?_
  gcongr
  exact ENNReal.div_le_of_le_mul (hz.le.trans_eq (mul_comm _ _))

end EMetricSpace

section InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : ℝ≥0}

/-- The objective `φ y + d(x, y)² / (2τ)` for `φ = ‖·‖² / 2`, as a real number, with the square
completed: its minimum value `‖x‖² / (2 (1 + τ))` plus `(1 + τ) / (2τ)` times the squared
distance from `y` to the minimizer `x / (1 + τ)`. This is
`TauCeti.norm_sq_div_two_add_norm_sub_sq_div` with the penalty read in `EReal`. -/
theorem half_norm_sq_add_edist_sq_div (hτ : 0 < τ) (x y : E) :
    ((‖y‖ ^ 2 / 2 : ℝ) : EReal) + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) =
      ((‖x‖ ^ 2 / (2 * (1 + τ)) + (1 + τ) / (2 * τ) * ‖y - (1 + (τ : ℝ))⁻¹ • x‖ ^ 2 : ℝ) :
        EReal) := by
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, ← EReal.coe_add, dist_eq_norm,
    norm_sq_div_two_add_norm_sub_sq_div (NNReal.coe_pos.2 hτ).ne' (by positivity)]

/-- On a seminormed real inner product space, the Moreau–Yosida approximation of the energy
`‖·‖² / 2` with time step `τ` is `‖x‖² / (2 (1 + τ))`. -/
@[simp]
theorem moreauYosida_half_norm_sq (τ : ℝ≥0) (x : E) :
    moreauYosida (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ x =
      ((‖x‖ ^ 2 / (2 * (1 + τ)) : ℝ) : EReal) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · -- With `τ = 0` the penalty is `⊤` away from `x`, and `0` at points at distance `0`.
    apply le_antisymm
    · simpa using moreauYosida_le (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) 0 (x := x) (y := x)
        (edist_ne_top _ _)
    · refine le_moreauYosida_iff.2 fun y _ ↦ ?_
      by_cases hxy : edist x y = 0
      · have : ‖x‖ = ‖y‖ := ((EMetric.inseparable_iff.2 hxy).map continuous_norm).eq
        simp [hxy, this]
      · rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hxy),
          EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  have hτ : 0 < τ := pos_iff_ne_zero.2 hτ
  apply le_antisymm
  · have h := moreauYosida_le (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ
      (x := x) (y := (1 + (τ : ℝ))⁻¹ • x) (edist_ne_top _ _)
    rw [half_norm_sq_add_edist_sq_div hτ] at h
    simpa using h
  · refine le_moreauYosida_iff.2 fun y _ ↦ ?_
    rw [half_norm_sq_add_edist_sq_div hτ, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (by positivity)

end InnerProductSpace

section NormedInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : ℝ≥0}

/-- On a real inner product space, the resolvent of the energy `‖·‖² / 2` with time step `τ`
is the single point `x / (1 + τ)`. -/
@[simp]
theorem moreauYosidaResolvent_half_norm_sq (τ : ℝ≥0) (x : E) :
    moreauYosidaResolvent (fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) τ x = {(1 + (τ : ℝ))⁻¹ • x} := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · -- With `τ = 0` the penalty is `⊤` away from `x`, so the resolvent is `{x}`.
    ext y
    rw [mem_moreauYosidaResolvent_iff_eq_moreauYosida, moreauYosida_half_norm_sq]
    by_cases hxy : y = x
    · simp [hxy]
    · have h0 : edist x y ≠ 0 := by simpa [eq_comm] using hxy
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 h0), EReal.coe_ennreal_top,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp [hxy]
  have hτ : 0 < τ := pos_iff_ne_zero.2 hτ
  have hk : 0 < (1 + (τ : ℝ)) / (2 * τ) := by have := NNReal.coe_pos.2 hτ; positivity
  ext y
  rw [mem_moreauYosidaResolvent_iff_eq_moreauYosida, moreauYosida_half_norm_sq,
    half_norm_sq_add_edist_sq_div hτ]
  simp only [ne_eq, edist_ne_top, not_false_eq_true, true_and, EReal.coe_eq_coe_iff,
    mem_singleton_iff]
  simp [hk.ne', sub_eq_zero]

end NormedInnerProductSpace

end TauCeti
