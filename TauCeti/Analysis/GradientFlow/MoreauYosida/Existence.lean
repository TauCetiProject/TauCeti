/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Sequences
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.EMetricSpace.Bounded

/-!
# Existence of resolvent steps and of minimizing movement sequences

For an energy `φ : X → EReal` on an extended metric space and a time step `τ > 0`, a point of the
resolvent `J_τ x` minimizes `y ↦ φ y + d(x, y)² / (2τ)`. This file proves, by the direct method of
the calculus of variations, that such a minimizer exists under the hypotheses of
Ambrosio–Gigli–Savaré, and hence that the minimizing movement scheme can be run from every point
of the relevant finite-distance component.

The hypotheses use an auxiliary notion of convergence on `X`, which need not be that of the
metric. In applications it is weaker: the weak topology of a Hilbert space, or the narrow topology
on the Wasserstein space `P₂(X)`, whose bounded sets are not relatively compact for the metric.
Following Ambrosio–Gigli–Savaré, Assumption 2.1, with `y_n ⇀ y` denoting this convergence, the
hypotheses are:

* the distance is sequentially lower semicontinuous: if `y_n ⇀ y`, then
  `d(x, y) ≤ liminf d(x, y_n)` (only the point `x` of the resolvent step is needed);
* the energy is sequentially lower semicontinuous on bounded sets: if `y_n ⇀ y` and `(y_n)` has
  finite diameter, then `φ y ≤ liminf φ (y_n)`;
* bounded sublevels are relatively sequentially compact: a sequence of finite diameter along
  which `φ` is bounded above by a real number has a subsequence with `y_{n_k} ⇀ y` for some `y`;
* coercivity: `φ_{τ₀}(x₀) > -∞` for some time step `τ₀` and point `x₀`, where `φ_τ` is the
  Moreau–Yosida approximation.

Coercivity at `(τ₀, x₀)` propagates to every smaller time step and every point at finite distance
from `x₀` (`TauCeti.moreauYosida_ne_bot_of_lt`), through the quantitative bound
`φ_{τ₀}(x₀) ≤ φ_τ(x) + d(x, x₀)² / (2 (τ₀ - τ))` for `τ < τ₀`. Together with the other hypotheses
it makes a minimizing sequence for `φ_τ(x)` bounded and contained in a sublevel of `φ`, so that a
limit of a subsequence is a resolvent step.

## Main results

* `TauCeti.moreauYosida_le_moreauYosida_add`: the bound
  `φ_{τ₀}(x₀) ≤ φ_τ(x) + d(x, x₀)² / (2 (τ₀ - τ))` for `τ < τ₀` and `d(x, x₀) < ∞`, and
* `TauCeti.moreauYosida_ne_bot_of_lt`,
  `TauCeti.moreauYosida_ne_bot_of_forall_one_add_mul_pos`, and
  `TauCeti.moreauYosida_and_apply_eq_toReal`: propagation of coercivity to smaller
  time steps, across `1 + m τ > 0`, and finiteness of `φ_{τ'}(x)` and `φ x` at points at finite
  distance from `x₀`.
* `TauCeti.le_liminf_apply_add_edist_sq_div`: the penalized energy `φ + d(x, ·)² / (2τ)` is
  lower semicontinuous along any convergence for which `φ` and `d(x, ·)` are.
* `TauCeti.moreauYosidaResolvent_nonempty`: under the hypotheses above, the resolvent `J_τ x` is
  nonempty for every `τ < τ₀` and every `x` at finite distance from `x₀`.
* `TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous`: in a proper metric space, the
  resolvent of a lower semicontinuous coercive energy is nonempty, the auxiliary convergence being
  that of the metric.
* `TauCeti.exists_forall_mem_moreauYosidaResolvent`: under the same hypotheses, every point at
  finite distance from `x₀` starts a minimizing movement sequence, in which each term is a
  resolvent step from the previous one.
* `TauCeti.tendsto_moreauYosidaResolvent_and_mul_apply_of_mem_closure`: when `φ_{τ₀}(x₁) ≠ ⊥` for
  a positive reference step `τ₀ > 0`, base points converge to `x₀ ∈ closure {x | φ x ≠ ⊤}`,
  approximating steps `τ j` are eventually positive with `τ j → 0`, and eventually
  `y j ∈ J_{τ j} (x j)`, the resolvent steps `y j` converge to `x₀`, enjoy a uniform lower bound
  `(A : EReal) ≤ φ_{τ₀ / 2}(y j)` (and `φ (y j) ≠ ⊤`) eventually along the filter, and satisfy
  `τ j * ((φ (y j)).toReal - A) → 0`.

## Implementation notes

The auxiliary convergence is a map `l : X → Filter X`, with `y_n ⇀ y` meaning
`Tendsto (fun n ↦ y_n) atTop (l y)`. For a topology `σ` on `X` one takes `l = @nhds X σ`, and
for a topology induced by a map `f : X → Y`, such as the narrow topology on `P₂(X)` pulled back
from probability measures, `l y = comap f (𝓝 (f y))`. No property of `l` is used. Taking a map
rather than a second `TopologicalSpace X` instance keeps it from competing with the topology of
the metric.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, Chapter 2, Section 2.1 (Assumption 2.1) and
  Section 2.2 (Lemma 2.2.1 and Corollary 2.2.2).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section EDist

variable {X : Type*} [EDist X] {φ : X → EReal} {τ : ℝ≥0} {x : X}

/-- **Lower semicontinuity of the penalized energy.** If `φ y ≤ liminf φ (w n)` and
`d(x, y) ≤ liminf d(x, w n)`, then the penalized energy `φ + d(x, ·)² / (2τ)` satisfies the same
inequality, including at `τ = 0` with extended nonnegative division. -/
theorem le_liminf_apply_add_edist_sq_div {ι : Type*} {f : Filter ι} {w : ι → X}
    {y : X} (hd : edist x y ≤ liminf (fun n ↦ edist x (w n)) f)
    (hφ : φ y ≤ liminf (fun n ↦ φ (w n)) f) :
    φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞) ≤
      liminf (fun n ↦ φ (w n) + (edist x (w n) ^ 2 / (2 * τ) : ℝ≥0∞)) f := by
  rcases f.eq_or_neBot with rfl | _
  · simp
  have hsq : edist x y ^ 2 ≤ liminf (fun n ↦ edist x (w n) ^ 2) f := by
    calc edist x y ^ 2 ≤ (liminf (fun n ↦ edist x (w n)) f) ^ 2 := by gcongr
      _ ≤ liminf (fun n ↦ edist x (w n) ^ 2) f := by
        simpa only [sq, Pi.mul_def] using
          (ENNReal.le_liminf_mul (f := f) (u := fun n ↦ edist x (w n)) (v := fun n ↦ edist x (w n)))
  have hpenalty : edist x y ^ 2 / (2 * τ) ≤
      liminf (fun n ↦ edist x (w n) ^ 2 / (2 * τ)) f := by
    calc edist x y ^ 2 / (2 * τ) ≤
        liminf (fun n ↦ edist x (w n) ^ 2) f / (2 * τ) := by gcongr
      _ ≤ liminf (fun n ↦ edist x (w n) ^ 2 / (2 * τ)) f := by
        simpa only [Pi.mul_def, liminf_const, ← div_eq_mul_inv] using
          (ENNReal.le_liminf_mul (f := f) (u := fun n ↦ edist x (w n) ^ 2)
            (v := fun _ ↦ (2 * (τ : ℝ≥0∞))⁻¹))
  have hcoe : Monotone (fun t : ℝ≥0∞ ↦ (t : EReal)) :=
    fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  calc φ y + (edist x y ^ 2 / (2 * τ) : ℝ≥0∞)
      ≤ liminf (fun n ↦ φ (w n)) f +
        liminf (fun n ↦ ((edist x (w n) ^ 2 / (2 * τ) : ℝ≥0∞) : EReal)) f :=
        add_le_add hφ ((hcoe hpenalty).trans_eq (hcoe.map_liminf_of_continuousAt _
          continuous_coe_ennreal_ereal.continuousAt))
    _ ≤ liminf (fun n ↦ φ (w n) + (edist x (w n) ^ 2 / (2 * τ) : ℝ≥0∞)) f :=
      EReal.le_liminf_add

end EDist

section WeakPseudoEMetricSpace

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X] {τ τ₀ : ℝ≥0}

/-- For time steps `τ < τ₀`, the penalty `d(x₀, z)² / (2τ₀)` is at most
`d(x, z)² / (2τ) + d(x, x₀)² / (2 (τ₀ - τ))`. With `a = d(x, z)`, `b = d(x, x₀)` and `s = τ₀ - τ`,
this is the triangle inequality followed by `(a + b)² / (τ + s) ≤ a² / τ + b² / s`. -/
theorem edist_sq_div_le_add (hττ₀ : τ < τ₀) (x x₀ z : X) :
    edist x₀ z ^ 2 / (2 * τ₀) ≤ edist x z ^ 2 / (2 * τ) + edist x x₀ ^ 2 / (2 * (τ₀ - τ)) := by
  have hs : (τ₀ : ℝ≥0∞) - τ ≠ 0 := (tsub_pos_of_lt (ENNReal.coe_lt_coe.2 hττ₀)).ne'
  have hτ₀ : (τ₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (pos_of_gt hττ₀).ne'
  have hxzx₀ : edist x₀ z ≤ edist x x₀ + edist x z := edist_triangle_left x₀ z x
  -- Infinite distances make the right-hand side infinite.
  rcases eq_or_ne (edist x x₀) ⊤ with hb | hb
  · rw [hb, ENNReal.top_pow two_ne_zero, ENNReal.top_div_of_ne_top (by finiteness), add_top]
    exact le_top
  rcases eq_or_ne (edist x z) ⊤ with ha | ha
  · rw [ha, ENNReal.top_pow two_ne_zero, ENNReal.top_div_of_ne_top (by finiteness), top_add]
    exact le_top
  -- With `τ = 0`, the right-hand side is infinite unless `d(x, z) = 0`, and then `z` is as far
  -- from `x₀` as `x` is.
  rcases eq_or_ne τ 0 with rfl | hτ
  · rcases eq_or_ne (edist x z) 0 with ha₀ | ha₀
    · rw [ha₀, add_zero] at hxzx₀
      rw [ha₀, ENNReal.coe_zero, tsub_zero, zero_pow two_ne_zero, ENNReal.zero_div, zero_add]
      gcongr
    · rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 ha₀), top_add]
      exact le_top
  have hτ' : (τ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hτ
  have hxz : edist x₀ z ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hb, ha⟩) hxzx₀
  have h₁ : edist x z ^ 2 / (2 * τ) ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by simp [hτ'])
  have h₂ : edist x x₀ ^ 2 / (2 * (τ₀ - τ)) ≠ ⊤ :=
    ENNReal.div_ne_top (by finiteness) (by simp [hs])
  rw [← ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by simp [hτ₀]))
    (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩), ENNReal.toReal_add h₁ h₂]
  have hc := ENNReal.toReal_le_add hxzx₀ hb ha
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.coe_toReal, ENNReal.toReal_sub_of_le (ENNReal.coe_le_coe.2 hττ₀.le)
      ENNReal.coe_ne_top]
  have hsr : (0 : ℝ) < τ₀ - τ := sub_pos.2 (NNReal.coe_lt_coe.2 hττ₀)
  calc (edist x₀ z).toReal ^ 2 / (2 * τ₀)
      ≤ ((edist x x₀).toReal + (edist x z).toReal) ^ 2 / (2 * τ₀) := by gcongr
    _ ≤ (edist x z).toReal ^ 2 / (2 * τ) + (edist x x₀).toReal ^ 2 / (2 * (τ₀ - τ)) := by
      have := Finset.sq_sum_div_le_sum_sq_div Finset.univ
        ![(edist x x₀).toReal, (edist x z).toReal] (g := ![2 * ((τ₀ : ℝ) - τ), 2 * τ])
        (by simp only [Finset.mem_univ, Fin.forall_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, forall_const]; constructor <;> positivity)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      have hsum : (2 : ℝ) * τ₀ = 2 * (τ₀ - τ) + 2 * τ := by ring
      rwa [hsum, add_comm (_ ^ 2 / (2 * (τ : ℝ)))]

end WeakPseudoEMetricSpace

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X] {φ : X → EReal} {τ τ' τ₀ : ℝ≥0} {x x₀ : X}

/-- **Propagation of coercivity**, quantitatively (Ambrosio–Gigli–Savaré, Lemma 2.2.1). For time
steps `τ < τ₀` and a point `x` at finite distance from `x₀`,
`φ_{τ₀}(x₀) ≤ φ_τ(x) + d(x, x₀)² / (2 (τ₀ - τ))`. -/
theorem moreauYosida_le_moreauYosida_add (hττ₀ : τ < τ₀) (hx : edist x x₀ ≠ ⊤) :
    moreauYosida φ τ₀ x₀ ≤
      moreauYosida φ τ x + (edist x x₀ ^ 2 / (2 * (τ₀ - τ)) : ℝ≥0∞) := by
  have hQ : edist x x₀ ^ 2 / (2 * (τ₀ - τ)) ≠ ⊤ :=
    ENNReal.div_ne_top (by finiteness)
      (by simp [(tsub_pos_of_lt (ENNReal.coe_lt_coe.2 hττ₀)).ne'])
  rw [← EReal.coe_ennreal_toReal hQ, ← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _)), le_moreauYosida_iff]
  intro z hz
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    EReal.coe_ennreal_toReal hQ, add_assoc, ← EReal.coe_ennreal_add]
  have hx₀z : edist x₀ z ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hz⟩)
    (edist_triangle_left x₀ z x)
  exact (moreauYosida_le φ τ₀ hx₀z).trans (add_le_add le_rfl
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (edist_sq_div_le_add hττ₀ x x₀ z)))

/-- **Propagation of coercivity.** If `φ_{τ₀}(x₀) > -∞`, then `φ_τ(x) > -∞` for every time step
`τ < τ₀` and every point `x` at finite distance from `x₀`. -/
theorem moreauYosida_ne_bot_of_lt (hττ₀ : τ < τ₀) (hx : edist x x₀ ≠ ⊤)
    (h₀ : moreauYosida φ τ₀ x₀ ≠ ⊥) : moreauYosida φ τ x ≠ ⊥ := by
  intro h
  have := moreauYosida_le_moreauYosida_add (φ := φ) hττ₀ hx
  rw [h, EReal.bot_add, le_bot_iff] at this
  exact h₀ this

/-- For `τ' < τ₀`, if `φ_{τ₀}(x₀) ≠ ⊥`, `φ x ≠ ⊤`, and `d(x, x₀) < ∞`, then both `φ_{τ'}(x)` and
`φ x` are real numbers. -/
theorem moreauYosida_and_apply_eq_toReal (hτ'τ₀ : τ' < τ₀) (hx : edist x x₀ ≠ ⊤)
    (h₀ : moreauYosida φ τ₀ x₀ ≠ ⊥) (hxtop : φ x ≠ ⊤) :
    moreauYosida φ τ' x = ((moreauYosida φ τ' x).toReal : EReal) ∧
      φ x = ((φ x).toReal : EReal) :=
  ⟨(EReal.coe_toReal (ne_top_of_le_ne_top hxtop (moreauYosida_le_self φ τ' x))
      (moreauYosida_ne_bot_of_lt hτ'τ₀ hx h₀)).symm,
    (EReal.coe_toReal hxtop (apply_ne_bot_of_moreauYosida_ne_bot (edist_comm x x₀ ▸ hx) h₀)).symm⟩

/-- **Propagation of coercivity across `1 + m τ > 0`.** If `φ_σ(x₀) ≠ ⊥` holds for every time step
`σ > 0` satisfying `1 + m σ > 0`, then `φ_τ(x) ≠ ⊥` holds for every time step `τ ≥ 0` with
`1 + m τ > 0` and every point `x` at finite extended distance from `x₀`. -/
theorem moreauYosida_ne_bot_of_forall_one_add_mul_pos {m : ℝ}
    (hmτ : 0 < 1 + m * τ) (hx : edist x x₀ ≠ ⊤)
    (h : ∀ {σ : ℝ≥0}, 0 < σ → 0 < 1 + m * σ → moreauYosida φ σ x₀ ≠ ⊥) :
    moreauYosida φ τ x ≠ ⊥ := by
  have hτ₀ : ∃ τ₀ : ℝ≥0, τ < τ₀ ∧ 0 < 1 + m * τ₀ := by
    rcases le_or_gt 0 m with hm | hm
    · refine ⟨τ + 1, lt_add_one τ, ?_⟩
      push_cast
      nlinarith
    · have hm_pos : 0 < -m := neg_pos.2 hm
      have hτ_lt : (τ : ℝ) < (-m)⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ hm_pos]
        linarith
      set r : ℝ := ((τ : ℝ) + (-m)⁻¹) / 2
      have hr_pos : 0 ≤ r := by positivity
      refine ⟨r.toNNReal, ?_, ?_⟩
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr_pos]
        dsimp [r]
        linarith
      · rw [Real.coe_toNNReal r hr_pos]
        have hr_lt : r < (-m)⁻¹ := by dsimp [r]; linarith
        have : r * (-m) < 1 := by rw [← lt_div_iff₀ hm_pos, ← inv_eq_one_div]; exact hr_lt
        linarith
  obtain ⟨τ₀, hττ₀, hmτ₀⟩ := hτ₀
  exact moreauYosida_ne_bot_of_lt hττ₀ hx (h (zero_le.trans_lt hττ₀) hmτ₀)

/-- **Propagation of coercivity**, real form. If `φ_{τ₀}(x₀) = m` is a real number, `τ < τ₀`,
and `x` lies within the real distance `D` of `x₀`, then `m - D² / (2 (τ₀ - τ)) ≤ φ_τ(x)`. -/
theorem coe_sub_div_le_moreauYosida {m D : ℝ} (hττ₀ : τ < τ₀) (hm : moreauYosida φ τ₀ x₀ = m)
    (hD : 0 ≤ D) (hxD : edist x x₀ ≤ ENNReal.ofReal D) :
    ((m - D ^ 2 / (2 * (τ₀ - τ)) : ℝ) : EReal) ≤ moreauYosida φ τ x := by
  have hx : edist x x₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxD
  have hQ : edist x x₀ ^ 2 / (2 * ((τ₀ : ℝ≥0∞) - τ)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top hx)
      (by simp [(tsub_pos_of_lt (ENNReal.coe_lt_coe.2 hττ₀)).ne'])
  have hτ₀τ : (0 : ℝ) < τ₀ - τ := sub_pos.2 (NNReal.coe_lt_coe.2 hττ₀)
  have hQD : (edist x x₀ ^ 2 / (2 * ((τ₀ : ℝ≥0∞) - τ))).toReal ≤ D ^ 2 / (2 * (τ₀ - τ)) := by
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_sub_of_le (ENNReal.coe_le_coe.2 hττ₀.le) ENNReal.coe_ne_top,
      ENNReal.coe_toReal]
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal hD hxD
  have hcoer := moreauYosida_le_moreauYosida_add (φ := φ) hττ₀ hx
  rw [hm, ← EReal.coe_ennreal_toReal hQ] at hcoer
  rw [EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))]
  exact hcoer.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hQD))

/-- A point `v` at finite distance from `x` whose penalized energy with time step `τ` is at most
`B` lies at distance `d` from `x` with `d² (τ' - τ) ≤ (B - A) 2ττ'`, where `A = φ_{τ'}(x)` for a
larger time step `τ'`: subtract `A ≤ φ v + d² / (2τ')` from `φ v + d² / (2τ) ≤ B`. -/
private theorem toReal_edist_sq_mul_le (hττ' : τ < τ') {A B : ℝ}
    (hA : moreauYosida φ τ' x = A) {v : X} (hv : edist x v ≠ ⊤)
    (hB : φ v + (edist x v ^ 2 / (2 * τ) : ℝ≥0∞) ≤ B) :
    (edist x v).toReal ^ 2 * (τ' - τ) ≤ (B - A) * (2 * τ * τ') := by
  have hτ' : 0 < τ' := zero_le.trans_lt hττ'
  have hP' : edist x v ^ 2 / (2 * τ') ≠ ⊤ :=
    ENNReal.div_ne_top (by finiteness) (by simp [hτ'.ne'])
  have htop : φ v ≠ ⊤ := by
    rintro h
    rw [h, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), top_le_iff] at hB
    exact EReal.coe_ne_top _ hB
  have hbot : φ v ≠ ⊥ := apply_ne_bot_of_moreauYosida_ne_bot hv (hA ▸ EReal.coe_ne_bot A)
  have hA' := hA ▸ moreauYosida_le φ τ' hv
  obtain ⟨a, ha⟩ : ∃ a : ℝ, φ v = a := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  -- With `τ = 0` the penalty is `⊤` away from `x`, so `v` is at distance `0` from `x`.
  rcases eq_or_ne τ 0 with rfl | hτ
  · have hv0 : edist x v = 0 := by
      by_contra h0
      rw [ha, ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 h0),
        EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hB
      exact EReal.coe_ne_top _ hB
    simp [hv0]
  have hτ : 0 < τ := pos_iff_ne_zero.2 hτ
  have hP : edist x v ^ 2 / (2 * τ) ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by simp [hτ.ne'])
  rw [ha, ← EReal.coe_ennreal_toReal hP, ← EReal.coe_add, EReal.coe_le_coe_iff] at hB
  rw [ha, EReal.coe_le_coe_add_coe_ennreal_iff hP'] at hA'
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.coe_toReal] at hB hA'
  have hττ'r : (τ : ℝ) < τ' := NNReal.coe_lt_coe.2 hττ'
  have key : (edist x v).toReal ^ 2 * (τ' - τ) / (2 * τ * τ') ≤ B - A := by
    have : (edist x v).toReal ^ 2 * (τ' - τ) / (2 * τ * τ') =
        (edist x v).toReal ^ 2 / (2 * τ) - (edist x v).toReal ^ 2 / (2 * τ') := by
      field_simp
    linarith
  rwa [div_le_iff₀ (by positivity)] at key

/-- **Existence of resolvent steps** (Ambrosio–Gigli–Savaré, Corollary 2.2.2). Let `l y` be the
filter of an auxiliary convergence `y_n ⇀ y` on `X`, possibly weaker than that of the metric (for
instance `l = @nhds X σ` for a topology `σ`), such that

* `y ↦ d(x, y)` is sequentially lower semicontinuous for `⇀`;
* `φ` is sequentially lower semicontinuous for `⇀` along sequences of finite diameter;
* every sequence of finite diameter along which `φ` is bounded above by a real number has a
  `⇀`-convergent subsequence;

and let `φ` be coercive: `φ_{τ₀}(x₀) > -∞`. Then for every time step `τ < τ₀` and every
point `x` at finite distance from `x₀`, the resolvent `J_τ x` is nonempty. -/
theorem moreauYosidaResolvent_nonempty {l : X → Filter X}
    (hd : ∀ ⦃v : ℕ → X⦄ ⦃y : X⦄, Tendsto v atTop (l y) →
      edist x y ≤ liminf (fun n ↦ edist x (v n)) atTop)
    (hφ : ∀ ⦃v : ℕ → X⦄ ⦃y : X⦄, Metric.ediam (range v) ≠ ⊤ → Tendsto v atTop (l y) →
      φ y ≤ liminf (fun n ↦ φ (v n)) atTop)
    (hcpt : ∀ (c : ℝ) ⦃v : ℕ → X⦄, Metric.ediam (range v) ≠ ⊤ → (∀ n, φ (v n) ≤ c) →
      ∃ y, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (v ∘ ψ) atTop (l y))
    (hττ₀ : τ < τ₀) (hx : edist x x₀ ≠ ⊤) (h₀ : moreauYosida φ τ₀ x₀ ≠ ⊥) :
    (moreauYosidaResolvent φ τ x).Nonempty := by
  -- If `φ_τ(x) = ⊤`, every point at finite distance from `x` is a minimizer, `x` itself included.
  rcases eq_or_ne (moreauYosida φ τ x) ⊤ with htop | htop
  · exact ⟨x, self_mem_moreauYosidaResolvent_of_eq_top htop⟩
  -- Coercivity at an intermediate time step `τ < τ' < τ₀` makes `φ_{τ'}(x)` and `φ_τ(x)` real.
  obtain ⟨τ', hττ', hτ'τ₀⟩ := exists_between hττ₀
  have hmono := antitone_moreauYosida φ x hττ'.le
  have hbot' := moreauYosida_ne_bot_of_lt hτ'τ₀ hx h₀
  obtain ⟨M, hM⟩ : ∃ M : ℝ, moreauYosida φ τ x = M :=
    ⟨_, (EReal.coe_toReal htop fun h ↦ hbot' (le_bot_iff.1 (h ▸ hmono))).symm⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, moreauYosida φ τ' x = A :=
    ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top htop hmono) hbot').symm⟩
  -- A minimizing sequence `v`, with penalized energies below `M + 1 / (n + 1)`.
  have hseq : ∀ n : ℕ, ∃ v, edist x v ≠ ⊤ ∧
      φ v + (edist x v ^ 2 / (2 * τ) : ℝ≥0∞) < ((M + 1 / (n + 1) : ℝ) : EReal) := fun n ↦ by
    have hlt : moreauYosida φ τ x < ((M + 1 / (n + 1) : ℝ) : EReal) := by
      rw [hM, EReal.coe_lt_coe_iff]
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]
    simpa only [moreauYosida_def, iInf_lt_iff, exists_prop] using hlt
  choose v hvx hv using hseq
  have hle : ∀ n, φ (v n) + (edist x (v n) ^ 2 / (2 * τ) : ℝ≥0∞) ≤ ((M + 1 : ℝ) : EReal) :=
    fun n ↦ (hv n).le.trans <| EReal.coe_le_coe_iff.2 <| add_le_add le_rfl <|
      (div_le_one n.cast_add_one_pos).2 (by linarith [n.cast_nonneg (α := ℝ)])
  -- The minimizing sequence is bounded and lies in a sublevel of `φ`.
  set C : ℝ := (M + 1 - A) * (2 * τ * τ') / (τ' - τ)
  have hR : ∀ n, edist x (v n) ≤ ENNReal.ofReal √C := fun n ↦ by
    rw [ENNReal.le_ofReal_iff_toReal_le (hvx n) (Real.sqrt_nonneg _)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [le_div_iff₀ (sub_pos.2 (NNReal.coe_lt_coe.2 hττ'))]
    exact toReal_edist_sq_mul_le hττ' hA (hvx n) (hle n)
  have hdiam : Metric.ediam (range v) ≠ ⊤ :=
    ediam_range_ne_top_of_edist_le ENNReal.ofReal_ne_top hR
  obtain ⟨y, ψ, hψ, hy⟩ := hcpt (M + 1) hdiam fun n ↦
    (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans (hle n)
  -- The limit `y` is at finite distance from `x`.
  have hyx : edist x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
    (hd hy).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hR (ψ k)))
  -- The penalized energies along the subsequence tend to `M`, so the limit `y` attains `M`.
  have hlim : Tendsto (fun k ↦ ((M + 1 / ((ψ k : ℕ) + 1) : ℝ) : EReal)) atTop (𝓝 (M : EReal)) :=
    EReal.tendsto_coe.2 (by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).const_add M)
  refine ⟨y, mem_moreauYosidaResolvent_iff_eq_moreauYosida.2
    ⟨hyx, le_antisymm ?_ (moreauYosida_le φ τ hyx)⟩⟩
  rw [hM, ← hlim.liminf_eq]
  exact (le_liminf_apply_add_edist_sq_div (hd hy)
    (hφ (ne_top_of_le_ne_top hdiam (Metric.ediam_mono (range_comp_subset_range ψ v))) hy)).trans
    (liminf_le_liminf (Eventually.of_forall fun k ↦ (hv (ψ k)).le))

/-- **Existence of minimizing movement sequences** (Ambrosio–Gigli–Savaré, Corollary 2.2.2).
Under the hypotheses of `TauCeti.moreauYosidaResolvent_nonempty`, with the lower semicontinuity
of the distance now required from every base point, every point `x` at finite distance from `x₀`
starts a sequence `u` with `u 0 = x` in which each `u (n + 1)` is a resolvent step from `u n`. -/
theorem exists_forall_mem_moreauYosidaResolvent {l : X → Filter X}
    (hd : ∀ (z : X) ⦃v : ℕ → X⦄ ⦃y : X⦄, Tendsto v atTop (l y) →
      edist z y ≤ liminf (fun n ↦ edist z (v n)) atTop)
    (hφ : ∀ ⦃v : ℕ → X⦄ ⦃y : X⦄, Metric.ediam (range v) ≠ ⊤ → Tendsto v atTop (l y) →
      φ y ≤ liminf (fun n ↦ φ (v n)) atTop)
    (hcpt : ∀ (c : ℝ) ⦃v : ℕ → X⦄, Metric.ediam (range v) ≠ ⊤ → (∀ n, φ (v n) ≤ c) →
      ∃ y, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (v ∘ ψ) atTop (l y))
    (hττ₀ : τ < τ₀) (hx : edist x x₀ ≠ ⊤) (h₀ : moreauYosida φ τ₀ x₀ ≠ ⊥) :
    ∃ u : ℕ → X, u 0 = x ∧ ∀ n, u (n + 1) ∈ moreauYosidaResolvent φ τ (u n) := by
  -- A resolvent step from every point of the finite-distance component of `x₀`.
  have step : ∀ z, ∃ y, edist z x₀ ≠ ⊤ → y ∈ moreauYosidaResolvent φ τ z := fun z ↦ by
    by_cases hz : edist z x₀ = ⊤
    · exact ⟨z, fun h ↦ (h hz).elim⟩
    · obtain ⟨y, hy⟩ := moreauYosidaResolvent_nonempty (hd z) hφ hcpt hττ₀ hz h₀
      exact ⟨y, fun _ ↦ hy⟩
  choose f hf using step
  have hu : ∀ n, edist (f^[n] x) x₀ ≠ ⊤ := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ne_top_of_le_ne_top
        (ENNReal.add_ne_top.2 ⟨edist_ne_top_of_mem_moreauYosidaResolvent (hf _ ih), ih⟩)
        (edist_triangle_left _ _ _)
  exact ⟨fun n ↦ f^[n] x, rfl, fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using hf _ (hu n)⟩

end PseudoEMetricSpace

/-- **Existence of resolvent steps in a proper space.** In a proper metric space, the resolvent
`J_τ x` of a lower semicontinuous energy `φ` with `φ_{τ₀}(x₀) > -∞` is nonempty for every time
step `τ < τ₀`. This is `TauCeti.moreauYosidaResolvent_nonempty` with `l = 𝓝`, the
convergence of the metric, for which bounded sequences have convergent subsequences. -/
theorem moreauYosidaResolvent_nonempty_of_lowerSemicontinuous {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {φ : X → EReal} {τ τ₀ : ℝ≥0} {x x₀ : X} (hφ : LowerSemicontinuous φ)
    (hττ₀ : τ < τ₀) (h₀ : moreauYosida φ τ₀ x₀ ≠ ⊥) :
    (moreauYosidaResolvent φ τ x).Nonempty :=
  moreauYosidaResolvent_nonempty (l := 𝓝)
    (fun _ y hv ↦ (((continuous_const.edist continuous_id).tendsto y).comp hv).liminf_eq.ge)
    (fun _ y _ hv ↦ (hφ.le_liminf y).trans hv.liminf_le_liminf_comp)
    (fun _ _ hv _ ↦
      let ⟨a, _, ψ, hψ, h⟩ := tendsto_subseq_of_bounded (Metric.isBounded_iff_ediam_ne_top.2 hv)
        fun n ↦ mem_range_self n
      ⟨a, ψ, hψ, h⟩)
    hττ₀ (edist_ne_top x x₀) h₀

section SmallStep

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {τ₀ : ℝ≥0} {x₁ x₀ : X}

private lemma tendsto_moreauYosidaResolvent_of_mem_closure (hτ₀ : 0 < τ₀)
    (hA₀ : moreauYosida φ τ₀ x₁ = ((moreauYosida φ τ₀ x₁).toReal : EReal))
    (hx₀ : x₀ ∈ closure {x | φ x ≠ ⊤}) {ι : Type*} {l : Filter ι}
    {τ : ι → ℝ≥0} {x y : ι → X} (hτ : ∀ᶠ j in l, 0 < τ j) (hτ0 : Tendsto τ l (𝓝 0))
    (hx : Tendsto x l (𝓝 x₀)) (hy : ∀ᶠ j in l, y j ∈ moreauYosidaResolvent φ (τ j) (x j)) :
    Tendsto y l (𝓝 x₀) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨v, hv, hv_d⟩ := Metric.mem_closure_iff.1 hx₀ (ε / 6) (by positivity)
  have hτ_ev : ∀ᶠ j in l, 4 * (τ j : ℝ) * ((φ v).toReal -
      (moreauYosida φ τ₀ x₁).toReal + dist x₁ (x j) ^ 2 / τ₀) < (ε / 6) ^ 2 :=
    (((NNReal.tendsto_coe.2 hτ0).const_mul 4).mul ((tendsto_const_nhds.sub tendsto_const_nhds).add
      (((tendsto_const_nhds.dist hx).pow 2).div_const _))).eventually <| by
        simpa using gt_mem_nhds (sq_pos_of_pos (by positivity : 0 < ε / 6))
  have h4_ev : ∀ᶠ j in l, 4 * τ j ≤ τ₀ :=
    (hτ0.const_mul 4).eventually (ge_mem_nhds ((mul_zero (4 : ℝ≥0)).symm ▸ hτ₀))
  filter_upwards [hτ, hy, h4_ev,
    hx.eventually (Metric.ball_mem_nhds x₀ (by positivity : 0 < ε / 6)), hτ_ev] with
    j hjτ hj1 hj4 hj0 hjτ_ev
  have hdv_sq : dist (x j) v ^ 2 < (ε / 3) ^ 2 := pow_lt_pow_left₀
    ((dist_triangle (x j) x₀ v).trans_lt (by linarith [Metric.mem_ball.1 hj0, hv_d]))
    dist_nonneg two_ne_zero
  have hd1 : dist (x j) (y j) < ε / 2 :=
    (pow_lt_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 <|
      (dist_sq_le_of_mem_moreauYosidaResolvent hjτ hj4 hA₀ hj1 hv).trans_lt (by linarith)
  exact (dist_triangle (y j) (x j) x₀).trans_lt <|
    by rw [dist_comm (y j) (x j)]; linarith [Metric.mem_ball.1 hj0]

private lemma tendsto_mul_apply_sub_of_mem_closure (hx₀ : x₀ ∈ closure {x | φ x ≠ ⊤})
    {ι : Type*} {l : Filter ι} {τ : ι → ℝ≥0} {x y : ι → X}
    (hτ : ∀ᶠ j in l, 0 < τ j) (hτ0 : Tendsto τ l (𝓝 0))
    (hx : Tendsto x l (𝓝 x₀)) (hy : ∀ᶠ j in l, y j ∈ moreauYosidaResolvent φ (τ j) (x j))
    {A : ℝ} (hA_ev : ∀ᶠ j in l, (A : EReal) ≤ moreauYosida φ (τ₀ / 2) (y j)) :
    Tendsto (fun j ↦ (τ j : ℝ) * ((φ (y j)).toReal - A)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨v, hv, hv_d⟩ := Metric.mem_closure_iff.1 hx₀ (Real.sqrt (ε / 2) / 2) (by positivity)
  have hτ_ev : ∀ᶠ j in l, (τ j : ℝ) * ((φ v).toReal - A) < ε / 2 :=
    (zero_mul ((φ v).toReal - A) ▸ (NNReal.tendsto_coe.2 hτ0).mul_const _).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 2))
  filter_upwards [hτ, hy, hA_ev,
    hx.eventually (Metric.ball_mem_nhds x₀ (by positivity : 0 < Real.sqrt (ε / 2) / 2)),
    hτ_ev] with j hjτ hj1 hAj hj0 hjτ_ev
  have hmy_bot : moreauYosida φ (τ₀ / 2) (y j) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot A) hAj
  have hy_bot : φ (y j) ≠ ⊥ :=
    ne_bot_of_le_ne_bot hmy_bot (moreauYosida_le_self φ (τ₀ / 2) (y j))
  have hv_bot : φ v ≠ ⊥ :=
    apply_ne_bot_of_moreauYosida_ne_bot (edist_ne_top (y j) v) hmy_bot
  have h0 : A ≤ (φ (y j)).toReal := EReal.coe_le_coe_iff.1 <|
    (hAj.trans (moreauYosida_le_self φ (τ₀ / 2) (y j))).trans_eq
      (apply_eq_toReal_of_mem_moreauYosidaResolvent hjτ hy_bot hj1 (edist_ne_top _ _) hv)
  have hdv : dist (x j) v < Real.sqrt (ε / 2) :=
    (dist_triangle (x j) x₀ v).trans_lt (by linarith [Metric.mem_ball.1 hj0, hv_d])
  have hdv_sq : dist (x j) v ^ 2 < ε / 2 :=
    Real.sq_sqrt (by positivity : 0 ≤ ε / 2) ▸ pow_lt_pow_left₀ hdv dist_nonneg two_ne_zero
  have h1 := toReal_apply_add_le_of_mem_moreauYosidaResolvent hjτ hy_bot hv_bot hj1 hv
  have h1' : (φ (y j)).toReal ≤ (φ v).toReal + dist (x j) v ^ 2 / (2 * τ j) := by
    linarith [(by positivity : 0 ≤ dist (x j) (y j) ^ 2 / (2 * (τ j : ℝ)))]
  have hne : (τ j : ℝ) ≠ 0 := (NNReal.coe_pos.2 hjτ).ne'
  have h2 : (τ j : ℝ) * ((φ (y j)).toReal - A) ≤
      (τ j : ℝ) * ((φ v).toReal - A) + dist (x j) v ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h1' A) (NNReal.coe_nonneg _)).trans_eq
      (by rw [add_sub_right_comm, mul_add]; congr 1; field_simp)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 h0))]
  linarith

/-- When `φ_{τ₀}(x₁) ≠ ⊥` for a positive reference step `τ₀ > 0`, base points
`x j → x₀ ∈ closure {z | φ z ≠ ⊤}`, time steps `τ j` are eventually positive with `τ j → 0`,
and eventually `y j ∈ J_{τ j} (x j)`, the resolvent steps `y j` converge to `x₀`, satisfy an
eventual uniform coercivity lower bound `(A : EReal) ≤ φ_{τ₀ / 2}(y j)` together with
`φ (y j) ≠ ⊤` eventually along `l`, and satisfy `τ j * ((φ (y j)).toReal - A) → 0`. -/
theorem tendsto_moreauYosidaResolvent_and_mul_apply_of_mem_closure (hτ₀ : 0 < τ₀)
    (h₀ : moreauYosida φ τ₀ x₁ ≠ ⊥) (hx₀ : x₀ ∈ closure {x | φ x ≠ ⊤}) {ι : Type*}
    {l : Filter ι} {τ : ι → ℝ≥0} {x y : ι → X} (hτ : ∀ᶠ j in l, 0 < τ j)
    (hτ0 : Tendsto τ l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀))
    (hy : ∀ᶠ j in l, y j ∈ moreauYosidaResolvent φ (τ j) (x j)) :
    ∃ A : ℝ, Tendsto y l (𝓝 x₀) ∧
      (∀ᶠ j in l, (A : EReal) ≤ moreauYosida φ (τ₀ / 2) (y j) ∧ φ (y j) ≠ ⊤) ∧
      Tendsto (fun j ↦ (τ j : ℝ) * ((φ (y j)).toReal - A)) l (𝓝 0) := by
  obtain ⟨w, hw, -⟩ := Metric.mem_closure_iff.1 hx₀ 1 one_pos
  have hA₀ : moreauYosida φ τ₀ x₁ = ((moreauYosida φ τ₀ x₁).toReal : EReal) :=
    (EReal.coe_toReal (moreauYosida_ne_top_of_ne_top hτ₀ (edist_ne_top x₁ w) hw) h₀).symm
  have hy_tend := tendsto_moreauYosidaResolvent_of_mem_closure hτ₀ hA₀ hx₀ hτ hτ0 hx hy
  set A : ℝ := (moreauYosida φ τ₀ x₁).toReal - (dist x₀ x₁ + 1) ^ 2 / (2 * (τ₀ - (τ₀ / 2 : ℝ≥0)))
  have hA_ev : ∀ᶠ j in l, (A : EReal) ≤ moreauYosida φ (τ₀ / 2) (y j) ∧ φ (y j) ≠ ⊤ := by
    filter_upwards [hτ, hy, hy_tend.eventually (Metric.ball_mem_nhds x₀ one_pos)] with
      j hjτ hj1 hj
    refine ⟨coe_sub_div_le_moreauYosida (half_lt_self hτ₀) hA₀ (by positivity) ?_,
      apply_ne_top_of_mem_moreauYosidaResolvent_of_ne_top hjτ hj1 (edist_ne_top _ _) hw⟩
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal
      ((dist_triangle (y j) x₀ x₁).trans (by linarith [Metric.mem_ball.1 hj]))
  exact ⟨A, hy_tend, hA_ev,
    tendsto_mul_apply_sub_of_mem_closure hx₀ hτ hτ0 hx hy (hA_ev.mono fun _ h ↦ h.1)⟩

end SmallStep

end TauCeti
