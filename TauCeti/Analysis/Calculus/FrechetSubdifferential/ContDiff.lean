/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.FrechetSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# `C¹` test functions for Fréchet superdifferentials

On a finite-dimensional real normed space `V`, an element `p` of the Fréchet superdifferential
`D⁺u(x)` is the derivative at `x` of a `C¹` function `φ` on all of `V` that touches `u` from above
at `x` strictly: `φ x = u x` and `u y < φ y` for `y ≠ x` near `x`. Conversely, if `u - φ` has a
local maximum at `x` for a function `φ` differentiable at `x`, then `fderiv ℝ φ x ∈ D⁺u(x)`
(`TauCeti.mem_frechetSuperdifferential_iff_exists_isLocalMax`). No regularity of `u` is assumed.

This is the form of the test-function characterization in which the viscosity predicates of
first-order equations can be tested by `C¹` functions only (Evans, §10.1.2, Lemma;
Crandall–Evans–Lions, Proposition 1.1).

The construction works in coordinates `w : Fin n → ℝ` with the sup norm, where the defect
`G w = u (x + w) - u x - p w` satisfies `G w ≤ ‖w‖ ρ(‖w‖)` for the monotone modulus
`ρ r = sup {G w / ‖w‖ | 0 < ‖w‖ ≤ r}`, which tends to `0` at `0`. Averaging twice,
`ρ₁ r = r⁻¹ ∫_r^{2r} ρ` is continuous with `ρ ≤ ρ₁`, and `σ r = ∫_r^{2r} ρ₁` is `C¹` with
`r ρ(r) ≤ σ r`. The test function adds `∑ i, (σ (w i) + σ (-w i) + w i ^ 2)`, which is `C¹`
because every summand is, and which dominates `σ ‖w‖ + ‖w‖ ^ 2` at a coordinate of maximal
modulus.

## Main statements

* `TauCeti.mem_frechetSuperdifferential_iff_exists_contDiff` — `p ∈ D⁺u(x)` exactly when some
  `C¹` function `φ` on `V` with `fderiv ℝ φ x = p` touches `u` strictly from above at `x`;
* `TauCeti.mem_frechetSubdifferential_iff_exists_contDiff` — the same for `D⁻u(x)`, touching from
  below.
* `TauCeti.isLocalMax_sub_of_eventually_lt` and `TauCeti.isLocalMin_sub_of_eventually_lt` — a
  function that touches `u` strictly from above (below) at `x` makes `u - φ` have a local maximum
  (minimum) at `x`.

The refinement in which `φ` is also `C^∞` on `V \ {x}` is not in this file.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.2, Lemma.
* M. G. Crandall, L. C. Evans, P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), Proposition 1.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter Set MeasureTheory
open scoped Topology

/-- Integrals over `[r, 2r]` of a function vanishing on `(-∞, 0]` vanish for `r ≤ 0`. -/
private theorem intervalIntegral_two_mul_eq_zero {f : ℝ → ℝ} (hf : ∀ t ≤ 0, f t = 0) {r : ℝ}
    (hr : r ≤ 0) : ∫ s in r..2 * r, f s = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ hf s ?_]
  · simp
  rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.1, h.2]

/-- A monotone `ρ : ℝ → ℝ` that vanishes on `(-∞, 0]` and tends to `0` at `0` lies below a
continuous function on `[0, ∞)` that vanishes on `(-∞, 0]`, the average `r ↦ r⁻¹ ∫_r^{2r} ρ`. -/
private theorem exists_continuous_le {ρ : ℝ → ℝ} (hρ : Monotone ρ) (hρ₀ : ∀ t ≤ 0, ρ t = 0)
    (hρt : Tendsto ρ (𝓝 0) (𝓝 0)) :
    ∃ ρ₁ : ℝ → ℝ, Continuous ρ₁ ∧ (∀ t ≤ 0, ρ₁ t = 0) ∧ ∀ t, 0 ≤ t → ρ t ≤ ρ₁ t := by
  have hint : ∀ a b, IntervalIntegrable ρ volume a b := fun _ _ ↦ hρ.intervalIntegrable
  have hρnn : ∀ t, 0 ≤ t → 0 ≤ ρ t := fun t ht ↦ (hρ₀ 0 le_rfl).symm.le.trans (hρ ht)
  set ρ₁ : ℝ → ℝ := fun r ↦ (∫ s in r..2 * r, ρ s) / r
  have hρ₁0 : ∀ r ≤ 0, ρ₁ r = 0 := fun r hr ↦ by
    change (∫ s in r..2 * r, ρ s) / r = 0
    rw [intervalIntegral_two_mul_eq_zero hρ₀ hr, zero_div]
  have hle : ∀ r, 0 < r → ρ r ≤ ρ₁ r ∧ ρ₁ r ≤ ρ (2 * r) := by
    intro r hr
    have h₁ := intervalIntegral.integral_mono_on (by linarith : r ≤ 2 * r)
      intervalIntegrable_const (hint r (2 * r)) fun s hs ↦ hρ hs.1
    have h₂ := intervalIntegral.integral_mono_on (by linarith : r ≤ 2 * r)
      (hint r (2 * r)) intervalIntegrable_const fun s hs ↦ hρ hs.2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
    exact ⟨(le_div_iff₀ hr).2 (by linarith), (div_le_iff₀ hr).2 (by linarith)⟩
  refine ⟨ρ₁, continuous_iff_continuousAt.2 fun r ↦ ?_, hρ₁0, fun s hs ↦ ?_⟩
  · rcases ne_or_eq r 0 with hr | rfl
    · have hA : Continuous fun r ↦ ∫ s in r..2 * r, ρ s := by
        have hP := intervalIntegral.continuous_primitive hint 0
        exact ((hP.comp (continuous_const.mul continuous_id)).sub hP).congr fun r ↦
          intervalIntegral.integral_interval_sub_left (hint 0 _) (hint 0 _)
      exact hA.continuousAt.div continuousAt_id hr
    · rw [ContinuousAt, hρ₁0 0 le_rfl]
      refine squeeze_zero (g := fun r ↦ ρ (2 * |r|)) (fun r ↦ ?_) (fun r ↦ ?_) ?_
      · rcases le_or_gt r 0 with hr | hr
        · exact (hρ₁0 r hr).symm.le
        · exact (hρnn r hr.le).trans (hle r hr).1
      · rcases le_or_gt r 0 with hr | hr
        · rw [hρ₁0 r hr]
          exact hρnn _ (by positivity)
        · rw [abs_of_pos hr]
          exact (hle r hr).2
      · have h2 : Tendsto (fun r : ℝ ↦ 2 * |r|) (𝓝 0) (𝓝 0) :=
          (continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)
        exact hρt.comp h2
  · rcases hs.lt_or_eq with hs | rfl
    · exact (hle s hs).1
    · rw [hρ₀ 0 le_rfl, hρ₁0 0 le_rfl]

/-- A monotone `ρ : ℝ → ℝ` that vanishes on `(-∞, 0]` and tends to `0` at `0` has a nonnegative
`C¹` majorant `σ` of `r ↦ r * ρ r` on `[0, ∞)` with `σ 0 = 0`. -/
private theorem exists_contDiff_mul_le {ρ : ℝ → ℝ} (hρ : Monotone ρ) (hρ₀ : ∀ t ≤ 0, ρ t = 0)
    (hρt : Tendsto ρ (𝓝 0) (𝓝 0)) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ 1 σ ∧ σ 0 = 0 ∧ (∀ t, 0 ≤ σ t) ∧ ∀ r, 0 ≤ r → r * ρ r ≤ σ r := by
  have hρnn : ∀ t, 0 ≤ t → 0 ≤ ρ t := fun t ht ↦ (hρ₀ 0 le_rfl).symm.le.trans (hρ ht)
  obtain ⟨ρ₁, hρ₁c, hρ₁0, hρρ₁⟩ := exists_continuous_le hρ hρ₀ hρt
  -- The second average `σ r = ∫_r^{2r} ρ₁ = B (2r) - B r`, with `B` a `C¹` primitive of `ρ₁`.
  set B : ℝ → ℝ := fun r ↦ ∫ s in 0..r, ρ₁ s
  have hBd : ∀ r, HasDerivAt B (ρ₁ r) r := fun r ↦ (hρ₁c.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hBc : ContDiff ℝ 1 B := by
    rw [contDiff_one_iff_deriv, show deriv B = ρ₁ from funext fun r ↦ (hBd r).deriv]
    exact ⟨fun r ↦ (hBd r).differentiableAt, hρ₁c⟩
  have hσ : ∀ r, B (2 * r) - B r = ∫ s in r..2 * r, ρ₁ s := fun r ↦
    intervalIntegral.integral_interval_sub_left (hρ₁c.intervalIntegrable _ _)
      (hρ₁c.intervalIntegrable _ _)
  have hσle : ∀ r, 0 ≤ r → r * ρ r ≤ B (2 * r) - B r := by
    intro r hr
    have h := intervalIntegral.integral_mono_on (by linarith : r ≤ 2 * r)
      intervalIntegrable_const (hρ₁c.intervalIntegrable (μ := volume) r (2 * r))
      fun s hs ↦ (hρ hs.1).trans (hρρ₁ s (hr.trans hs.1))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    rw [hσ]
    linarith
  refine ⟨fun r ↦ B (2 * r) - B r, (hBc.comp (contDiff_const.mul contDiff_id)).sub hBc,
    by simp, fun t ↦ ?_, hσle⟩
  rcases le_or_gt t 0 with ht | ht
  · simp only [hσ, intervalIntegral_two_mul_eq_zero hρ₁0 ht, le_refl]
  · exact (mul_nonneg ht.le (hρnn t ht.le)).trans (hσle t ht.le)

/-- If `G w ≤ ε ‖w‖` near `0` for every `ε > 0`, then `G w ≤ ‖w‖ ρ(‖w‖)` for `0 < ‖w‖ ≤ r₀`, for
some `r₀ > 0` and a monotone `ρ` that vanishes on `(-∞, 0]` and tends to `0` at `0`. -/
private theorem exists_monotone_modulus {E : Type*} [SeminormedAddCommGroup E] {G : E → ℝ}
    (hG : ∀ ε > 0, ∀ᶠ w in 𝓝 0, G w ≤ ε * ‖w‖) :
    ∃ ρ : ℝ → ℝ, Monotone ρ ∧ (∀ t ≤ 0, ρ t = 0) ∧ Tendsto ρ (𝓝 0) (𝓝 0) ∧
      ∃ r₀ > 0, ∀ w, 0 < ‖w‖ → ‖w‖ ≤ r₀ → G w ≤ ‖w‖ * ρ ‖w‖ := by
  obtain ⟨r₀, hr₀, hr₀G⟩ : ∃ r₀ > 0, ∀ w, ‖w‖ ≤ r₀ → G w ≤ ‖w‖ := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hG 1 one_pos)
    exact ⟨δ / 2, by positivity, fun w hw ↦ by
      simpa using h (show dist w 0 < δ by rw [dist_zero_right]; linarith)⟩
  -- The monotone modulus `ρ r = sup {G w / ‖w‖ | 0 < ‖w‖ ≤ min r r₀} ∪ {0}`.
  set S : ℝ → Set ℝ := fun r ↦
    insert 0 ((fun w ↦ G w / ‖w‖) '' {w | 0 < ‖w‖ ∧ ‖w‖ ≤ min r r₀})
  have hSbdd : ∀ r, BddAbove (S r) := fun r ↦ ⟨1, by
    rintro _ (rfl | ⟨w, ⟨hw0, hw⟩, rfl⟩)
    · exact zero_le_one
    · exact (div_le_one hw0).2 (hr₀G w (hw.trans (min_le_right _ _)))⟩
  refine ⟨fun r ↦ sSup (S r), fun r r' h ↦ csSup_le_csSup (hSbdd r') (insert_nonempty _ _)
    (insert_subset_insert (image_mono fun w hw ↦ ⟨hw.1, hw.2.trans (min_le_min_right _ h)⟩)),
    fun r hr ↦ le_antisymm (csSup_le (insert_nonempty _ _) ?_)
      (le_csSup (hSbdd r) (mem_insert _ _)),
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_, r₀, hr₀, fun w hw0 hw ↦ ?_⟩
  · rintro _ (rfl | ⟨w, ⟨hw0, hw⟩, rfl⟩)
    · exact le_rfl
    · linarith [hw.trans (min_le_left _ _)]
  · obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hG (ε / 2) (half_pos hε))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    have hnn : 0 ≤ sSup (S r) := le_csSup (hSbdd r) (mem_insert _ _)
    have hle : sSup (S r) ≤ ε / 2 := csSup_le (insert_nonempty _ _) (by
      rintro _ (rfl | ⟨w, ⟨hw0, hw⟩, rfl⟩)
      · positivity
      · rw [div_le_iff₀ hw0]
        refine h ?_
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
        rw [dist_zero_right]
        linarith [hw.trans (min_le_left _ _), le_abs_self r])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · have h : G w / ‖w‖ ≤ sSup (S ‖w‖) :=
      le_csSup (hSbdd _) (mem_insert_of_mem _ ⟨w, ⟨hw0, le_min le_rfl hw⟩, rfl⟩)
    rwa [div_le_iff₀ hw0, mul_comm] at h

/-- On `Fin n → ℝ` with the sup norm: if `G w ≤ ε ‖w‖` near `0` for every `ε > 0`, then a
nonnegative `C¹` function `Ψ` with `Ψ 0 = 0` lies strictly above `G` at every `w ≠ 0` near `0`. -/
private theorem exists_contDiff_lt {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ ε > 0, ∀ᶠ w in 𝓝 0, G w ≤ ε * ‖w‖) :
    ∃ Ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 Ψ ∧ Ψ 0 = 0 ∧ (∀ w, 0 ≤ Ψ w) ∧
      ∀ᶠ w in 𝓝[≠] 0, G w < Ψ w := by
  obtain ⟨ρ, hmono, hρ₀, hρt, r₀, hr₀, hGρ⟩ := exists_monotone_modulus hG
  obtain ⟨σ, hσ, hσ0, hσnn, hσle⟩ := exists_contDiff_mul_le hmono hρ₀ hρt
  -- The summand `h t = σ t + σ (-t) + t ^ 2` dominates `σ |t| + |t| ^ 2`.
  set h : ℝ → ℝ := fun t ↦ σ t + σ (-t) + t ^ 2 with hh
  have hhnn : ∀ t, 0 ≤ h t := fun t ↦ by
    have := hσnn t
    have := hσnn (-t)
    positivity
  have hhabs : ∀ t, σ |t| + |t| ^ 2 ≤ h t := fun t ↦ by
    rcases abs_choice t with ht | ht <;> rw [ht] <;> simp only [hh, neg_sq] <;>
      linarith [hσnn t, hσnn (-t)]
  have hc : ∀ i : Fin n, ContDiff ℝ 1 fun w : Fin n → ℝ ↦ w i := fun i ↦
    contDiff_apply ℝ (fun _ ↦ ℝ) i
  refine ⟨fun w ↦ ∑ i, h (w i), ContDiff.sum fun i _ ↦
    ((hσ.comp (hc i)).add (hσ.comp (hc i).neg)).add ((hc i).pow 2), by simp [hh, hσ0], fun w ↦
    Finset.sum_nonneg fun i _ ↦ hhnn _, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : Fin n → ℝ) hr₀)] with w hw hwr
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨i, hi⟩ : ∃ i, ‖w‖ ≤ ‖w i‖ := by
    by_contra! H
    exact lt_irrefl _ ((pi_norm_lt_iff hw0).2 H)
  have hi' : |w i| = ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact le_antisymm (norm_le_pi_norm w i) hi
  calc G w ≤ σ ‖w‖ := (hGρ w hw0 (by simpa using hwr)).trans (hσle _ hw0.le)
    _ < σ ‖w‖ + ‖w‖ ^ 2 := by linarith [pow_pos hw0 2]
    _ ≤ h (w i) := hi' ▸ hhabs (w i)
    _ ≤ ∑ j, h (w j) := Finset.single_le_sum (fun j _ ↦ hhnn (w j)) (Finset.mem_univ i)

section Touching

variable {X : Type*} [TopologicalSpace X] {u φ : X → ℝ} {x : X}

/-- If `φ` touches `u` at `x` and lies strictly above `u` at every `y ≠ x` near `x`, then `u - φ`
has a local maximum at `x`. -/
theorem isLocalMax_sub_of_eventually_lt (hφu : φ x = u x) (hlt : ∀ᶠ y in 𝓝[≠] x, u y < φ y) :
    IsLocalMax (fun y ↦ u y - φ y) x := by
  filter_upwards [eventually_nhdsWithin_iff.1 hlt] with y hy
  rcases eq_or_ne y x with rfl | hyx
  · exact le_rfl
  · rw [hφu, sub_self]
    linarith [hy hyx]

/-- If `φ` touches `u` at `x` and lies strictly below `u` at every `y ≠ x` near `x`, then `u - φ`
has a local minimum at `x`. -/
theorem isLocalMin_sub_of_eventually_lt (hφu : φ x = u x) (hlt : ∀ᶠ y in 𝓝[≠] x, φ y < u y) :
    IsLocalMin (fun y ↦ u y - φ y) x := by
  filter_upwards [eventually_nhdsWithin_iff.1 hlt] with y hy
  rcases eq_or_ne y x with rfl | hyx
  · exact le_rfl
  · rw [hφu, sub_self]
    linarith [hy hyx]

end Touching

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {u : V → ℝ} {x : V} {p : V →L[ℝ] ℝ}

/-- **Test-function characterization by `C¹` functions**: on a finite-dimensional space, `p` lies
in the Fréchet superdifferential of `u` at `x` exactly when it is the derivative at `x` of a `C¹`
function `φ` on `V` that touches `u` strictly from above at `x`: `φ x = u x` and `u y < φ y` for
every `y ≠ x` near `x`. In particular `u - φ` has a strict local maximum at `x`. -/
theorem mem_frechetSuperdifferential_iff_exists_contDiff :
    p ∈ frechetSuperdifferential u x ↔
      ∃ φ : V → ℝ, ContDiff ℝ 1 φ ∧ fderiv ℝ φ x = p ∧ φ x = u x ∧
        ∀ᶠ y in 𝓝[≠] x, u y < φ y := by
  refine ⟨fun hp ↦ ?_, fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ?_⟩
  · set e := (Module.finBasis ℝ V).equivFunL
    set G : (Fin (Module.finrank ℝ V) → ℝ) → ℝ := fun w ↦ u (x + e.symm w) - u x - p (e.symm w)
      with hG
    have hGε : ∀ ε > 0, ∀ᶠ w in 𝓝 0, G w ≤ ε * ‖w‖ := by
      intro ε hε
      set C := ‖(e.symm : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] V)‖ + 1
      have hC : 0 < C := by positivity
      have ht : Tendsto (fun w ↦ x + e.symm w) (𝓝 0) (𝓝 x) :=
        (continuous_const.add e.symm.continuous).tendsto' 0 x (by simp)
      filter_upwards [ht.eventually ((mem_frechetSuperdifferential_iff.1 hp) (ε / C)
        (by positivity))] with w hw
      simp only [add_sub_cancel_left] at hw
      have hn : ‖e.symm w‖ ≤ C * ‖w‖ :=
        ((e.symm : (Fin _ → ℝ) →L[ℝ] V).le_opNorm w).trans (by gcongr; linarith)
      calc G w ≤ ε / C * ‖e.symm w‖ := by simp only [hG]; linarith
        _ ≤ ε / C * (C * ‖w‖) := by gcongr
        _ = ε * ‖w‖ := by field_simp
    obtain ⟨Ψ, hΨ, hΨ0, hΨnn, hΨG⟩ := exists_contDiff_lt hGε
    have hΨd : HasFDerivAt Ψ (0 : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] ℝ) (e (x - x)) := by
      have hmin : IsLocalMin Ψ 0 := Eventually.of_forall fun w ↦ hΨ0 ▸ hΨnn w
      have hd := (hΨ.differentiable one_ne_zero 0).hasFDerivAt
      rw [hmin.hasFDerivAt_eq_zero hd] at hd
      simpa using hd
    have h₁ : HasFDerivAt (fun y : V ↦ y - x) (ContinuousLinearMap.id ℝ V) x :=
      (hasFDerivAt_id x).sub_const x
    refine ⟨fun y ↦ u x + p (y - x) + Ψ (e (y - x)), (contDiff_const.add
      (p.contDiff.comp (contDiff_id.sub contDiff_const))).add
        (hΨ.comp (e.contDiff.comp (contDiff_id.sub contDiff_const))), ?_, by simp [hΨ0], ?_⟩
    · have h : HasFDerivAt (fun y ↦ u x + p (y - x) + Ψ (e (y - x))) p x :=
        (((hasFDerivAt_const (u x) x).add (p.hasFDerivAt.comp x h₁)).add
          (hΨd.comp x (e.hasFDerivAt.comp x h₁))).congr_fderiv (by ext; simp)
      exact h.fderiv
    · have ht : Tendsto (fun y ↦ e (y - x)) (𝓝[≠] x) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((e.continuous.comp (continuous_id.sub continuous_const)).tendsto' x 0
            (by simp)).mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun y hy ↦ by simpa [sub_eq_zero] using hy)
      filter_upwards [ht.eventually hΨG] with y hy
      simp only [hG, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel] at hy
      linarith
  · rw [← hφx]
    exact (isLocalMax_sub_of_eventually_lt hφu hlt).mem_frechetSuperdifferential
      ((hφ.differentiable one_ne_zero) x).hasFDerivAt

/-- **Test-function characterization by `C¹` functions**: on a finite-dimensional space, `p` lies
in the Fréchet subdifferential of `u` at `x` exactly when it is the derivative at `x` of a `C¹`
function `φ` on `V` that touches `u` strictly from below at `x`. -/
theorem mem_frechetSubdifferential_iff_exists_contDiff :
    p ∈ frechetSubdifferential u x ↔
      ∃ φ : V → ℝ, ContDiff ℝ 1 φ ∧ fderiv ℝ φ x = p ∧ φ x = u x ∧
        ∀ᶠ y in 𝓝[≠] x, φ y < u y := by
  rw [← Set.neg_mem_neg, ← frechetSuperdifferential_neg,
    mem_frechetSuperdifferential_iff_exists_contDiff]
  refine ⟨fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ⟨fun y ↦ -φ y, hφ.neg, ?_, by simp [hφu],
    hlt.mono fun y hy ↦ by linarith⟩, fun ⟨φ, hφ, hφx, hφu, hlt⟩ ↦ ⟨fun y ↦ -φ y, hφ.neg,
    by rw [fderiv_fun_neg, hφx], by simp [hφu], hlt.mono fun y hy ↦ by linarith⟩⟩
  rw [fderiv_fun_neg, hφx, neg_neg]

end TauCeti
