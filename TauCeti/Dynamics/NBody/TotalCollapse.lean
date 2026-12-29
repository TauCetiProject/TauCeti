/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.NBody.Basic
import TauCeti.Dynamics.NBody.LagrangeJacobi
import TauCeti.Dynamics.NBody.Sundman
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Total collapse in the Newtonian `n`-body problem

A motion of `n` bodies on `[t₀, t₁)` ends in total collapse at the origin when its moment of inertia
`I = Σ mⱼ ‖xⱼ‖²` tends to `0` at the finite time `t₁`. The theorem of Sundman and Weierstrass says
that total collapse is possible only if the angular momentum is `0`
(`TauCeti.NBody.IsSolutionOn.angularMomentum_eq_zero_of_inertia_tendsto_zero`).

The masses are nonnegative. Bodies of mass `0` contribute nothing to the moment of inertia, so they
need not approach the origin. The origin need not be the centre of mass, and the space may have any
dimension.

Let `J = Σ mⱼ ⟪xⱼ, vⱼ⟫`, so that `I' = 2 J`, let `H` be the energy and `|C|²` the squared norm of
the angular momentum; the last two are constant. If two bodies have positive mass, the force
function `U` tends to `∞` at the collapse, so `J' = 2 H + U` is eventually positive and `J` is
eventually negative. By Sundman's inequality the function `2 J² - |C|² log I - 2 H I` is then
eventually decreasing, hence bounded above, which forces `|C|² = 0` because `-log I` tends to `∞`.
If at most one body has positive mass, the kinetic energy is constant, and `|C|² ≤ 2 I T` tends to
`0`.

## Main results

* `TauCeti.NBody.IsSolutionOn.angularMomentum_eq_zero_of_inertia_tendsto_zero`: a solution on
  `[t₀, t₁)` that ends in total collapse has angular momentum `0`.

## References

* S. B. Volchan, *Some insights from total collapse*, arXiv:0803.2258v1 (2008), Theorem 1,
  pp. 8-9, in `ℝ³`, for positive masses and in the centre-of-mass frame.
-/

public section

noncomputable section

namespace TauCeti.NBody

open Filter Set Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

namespace IsSolutionOn

variable {m : Fin n → ℝ} {x v : ℝ → Fin n → E} {t₀ t₁ : ℝ}

/-- If the moment of inertia is positive on `[t₀, t₁)` and tends to `0` at `t₁`, where the force
function tends to `∞`, then the virial `Σ mⱼ ⟪xⱼ, vⱼ⟫`, half the derivative of the moment of
inertia, is negative on some interval `[s₀, t₁)`. -/
private theorem exists_forall_sum_mul_inner_neg (h : IsSolutionOn m x v (Ico t₀ t₁))
    (ht : t₀ < t₁) (hpos : ∀ t ∈ Ico t₀ t₁, 0 < inertia m (x t))
    (hI : Tendsto (fun t ↦ inertia m (x t)) (𝓝[<] t₁) (𝓝 0))
    (hU : Tendsto (fun t ↦ forceFunction m (x t)) (𝓝[<] t₁) atTop) :
    ∃ s₀ ∈ Ico t₀ t₁, ∀ t ∈ Ico s₀ t₁, ∑ j, m j * ⟪x t j, v t j⟫ < 0 := by
  -- The virial `J` has derivative `2 H + U`, which is positive near `t₁`.
  obtain ⟨s₀, hs₀, hU'⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht).1
    (hU.eventually_ge_atTop (-(2 * energy m (x t₀) (v t₀))))
  obtain ⟨s₁, hs₀₁, hs₁⟩ := exists_between hs₀.2
  refine ⟨s₁, ⟨hs₀.1.trans hs₀₁.le, hs₁⟩, fun s hs ↦ ?_⟩
  by_contra! hJs
  have hsub : Ico s t₁ ⊆ Ico t₀ t₁ := Ico_subset_Ico_left ((hs₀.1.trans hs₀₁.le).trans hs.1)
  have hsol := h.mono hsub
  have hJ : MonotoneOn (fun t ↦ ∑ j, m j * ⟪x t j, v t j⟫) (Ico s t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico s t₁)
      (fun t ht ↦ (hsol.hasDerivWithinAt_sum_mul_inner ht).continuousWithinAt)
      (fun t ht ↦ (hsol.hasDerivWithinAt_sum_mul_inner (interior_subset ht)).mono interior_subset)
      fun t ht ↦ ?_
    replace ht := interior_subset ht
    have hE := energy_eq h ordConnected_Ico (left_mem_Ico.2 ‹t₀ < t₁›) (hsub ht)
    rw [energy_def] at hE
    have := hU' ⟨hs₀₁.trans_le (hs.1.trans ht.1), ht.2⟩
    rw [mem_ofPred_eq] at this
    linarith
  -- If `J` were nonnegative at `s`, then `I` would not decrease after `s`, against `I → 0`.
  have hI' : MonotoneOn (fun t ↦ inertia m (x t)) (Ico s t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico s t₁)
      (fun t ht ↦ (hasDerivWithinAt_inertia m
        (hsol.hasDerivWithinAt_pos t ht)).continuousWithinAt)
      (fun t ht ↦ (hasDerivWithinAt_inertia m
        (hsol.hasDerivWithinAt_pos t (interior_subset ht))).mono interior_subset)
      fun t ht ↦ ?_
    replace ht := interior_subset ht
    have := hJ (left_mem_Ico.2 hs.2) ht ht.1
    dsimp only at this
    linarith
  refine (hpos s (hsub (left_mem_Ico.2 hs.2))).not_ge (ge_of_tendsto hI ?_)
  filter_upwards [Ico_mem_nhdsLT hs.2] with t ht using hI' (left_mem_Ico.2 hs.2) ht ht.1

/-- If the masses are nonnegative, the moment of inertia `I` is positive and the virial
`J = Σ mⱼ ⟪xⱼ, vⱼ⟫` is nonpositive on an interval, then the function `2 J² - |C|² log I - 2 H I` is
antitone there. -/
private theorem antitoneOn_sundman {s : Set ℝ} (hm : ∀ k, 0 ≤ m k) (h : IsSolutionOn m x v s)
    (hs : Convex ℝ s) (hpos : ∀ t ∈ s, 0 < inertia m (x t))
    (hJ : ∀ t ∈ s, ∑ j, m j * ⟪x t j, v t j⟫ ≤ 0) {s₀ : ℝ} (hs₀ : s₀ ∈ s) :
    AntitoneOn (fun t ↦ 2 * (∑ j, m j * ⟪x t j, v t j⟫) ^ 2 -
      angularMomentumSq m (x s₀) (v s₀) * Real.log (inertia m (x t)) -
      2 * energy m (x s₀) (v s₀) * inertia m (x t)) s := by
  have hderiv (t : ℝ) (ht : t ∈ s) := ((((h.hasDerivWithinAt_sum_mul_inner ht).pow 2).const_mul
    2).sub (((hasDerivWithinAt_inertia m (h.hasDerivWithinAt_pos t ht)).log
      (hpos t ht).ne').const_mul (angularMomentumSq m (x s₀) (v s₀)))).sub
    ((hasDerivWithinAt_inertia m (h.hasDerivWithinAt_pos t ht)).const_mul
      (2 * energy m (x s₀) (v s₀)))
  refine antitoneOn_of_hasDerivWithinAt_nonpos hs (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  replace ht := interior_subset ht
  -- The derivative is `2 J (2 T - |C|² / I)`; its second factor is nonnegative by Sundman.
  have hC : angularMomentumSq m (x s₀) (v s₀) / inertia m (x t) ≤ 2 * kineticEnergy m (v t) := by
    rw [div_le_iff₀ (hpos t ht), ← angularMomentumSq_eq h hs.ordConnected hs₀ ht]
    linarith [angularMomentumSq_le hm (x t) (v t)]
  have hE := energy_eq h hs.ordConnected hs₀ ht
  rw [energy_def] at hE
  rw [← hE]
  convert mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two (hJ t ht))
    (sub_nonneg.2 hC) using 1
  push_cast
  ring

/-- If the masses are nonnegative and the force function vanishes along a motion on `[t₀, t₁)`
ending in total collapse, then `|C|² ≤ 0` on `[t₀, t₁)`. -/
private theorem angularMomentumSq_nonpos_of_forceFunction_eq_zero
    (h : IsSolutionOn m x v (Ico t₀ t₁)) (hm : ∀ k, 0 ≤ m k)
    (hI : Tendsto (fun t ↦ inertia m (x t)) (𝓝[<] t₁) (𝓝 0))
    (hU : ∀ t ∈ Ico t₀ t₁, forceFunction m (x t) = 0) {t : ℝ} (ht : t ∈ Ico t₀ t₁) :
    angularMomentumSq m (x t) (v t) ≤ 0 := by
  -- The kinetic energy `T` is constant, so `|C|² ≤ 2 I T` tends to `0`.
  refine ge_of_tendsto (by simpa using (hI.const_mul 2).mul_const (kineticEnergy m (v t))) ?_
  filter_upwards [Ico_mem_nhdsLT (ht.1.trans_lt ht.2)] with τ hτ
  have hT := energy_eq h ordConnected_Ico ht hτ
  rw [energy_def, energy_def, hU τ hτ, hU t ht, sub_zero, sub_zero] at hT
  rw [← hT, ← angularMomentumSq_eq h ordConnected_Ico ht hτ]
  exact angularMomentumSq_le hm (x τ) (v τ)

/-- **Total collapse (Sundman–Weierstrass).** Let `(x, v)` be a solution of Newton's equations on
`[t₀, t₁)` with nonnegative masses whose moment of inertia `Σ mⱼ ‖xⱼ‖²` tends to `0` at `t₁`. Then
its angular momentum is `0`. -/
theorem angularMomentum_eq_zero_of_inertia_tendsto_zero (h : IsSolutionOn m x v (Ico t₀ t₁))
    (hm : ∀ k, 0 ≤ m k) (hI : Tendsto (fun t ↦ inertia m (x t)) (𝓝[<] t₁) (𝓝 0)) {t : ℝ}
    (ht : t ∈ Ico t₀ t₁) : angularMomentum m (x t) (v t) = 0 := by
  have ht₀₁ : t₀ < t₁ := ht.1.trans_lt ht.2
  rw [← angularMomentumSq_eq_zero_iff]
  refine le_antisymm (not_lt.1 fun hC ↦ ?_) (angularMomentumSq_nonneg m _ _)
  by_cases hmm : ∃ i j, i ≠ j ∧ 0 < m i ∧ 0 < m j
  · obtain ⟨i, j, hij, hi, hj⟩ := hmm
    have hpos (τ : ℝ) (hτ : τ ∈ Ico t₀ t₁) : 0 < inertia m (x τ) := by
      by_cases hxi : x τ i = 0
      · exact inertia_pos hm hj (hxi ▸ (h.injective τ hτ).ne hij.symm)
      · exact inertia_pos hm hi hxi
    have hij₀ := (tendsto_zero_of_inertia_tendsto_zero hm hI hi).sub
      (tendsto_zero_of_inertia_tendsto_zero hm hI hj)
    have hU : Tendsto (fun τ ↦ forceFunction m (x τ)) (𝓝[<] t₁) atTop :=
      tendsto_forceFunction_atTop hm hi hj
        (eventually_of_mem (Ico_mem_nhdsLT ht₀₁) fun τ hτ ↦ (h.injective τ hτ).ne hij)
        (by simpa using hij₀)
    obtain ⟨s₀, hs₀, hJ⟩ := h.exists_forall_sum_mul_inner_neg ht₀₁ hpos hI hU
    have hsub : Ico s₀ t₁ ⊆ Ico t₀ t₁ := Ico_subset_Ico_left hs₀.1
    have hmem : s₀ ∈ Ico s₀ t₁ := left_mem_Ico.2 hs₀.2
    have hanti := antitoneOn_sundman hm (h.mono hsub) (convex_Ico s₀ t₁)
      (fun τ hτ ↦ hpos τ (hsub hτ)) (fun τ hτ ↦ (hJ τ hτ).le) hmem
    rw [angularMomentumSq_eq h ordConnected_Ico hs₀ ht] at hC
    -- The bound `|C|² (-log I) ≤ B + 2 H I` contradicts `I → 0`.
    obtain ⟨B, hB⟩ : ∃ B, ∀ τ ∈ Ico s₀ t₁,
        angularMomentumSq m (x s₀) (v s₀) * -Real.log (inertia m (x τ)) ≤
          B + 2 * energy m (x s₀) (v s₀) * inertia m (x τ) := by
      refine ⟨_, fun τ hτ ↦ le_trans ?_ (add_le_add_left (hanti hmem hτ hτ.1) _)⟩
      linarith [sq_nonneg (∑ j, m j * ⟪x τ j, v τ j⟫)]
    have hlog : Tendsto (fun τ ↦ angularMomentumSq m (x s₀) (v s₀) * -Real.log (inertia m (x τ)))
        (𝓝[<] t₁) atTop :=
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨hI, eventually_of_mem (Ico_mem_nhdsLT ht₀₁) hpos⟩))).const_mul_atTop hC
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_mono' _ (eventually_of_mem (Ico_mem_nhdsLT hs₀.2) hB) hlog) _
      ((hI.const_mul _).const_add B)
  · push Not at hmm
    refine hC.not_ge (h.angularMomentumSq_nonpos_of_forceFunction_eq_zero hm hI (fun τ _ ↦ ?_) ht)
    rw [forceFunction_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rcases (hm i).eq_or_lt with hi | hi
    · simp [← hi]
    · simp [(hmm i j (Finset.mem_Ioi.1 hj).ne hi).antisymm (hm j)]

end IsSolutionOn

end TauCeti.NBody
