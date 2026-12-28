/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.NavierStokesHsSolution.EnergyEstimate
public import TauCeti.Analysis.PDE.Incompressible.NavierStokesHsSolution.Euler
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# The continuation criterion for `Hˢ` solutions of the Navier–Stokes and Euler equations

Let `s > d / 2 + 1`, where `d` is the dimension of `E`, and `s ≥ 2`. Kato's theorem
(`TauCeti.exists_isNavierStokesHsSolution`) gives an `Hˢ` solution of the Navier–Stokes equations
with viscosity `ν ≥ 0` on a time interval whose length is bounded below in terms of the `Hˢ` norm
of the datum alone. This file proves that an `Hˢ` solution on `[a, T)` extends beyond `T` as soon
as `∫ₐᵀ ‖∇u(t)‖_∞ dt < ∞` (`TauCeti.exists_gt_isNavierStokesHsSolution_of_integrableOn`, and
`TauCeti.exists_gt_isEulerHsSolution_of_integrableOn` for the Euler equations). Equivalently, if
`T < ∞` is the maximal time of existence then `∫ₐᵀ ‖∇u(t)‖_∞ dt = ∞`. The Beale–Kato–Majda
criterion follows from this form by controlling `‖∇u‖_∞` through the vorticity.

The proof has three steps.

* The `Hˢ` energy estimate `‖u(t)‖_{Hˢ} ≤ ‖u(a)‖_{Hˢ} exp (C ∫ₐᵗ ‖∇u‖_∞)`
  (`TauCeti.exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution`) bounds the `Hˢ` norm of
  the solution on all of `[a, T)` by some `M`. A bounded `Hˢ` norm on `[a, T)` already suffices
  for the continuation (`TauCeti.exists_gt_isNavierStokesHsSolution_of_norm_le`).
* Local existence then gives, from every time `t₀ < T`, a solution on `[t₀, t₀ + δ]` with `δ`
  depending only on `M`; for `t₀` close enough to `T` this passes `T`.
* By uniqueness (`TauCeti.IsNavierStokesHsSolution.eqOn`) the new solution agrees with `u` on
  `[t₀, T)`, and the two solutions concatenate at `t₀`
  (`TauCeti.IsNavierStokesHsSolution.piecewise`).

The concatenation needs one observation: the time derivatives of the two solutions at `t₀` agree.
Both derivatives are solenoidal
(`TauCeti.IsNavierStokesHsSolution.lerayProjectionCLM_eq_self_of_hasDerivWithinAt`), and by the
momentum equation they differ by the gradient of the difference of the two pressures, which the
Leray projection annihilates.

## Main declarations

* `TauCeti.IsNavierStokesHsSolution.piecewise`: concatenation of `Hˢ` solutions.
* `TauCeti.exists_gt_isNavierStokesHsSolution_of_norm_le`: continuation of a solution whose `Hˢ`
  norm stays bounded.
* `TauCeti.exists_gt_isNavierStokesHsSolution_of_integrableOn`: **the continuation criterion**.
* `TauCeti.exists_gt_isEulerHsSolution_of_integrableOn`: the continuation criterion for the Euler
  equations.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. **9** (1972),
  296–305.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations*, Graduate Studies in Math. **225**, AMS, 2022, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory Module Filter Topology WithLp
open Set hiding inclusion
open scoped BesselPotentialSpace ENNReal Gradient

namespace TauCeti

open BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : ℝ} {hs : (finrank ℝ E : ℝ) / 2 + 1 < s}
  {ν a b c : ℝ} {u v : ℝ → E → E} {p q : ℝ → E → ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-- Two nonlinear terms `-((U · ∇) U + ∇P₁)` and `-((U · ∇) U + ∇P₂)` of the momentum equation with
the same velocity differ by a pressure gradient, which the Leray projection annihilates. -/
private theorem lerayProjectionCLM_sub_eq_zero (hs₁ : (finrank ℝ E : ℝ) < 2 * s) {U : E → E}
    {P₁ P₂ : E → ℝ} (hP₁ : Differentiable ℝ P₁) (hP₂ : Differentiable ℝ P₂)
    {n₁ n₂ : H^{s}(E, E_ℂ)}
    (hn₁ : ∀ x, toZeroAtInfty hs₁ n₁ x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ P₁ x)))
    (hn₂ : ∀ x, toZeroAtInfty hs₁ n₂ x =
      complexificationOfRealₗᵢ E (-(fderiv ℝ U x (U x) + ∇ P₂ x))) :
    lerayProjectionCLM s (n₁ - n₂) = 0 := by
  refine lerayProjectionCLM_eq_zero_of_toZeroAtInfty_eq_gradient hs₁ (q := P₂ - P₁) (fun x ↦ ?_)
    (hP₂.sub hP₁)
  rw [map_sub, sub_apply, hn₁, hn₂, gradient_sub (hP₂ x) (hP₁ x), ← map_sub]
  congr 1
  abel

namespace IsNavierStokesHsSolution

/-- **Concatenation of `Hˢ` solutions.** If `(u, p)` is an `Hˢ` solution of the Navier–Stokes
equations on `[a, b]` with `a < b`, and `(v, q)` is one on `[b, c]` with the same viscosity and
`u b = v b`, then the velocity and pressure equal to `(u, p)` up to time `b` and to `(v, q)` after
it form an `Hˢ` solution on `[a, c]`.

The hypothesis `a < b` cannot be dropped: on the degenerate interval `[b, b]` the pressure `p b` is
not tied to the velocity by a time derivative, so it can differ from `q b` by a nonconstant
function. -/
theorem piecewise (hu : IsNavierStokesHsSolution hs ν a b u p)
    (hv : IsNavierStokesHsSolution hs ν b c v q) (hab : a < b) (huv : u b = v b) :
    IsNavierStokesHsSolution hs ν a c ((Iic b).piecewise u v) ((Iic b).piecewise p q) := by
  rcases le_or_gt c b with hcb | hbc
  · -- On `[a, c] ⊆ [a, b]` the concatenation is `(u, p)`.
    exact (hu.mono le_rfl hcb).congr (fun t ht ↦ (piecewise_eq_of_mem _ _ _ (ht.2.trans hcb)).symm)
      fun t ht ↦ (piecewise_eq_of_mem _ _ _ (ht.2.trans hcb)).symm
  obtain ⟨hbl, hbr⟩ : b ∈ Icc a b ∧ b ∈ Icc b c := ⟨right_mem_Icc.2 hab.le, left_mem_Icc.2 hbc.le⟩
  obtain ⟨w₁, w₁', n₁, hw₁, hw₁', hd₁, hu₁, hn₁, heq₁⟩ := hu.exists_hasDerivWithinAt
  obtain ⟨w₂, w₂', n₂, hw₂, hw₂', hd₂, hv₂, hn₂, heq₂⟩ := hv.exists_hasDerivWithinAt
  -- The lifts of the velocity agree at time `b`.
  have hw : w₁ b = w₂ b := toZeroAtInfty_injective (hs := (by linarith : (finrank ℝ E : ℝ) < 2 * s))
    (ZeroAtInftyContinuousMap.ext fun x ↦ by rw [hu₁ b hbl, hv₂ b hbr, huv])
  -- So do their time derivatives: both are solenoidal, and they differ by a pressure gradient.
  have hw' : w₁' b = w₂' b := by
    have hgrad := sub_eq_zero.1 <| (map_sub _ _ _).symm.trans <| lerayProjectionCLM_sub_eq_zero
      (by linarith) (hu.differentiable b hbl) (hv.differentiable b hbr) (hn₁ b hbl)
      (huv ▸ hn₂ b hbr)
    rw [← hu.lerayProjectionCLM_eq_self_of_hasDerivWithinAt hab hu₁ hbl (hd₁ b hbl),
      ← hv.lerayProjectionCLM_eq_self_of_hasDerivWithinAt hbc hv₂ hbr (hd₂ b hbr),
      heq₁ b hbl, heq₂ b hbr, hw]
    simp only [map_add, lerayProjectionCLM_inclusion, hgrad]
  -- The concatenated lift and its derivative agree with those of `u` and `v` on each piece.
  have hW₁ := (piecewise_eqOn (s := Iic b) w₁ w₂).mono (Icc_subset_Iic_self (a := a))
  have hW₁' := (piecewise_eqOn (s := Iic b) w₁' w₂').mono (Icc_subset_Iic_self (a := a))
  have hW : EqOn ((Iic b).piecewise w₁ w₂) w₂ (Icc b c) :=
    (eqOn_piecewise _).2 ⟨fun t ht ↦ by rw [le_antisymm ht.2 ht.1.1, hw], eqOn_refl _ _⟩
  have hW' : EqOn ((Iic b).piecewise w₁' w₂') w₂' (Icc b c) :=
    (eqOn_piecewise _).2 ⟨fun t ht ↦ by rw [le_antisymm ht.2 ht.1.1, hw'], eqOn_refl _ _⟩
  refine ⟨⟨(Iic b).piecewise w₁ w₂, (Iic b).piecewise w₁' w₂', (Iic b).piecewise n₁ n₂, ?_, ?_,
    fun t ht ↦ ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_, fun t ht ↦ ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact (hw₁.congr hW₁).union_of_isClosed (hw₂.congr hW) isClosed_Icc isClosed_Icc
  · rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact (hw₁'.congr hW₁').union_of_isClosed (hw₂'.congr hW') isClosed_Icc isClosed_Icc
  · refine hasDerivWithinAt_Icc_of_Icc_of_Icc (b := b) (fun ht ↦ ?_) (fun ht ↦ ?_) ht
    · rw [hW₁' ht]
      exact (hd₁ t ht).congr (fun τ hτ ↦ by rw [hW₁ hτ]) (by rw [hW₁ ht])
    · rw [hW' ht]
      exact (hd₂ t ht).congr (fun τ hτ ↦ by rw [hW hτ]) (by rw [hW ht])
  -- The remaining fields hold at each time by the corresponding field of `(u, p)` or `(v, q)`.
  all_goals obtain ⟨htb, ht⟩ | ⟨htb, ht⟩ : t ∈ Iic b ∧ t ∈ Icc a b ∨ t ∉ Iic b ∧ t ∈ Icc b c :=
    (le_or_gt t b).imp (fun htb ↦ ⟨htb, ht.1, htb⟩) fun htb ↦ ⟨htb.not_ge, htb.le, ht.2⟩
  · simpa only [piecewise_eq_of_mem _ _ _ htb] using hu₁ t ht x
  · simpa only [piecewise_eq_of_notMem _ _ _ htb] using hv₂ t ht x
  · simpa only [piecewise_eq_of_mem _ _ _ htb] using hn₁ t ht x
  · simpa only [piecewise_eq_of_notMem _ _ _ htb] using hn₂ t ht x
  · simpa only [piecewise_eq_of_mem _ _ _ htb] using heq₁ t ht
  · simpa only [piecewise_eq_of_notMem _ _ _ htb] using heq₂ t ht
  · simpa only [piecewise_eq_of_mem _ _ _ htb] using hu.trace_fderiv_eq_zero t ht
  · simpa only [piecewise_eq_of_notMem _ _ _ htb] using hv.trace_fderiv_eq_zero t ht
  · simpa only [piecewise_eq_of_mem _ _ _ htb] using hu.differentiable t ht
  · simpa only [piecewise_eq_of_notMem _ _ _ htb] using hv.differentiable t ht

end IsNavierStokesHsSolution

/-- **Continuation under an `Hˢ` bound.** Let `s > d / 2 + 1`, `s ≥ 2` and `ν ≥ 0`. If `(u, p)` is
an `Hˢ` solution of the Navier–Stokes equations on `[a, T']` for every `T' < T` (the Euler
equations for `ν = 0`) and its lift `w` to `Hˢ` stays bounded on `[a, T)`, then the solution extends
beyond `T`: there are `T'' > T` and an `Hˢ` solution `(v, q)` on `[a, T'']` whose velocity agrees
with `u` on `[a, T)`. -/
theorem exists_gt_isNavierStokesHsSolution_of_norm_le (hs2 : 2 ≤ s) (hν : 0 ≤ ν) {T M : ℝ}
    (hu : ∀ T' < T, IsNavierStokesHsSolution hs ν a T' u p) {w : ℝ → H^{s}(E, E_ℂ)}
    (hw : ∀ t ∈ Ico a T, ∀ x, toZeroAtInfty (by linarith) (w t) x =
      complexificationOfRealₗᵢ E (u t x))
    (hM : ∀ t ∈ Ico a T, ‖w t‖ ≤ M) :
    ∃ T'' > T, ∃ (v : ℝ → E → E) (q : ℝ → E → ℝ),
      IsNavierStokesHsSolution hs ν a T'' v q ∧ EqOn u v (Ico a T) := by
  rcases le_or_gt T a with hTa | haT
  · -- `[a, T)` is empty, and the zero solution will do.
    exact ⟨T + 1, by linarith, 0, 0, isNavierStokesHsSolution_zero hs ν a (T + 1),
      fun t ht ↦ absurd (ht.1.trans_lt ht.2) (not_lt.2 hTa)⟩
  obtain ⟨C, hC, hex⟩ := exists_isNavierStokesHsSolution hs
  -- Local existence from every `t₀ ∈ [a, T)` holds for a time `δ` depending only on `M`.
  set δ := 1 / (2 * C * M + 1) with hδdef
  have hM₀ : 0 ≤ 2 * C * M := by
    have := (norm_nonneg _).trans (hM a ⟨le_rfl, haT⟩)
    positivity
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  -- Restart at a time `t₀ < T` with `T < t₀ + δ`.
  set t₀ := T - min δ (T - a) / 2 with ht₀def
  have hmin : 0 < min δ (T - a) := lt_min hδ (by linarith)
  have ht₀a : a < t₀ := by linarith [min_le_right δ (T - a)]
  have ht₀δ : T < t₀ + δ := by linarith [min_le_left δ (T - a)]
  have ht₀ : t₀ ∈ Ico a T := ⟨ht₀a.le, by linarith⟩
  have hu₀ := hu t₀ ht₀.2
  have hT : 2 * C * δ * ‖w t₀‖ ≤ 1 := by
    calc 2 * C * δ * ‖w t₀‖ ≤ 2 * C * δ * M := by gcongr; exact hM t₀ ht₀
      _ = 2 * C * M / (2 * C * M + 1) := by rw [hδdef]; ring
      _ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  obtain ⟨W, U, P, hU, hW0, -, hUW, -⟩ := hex hν
    (lerayProjectionCLM_eq_self_of_trace_fderiv_eq_zero (by linarith) (hw t₀ ht₀)
      (hu₀.trace_fderiv_eq_zero t₀ ⟨ht₀a.le, le_rfl⟩))
    (complexConjCLM_eq_self_of_toZeroAtInfty_eq (by linarith) (hw t₀ ht₀)) hT
  -- The new solution, started at `t₀`, agrees with `u` on `[t₀, T)` by uniqueness.
  have hV : IsNavierStokesHsSolution hs ν t₀ (t₀ + δ) (fun t ↦ U (t + -t₀))
      (fun t ↦ P (t + -t₀)) := by
    simpa [add_comm δ] using hU.comp_add_const (-t₀)
  have hUu : u t₀ = U (t₀ + -t₀) := by
    rw [add_neg_cancel]
    funext x
    apply (complexificationOfRealₗᵢ E).injective
    rw [← hw t₀ ht₀, ← hW0, hUW 0 (left_mem_Icc.2 hδ.le)]
  -- Concatenate at `t₀`.
  refine ⟨t₀ + δ, ht₀δ, _, _, hu₀.piecewise hV ht₀a hUu, fun t ht ↦ ?_⟩
  by_cases htb : t ≤ t₀
  · exact (piecewise_eq_of_mem _ _ _ htb).symm
  · rw [piecewise_eq_of_notMem _ _ _ htb]
    exact ((hu t ht.2).mono ht₀a.le le_rfl).eqOn hν hs2 (hV.mono le_rfl (by linarith [ht.2])) hUu
      ⟨(not_le.1 htb).le, le_rfl⟩

/-- **The continuation criterion for `Hˢ` solutions.** Let `s > d / 2 + 1`, `s ≥ 2` and `ν ≥ 0`.
If `(u, p)` is an `Hˢ` solution of the Navier–Stokes equations on `[a, T']` for every `T' < T`
(the Euler equations for `ν = 0`) and `∫ₐᵀ ‖∇u(t)‖_∞ dt < ∞`, then the solution extends beyond `T`:
there are `T'' > T` and an `Hˢ` solution `(v, q)` on `[a, T'']` whose velocity agrees with `u` on
`[a, T)`. -/
theorem exists_gt_isNavierStokesHsSolution_of_integrableOn (hs2 : 2 ≤ s) (hν : 0 ≤ ν) {T : ℝ}
    (hu : ∀ T' < T, IsNavierStokesHsSolution hs ν a T' u p)
    (hint : IntegrableOn (fun t ↦ lpNorm (fderiv ℝ (u t)) ∞ volume) (Ico a T)) :
    ∃ T'' > T, ∃ (v : ℝ → E → E) (q : ℝ → E → ℝ),
      IsNavierStokesHsSolution hs ν a T'' v q ∧ EqOn u v (Ico a T) := by
  have hs₀ : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C, hC, hen⟩ := exists_norm_le_mul_exp_integral_of_isNavierStokesHsSolution hs hs2
  -- Lifts of the velocity to `Hˢ` at the times of `[a, T)`.
  have hlift (t : ℝ) (ht : t ∈ Ico a T) : ∃ y : H^{s}(E, E_ℂ), ∀ x,
      toZeroAtInfty hs₀ y x = complexificationOfRealₗᵢ E (u t x) := by
    obtain ⟨w, -, -, -, -, -, hw, -⟩ := (hu t ht.2).exists_hasDerivWithinAt
    exact ⟨w t, hw t ⟨ht.1, le_rfl⟩⟩
  choose! w hw using hlift
  -- By the energy estimate, `‖w(t)‖ ≤ ‖w(a)‖ exp (C ∫ₐᵗ ‖∇u‖_∞) ≤ ‖w(a)‖ exp (C ∫ₐᵀ ‖∇u‖_∞)`.
  refine exists_gt_isNavierStokesHsSolution_of_norm_le hs2 hν hu hw
    (M := ‖w a‖ * Real.exp (C * ∫ t in Ico a T, lpNorm (fderiv ℝ (u t)) ∞ volume)) fun t ht ↦ ?_
  have hsub : Icc a t ⊆ Ico a T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  refine (hen hν (hu t ht.2) (fun τ hτ ↦ hw τ (hsub hτ)) t ⟨ht.1, le_rfl⟩).trans ?_
  gcongr
  rw [intervalIntegral.integral_of_le ht.1]
  exact setIntegral_mono_set hint (ae_of_all _ fun τ ↦ lpNorm_nonneg)
    (ae_of_all _ fun τ hτ ↦ ⟨hτ.1.le, hτ.2.trans_lt ht.2⟩)

/-- **The continuation criterion for the Euler equations.** Let `s > d / 2 + 1` and `s ≥ 2`. If
`(u, p)` is an `Hˢ` solution of the Euler equations on `[a, T']` for every `T' < T` and
`∫ₐᵀ ‖∇u(t)‖_∞ dt < ∞`, then there are `T'' > T` and an `Hˢ` solution `(v, q)` of the Euler
equations on `[a, T'']` whose velocity agrees with `u` on `[a, T)`. -/
theorem exists_gt_isEulerHsSolution_of_integrableOn (hs2 : 2 ≤ s) {T : ℝ}
    (hu : ∀ T' < T, IsEulerHsSolution hs a T' u p)
    (hint : IntegrableOn (fun t ↦ lpNorm (fderiv ℝ (u t)) ∞ volume) (Ico a T)) :
    ∃ T'' > T, ∃ (v : ℝ → E → E) (q : ℝ → E → ℝ),
      IsEulerHsSolution hs a T'' v q ∧ EqOn u v (Ico a T) := by
  obtain ⟨T'', hT'', v, q, hv, huv⟩ := exists_gt_isNavierStokesHsSolution_of_integrableOn hs2
    le_rfl (fun T' hT' ↦ (hu T' hT').isNavierStokesHsSolution) hint
  exact ⟨T'', hT'', v, q, hv.isEulerHsSolution, huv⟩

end TauCeti
