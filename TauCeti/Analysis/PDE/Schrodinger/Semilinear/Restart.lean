/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Solution
import TauCeti.Analysis.PDE.Schrodinger.Semilinear.Forcing
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Restarting and gluing solutions of the nonlinear Schrödinger equation

The equation `i∂ₜu + Δu = μ|u|^α u` is autonomous, so its solutions in the sense of
`TauCeti.IsNLSSolution` can be restarted at a later time and glued end to end:

* if `u` is a solution on `[0, T)` and `t₀ ≥ 0`, then `t ↦ u(t + t₀)` is a solution on
  `[0, T - t₀)` (`TauCeti.IsNLSSolution.comp_add_const`);
* if `0 ≤ t₀ < T` and `v` is a solution on `[0, T')` with `v(0) = u(t₀)`, then the curve
  equal to `u` on `[0, t₀]` and to `v(· - t₀)` on `[t₀, t₀ + T')` is a solution on
  `[0, t₀ + T')` (`TauCeti.IsNLSSolution.glue`).

These are the steps from which solutions defined on short intervals are continued to maximal
solutions.

The weak formulation of `TauCeti.IsNLSSolution` integrates the nonlinear term
`s ↦ ∫ ⟪φ(x), g(u(s, x))⟫ dx` over `(0, t]` as a Bochner integral, which is `0` where that function
is not integrable. Moving the base point of the formulation splits these integrals at `t₀`, so the
general statements assume that the nonlinear term is integrable on every `(0, t]` inside the
interval of existence, for every Schwartz test function. Up to the mass-critical power, `dα ≤ 4`,
this holds for every solution
(`TauCeti.IsNLSSolution.integrableOn_integral_inner_powerNonlinearity`): the nonlinearity lies in
the dual Strichartz space `L^{q'}(0, t; L^{(α+2)'})`, which pairs with the test function. In that
range restarting and gluing need no further hypothesis
(`TauCeti.IsNLSSolution.comp_add_const_of_mul_le_four`,
`TauCeti.IsNLSSolution.glue_of_mul_le_four`).

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10, AMS,
  2003, Section 3.1 (Definition 3.1.5 and Remark 3.1.6: maximal solutions are built by
  restarting and gluing local ones).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set Module NLS
open scoped ENNReal InnerProductSpace Laplacian SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ α T T' t₀ : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)}

local notation "R" => ENNReal.ofReal (α + 2)
local notation "Q" => ENNReal.ofReal (strichartzExponent E α)

/-! ### Integrability of the nonlinear term -/

/-- **The nonlinear term of a solution is locally integrable in time up to the mass-critical
power.** For `α > 0` in dimension `d ≥ 1` with `dα ≤ 4`, a solution on `[0, T)` and a Schwartz
function `φ`, the pairing `s ↦ ∫ ⟪φ(x), g(u(s, x))⟫ dx` of the weak formulation is integrable on
`(0, t]` for every `t < T`. -/
theorem IsNLSSolution.integrableOn_integral_inner_powerNonlinearity
    (hu : IsNLSSolution μ α T u) (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) (φ : 𝓢(E, ℂ)) {t : ℝ} (ht : t < T) :
    IntegrableOn (fun s ↦ ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((u s : E → ℂ) x)⟫_ℂ)
      (Ioc 0 t) := by
  have hc : ContinuousOn u (Ioc 0 t) :=
    hu.continuousOn.mono fun _ hs ↦ ⟨hs.1.le, hs.2.trans_lt ht⟩
  have hmix := hu.eLpNorm_eLpNorm_lt_top t ht
  rw [restrict_Ico_eq_restrict_Ioc] at hmix
  obtain ⟨Φ, hΦ⟩ := exists_ae_eq_powerNonlinearity μ hα hE hd (fun _ ↦ measure_ne_top _ _)
    (hc.aestronglyMeasurable measurableSet_Ioc) hmix
  have : (R).HolderConjugate (R).conjExponent :=
    .conjExponent (one_le_two.trans (two_lt_ofReal_add_two hα).le)
  -- Pairing with `φ ∈ L^{α+2}` maps `L^{q'}(0, t; L^{(α+2)'})` to `L^{q'}(0, t) ⊆ L¹(0, t)`.
  let L := (φ.memLp R (ENNReal.HolderConjugate.ne_zero R (R).conjExponent)).innerLpCLM ℂ
    (q' := (R).conjExponent)
  refine ((Lp.memLp (L.compLpL (Q).conjExponent _ Φ)).integrable
    (ENNReal.one_le_conjExponent _)).congr ?_
  filter_upwards [L.coeFn_compLpL (p := (Q).conjExponent) Φ, hΦ] with s hs hΦs
  rw [hs, MemLp.innerLpCLM_apply]
  exact integral_congr_ae (hΦs.mono fun x hx ↦ congrArg (inner ℂ (φ x)) hx)

/-! ### Restarting -/

/-- The linear term `s ↦ ⟪ψ, u(s)⟫` of the weak formulation is interval integrable on `[0, b]` for
every `b ∈ [0, T)`, since a solution is continuous there. -/
private theorem IsNLSSolution.intervalIntegrable_inner (hu : IsNLSSolution μ α T u)
    (ψ : Lp ℂ 2 (volume : Measure E)) {b : ℝ} (hb : b ∈ Ico 0 T) :
    IntervalIntegrable (fun s ↦ ⟪ψ, u s⟫_ℂ) volume 0 b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hb.1]
  exact continuousOn_const.inner (hu.continuousOn.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hb.2⟩)

/-- **Restarting a solution.** If `u` is a solution on `[0, T)` whose nonlinear term is
integrable on every `(0, t]` with `t < T`, then for every `t₀ ≥ 0` the curve `t ↦ u(t + t₀)` is a
solution on `[0, T - t₀)`. For `t₀ ≥ T` the interval is empty. -/
theorem IsNLSSolution.comp_add_const (hu : IsNLSSolution μ α T u)
    (hg : ∀ φ : 𝓢(E, ℂ), ∀ t < T, IntegrableOn
      (fun s ↦ ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((u s : E → ℂ) x)⟫_ℂ)
      (Ioc 0 t))
    (ht₀ : 0 ≤ t₀) : IsNLSSolution μ α (T - t₀) fun t ↦ u (t + t₀) := by
  refine ⟨?_, fun T'' hT'' ↦ ?_, fun φ t ht ↦ ?_⟩
  · refine hu.continuousOn.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦ ?_
    exact ⟨add_nonneg ht.1 ht₀, lt_sub_iff_add_lt.1 ht.2⟩
  · -- Translate `[0, T'')` to `[t₀, T'' + t₀) ⊆ [0, T'' + t₀)`.
    have htr := eLpNorm_comp_add_right_restrict_preimage (mu := volume) (p := Q)
      (fun t ↦ eLpNorm (u t) R volume) t₀ (Ico t₀ (T'' + t₀))
    rw [preimage_add_const_Ico, sub_self, add_sub_cancel_right] at htr
    rw [htr]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (Ico_subset_Ico_left ht₀) le_rfl)).trans_lt
      (hu.eLpNorm_eLpNorm_lt_top _ (lt_sub_iff_add_lt.1 hT''))
  · -- Write the formulation at `t + t₀` and at `t₀` as interval integrals from `0` and subtract.
    have htT : t + t₀ < T := lt_sub_iff_add_lt.1 ht.2
    have ht₀T : t₀ < T := lt_of_le_of_lt (le_add_of_nonneg_left ht.1) htT
    have h₁ := hu.inner_toLp_eq φ (t + t₀) ⟨add_nonneg ht.1 ht₀, htT⟩
    have h₂ := hu.inner_toLp_eq φ t₀ ⟨ht₀, ht₀T⟩
    have hF (b : ℝ) (hb : b ∈ Ico 0 T) : IntervalIntegrable
        (fun s ↦ ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((u s : E → ℂ) x)⟫_ℂ)
        volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).2 (hg φ b hb.2)
    simp only [zero_add, ← intervalIntegral.integral_of_le ht.1]
    simp only [← intervalIntegral.integral_of_le ht₀,
      ← intervalIntegral.integral_of_le (add_nonneg ht.1 ht₀)] at h₁ h₂
    generalize (Δ φ).toLp 2 volume = ψ at h₁ h₂ ⊢
    rw [intervalIntegral.integral_comp_add_right (fun s ↦ ⟪ψ, u s⟫_ℂ),
      intervalIntegral.integral_comp_add_right
        (fun s ↦ ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((u s : E → ℂ) x)⟫_ℂ),
      zero_add,
      ← intervalIntegral.integral_interval_sub_left
        (hu.intervalIntegrable_inner ψ ⟨add_nonneg ht.1 ht₀, htT⟩)
        (hu.intervalIntegrable_inner ψ ⟨ht₀, ht₀T⟩),
      ← intervalIntegral.integral_interval_sub_left (hF _ ⟨add_nonneg ht.1 ht₀, htT⟩)
        (hF _ ⟨ht₀, ht₀T⟩), h₁, h₂]
    ring

/-! ### Gluing -/

/-- From the gluing time on, the glued curve is the second piece shifted by `t₀`; at `t₀` itself
both descriptions give `u(t₀) = v(0)`. -/
private theorem ite_le_eq_sub (h0 : v 0 = u t₀) {s : ℝ} (hs : t₀ ≤ s) :
    (if s ≤ t₀ then u s else v (s - t₀)) = v (s - t₀) := by
  split_ifs with h
  · rw [le_antisymm h hs, sub_self, h0]
  · rfl

/-- The glued curve of two solutions has finite `L^q L^{α+2}` norm on every `[0, T'')` with
`T'' < t₀ + T'`: split the interval at `t₀` and translate the second piece back to
`[0, T'' - t₀)`. -/
private theorem eLpNorm_eLpNorm_ite_le_lt_top (hu : IsNLSSolution μ α T u)
    (hv : IsNLSSolution μ α T' v) (ht₀ : t₀ ∈ Ico 0 T) (h0 : v 0 = u t₀)
    (hw : ContinuousOn (fun t ↦ if t ≤ t₀ then u t else v (t - t₀)) (Ico 0 (t₀ + T'))) {T'' : ℝ}
    (hT'' : T'' < t₀ + T') :
    eLpNorm (fun t ↦ eLpNorm (if t ≤ t₀ then u t else v (t - t₀) : Lp ℂ 2 (volume : Measure E))
      R volume) Q (volume.restrict (Ico 0 T'')) < ∞ := by
  rcases eq_or_ne Q 0 with hQ | hQ
  · have hm := (hw.mono (Ico_subset_Ico_right hT''.le)).aestronglyMeasurable (μ := volume)
      measurableSet_Ico
    rw [hQ, eLpNorm_exponent_zero (hm.aemeasurable_eLpNorm_Lp .rfl R).aestronglyMeasurable]
    exact ENNReal.zero_lt_top
  have hsplit : volume.restrict (Ico 0 T'') ≤
      volume.restrict (Ico 0 t₀) + volume.restrict (Ico t₀ T'') :=
    (Measure.restrict_mono Ico_subset_Ico_union_Ico le_rfl).trans (Measure.restrict_union_le _ _)
  refine (eLpNorm_mono_measure _ hsplit).trans_lt ?_
  have hQr : 0 < (Q).toReal := ENNReal.toReal_pos hQ ENNReal.ofReal_ne_top
  refine (ENNReal.rpow_lt_top_iff_of_pos hQr).1
    ((eLpNorm_add_measure_rpow_le _ _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.rpow_lt_top_of_nonneg hQr.le ?_, ENNReal.rpow_lt_top_of_nonneg hQr.le ?_⟩))
  · refine ne_of_lt <| (eLpNorm_congr_ae ?_).trans_lt (hu.eLpNorm_eLpNorm_lt_top t₀ ht₀.2)
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    rw [ite_eq_left hs.2.le]
  · have htr := eLpNorm_comp_add_right_restrict_preimage (mu := volume) (p := Q)
      (fun s ↦ eLpNorm (v s) R volume) (-t₀) (Ico 0 (T'' - t₀))
    rw [preimage_add_const_Ico, sub_neg_eq_add, sub_neg_eq_add, zero_add, sub_add_cancel] at htr
    refine ne_of_lt <| (eLpNorm_congr_ae ?_).trans_lt
      (htr.trans_lt (hv.eLpNorm_eLpNorm_lt_top _ (sub_lt_iff_lt_add'.2 hT'')))
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    rw [ite_le_eq_sub h0 hs.1, sub_eq_add_neg]

/-- The time integral of a function `G` along the glued curve over `[0, t]`, `t ≥ t₀`, is its
integral along `u` over `[0, t₀]` plus its integral along `v` over `[0, t - t₀]`. -/
private theorem intervalIntegral_ite_le (G : Lp ℂ 2 (volume : Measure E) → ℂ)
    (h0 : v 0 = u t₀) (ht₀ : 0 ≤ t₀) {t : ℝ} (ht : t₀ ≤ t)
    (hGu : IntervalIntegrable (fun s ↦ G (u s)) volume 0 t₀)
    (hGv : IntervalIntegrable (fun s ↦ G (v s)) volume 0 (t - t₀)) :
    ∫ s in 0..t, G (if s ≤ t₀ then u s else v (s - t₀)) =
      (∫ s in 0..t₀, G (u s)) + ∫ s in 0..t - t₀, G (v s) := by
  have e₁ : EqOn (fun s ↦ G (if s ≤ t₀ then u s else v (s - t₀))) (fun s ↦ G (u s))
      (uIcc 0 t₀) := fun s hs ↦ by
    rw [uIcc_of_le ht₀] at hs
    simp only [ite_eq_left hs.2]
  have e₂ : EqOn (fun s ↦ G (if s ≤ t₀ then u s else v (s - t₀))) (fun s ↦ G (v (s - t₀)))
      (uIcc t₀ t) := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    simp only [ite_le_eq_sub h0 hs.1]
  have hGv' := hGv.comp_sub_right t₀
  rw [zero_add, sub_add_cancel] at hGv'
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_congr (e₁.mono uIoc_subset_uIcc)).2 hGu)
      ((intervalIntegrable_congr (e₂.mono uIoc_subset_uIcc)).2 hGv'),
    intervalIntegral.integral_congr e₁, intervalIntegral.integral_congr e₂,
    intervalIntegral.integral_comp_sub_right (fun s ↦ G (v s)), sub_self]

/-- **Gluing two solutions.** Let `u` be a solution on `[0, T)`, let `t₀ < T`, and let `v` be a
solution on `[0, T')` with `v(0) = u(t₀)`. If the nonlinear terms of `u` on `(0, t₀]` and of `v` on
every `(0, t]` with `t < T'` are integrable, then the curve equal to `u` up to `t₀` and to
`v(· - t₀)` after `t₀` is a solution on `[0, t₀ + T')`. For `t₀ < 0` this curve is `v` restarted
at `-t₀` on `[0, t₀ + T')`, and `u` plays no role. -/
theorem IsNLSSolution.glue (hu : IsNLSSolution μ α T u)
    (hgu : ∀ φ : 𝓢(E, ℂ), IntegrableOn
      (fun s ↦ ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((u s : E → ℂ) x)⟫_ℂ)
      (Ioc 0 t₀))
    (hv : IsNLSSolution μ α T' v)
    (hgv : ∀ φ : 𝓢(E, ℂ), ∀ t < T', IntegrableOn
      (fun s ↦ ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((v s : E → ℂ) x)⟫_ℂ)
      (Ioc 0 t))
    (ht₀ : t₀ < T) (h0 : v 0 = u t₀) :
    IsNLSSolution μ α (t₀ + T') fun t ↦ if t ≤ t₀ then u t else v (t - t₀) := by
  rcases lt_or_ge t₀ 0 with hneg | hnn
  · -- For `t₀ < 0` the glued curve is `v` restarted at `-t₀`.
    have h := hv.comp_add_const hgv (neg_nonneg.2 hneg.le)
    rw [sub_neg_eq_add, add_comm] at h
    refine h.congr fun t ht ↦ ?_
    rw [ite_eq_right (not_le.2 (hneg.trans_le ht.1)), sub_eq_add_neg]
  replace ht₀ : t₀ ∈ Ico 0 T := ⟨hnn, ht₀⟩
  have hw : ContinuousOn (fun t ↦ if t ≤ t₀ then u t else v (t - t₀)) (Ico 0 (t₀ + T')) := by
    have hle : {s : ℝ | s ≤ t₀} = Iic t₀ := rfl
    have hgt : {s : ℝ | ¬s ≤ t₀} = Ioi t₀ := by
      ext s
      simp
    refine ContinuousOn.if (fun s hs ↦ ?_) ?_ ?_
    · rw [hle, frontier_Iic] at hs
      rw [mem_singleton_iff.1 hs.2, sub_self, h0]
    · rw [hle, closure_Iic]
      exact hu.continuousOn.mono fun s hs ↦ ⟨hs.1.1, hs.2.trans_lt ht₀.2⟩
    · rw [hgt, closure_Ioi]
      exact hv.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun s hs ↦ ⟨sub_nonneg.2 hs.2, sub_lt_iff_lt_add'.2 hs.1.2⟩
  refine ⟨hw, fun T'' hT'' ↦ eLpNorm_eLpNorm_ite_le_lt_top hu hv ht₀ h0 hw hT'', fun φ t ht ↦ ?_⟩
  rcases lt_or_ge t t₀ with htt₀ | htt₀
  · -- Before the gluing time the curve is `u`.
    exact ((hu.mono ht₀.2.le).congr (v := fun t ↦ if t ≤ t₀ then u t else v (t - t₀))
      fun s hs ↦ (ite_eq_left hs.2.le).symm).inner_toLp_eq φ t ⟨ht.1, htt₀⟩
  -- After it, add the formulation of `v` at `t - t₀` to that of `u` at `t₀`.
  have htT' : t - t₀ ∈ Ico 0 T' := ⟨sub_nonneg.2 htt₀, sub_lt_iff_lt_add'.2 ht.2⟩
  have hv' := hv.inner_toLp_eq φ (t - t₀) htT'
  have hu' := hu.inner_toLp_eq φ t₀ ht₀
  rw [h0] at hv'
  simp only [← intervalIntegral.integral_of_le ht₀.1, ← intervalIntegral.integral_of_le htT'.1,
    ← intervalIntegral.integral_of_le ht.1] at hu' hv' ⊢
  generalize (Δ φ).toLp 2 volume = ψ at hu' hv' ⊢
  rw [ite_le_eq_sub h0 htt₀, ite_eq_left ht₀.1,
    intervalIntegral_ite_le (fun f ↦ ⟪ψ, f⟫_ℂ) h0 ht₀.1 htt₀
      (hu.intervalIntegrable_inner _ ht₀) (hv.intervalIntegrable_inner _ htT'),
    intervalIntegral_ite_le
      (fun f ↦ ∫ x, ⟪φ x, Semilinear.powerNonlinearity μ (α + 1) ((f : E → ℂ) x)⟫_ℂ) h0 ht₀.1 htt₀
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1).2 (hgu φ))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htT'.1).2 (hgv φ _ htT'.2)), hv', hu']
  ring

/-! ### Up to the mass-critical power -/

/-- **Restarting a solution up to the mass-critical power.** For `α > 0` in dimension `d ≥ 1`
with `dα ≤ 4`, if `u` is a solution on `[0, T)` and `t₀ ≥ 0`, then `t ↦ u(t + t₀)` is a solution
on `[0, T - t₀)`. -/
theorem IsNLSSolution.comp_add_const_of_mul_le_four (hu : IsNLSSolution μ α T u) (hα : 0 < α)
    (hE : 0 < finrank ℝ E) (hd : finrank ℝ E * α ≤ 4) (ht₀ : 0 ≤ t₀) :
    IsNLSSolution μ α (T - t₀) fun t ↦ u (t + t₀) :=
  hu.comp_add_const (fun φ _ ht ↦ hu.integrableOn_integral_inner_powerNonlinearity hα hE hd φ ht)
    ht₀

/-- **Gluing two solutions up to the mass-critical power.** For `α > 0` in dimension `d ≥ 1` with
`dα ≤ 4`, let `u` be a solution on `[0, T)`, let `t₀ < T`, and let `v` be a solution on `[0, T')`
with `v(0) = u(t₀)`. Then the curve equal to `u` up to `t₀` and to `v(· - t₀)` after `t₀` is a
solution on `[0, t₀ + T')`. -/
theorem IsNLSSolution.glue_of_mul_le_four (hu : IsNLSSolution μ α T u)
    (hv : IsNLSSolution μ α T' v) (hα : 0 < α) (hE : 0 < finrank ℝ E)
    (hd : finrank ℝ E * α ≤ 4) (ht₀ : t₀ < T) (h0 : v 0 = u t₀) :
    IsNLSSolution μ α (t₀ + T') fun t ↦ if t ≤ t₀ then u t else v (t - t₀) :=
  hu.glue (fun φ ↦ hu.integrableOn_integral_inner_powerNonlinearity hα hE hd φ ht₀) hv
    (fun φ _ ht ↦ hv.integrableOn_integral_inner_powerNonlinearity hα hE hd φ ht) ht₀ h0

end TauCeti
