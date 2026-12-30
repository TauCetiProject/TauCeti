/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Ball
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Bounded maps with vanishing gradient in the limit

Let `u j` be maps on a connected open set `Ω` with values in a compact set `K`, whose weak
derivatives `D j` tend to zero in `Lᵖ` of every compact subset of `Ω`, `1 ≤ p ≤ ∞`. Then a
subsequence of `u j` converges to a constant `c ∈ K` in the same sense
(`TauCeti.exists_strictMono_tendsto_eLpNorm_sub_const`). No regularity of the boundary of `Ω` is
assumed, and `Ω` may be unbounded.

On a ball this follows from the Poincaré–Wirtinger inequality
(`TauCeti.HasWeakFDerivOn.eLpNorm_sub_setAverage_ball_le`), since the averages lie in a bounded set.
If the `u j` converge to `c` on a ball that meets another one, then the averages over the second
ball also tend to `c`. So the points near which `u j → c` form a set that is open and relatively
closed in `Ω`.

## Main results

* `TauCeti.exists_strictMono_tendsto_eLpNorm_sub_const`: the convergence of a subsequence.
-/

public section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens E} {u : ℕ → E → F}
  {D : ℕ → E → E →L[ℝ] F} {c : F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] [NormedSpace ℝ F] in
/-- Constants converge in `Lᵖ` of a set of positive finite measure exactly when they converge. -/
private theorem tendsto_eLpNorm_const_sub_iff {a : ℕ → F} {T : Set E} (hp : p ≠ 0)
    (hT : μ T ≠ 0) (hT' : μ T ≠ ∞) :
    Tendsto (fun j ↦ eLpNorm (fun _ : E ↦ a j - c) p (μ.restrict T)) atTop (𝓝 0) ↔
      Tendsto a atTop (𝓝 c) := by
  have hm : μ T ^ (1 / p.toReal) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hT, hT']
  have hm' : μ T ^ (1 / p.toReal) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hT'
  have hT₀ : μ.restrict T ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  simp only [eLpNorm_const _ hp hT₀, Measure.restrict_apply_univ, tendsto_iff_edist_tendsto_0,
    eDist_eq_eNorm_sub]
  generalize μ T ^ (1 / p.toReal) = m at hm hm'
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using ENNReal.Tendsto.mul_const h (.inr hm')⟩
  simpa [mul_assoc, ENNReal.mul_inv_cancel hm hm'] using
    ENNReal.Tendsto.mul_const h (.inr (ENNReal.inv_ne_top.2 hm))

/-- The oscillation over a ball tends to zero with the weak derivatives. -/
private theorem tendsto_eLpNorm_sub_setAverage_ball (hp : 1 ≤ p)
    (hD : ∀ j, HasWeakFDerivOn μ Ω (u j) (D j))
    {x : E} {r : ℝ} (hB : ball x r ⊆ Ω)
    (hD0 : Tendsto (fun j ↦ eLpNorm (D j) p (μ.restrict (ball x r))) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (fun y ↦ u j y - ⨍ z in ball x r, u j z ∂μ) p
      (μ.restrict (ball x r))) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * r)) hD0
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun j ↦ ((hD j).eLpNorm_sub_setAverage_ball_le hB hp).trans ?_
  gcongr

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Convergence on compact subsets of `Ω` gives convergence on the balls whose closed balls lie in
`Ω`. -/
private theorem tendsto_eLpNorm_ball_of_closedBall_subset
    (hD0 : ∀ S : Set E, IsCompact S → S ⊆ Ω →
      Tendsto (fun j ↦ eLpNorm (D j) p (μ.restrict S)) atTop (𝓝 0)) {x : E} {r : ℝ}
    (hB : closedBall x r ⊆ Ω) :
    Tendsto (fun j ↦ eLpNorm (D j) p (μ.restrict (ball x r))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hD0 _ (isCompact_closedBall x r) hB) (fun _ ↦ zero_le)
    fun j ↦ eLpNorm_mono_measure _ (Measure.restrict_mono_set μ ball_subset_closedBall)

/-- If the weak derivatives tend to zero and `u j → c` on a part of positive measure of a ball,
then `u j → c` on the ball. -/
private theorem tendsto_eLpNorm_sub_const_ball (hp : 1 ≤ p)
    (hD : ∀ j, HasWeakFDerivOn μ Ω (u j) (D j))
    {x : E} {r : ℝ} (hB : ball x r ⊆ Ω)
    (hD0 : Tendsto (fun j ↦ eLpNorm (D j) p (μ.restrict (ball x r))) atTop (𝓝 0))
    {T : Set E} (hTB : T ⊆ ball x r) (hT : μ T ≠ 0)
    (h : Tendsto (fun j ↦ eLpNorm (fun y ↦ u j y - c) p (μ.restrict T)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLpNorm (fun y ↦ u j y - c) p (μ.restrict (ball x r))) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hosc := tendsto_eLpNorm_sub_setAverage_ball hp hD hB hD0
  -- The averages over the ball tend to `c`, as seen on `T`.
  have havg : Tendsto (fun j ↦ ⨍ z in ball x r, u j z ∂μ) atTop (𝓝 c) := by
    refine (tendsto_eLpNorm_const_sub_iff hp0 hT (measure_ne_top_of_subset hTB
      measure_ball_lt_top.ne)).1 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h.add hosc) (fun _ ↦ zero_le) fun j ↦ ?_)
    calc _ = eLpNorm ((fun y ↦ u j y - c) - fun y ↦ u j y - ⨍ z in ball x r, u j z ∂μ) p
          (μ.restrict T) := by simp [Pi.sub_def]
      _ ≤ _ := (eLpNorm_sub_le hp).trans <| by
          gcongr
  have hconst := (tendsto_eLpNorm_const_sub_iff (E := E) (μ := μ) hp0
    (fun h0 ↦ hT (measure_mono_null hTB h0)) measure_ball_lt_top.ne).2 havg
  simpa [Pi.add_def] using tendsto_eLpNorm_add_of_tendsto hosc hconst

/-- If the weak derivatives tend to zero, `Ω` is connected and `u j → c` on a ball in `Ω`, then
`u j → c` on every compact subset of `Ω`. -/
private theorem tendsto_eLpNorm_sub_const_of_isCompact (hp : 1 ≤ p)
    (hΩ : IsPreconnected (Ω : Set E)) (hD : ∀ j, HasWeakFDerivOn μ Ω (u j) (D j))
    (hD0 : ∀ S : Set E, IsCompact S → S ⊆ Ω →
      Tendsto (fun j ↦ eLpNorm (D j) p (μ.restrict S)) atTop (𝓝 0))
    {x₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀) (hB₀ : ball x₀ r₀ ⊆ Ω)
    (h : Tendsto (fun j ↦ eLpNorm (fun y ↦ u j y - c) p (μ.restrict (ball x₀ r₀))) atTop (𝓝 0))
    {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    Tendsto (fun j ↦ eLpNorm (fun y ↦ u j y - c) p (μ.restrict S)) atTop (𝓝 0) := by
  -- The points near which `u j → c` form a set that is open and relatively closed in `Ω`.
  let A : Set E := {x | ∃ r > 0, Tendsto (fun j ↦ eLpNorm (fun y ↦ u j y - c) p
    (μ.restrict (ball x r))) atTop (𝓝 0)}
  have hmono {s t : Set E} (hst : s ⊆ t)
      (ht : Tendsto (fun j ↦ eLpNorm (fun y ↦ u j y - c) p (μ.restrict t)) atTop (𝓝 0)) :
      Tendsto (fun j ↦ eLpNorm (fun y ↦ u j y - c) p (μ.restrict s)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
      fun j ↦ eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hst)
  have hA : IsOpen A := Metric.isOpen_iff.2 fun x ⟨r, hr, hx⟩ ↦ ⟨r, hr, fun y hy ↦
    ⟨r - dist y x, sub_pos.2 hy, hmono (ball_subset_ball' (by linarith)) hx⟩⟩
  have hΩA : (Ω : Set E) ⊆ A := by
    refine hΩ.subset_of_closure_inter_subset hA ⟨x₀, hB₀ (mem_ball_self hr₀), r₀, hr₀, h⟩ ?_
    rintro x ⟨hxA, hxΩ⟩
    obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hxΩ)
    obtain ⟨y, hyx, s, hs, hy⟩ := mem_closure_iff.1 hxA _ isOpen_ball (mem_ball_self hr)
    exact ⟨r, hr, tendsto_eLpNorm_sub_const_ball hp hD (ball_subset_closedBall.trans hB)
      (tendsto_eLpNorm_ball_of_closedBall_subset hD0 hB) inter_subset_left
      ((isOpen_ball.inter isOpen_ball).measure_ne_zero μ ⟨y, hyx, mem_ball_self hs⟩)
      (hmono inter_subset_right hy)⟩
  -- Finitely many of these balls cover `S`.
  choose! r hr hrA using fun x (hx : x ∈ S) ↦ hΩA (hSΩ hx)
  obtain ⟨t, htS, ht⟩ := hS.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x hx)
  refine hmono ht (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum t fun x hx ↦ hrA x (htS x hx)) (fun _ ↦ zero_le)
    fun j ↦ eLpNorm_restrict_biUnion_finset_le _ hp t _)

/-- **Bounded maps whose weak derivatives tend to zero subconverge to a constant.** On a connected
open set `Ω` let `u j` be maps with values in a compact set `K` almost everywhere, with weak
derivatives `D j → 0` in `Lᵖ(S)` for every compact `S ⊆ Ω`, where `1 ≤ p ≤ ∞`. Then there are
`c ∈ K` and a subsequence that converges to `c` in `Lᵖ(S)` for every compact `S ⊆ Ω`. -/
theorem exists_strictMono_tendsto_eLpNorm_sub_const (hp : 1 ≤ p) (hΩ : IsConnected (Ω : Set E))
    {K : Set F} (hK : IsCompact K) (huK : ∀ j, ∀ᵐ x ∂μ.restrict Ω, u j x ∈ K)
    (hD : ∀ j, HasWeakFDerivOn μ Ω (u j) (D j))
    (hD0 : ∀ S : Set E, IsCompact S → S ⊆ Ω →
      Tendsto (fun j ↦ eLpNorm (D j) p (μ.restrict S)) atTop (𝓝 0)) :
    ∃ c ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ S : Set E, IsCompact S → S ⊆ Ω →
      Tendsto (fun j ↦ eLpNorm (fun x ↦ u (φ j) x - c) p (μ.restrict S)) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨r₀, hr₀, hB₀'⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx₀)
  have hB₀ := ball_subset_closedBall.trans hB₀'
  have hosc := tendsto_eLpNorm_sub_setAverage_ball hp hD hB₀
    (tendsto_eLpNorm_ball_of_closedBall_subset hD0 hB₀')
  -- At almost every point of the ball, a subsequence of `u j` is asymptotic to the averages.
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (g := 0)
    (f := fun j y ↦ u j y - ⨍ z in ball x₀ r₀, u j z ∂μ) hp0
    (by simpa using hosc)).exists_seq_tendsto_ae
  have : (ae (μ.restrict (ball x₀ r₀))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos μ x₀ hr₀).ne'
  obtain ⟨x, hx, hxK⟩ := (hae.and (ae_all_iff.2 fun j ↦
    ae_restrict_of_ae_restrict_of_subset hB₀ (huK j))).exists
  obtain ⟨c, hc, ψ, hψ, hψc⟩ := hK.tendsto_subseq fun j ↦ hxK (φ j)
  have hφψ := hφ.comp hψ
  have havg : Tendsto (fun j ↦ ⨍ z in ball x₀ r₀, u (φ (ψ j)) z ∂μ) atTop (𝓝 c) := by
    simpa using hψc.sub (hx.comp hψ.tendsto_atTop)
  have hconst := (tendsto_eLpNorm_const_sub_iff (E := E) (μ := μ) hp0
    (measure_ball_pos μ x₀ hr₀).ne' measure_ball_lt_top.ne).2 havg
  refine ⟨c, hc, φ ∘ ψ, hφψ, fun S hS hSΩ ↦ tendsto_eLpNorm_sub_const_of_isCompact hp
    hΩ.isPreconnected (fun j ↦ hD _) (fun S hS hSΩ ↦ (hD0 S hS hSΩ).comp hφψ.tendsto_atTop)
    hr₀ hB₀ ?_ hS hSΩ⟩
  simpa [Pi.add_def] using
    tendsto_eLpNorm_add_of_tendsto (hosc.comp hφψ.tendsto_atTop) hconst

end TauCeti
