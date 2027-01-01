/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.MeanValue.LowerBound
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

/-!
# A mountain pass theorem on convex sets

Let `K` be a closed convex set in a real Hilbert space and let `W` be a function on `K` with a
continuous derivative `W'` within `K`. A point `x ∈ K` is **stationary** for `W` on `K` when
`W' x (y - x) ≤ 0` for every `y ∈ K`: to first order, `W` does not increase from `x` into `K`. Every
maximiser is stationary, and at an interior point this says that `W' x = 0`. This file finds
stationary points which are not maximisers, by a form of the mountain pass theorem of Ambrosetti and
Rabinowitz on convex sets: between two maximisers, one of them isolated, there is a pass. It
needs no second derivative and no Lipschitz bound for `W'`, and it takes the boundary of `K` into
account.

Some compactness is needed: `K` is compact modulo an additive subgroup `Λ` of translations which
preserve `K`, `W` and `W'`. For compact `K` take `Λ = ⊥`.

* `TauCeti.joinedIn_inter_lt_of_forall_exists_pos`: if there is no stationary point with `W ≤ c`,
  then any two points of the superlevel `K ∩ {c < W}` are joined by a path in it.
* `TauCeti.exists_lt_forall_le_zero_of_isMaxOn`: if `W` has two maximisers on `K`, one of which is
  an isolated maximiser, then it has a stationary point which is not a maximiser.

The first statement is proved by deforming paths. The map `x ↦ P (x + ∇W x) - x`, where `P` is the
metric projection onto `K`, is a continuous field of directions pointing into `K` along which `W`
increases, and it vanishes exactly at the stationary points. Moving by a small multiple of it, cut
off above the level `c`, raises `W` by a fixed amount `δ` on `{W ≤ c}`. So a path in `K` on which
`W > c - n δ`, such as a segment, is moved in `n` steps to a path on which `W > c`.

This is the usual deformation argument for minimax theorems. Two points differ from the classical
setting: paths are moved by discrete projected gradient steps instead of the flow of a
pseudo-gradient field, and compactness modulo `Λ` replaces the Palais-Smale condition.

## References

* A. Ambrosetti and P. H. Rabinowitz, *Dual variational methods in critical point theory and
  applications*, J. Funct. Anal. 14 (1973), 349–381, for the mountain pass theorem.
* M. Struwe, *Variational Methods*, Springer, Chapter II, the section *Ljusternik-Schnirelman Theory
  on Convex Sets*, for critical point theory on closed convex sets.
-/

public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace unitInterval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : Set E} {W : E → ℝ} {W' : E → StrongDual ℝ E}

/-- The projected gradient step `P (x + ∇W x) - x`, where `P` is the metric projection onto `K`. -/
private noncomputable def projStep (K : Set E) (W' : E → StrongDual ℝ E) (x : E) : E :=
  metricProj K (x + (InnerProductSpace.toDual ℝ E).symm (W' x)) - x

private theorem add_smul_projStep_mem (hKc : IsClosed K) (hK : Convex ℝ K) {x : E} (hx : x ∈ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • projStep K W' x ∈ K :=
  hK.add_smul_sub_mem hx (metricProj_mem ⟨x, hx⟩ hKc.isComplete hK _) ht

/-- `W` increases in the direction of the projected gradient step. -/
private theorem norm_sq_projStep_le (hKc : IsClosed K) (hK : Convex ℝ K) {x : E} (hx : x ∈ K) :
    ‖projStep K W' x‖ ^ 2 ≤ W' x (projStep K W' x) := by
  set g := (InnerProductSpace.toDual ℝ E).symm (W' x)
  have hg (v : E) : W' x v = ⟪g, v⟫ := InnerProductSpace.toDual_symm_apply.symm
  have h := inner_sub_metricProj_sub_metricProj_nonpos hKc.isComplete hK (x + g) hx
  have h₁ : x + g - metricProj K (x + g) = g - projStep K W' x := by
    rw [projStep]; abel
  have h₂ : x - metricProj K (x + g) = -projStep K W' x := by
    rw [projStep]; abel
  rw [h₁, h₂, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at h
  rw [hg]
  linarith

/-- The projected gradient step does not vanish at a point which is not stationary. -/
private theorem projStep_ne_zero (hKc : IsClosed K) (hK : Convex ℝ K) {x : E}
    (h : ∃ y ∈ K, 0 < W' x (y - x)) : projStep K W' x ≠ 0 := by
  obtain ⟨y, hy, hpos⟩ := h
  intro h₀
  have h := inner_sub_metricProj_sub_metricProj_nonpos hKc.isComplete hK
    (x + (InnerProductSpace.toDual ℝ E).symm (W' x)) hy
  rw [sub_eq_zero.1 h₀, add_sub_cancel_left, InnerProductSpace.toDual_symm_apply] at h
  exact hpos.not_ge h

private theorem continuousOn_projStep (hKc : IsClosed K) (hK : Convex ℝ K)
    (hW' : ContinuousOn W' K) : ContinuousOn (projStep K W') K :=
  ((hKc.isComplete.lipschitzWith_one_metricProj hK).continuous.comp_continuousOn
    (continuousOn_id.add ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      hW'))).sub continuousOn_id

/-- The projected gradient step is invariant under a translation preserving `K` and `W'`. -/
private theorem projStep_add (hKc : IsClosed K) (hK : Convex ℝ K) {x v : E} (hx : x ∈ K)
    (hv : ∀ y ∈ K, y + v ∈ K) (hv' : ∀ y ∈ K, y - v ∈ K) (hW' : W' (x + v) = W' x) :
    projStep K W' (x + v) = projStep K W' x := by
  have hne : K.Nonempty := ⟨x, hx⟩
  set g := (InnerProductSpace.toDual ℝ E).symm (W' x)
  have h : metricProj K (x + v + g) = metricProj K (x + g) + v := by
    refine metricProj_eq_of_forall_inner_sub_sub_nonpos
      (hv _ (metricProj_mem hne hKc.isComplete hK _)) fun z hz ↦ ?_
    have h := inner_sub_metricProj_sub_metricProj_nonpos hKc.isComplete hK (x + g) (hv' z hz)
    rwa [show x + v + g - (metricProj K (x + g) + v) = x + g - metricProj K (x + g) by abel,
      show z - (metricProj K (x + g) + v) = z - v - metricProj K (x + g) by abel]
  rw [projStep, projStep, hW', h]
  abel

variable {Λ : AddSubgroup E} {C : Set E} {c : ℝ}

/-- Near the sublevel `{W ≤ c}`, if it contains no stationary point, `W` increases at a uniform rate
along projected gradient steps of a uniform length. -/
private theorem exists_uniform_rate (hKc : IsClosed K) (hK : Convex ℝ K)
    (hWc : ContinuousOn W K) (hW' : ContinuousOn W' K) (hΛK : ∀ v ∈ Λ, ∀ x ∈ K, x + v ∈ K)
    (hΛW : ∀ v ∈ Λ, ∀ x ∈ K, W (x + v) = W x) (hΛW' : ∀ v ∈ Λ, ∀ x ∈ K, W' (x + v) = W' x)
    (hC : IsCompact C) (hCK : C ⊆ K) (hΛC : ∀ x ∈ K, ∃ v ∈ Λ, x + v ∈ C)
    (hpos : ∀ x ∈ K, W x ≤ c → ∃ y ∈ K, 0 < W' x (y - x)) :
    ∃ ρ > 0, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, W x ≤ c + ρ → ∀ t ∈ Icc 0 τ,
      ρ ≤ W' (x + t • projStep K W' x) (projStep K W' x) := by
  -- `h t x` is positive at `t = 0`, so it is bounded below for small `t` on the compact set `C`.
  let h : ℝ → E → ℝ := fun t x ↦
    W' (x + t • projStep K W' x) (projStep K W' x) + max (W x - c) 0
  have hV := continuousOn_projStep hKc hK hW'
  have hmaps : MapsTo (fun z : ℝ × E ↦ z.2 + z.1 • projStep K W' z.2) (Icc 0 1 ×ˢ K) K :=
    fun z hz ↦ add_smul_projStep_mem hKc hK hz.2 hz.1
  have hV₂ : ContinuousOn (fun z : ℝ × E ↦ projStep K W' z.2) (Icc 0 1 ×ˢ K) :=
    hV.comp continuousOn_snd mapsTo_snd_prod
  have hcont : ContinuousOn (fun z : ℝ × E ↦ h z.1 z.2) (Icc 0 1 ×ˢ K) :=
    ((hW'.comp (continuousOn_snd.add (continuousOn_fst.smul hV₂)) hmaps).clm_apply hV₂).add
      (((hWc.comp continuousOn_snd mapsTo_snd_prod).sub continuousOn_const).sup continuousOn_const)
  have h₀ : ∀ x ∈ K, 0 < h 0 x := fun x hx ↦ by
    have hle := norm_sq_projStep_le (W' := W') hKc hK hx
    simp only [h, zero_smul, add_zero]
    rcases le_or_gt (W x) c with hxc | hxc
    · have := pow_pos (norm_pos_iff.2 (projStep_ne_zero hKc hK (hpos x hx hxc))) 2
      linarith [le_max_right (W x - c) 0]
    · linarith [le_max_left (W x - c) 0, sq_nonneg ‖projStep K W' x‖]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨κ, hκ, hκC⟩ : ∃ κ > 0, ∀ x ∈ C, κ ≤ h 0 x := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · have h₁ : ContinuousOn (h 0) C :=
        hcont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨h0I, hCK hx⟩
      obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn hne h₁
      exact ⟨h 0 x, h₀ x (hCK hx), fun y hy ↦ hmin hy⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ C, x ∈ K → t ∈ Icc (0 : ℝ) 1 → κ / 2 < h t x := by
    refine hC.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hlt : κ / 2 < h 0 x := by linarith [hκC x hx]
    have h₁ : ∀ᶠ z : ℝ × E in 𝓝[Icc 0 1 ×ˢ K] (0, x), κ / 2 < h z.1 z.2 :=
      (hcont (0, x) ⟨h0I, hCK hx⟩).eventually (lt_mem_nhds hlt)
    filter_upwards [eventually_nhdsWithin_iff.1 h₁] with z hz hzK hzI
    exact hz ⟨hzI, hzK⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨κ / 4, by positivity, min (ε / 2) 1, ⟨by positivity, min_le_right _ _⟩,
    fun x hx hxc t ht ↦ ?_⟩
  obtain ⟨v, hv, hxv⟩ := hΛC x hx
  have hstep : projStep K W' (x + v) = projStep K W' x :=
    projStep_add hKc hK hx (hΛK v hv)
      (fun y hy ↦ by simpa [sub_eq_add_neg] using hΛK (-v) (neg_mem hv) y hy) (hΛW' v hv x hx)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have htε : dist t 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left _ _)]
  have key := hball htε (x + v) hxv (hΛK v hv x hx) htI
  simp only [h] at key
  rw [hstep, hΛW v hv x hx, add_right_comm,
    hΛW' v hv _ (add_smul_projStep_mem hKc hK hx htI)] at key
  have : max (W x - c) 0 ≤ κ / 4 := max_le (by linarith) (by positivity)
  linarith

/-- **The deformation.** If there is no stationary point with `W ≤ c`, then `K` can be deformed in
itself so that `W` does not decrease along the deformation and the final map raises it by a fixed
amount on `{W ≤ c}`. -/
private theorem exists_deformation (hKc : IsClosed K) (hK : Convex ℝ K)
    (hW : ∀ x ∈ K, HasFDerivWithinAt W (W' x) K x) (hW' : ContinuousOn W' K)
    (hΛK : ∀ v ∈ Λ, ∀ x ∈ K, x + v ∈ K) (hΛW : ∀ v ∈ Λ, ∀ x ∈ K, W (x + v) = W x)
    (hΛW' : ∀ v ∈ Λ, ∀ x ∈ K, W' (x + v) = W' x)
    (hC : IsCompact C) (hCK : C ⊆ K) (hΛC : ∀ x ∈ K, ∃ v ∈ Λ, x + v ∈ C)
    (hpos : ∀ x ∈ K, W x ≤ c → ∃ y ∈ K, 0 < W' x (y - x)) :
    ∃ δ > 0, ∃ f : E → E, ContinuousOn f K ∧ MapsTo f K K ∧
      (∀ x ∈ K, W x ≤ c → W x + δ ≤ W (f x)) ∧
      ∀ x ∈ K, JoinedIn (K ∩ {y | W x ≤ W y}) x (f x) := by
  have hWc : ContinuousOn W K := fun x hx ↦ (hW x hx).continuousWithinAt
  obtain ⟨ρ, hρ, τ, hτ, hrate⟩ :=
    exists_uniform_rate hKc hK hWc hW' hΛK hΛW hΛW' hC hCK hΛC hpos
  -- The length of the step at `x`: `τ` for `W x ≤ c` and `0` for `W x ≥ c + ρ`.
  let χ : E → ℝ := fun x ↦ τ * max 0 (min 1 ((c + ρ - W x) / ρ))
  have hχ₀ (x : E) : 0 ≤ χ x := mul_nonneg hτ.1.le (le_max_left _ _)
  have hχτ (x : E) : χ x ≤ τ :=
    mul_le_of_le_one_right hτ.1.le (max_le zero_le_one (min_le_left _ _))
  have hχ (x : E) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      x + (t * χ x) • projStep K W' x ∈ K ∧
        W x + ρ * (t * χ x) ≤ W (x + (t * χ x) • projStep K W' x) := by
    have hs₀ : 0 ≤ t * χ x := mul_nonneg ht.1 (hχ₀ x)
    have hsτ : t * χ x ≤ τ := (mul_le_of_le_one_left (hχ₀ x) ht.2).trans (hχτ x)
    have hmem (r : ℝ) (hr : r ∈ Icc 0 (t * χ x)) : x + r • projStep K W' x ∈ K :=
      add_smul_projStep_mem hKc hK hx ⟨hr.1, hr.2.trans (hsτ.trans hτ.2)⟩
    refine ⟨hmem _ ⟨hs₀, le_rfl⟩, ?_⟩
    rcases le_or_gt (W x) (c + ρ) with hxc | hxc
    · exact hK.add_mul_le_of_le_hasFDerivWithinAt_apply hW hs₀ hx (hmem _ ⟨hs₀, le_rfl⟩) fun r hr ↦
        hrate x hx hxc r ⟨hr.1, hr.2.trans hsτ⟩
    · have : χ x = 0 := by
        have : (c + ρ - W x) / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le
        simp only [χ, max_eq_left ((min_le_right _ _).trans this), mul_zero]
      simp [this]
  refine ⟨ρ * τ, mul_pos hρ hτ.1, fun x ↦ x + χ x • projStep K W' x, ?_, fun x hx ↦ ?_,
    fun x hx hxc ↦ ?_, fun x hx ↦ ?_⟩
  · exact continuousOn_id.add ((continuousOn_const.mul (continuousOn_const.sup
      (continuousOn_const.inf ((continuousOn_const.sub hWc).div_const ρ)))).smul
        (continuousOn_projStep hKc hK hW'))
  · simpa using (hχ x hx 1 ⟨zero_le_one, le_rfl⟩).1
  · have h₁ : χ x = τ := by
      have : 1 ≤ (c + ρ - W x) / ρ := (one_le_div hρ).2 (by linarith)
      simp only [χ, min_eq_left this, max_eq_right zero_le_one, mul_one]
    have h := (hχ x hx 1 ⟨zero_le_one, le_rfl⟩).2
    simpa only [one_mul, h₁] using h
  · refine JoinedIn.ofLine (f := fun t : ℝ ↦ x + (t * χ x) • projStep K W' x)
      (by fun_prop) (by simp) (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h := hχ x hx t ht
    have : 0 ≤ ρ * (t * χ x) := mul_nonneg hρ.le (mul_nonneg ht.1 (hχ₀ x))
    exact ⟨h.1, mem_ofPred.2 (by linarith [h.2])⟩

/-- **If no stationary point has `W ≤ c`, the superlevel `{W > c}` is path connected.** Let `W` have
a continuous derivative `W'` within a closed convex set `K`, and let `K` be compact modulo a group
`Λ` of translations preserving `K`, `W` and `W'`. If no point of `K` with `W ≤ c` is stationary,
that is, if from every such point `x` the derivative is positive towards some `y ∈ K`, then any two
points of `K` with `W > c` are joined by a path in `K` along which `W > c`. -/
theorem joinedIn_inter_lt_of_forall_exists_pos (hKc : IsClosed K) (hK : Convex ℝ K)
    (hW : ∀ x ∈ K, HasFDerivWithinAt W (W' x) K x) (hW' : ContinuousOn W' K)
    (hΛK : ∀ v ∈ Λ, ∀ x ∈ K, x + v ∈ K) (hΛW : ∀ v ∈ Λ, ∀ x ∈ K, W (x + v) = W x)
    (hΛW' : ∀ v ∈ Λ, ∀ x ∈ K, W' (x + v) = W' x)
    (hC : IsCompact C) (hΛC : ∀ x ∈ K, ∃ v ∈ Λ, x + v ∈ C)
    (hpos : ∀ x ∈ K, W x ≤ c → ∃ y ∈ K, 0 < W' x (y - x)) {a b : E} (ha : a ∈ K) (hb : b ∈ K)
    (hac : c < W a) (hbc : c < W b) : JoinedIn (K ∩ {x | c < W x}) a b := by
  -- Replace `C` by its intersection with `K`.
  have hCK : C ∩ K ⊆ K := inter_subset_right
  have hCc : IsCompact (C ∩ K) := hC.inter_right hKc
  have hΛCK : ∀ x ∈ K, ∃ v ∈ Λ, x + v ∈ C ∩ K := fun x hx ↦
    (hΛC x hx).imp fun v hv ↦ ⟨hv.1, hv.2, hΛK v hv.1 x hx⟩
  obtain ⟨δ, hδ, f, hf, hfK, hfδ, hfj⟩ :=
    exists_deformation hKc hK hW hW' hΛK hΛW hΛW' hCc hCK hΛCK hpos
  -- If the superlevel above `e - δ` is path connected, then so is the superlevel above `e ≤ c`.
  have hstep (e : ℝ) (he : e ≤ c)
      (h : ∀ a ∈ K, ∀ b ∈ K, e - δ < W a → e - δ < W b → JoinedIn (K ∩ {x | e - δ < W x}) a b) :
      ∀ a ∈ K, ∀ b ∈ K, e < W a → e < W b → JoinedIn (K ∩ {x | e < W x}) a b := by
    intro a ha b hb hae hbe
    have hmono {x : E} (hx : e < W x) : K ∩ {y | W x ≤ W y} ⊆ K ∩ {y | e < W y} :=
      fun y hy ↦ ⟨hy.1, hx.trans_le hy.2⟩
    have hmid := (h a ha b hb (by linarith) (by linarith)).map (hf.mono inter_subset_left)
    refine ((hfj a ha).mono (hmono hae)).trans ((hmid.mono ?_).trans
      ((hfj b hb).mono (hmono hbe)).symm)
    rintro _ ⟨x, ⟨hx, hxe⟩, rfl⟩
    refine ⟨hfK hx, mem_ofPred.2 ?_⟩
    rw [mem_ofPred_eq] at hxe
    rcases le_or_gt (W x) c with hxc | hxc
    · linarith [hfδ x hx hxc]
    · exact (he.trans_lt hxc).trans_le (hfj x hx).target_mem.2
  have hdown (n : ℕ) (h : ∀ a ∈ K, ∀ b ∈ K, c - n * δ < W a → c - n * δ < W b →
      JoinedIn (K ∩ {x | c - n * δ < W x}) a b) :
      ∀ a ∈ K, ∀ b ∈ K, c < W a → c < W b → JoinedIn (K ∩ {x | c < W x}) a b := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      refine ih (hstep _ (by linarith [mul_nonneg n.cast_nonneg hδ.le]) ?_)
      have : c - n * δ - δ = c - (n + 1 : ℕ) * δ := by push_cast; ring
      rwa [this]
  -- `W` is bounded below on `K`, so a far enough superlevel is the convex set `K`.
  obtain ⟨m, hm⟩ : ∃ m, ∀ x ∈ K, m ≤ W x := by
    obtain ⟨m, hm⟩ := (hCc.image_of_continuousOn
      fun x hx ↦ ((hW x (hCK hx)).continuousWithinAt.mono hCK)).bddBelow
    refine ⟨m, fun x hx ↦ ?_⟩
    obtain ⟨v, hv, hxv⟩ := hΛCK x hx
    exact hΛW v hv x hx ▸ hm (mem_image_of_mem W hxv)
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - m) / δ)
  rw [div_lt_iff₀ hδ] at hn
  exact hdown n (fun a ha b hb _ _ ↦ JoinedIn.of_segment_subset fun x hx ↦
    have hx := hK.segment_subset ha hb hx
    ⟨hx, mem_ofPred.2 (by linarith [hm x hx])⟩) a ha b hb hac hbc

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- On the sphere of radius `r` about an isolated maximiser `a` of `W` on `K`, where `a` is the only
maximiser at distance less than `2 r`, the values of `W` stay away from the maximum. -/
private theorem exists_lt_forall_mem_sphere_le (hKc : IsClosed K) (hWc : ContinuousOn W K)
    (hΛK : ∀ v ∈ Λ, ∀ x ∈ K, x + v ∈ K) (hΛW : ∀ v ∈ Λ, ∀ x ∈ K, W (x + v) = W x)
    (hC : IsCompact C) (hΛC : ∀ x ∈ K, ∃ v ∈ Λ, x + v ∈ C) {a : E} {r : ℝ} (hr : 0 < r)
    (hmax : IsMaxOn W K a) (hiso : ∀ x ∈ K, dist x a < 2 * r → W x = W a → x = a) :
    ∃ c < W a, ∀ x ∈ sphere a r ∩ K, W x ≤ c := by
  by_contra! hcon
  -- Otherwise `W (x n) → W a` for points `x n` of the sphere, and `x n + v n → y` in `K`.
  obtain ⟨d, -, hda, hd⟩ := exists_seq_strictMono_tendsto' (sub_one_lt (W a))
  choose x hx hdx using fun n ↦ hcon (d n) (hda n).2
  choose v hv hxv using fun n ↦ hΛC (x n) (hx n).2
  obtain ⟨y, hy, φ, hφ, hlim⟩ := (hC.inter_right hKc).tendsto_subseq
    fun n ↦ ⟨hxv n, hΛK _ (hv n) _ (hx n).2⟩
  have hWy : W y = W a := by
    have h₁ : Tendsto (fun n ↦ W (x (φ n) + v (φ n))) atTop (𝓝 (W y)) :=
      (hWc y hy.2).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, .of_forall fun n ↦ hΛK _ (hv _) _ (hx _).2⟩)
    have h₂ : Tendsto (fun n ↦ W (x n)) atTop (𝓝 (W a)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hd tendsto_const_nhds (fun n ↦ (hdx n).le)
        fun n ↦ hmax (hx n).2
    refine tendsto_nhds_unique h₁ ((h₂.comp hφ.tendsto_atTop).congr fun n ↦ ?_)
    exact (hΛW _ (hv _) _ (hx _).2).symm
  -- So `y - v n` is a maximiser near the sphere, but not `a`.
  obtain ⟨n, hn⟩ := ((tendsto_iff_dist_tendsto_zero.1 hlim).eventually_lt_const hr).exists
  have hn' : dist (y - v (φ n)) (x (φ n)) < r := by
    rwa [dist_comm, ← dist_add_right _ _ (v (φ n)), sub_add_cancel]
  have hxn : dist (x (φ n)) a = r := (hx (φ n)).1
  have hmem : y - v (φ n) ∈ K := by
    simpa [sub_eq_add_neg] using hΛK _ (neg_mem (hv (φ n))) y hy.2
  have hWn : W (y - v (φ n)) = W a := by
    rw [← hWy, ← hΛW _ (hv (φ n)) _ hmem, sub_add_cancel]
  have heq := hiso _ hmem (by linarith [dist_triangle (y - v (φ n)) (x (φ n)) a]) hWn
  rw [heq, dist_comm, hxn] at hn'
  exact lt_irrefl _ hn'

/-- **A second stationary point.** Let `W` have a continuous derivative `W'` within a closed convex
set `K` of a real Hilbert space, and let `K` be compact modulo a group `Λ` of translations
preserving `K`, `W` and `W'`. If `a ≠ b` are maximisers of `W` on `K` and `a` is isolated among the
maximisers, then `W` has a stationary point `x` on `K`, `W' x (y - x) ≤ 0` for every `y ∈ K`, which
is not a maximiser. -/
theorem exists_lt_forall_le_zero_of_isMaxOn (hKc : IsClosed K) (hK : Convex ℝ K)
    (hW : ∀ x ∈ K, HasFDerivWithinAt W (W' x) K x) (hW' : ContinuousOn W' K)
    (hΛK : ∀ v ∈ Λ, ∀ x ∈ K, x + v ∈ K) (hΛW : ∀ v ∈ Λ, ∀ x ∈ K, W (x + v) = W x)
    (hΛW' : ∀ v ∈ Λ, ∀ x ∈ K, W' (x + v) = W' x)
    (hC : IsCompact C) (hΛC : ∀ x ∈ K, ∃ v ∈ Λ, x + v ∈ C) {a b : E}
    (ha : a ∈ K) (hmax : IsMaxOn W K a) (hiso : ∀ᶠ x in 𝓝[K] a, W x = W a → x = a)
    (hb : b ∈ K) (hab : W b = W a) (hne : b ≠ a) :
    ∃ x ∈ K, W x < W a ∧ ∀ y ∈ K, W' x (y - x) ≤ 0 := by
  by_contra! hcon
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hiso)
  have hbε : ε ≤ dist b a := not_lt.1 fun h ↦ hne (hball h hb hab)
  -- On the part of `K` at distance `ε / 2` from `a`, the values of `W` are at most some `c < W a`.
  obtain ⟨c, hca, hc⟩ := exists_lt_forall_mem_sphere_le hKc
    (fun x hx ↦ (hW x hx).continuousWithinAt) hΛK hΛW hC hΛC (half_pos hε) hmax
    fun x hx hxa ↦ hball (by linarith) hx
  -- A path from `a` to `b` on which `W > c` has to cross that sphere.
  obtain ⟨γ, hγ⟩ := joinedIn_inter_lt_of_forall_exists_pos hKc hK hW hW' hΛK hΛW hΛW' hC hΛC
    (fun x hx hxc ↦ hcon x hx (hxc.trans_lt hca)) ha hb hca (hab ▸ hca)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := ε / 2)
    (show Continuous fun t ↦ dist (γ t) a by fun_prop) ⟨0, by rw [γ.source, dist_self]; positivity⟩
    ⟨1, by rw [γ.target]; linarith⟩
  exact (hγ t).2.not_ge (hc _ ⟨ht, (hγ t).1⟩)

end TauCeti
