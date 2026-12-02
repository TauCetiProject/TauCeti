/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Bihari–LaSalle inequality and Osgood's criterion

Let `u, f ≥ 0` be continuous on `[0, T]`, and let `w` be continuous and monotone on `[0, ∞)` and
positive on `(0, ∞)`. If `u t ≤ k + ∫₀ᵗ f w(u)` on `[0, T]`, then on `[0, T]`

`∫_k^{max (u t) k} 1/w ≤ ∫₀ᵗ f`,

that is `G (max (u t) k) ≤ G k + ∫₀ᵗ f` for `G' = 1/w`. Stated with `G` rather than its inverse, it
needs no restriction on `t`. For `w s = s` it is Grönwall's inequality
`log (max (u t) k / k) ≤ ∫₀ᵗ f`. For `k ≤ 0` the statement also holds: for `k < 0` it is
vacuous, and for `k = 0` it is the limit of the case `k = ε` as `ε → 0`.

If moreover `1/w` is not integrable on `(0, 1]` and `u t ≤ ∫₀ᵗ f w(u)` on `[0, T]`, then `u = 0` on
`[0, T]` (Osgood's criterion, the uniqueness theorem for `u' = w(u)` with non-Lipschitz `w`).

## Main results

* `TauCeti.bihari`: the Bihari–LaSalle inequality.
* `TauCeti.eq_zero_of_le_integral_of_not_integrableOn_inv`: Osgood's criterion.

## Proof route

Pachpatte's proof. For `k > 0`, `z t = k + ∫₀ᵗ f w(u)` satisfies `z ≥ k > 0` and `z' = f w(u)`
inside `(0, T)` (`ContinuousOn.integral_hasDerivAt_of_mem_Ioo`). Since `0 ≤ u ≤ z` and `w` is
monotone, `(G ∘ z)' = f w(u)/w(z) ≤ f`, so `G ∘ z - ∫₀ᵗ f` is antitone on `[0, T]`
(`antitoneOn_of_hasDerivWithinAt_nonpos`) and `G (z t) ≤ ∫₀ᵗ f`. Finally `max (u t) k ≤ z t` and `G`
is increasing on `[k, ∞)`. Osgood's criterion applies the inequality with `k = ε`: the integrals
`∫_ε^{u t} 1/w` stay below `∫₀ᵗ f`, so if `u t > 0` then `1/w` is integrable on `(0, 1]`
(`integrableOn_Ioc_of_intervalIntegral_norm_bounded`).

## References

* B. G. Pachpatte, *Inequalities for Differential and Integral Equations*, Mathematics in Science
  and Engineering 197, Academic Press, San Diego, 1998, §2.3, Theorem 2.3.1, pp. 107–108, and the
  remark after it, p. 108.
-/

public section

open Set MeasureTheory Filter Topology

namespace TauCeti

/-- For `u, f ≥ 0` on `[0, T]` and `w` continuous on `[0, ∞)` and positive on `(0, ∞)`,
`k ≤ k + ∫₀ᵗ f w(u)` on `[0, T]`. -/
private theorem le_add_integral_mul {u f w : ℝ → ℝ} {k T : ℝ} (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t) (hw : ContinuousOn w (Ici 0)) (hwpos : ∀ s, 0 < s → 0 < w s) :
    ∀ t ∈ Icc 0 T, k ≤ k + ∫ s in 0..t, f s * w (u s) := by
  -- `w ≥ 0` on `[0, ∞)`, by continuity at `0`.
  have hw0 : ∀ s, 0 ≤ s → 0 ≤ w s := fun s hs ↦ by
    rcases hs.lt_or_eq with hs | rfl
    · exact (hwpos s hs).le
    exact ge_of_tendsto ((hw 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hwpos s hs).le)
  intro t ht
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
    mul_nonneg (hf0 s ⟨hs.1, hs.2.trans ht.2⟩) (hw0 _ (hu0 s ⟨hs.1, hs.2.trans ht.2⟩)))

/-- For `k > 0` and `w` continuous on `[0, ∞)` and positive on `(0, ∞)`, `G x = ∫_k^x 1/w` has
derivative `1 / w s` at every `s > 0`. -/
private theorem hasDerivAt_integral_inv {w : ℝ → ℝ} {k s : ℝ} (hk : 0 < k)
    (hw : ContinuousOn w (Ici 0)) (hwpos : ∀ s, 0 < s → 0 < w s) (hs : 0 < s) :
    HasDerivAt (fun x ↦ ∫ r in k..x, (w r)⁻¹) (w s)⁻¹ s := by
  have hwinv : ContinuousOn (fun s ↦ (w s)⁻¹) (Ioi 0) :=
    (hw.mono Ioi_subset_Ici_self).inv₀ fun s hs ↦ (hwpos s hs).ne'
  have hsub : uIcc k s ⊆ Ioi 0 := fun r hr ↦ by
    rcases mem_uIcc.1 hr with h | h <;> simp only [mem_Ioi] <;> linarith [h.1]
  exact intervalIntegral.integral_hasDerivAt_right ((hwinv.mono hsub).intervalIntegrable)
    (hwinv.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hwinv.continuousAt (Ioi_mem_nhds hs))

/-- The core of the Bihari–LaSalle inequality, for `k > 0`: with `z t = k + ∫₀ᵗ f w(u)` and
`G x = ∫_k^x 1/w`, `G (z t) ≤ ∫₀ᵗ f` on `[0, T]`. -/
private theorem integral_inv_le_of_pos {u f w : ℝ → ℝ} {k T : ℝ} (hk : 0 < k)
    (hu : ContinuousOn u (Icc 0 T)) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hf : ContinuousOn f (Icc 0 T))
    (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t) (hw : ContinuousOn w (Ici 0)) (hwm : MonotoneOn w (Ici 0))
    (hwpos : ∀ s, 0 < s → 0 < w s) (h : ∀ t ∈ Icc 0 T, u t ≤ k + ∫ s in 0..t, f s * w (u s)) :
    ∀ t ∈ Icc 0 T,
      ∫ r in k..(k + ∫ s in 0..t, f s * w (u s)), (w r)⁻¹ ≤ ∫ s in 0..t, f s := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hφc : ContinuousOn (fun s ↦ f s * w (u s)) (Icc 0 T) :=
    hf.mul (hw.comp hu fun s hs ↦ hu0 s hs)
  have hzpos : ∀ t ∈ Icc 0 T, 0 < k + ∫ s in 0..t, f s * w (u s) := fun t ht ↦
    hk.trans_le (le_add_integral_mul hu0 hf0 hw hwpos t ht)
  have hG := fun s (hs : 0 < s) ↦ hasDerivAt_integral_inv hk hw hwpos hs
  have hGc : ContinuousOn (fun x ↦ ∫ r in k..x, (w r)⁻¹) (Ioi 0) := fun s hs ↦
    (hG s hs).continuousAt.continuousWithinAt
  have hprim : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) →
      ContinuousOn (fun t ↦ ∫ s in 0..t, g s) (Icc 0 T) := fun {g} hg ↦ by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (hg.integrableOn_Icc.mono_set (by rw [uIcc_of_le hT]))
    rwa [uIcc_of_le hT] at h
  -- `H t = G (z t) - ∫₀ᵗ f` is continuous on `[0, T]` with derivative `≤ 0` inside.
  have hHc : ContinuousOn (fun t ↦ (∫ r in k..(k + ∫ s in 0..t, f s * w (u s)), (w r)⁻¹) -
      ∫ s in 0..t, f s) (Icc 0 T) :=
    (hGc.comp (continuousOn_const.add (hprim hφc)) hzpos).sub (hprim hf)
  have hHd : ∀ x ∈ interior (Icc 0 T), HasDerivWithinAt (fun t ↦
      (∫ r in k..(k + ∫ s in 0..t, f s * w (u s)), (w r)⁻¹) - ∫ s in 0..t, f s)
      ((w (k + ∫ s in 0..x, f s * w (u s)))⁻¹ * (f x * w (u x)) - f x) (interior (Icc 0 T)) x := by
    intro x hx
    rw [interior_Icc] at hx
    exact (((hG _ (hzpos x (Ioo_subset_Icc_self hx))).comp x
      ((hφc.integral_hasDerivAt_of_mem_Ioo hx).const_add k)).sub
      (hf.integral_hasDerivAt_of_mem_Ioo hx)).hasDerivWithinAt
  -- `w (u x) ≤ w (z x)`, so `f w(u) / w(z) ≤ f`.
  have hH' : ∀ x ∈ interior (Icc 0 T),
      (w (k + ∫ s in 0..x, f s * w (u s)))⁻¹ * (f x * w (u x)) - f x ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hx' := Ioo_subset_Icc_self hx
    have hmono : w (u x) ≤ w (k + ∫ s in 0..x, f s * w (u s)) :=
      hwm (hu0 x hx') (hzpos x hx').le (h x hx')
    rw [sub_nonpos, inv_mul_le_iff₀ (hwpos _ (hzpos x hx')), mul_comm]
    exact mul_le_mul_of_nonneg_right hmono (hf0 x hx')
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hHc hHd hH'
    ⟨le_rfl, hT⟩ ht ht.1
  simp only [intervalIntegral.integral_same, add_zero, sub_zero] at hle
  exact sub_nonpos.1 hle

/-- The Bihari–LaSalle inequality for `k > 0`. -/
private theorem bihari_of_pos {u f w : ℝ → ℝ} {k T : ℝ} (hk : 0 < k)
    (hu : ContinuousOn u (Icc 0 T)) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hf : ContinuousOn f (Icc 0 T))
    (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t) (hw : ContinuousOn w (Ici 0)) (hwm : MonotoneOn w (Ici 0))
    (hwpos : ∀ s, 0 < s → 0 < w s) (h : ∀ t ∈ Icc 0 T, u t ≤ k + ∫ s in 0..t, f s * w (u s)) :
    ∀ t ∈ Icc 0 T, ∫ s in k..max (u t) k, (w s)⁻¹ ≤ ∫ s in 0..t, f s := by
  have hz := le_add_integral_mul (k := k) hu0 hf0 hw hwpos
  have hwinv : ContinuousOn (fun s ↦ (w s)⁻¹) (Ioi 0) :=
    (hw.mono Ioi_subset_Ici_self).inv₀ fun s hs ↦ (hwpos s hs).ne'
  have hsub : ∀ s, 0 < s → uIcc k s ⊆ Ioi 0 := fun s hs r hr ↦ by
    rcases mem_uIcc.1 hr with h | h <;> simp only [mem_Ioi] <;> linarith [h.1]
  intro t ht
  have hzt := hk.trans_le (hz t ht)
  -- `max (u t) k ≤ z t`, and `1 / w ≥ 0` on `[k, z t]`.
  refine le_trans ?_
    (integral_inv_le_of_pos hk hu hu0 hf hf0 hw hwm hwpos h t ht)
  refine intervalIntegral.integral_mono_interval le_rfl (le_max_right _ _)
    (max_le (h t ht) (hz t ht)) ?_ ((hwinv.mono (hsub _ hzt)).intervalIntegrable)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
    inv_nonneg.2 (hwpos r (hk.trans hr.1)).le

/-- **The Bihari–LaSalle inequality.** Let `u, f ≥ 0` be continuous on `[0, T]`, and `w` continuous
and monotone on `[0, ∞)` and positive on `(0, ∞)`. If `u t ≤ k + ∫₀ᵗ f w(u)` on `[0, T]`, then
`∫_k^{max (u t) k} 1/w ≤ ∫₀ᵗ f` on `[0, T]`. -/
theorem bihari {u f w : ℝ → ℝ} {k T : ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hf : ContinuousOn f (Icc 0 T)) (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hw : ContinuousOn w (Ici 0)) (hwm : MonotoneOn w (Ici 0)) (hwpos : ∀ s, 0 < s → 0 < w s)
    (h : ∀ t ∈ Icc 0 T, u t ≤ k + ∫ s in 0..t, f s * w (u s)) :
    ∀ t ∈ Icc 0 T, ∫ s in k..max (u t) k, (w s)⁻¹ ≤ ∫ s in 0..t, f s := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hF : 0 ≤ ∫ s in 0..t, f s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hf0 s ⟨hs.1, hs.2.trans ht.2⟩
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · -- For `k < 0` the hypothesis at `t = 0` contradicts `u 0 ≥ 0`.
    have := h 0 h0
    simp only [intervalIntegral.integral_same, add_zero] at this
    linarith [hu0 0 h0]
  · -- For `k = 0`, let `ε ↓ 0` in the case `k = ε`.
    rw [max_eq_left (hu0 t ht)]
    rcases (hu0 t ht).eq_or_lt with hc | hc
    · rw [← hc, intervalIntegral.integral_same]
      exact hF
    by_cases hint : IntervalIntegrable (fun s ↦ (w s)⁻¹) volume 0 (u t)
    · have hcont := intervalIntegral.continuousOn_primitive_interval_left
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hc.le).1 hint).mono_set
          (by rw [uIcc_of_le hc.le]))
      rw [uIcc_of_le hc.le] at hcont
      have hlim : Tendsto (fun ε ↦ ∫ s in ε..u t, (w s)⁻¹) (𝓝[Ioc 0 (u t)] 0)
          (𝓝 (∫ s in 0..u t, (w s)⁻¹)) :=
        (hcont 0 ⟨le_rfl, hc.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
      have : (𝓝[Ioc 0 (u t)] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot hc
      refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      have hb := bihari_of_pos hε.1 hu hu0 hf hf0 hw hwm hwpos (fun s hs ↦ (h s hs).trans
        (by simp only [zero_add]; linarith [hε.1])) t ht
      rwa [max_eq_left hε.2] at hb
    · rw [intervalIntegral.integral_undef hint]
      exact hF
  · exact bihari_of_pos hk hu hu0 hf hf0 hw hwm hwpos h t ht

/-- **Osgood's criterion.** Let `u, f ≥ 0` be continuous on `[0, T]`, and `w` continuous and
monotone on `[0, ∞)` and positive on `(0, ∞)`, with `1 / w` not integrable on `(0, 1]`. If
`u t ≤ ∫₀ᵗ f w(u)` on `[0, T]`, then `u = 0` on `[0, T]`. -/
theorem eq_zero_of_le_integral_of_not_integrableOn_inv {u f w : ℝ → ℝ} {T : ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t) (hf : ContinuousOn f (Icc 0 T))
    (hf0 : ∀ t ∈ Icc 0 T, 0 ≤ f t) (hw : ContinuousOn w (Ici 0)) (hwm : MonotoneOn w (Ici 0))
    (hwpos : ∀ s, 0 < s → 0 < w s) (hosgood : ¬ IntegrableOn (fun s ↦ (w s)⁻¹) (Ioc 0 1))
    (h : ∀ t ∈ Icc 0 T, u t ≤ ∫ s in 0..t, f s * w (u s)) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  intro t ht
  by_contra hne
  have hut : 0 < u t := lt_of_le_of_ne (hu0 t ht) (Ne.symm hne)
  have hwinv : ContinuousOn (fun s ↦ (w s)⁻¹) (Ioi 0) :=
    (hw.mono Ioi_subset_Ici_self).inv₀ fun s hs ↦ (hwpos s hs).ne'
  have hint : ∀ {c d : ℝ}, 0 < c → IntegrableOn (fun s ↦ (w s)⁻¹) (Icc c d) := fun {c d} hc ↦
    (hwinv.mono fun r (hr : r ∈ Icc c d) ↦ hc.trans_le hr.1).integrableOn_compact isCompact_Icc
  -- `bihari` at `k = ε` bounds `∫_ε^{u t} 1/w` by `∫₀ᵗ f` for every `ε ∈ (0, u t)`.
  have hbound : ∀ ε, 0 < ε → ε ≤ u t → ∫ s in ε..u t, (w s)⁻¹ ≤ ∫ s in 0..t, f s := by
    intro ε hε hεu
    have hb := bihari (k := ε) hu hu0 hf hf0 hw hwm hwpos (fun t' ht' ↦ (h t' ht').trans
      (le_add_of_nonneg_left hε.le)) t ht
    rwa [max_eq_left hεu] at hb
  -- Hence `1 / w` is integrable on `(0, a]` with `a = min (u t) 1`, and so on `(0, 1]`.
  set a := min (u t) 1
  have ha0 : 0 < a := lt_min hut one_pos
  have hIoc : IntegrableOn (fun s ↦ (w s)⁻¹) (Ioc 0 a) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop)
      (a := fun n : ℕ ↦ a / (n + 2)) (b := fun _ ↦ a) (I := ∫ s in 0..t, f s)
      (fun n ↦ (hint (by positivity)).mono_set Ioc_subset_Icc_self) ?_ tendsto_const_nhds ?_
    · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · refine Eventually.of_forall fun n ↦ ?_
      have hεa : a / (n + 2) ≤ a := div_le_self ha0.le (by linarith)
      have hεpos : 0 < a / (n + 2) := by positivity
      have hnorm : ∫ x in Ioc (a / (n + 2)) a, ‖(w x)⁻¹‖ = ∫ x in (a / (n + 2))..a, (w x)⁻¹ := by
        rw [intervalIntegral.integral_of_le hεa]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        exact Real.norm_of_nonneg (inv_nonneg.2 (hwpos x (hεpos.trans hx.1)).le)
      rw [hnorm]
      refine le_trans ?_ (hbound _ hεpos (hεa.trans (min_le_left _ _)))
      refine intervalIntegral.integral_mono_interval le_rfl hεa (min_le_left _ _) ?_
        (((hint (d := u t) hεpos).mono_set (uIcc_subset_Icc ⟨le_rfl, hεa.trans (min_le_left _ _)⟩
          ⟨hεa.trans (min_le_left _ _), le_rfl⟩)).intervalIntegrable)
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
        inv_nonneg.2 (hwpos r (hεpos.trans hr.1)).le
  apply hosgood
  rw [← Ioc_union_Ioc_eq_Ioc ha0.le (min_le_right _ _)]
  exact hIoc.union ((hint ha0).mono_set Ioc_subset_Icc_self)

end TauCeti
