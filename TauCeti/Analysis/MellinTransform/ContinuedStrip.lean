/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Continued
import TauCeti.Analysis.Complex.PhragmenLindelof.RapidDecay
import TauCeti.Analysis.MellinTransform.Basic

/-!
# The continued Mellin transform on vertical strips

Let `f(t) = ∑_{k<n} a_k t^{α_k} + O(t^{α_n})` as `t → 0+` and `f = O(t^{-b})` at `+∞`. The
continued Mellin transform `TauCeti.mellinContAtZero f a α n` has at most a simple pole with residue
`a_k` at each `-α_k`, and minus its principal parts `a_k/(z + α_k)` it is bounded on closed
substrips of `-Re α_n < Re z < b`. Consequently, if it decays faster than every power of `|Im z|` on
one vertical line of this strip, then it does so uniformly on every closed substrip, by the
Phragmén–Lindelöf principle.

## Main results

* `TauCeti.tendsto_add_smul_mellinContAtZero`: the residue at `-α_k`, as a limit.
* `TauCeti.exists_norm_mellinContAtZero_sub_sum_le`: boundedness off the principal parts.
* `TauCeti.isBigO_mellinContAtZero_abs_rpow_neg`: rapid decay on closed substrips from rapid decay
  on one line.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §4.1.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E} {a : ℕ → E} {α : ℕ → ℂ} {n : ℕ}

/-- The integrals `∫_s t^{z-1} φ(t) dt`, for all `z` at once, are those of a function which is
locally integrable on `(0, ∞)` and equals `φ` or `0` at each point: if one of the integrals
converges then `φ` is locally integrable on `s`, and otherwise they are all `0` by convention. -/
private theorem exists_locallyIntegrableOn_setIntegral_eq (φ : ℝ → E) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∃ ψ : ℝ → E, LocallyIntegrableOn ψ (Ioi 0) ∧ (∀ t, ‖ψ t‖ ≤ ‖φ t‖) ∧ (∀ t ∉ s, ψ t = 0) ∧
      ∀ z : ℂ, ∫ t in s, (t : ℂ) ^ (z - 1) • ψ t = ∫ t in s, (t : ℂ) ^ (z - 1) • φ t := by
  by_cases h : ∃ z : ℂ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • φ t) s
  · obtain ⟨z, hz⟩ := h
    refine ⟨s.indicator φ, ?_, norm_indicator_le_norm_self φ, fun t ht ↦ indicator_of_notMem ht φ,
      fun w ↦ setIntegral_congr_fun hs fun t ht ↦ by simp only [indicator_of_mem ht]⟩
    have h₁ := locallyIntegrableOn_cpow_smul (((integrable_indicator_iff hs).mpr
      hz).locallyIntegrable.locallyIntegrableOn (Ioi 0)) (-(z - 1))
    intro x hx
    obtain ⟨u, hu, hi⟩ := h₁ x hx
    refine ⟨u ∩ Ioi 0, inter_mem hu self_mem_nhdsWithin, (hi.mono_set inter_subset_left).congr ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (ae_restrict_mem measurableSet_Ioi)] with t (ht : 0 < t)
    by_cases hts : t ∈ s
    · rw [indicator_of_mem hts, indicator_of_mem hts, smul_smul,
        ← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), neg_add_cancel, cpow_zero, one_smul]
    · rw [indicator_of_notMem hts, indicator_of_notMem hts, smul_zero]
  · refine ⟨0, locallyIntegrableOn_zero, by simp, by simp, fun z ↦ ?_⟩
    rw [integral_undef fun hz ↦ h ⟨z, hz⟩]
    simp

/-- The continued Mellin transform of `f` is that of a function which is locally integrable on
`(0, ∞)` and satisfies the same bounds at `0+` and `+∞`. -/
private theorem exists_locallyIntegrableOn_mellinContAtZero_eq
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k) =O[𝓝[>] 0]
      fun t ↦ (t : ℂ) ^ α n)
    {b : ℝ} (hb : f =O[atTop] (· ^ (-b))) :
    ∃ g : ℝ → E, LocallyIntegrableOn g (Ioi 0) ∧
      ((fun t : ℝ ↦ g t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k) =O[𝓝[>] 0]
        fun t ↦ (t : ℂ) ^ α n) ∧ g =O[atTop] (· ^ (-b)) ∧
      mellinContAtZero g a α n = mellinContAtZero f a α n := by
  set S : ℝ → E := fun t ↦ ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k
  obtain ⟨ψ₀, hψ₀, hle₀, hout₀, hint₀⟩ := exists_locallyIntegrableOn_setIntegral_eq
    (fun t ↦ f t - S t) (measurableSet_Ioc (a := 0) (b := 1))
  obtain ⟨ψ₁, hψ₁, hle₁, hout₁, hint₁⟩ := exists_locallyIntegrableOn_setIntegral_eq f
    (measurableSet_Ioi (a := 1))
  have hSl : LocallyIntegrableOn ((Ioc 0 1).indicator S) (Ioi 0) := fun x hx ↦
    let ⟨u, hu, hi⟩ := locallyIntegrableOn_sum_cpow_smul α a n x hx
    ⟨u, hu, hi.indicator measurableSet_Ioc⟩
  have hhead {t : ℝ} (ht : t ∈ Ioc 0 1) :
      (ψ₀ + (Ioc 0 1).indicator S + ψ₁) t = ψ₀ t + S t := by
    simp [indicator_of_mem ht, hout₁ t (notMem_Ioi.mpr ht.2)]
  have htail {t : ℝ} (ht : t ∈ Ioi 1) : (ψ₀ + (Ioc 0 1).indicator S + ψ₁) t = ψ₁ t := by
    have ht' : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ (mem_Ioi.mp ht).not_ge h.2
    simp [indicator_of_notMem ht', hout₀ t ht']
  refine ⟨ψ₀ + (Ioc 0 1).indicator S + ψ₁, (hψ₀.add hSl).add hψ₁, ?_, ?_, funext fun z ↦ ?_⟩
  · refine (IsBigO.of_bound' ?_).trans hn
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    rw [hhead ht, add_sub_cancel_right]
    exact hle₀ t
  · refine (IsBigO.of_bound' ?_).trans hb
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [htail ht]
    exact hle₁ t
  · set g := ψ₀ + (Ioc 0 1).indicator S + ψ₁
    have h₀ : ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) • (g t - S t) =
        ∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) • (f t - S t) :=
      (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        simp only [hhead ht, add_sub_cancel_right]).trans (hint₀ z)
    have h₁ : ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • g t =
        ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • f t :=
      (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp only [htail ht]).trans (hint₁ z)
    rw [mellinContAtZero_def, mellinContAtZero_def]
    exact congrArg₂ _ (congrArg (· + _) h₀) h₁

/-- The continued Mellin transform has at most a simple pole at `-α_k`, with residue `a_k`:
`(z + α_k) M(z) → a_k` as `z → -α_k`, if `-α_k` lies in the strip `-Re α_n < Re z < b` and the
other exponents differ from `α_k`. -/
theorem tendsto_add_smul_mellinContAtZero
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k) =O[𝓝[>] 0]
      fun t ↦ (t : ℂ) ^ α n)
    {b : ℝ} (hb : f =O[atTop] (· ^ (-b))) {k : ℕ} (hk : k < n) (hkn : (α k).re < (α n).re)
    (hkb : -(α k).re < b) (hne : ∀ j < n, j ≠ k → α j ≠ α k) :
    Tendsto (fun z ↦ (z + α k) • mellinContAtZero f a α n z) (𝓝[≠] (-α k)) (𝓝 (a k)) := by
  obtain ⟨g, hgl, hgn, hgb, hg⟩ := exists_locallyIntegrableOn_mellinContAtZero_eq hn hb
  rw [← hg]
  have hopen : IsOpen {z : ℂ | -(α n).re < z.re ∧ z.re < b} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hR : ContinuousAt (fun z ↦ mellinContAtZero g a α n z -
      ∑ j ∈ Finset.range n, (z + α j)⁻¹ • a j) (-α k) :=
    ((differentiableOn_mellinContAtZero_sub_sum hgl hgn hgb).differentiableAt
      (hopen.mem_nhds ⟨by simpa using hkn, by simpa using hkb⟩)).continuousAt
  have hO : ContinuousAt (fun z ↦ ∑ j ∈ (Finset.range n).erase k, (z + α j)⁻¹ • a j) (-α k) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    obtain ⟨hjk, hj⟩ := Finset.mem_erase.mp hj
    exact ((continuousAt_id.add continuousAt_const).inv₀ (by
      simpa [neg_add_eq_zero, eq_comm] using hne j (Finset.mem_range.mp hj) hjk)).smul
        continuousAt_const
  have h0 : ContinuousAt (fun z ↦ z + α k) (-α k) := by fun_prop
  have h := ((h0.tendsto.smul (hR.tendsto.add hO.tendsto)).add_const (a k)).mono_left
    (nhdsWithin_le_nhds (s := {-α k}ᶜ))
  simp only [neg_add_cancel, zero_smul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z + α k ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk), sub_add_eq_sub_sub, sub_add_cancel,
    smul_sub, smul_inv_smul₀ hz0, sub_add_cancel]

/-- The continued Mellin transform minus its principal parts `a_k/(z + α_k)`, `k < n`, is bounded on
every closed substrip of `-Re α_n < Re z < b`. -/
theorem exists_norm_mellinContAtZero_sub_sum_le
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k) =O[𝓝[>] 0]
      fun t ↦ (t : ℂ) ^ α n)
    {b : ℝ} (hb : f =O[atTop] (· ^ (-b))) {u v : ℝ} (hu : -(α n).re < u) (hv : v < b) :
    ∃ C : ℝ, ∀ z : ℂ, z.re ∈ Icc u v →
      ‖mellinContAtZero f a α n z - ∑ k ∈ Finset.range n, (z + α k)⁻¹ • a k‖ ≤ C := by
  obtain ⟨g, hgl, hgn, hgb, hg⟩ := exists_locallyIntegrableOn_mellinContAtZero_eq hn hb
  rw [← hg]
  have h0 := (integrableOn_Ioc_cpow_smul_of_isBigO
    (hgl.sub (locallyIntegrableOn_sum_cpow_smul α a n))
    (hgn.trans_ofReal_cpow_rpow eventually_mem_nhdsWithin (neg_neg (α n).re).symm)
    (z := u) (by simpa using hu)).norm
  have h1 := (integrableOn_Ioi_cpow_smul_of_isBigO hgl hgb (z := v) (by simpa using hv)).norm
  refine ⟨(∫ t : ℝ in Ioc 0 1, ‖(t : ℂ) ^ ((u : ℂ) - 1) •
      (g t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k)‖) +
    ∫ t : ℝ in Ioi 1, ‖(t : ℂ) ^ ((v : ℂ) - 1) • g t‖, fun z hz ↦ ?_⟩
  have hsplit : mellinContAtZero g a α n z - ∑ k ∈ Finset.range n, (z + α k)⁻¹ • a k =
      (∫ t : ℝ in Ioc 0 1, (t : ℂ) ^ (z - 1) •
        (g t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k)) +
        ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • g t := by
    rw [mellinContAtZero_def]
    abel
  rw [hsplit]
  refine norm_add_le_of_le
    (norm_integral_le_of_norm_le h0 (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_))
    (norm_integral_le_of_norm_le h1 (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_))
  · rw [norm_smul, norm_smul, norm_cpow_eq_rpow_re_of_pos ht.1,
      norm_cpow_eq_rpow_re_of_pos ht.1]
    gcongr ?_ * _
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by simpa using hz.1)
  · have ht0 : (0 : ℝ) < t := one_pos.trans ht
    rw [norm_smul, norm_smul, norm_cpow_eq_rpow_re_of_pos ht0, norm_cpow_eq_rpow_re_of_pos ht0]
    gcongr ?_ * _
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by simpa using hz.2)

/-- If the Mellin transform continued through the first `n` terms of an expansion at `0+` is
`O(|t| ^ (-K))` for every `K` on one line `Re z = σ` of the strip `-Re α_n < Re z < b`, then it is
so uniformly on every closed substrip `u ≤ Re z ≤ v`. -/
theorem isBigO_mellinContAtZero_abs_rpow_neg
    (hn : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ α k • a k) =O[𝓝[>] 0]
      fun t ↦ (t : ℂ) ^ α n)
    {b σ : ℝ} (hb : f =O[atTop] (· ^ (-b))) (hσ : σ ∈ Ioo (-(α n).re) b)
    (hline : ∀ K : ℝ, (fun t : ℝ ↦ mellinContAtZero f a α n (σ + t * I)) =O[cocompact ℝ]
      fun t ↦ |t| ^ (-K))
    {u v : ℝ} (hu : -(α n).re < u) (hv : v < b) (K : ℝ) :
    (fun q : ℝ × ℝ ↦ mellinContAtZero f a α n (q.1 + q.2 * I))
      =O[𝓟 (Icc u v) ×ˢ cocompact ℝ] fun q ↦ |q.2| ^ (-K) := by
  obtain ⟨g, hgl, hgn, hgb, hg⟩ := exists_locallyIntegrableOn_mellinContAtZero_eq hn hb
  rw [← hg] at hline ⊢
  obtain ⟨u', hu', hu''⟩ := exists_between (lt_min hu hσ.1)
  obtain ⟨v', hv'', hv'⟩ := exists_between (max_lt hv hσ.2)
  obtain ⟨C, hC⟩ := exists_norm_mellinContAtZero_sub_sum_le hgn hgb hu' hv'
  exact PhragmenLindelof.isBigO_abs_rpow_neg_of_sub_sum_inv_smul (p := 0)
    ⟨(lt_min_iff.1 hu'').2, (max_lt_iff.1 hv'').2⟩
    ((differentiableOn_mellinContAtZero_sub_sum hgl hgn hgb).mono fun z hz ↦
      ⟨hu'.trans hz.1, hz.2.trans hv'⟩)
    (fun z hz ↦ by simpa using hC z (Ioo_subset_Icc_self hz)) hline
    (lt_min_iff.1 hu'').1 (max_lt_iff.1 hv'').1 K

end TauCeti
