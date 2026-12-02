/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Integral.Semicontinuity
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Lower semicontinuity of quadratic actions

When positions converge uniformly in a compact set and velocities converge weakly in `L²`,
an upper bound for the quadratic actions passes to the limit. The kinetic field is
nonnegative on the diagonal, and both coefficients are continuous on the compact strip.
The result also applies to finite sums on different ordered intervals.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 7.2.
* The reduced-action developments in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convergent sequence of lower bounds for quadratic actions with uniformly convergent
positions and weakly convergent velocities. Its limit is the action of the limiting pair. -/
theorem exists_quadraticAction_lower_comparison
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    {a b : ℝ} (hab : a ≤ b) {K : Set E} (hK : IsCompact K)
    (hG : ContinuousOn G (Icc a b ×ˢ K)) (hV : ContinuousOn V (Icc a b ×ˢ K))
    (hGpos : ∀ p ∈ Icc a b ×ˢ K, ∀ u, 0 ≤ G p u u)
    {z : ℕ → ℝ → E} {ζ : ℝ → E}
    (hz : ∀ᶠ n in atTop, ContinuousOn (z n) (Icc a b))
    (hzζ : TendstoUniformlyOn z ζ atTop (Icc a b))
    (hzK : ∀ᶠ n in atTop, MapsTo (z n) (Icc a b) K)
    {v : ℕ → Lp E 2 (volume.restrict (Icc a b))} {w : Lp E 2 (volume.restrict (Icc a b))}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ w))) :
    ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 (quadraticAction G V ζ ⇑w a b)) ∧
      ∀ᶠ n in atTop, l n ≤ quadraticAction G V (z n) ⇑(v n) a b := by
  let B (p : ℝ × E) := (2 : ℝ)⁻¹ • G p
  have hB : ContinuousOn B (Icc a b ×ˢ K) := hG.const_smul ((2 : ℝ)⁻¹)
  have hζK : MapsTo ζ (Icc a b) K := fun s hs ↦
    hK.isClosed.mem_of_tendsto (hzζ.tendsto_at hs) (hzK.mono fun _ hn ↦ hn hs)
  have hpair : ∀ᶠ n in atTop,
      ContinuousOn (fun s ↦ (s, z n s)) (Icc a b) ∧
        MapsTo (fun s ↦ (s, z n s)) (Icc a b) (Icc a b ×ˢ K) :=
    (hz.and hzK).mono fun _ ⟨hn, hnK⟩ ↦
      ⟨continuousOn_id.prodMk hn, fun _ hs ↦ ⟨hs, hnK hs⟩⟩
  have hζc := continuousOn_id.prodMk (hzζ.continuousOn hz.frequently)
  have hζpair : MapsTo (fun s ↦ (s, ζ s)) (Icc a b) (Icc a b ×ˢ K) :=
    fun _ hs ↦ ⟨hs, hζK hs⟩
  -- Weak convergence gives a lower comparison for the kinetic integral.
  have hpos : ∀ᵐ s ∂volume.restrict (Icc a b), ∀ u, 0 ≤ B (s, ζ s) u u :=
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs u ↦ by
      simp only [B, smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hGpos (s, ζ s) (hζpair hs) u)
  obtain ⟨l, hl, hle⟩ := exists_integral_lower_comparison_of_tendstoUniformlyOn
    measurableSet_Icc isCompact_Icc (hpair.mono fun _ hn ↦ hB.comp hn.1 hn.2)
    (isCompact_Icc.tendstoUniformlyOn_comp_prodMk hK hB hzK hζK hzζ) hpos hw
  -- Uniform convergence of the positions gives convergence of the potential integrals.
  have hpot : Tendsto (fun n ↦ ∫ s in Icc a b, V (s, z n s)) atTop
      (𝓝 (∫ s in Icc a b, V (s, ζ s))) := by
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (by simpa only [uIcc_of_le hab, Function.comp_def] using
        hpair.mono fun _ hn ↦ hV.comp hn.1 hn.2)
      (by simpa only [uIcc_of_le hab] using
        isCompact_Icc.tendstoUniformlyOn_comp_prodMk hK hV hzK hζK hzζ)
  -- Add the convergent potential integral to the kinetic lower comparison.
  refine ⟨fun n ↦ l n + ∫ s in Icc a b, V (s, z n s), ?_, ?_⟩
  · rw [quadraticAction_eq_integral_add_integral hab (hG.comp hζc hζpair)
      (hV.comp hζc hζpair) (Lp.memLp w)]
    simpa only [B, smul_apply, smul_eq_mul, div_eq_inv_mul] using hl.add hpot
  · filter_upwards [hle, hpair] with n hn ⟨hzn, hznK⟩
    rw [quadraticAction_eq_integral_add_integral hab (hG.comp hzn hznK)
      (hV.comp hzn hznK) (Lp.memLp (v n))]
    simpa only [B, Function.comp_def, smul_apply, smul_eq_mul, div_eq_inv_mul] using
      add_le_add_left hn (∫ s in Icc a b, V (s, z n s))

/-- An eventually valid upper bound on quadratic actions passes to the limit under uniform
position convergence in a compact set and weak velocity convergence in `L²`. -/
theorem quadraticAction_le_of_tendsto
    {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ℝ × E → ℝ}
    {a b : ℝ} (hab : a ≤ b) {K : Set E} (hK : IsCompact K)
    (hG : ContinuousOn G (Icc a b ×ˢ K)) (hV : ContinuousOn V (Icc a b ×ˢ K))
    (hGpos : ∀ p ∈ Icc a b ×ˢ K, ∀ u, 0 ≤ G p u u)
    {z : ℕ → ℝ → E} {ζ : ℝ → E}
    (hz : ∀ᶠ n in atTop, ContinuousOn (z n) (Icc a b))
    (hzζ : TendstoUniformlyOn z ζ atTop (Icc a b))
    (hzK : ∀ᶠ n in atTop, MapsTo (z n) (Icc a b) K)
    {v : ℕ → Lp E 2 (volume.restrict (Icc a b))} {w : Lp E 2 (volume.restrict (Icc a b))}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ w)))
    {e : ℕ → ℝ} {L : ℝ} (he : Tendsto e atTop (𝓝 L))
    (hbound : ∀ᶠ n in atTop, quadraticAction G V (z n) ⇑(v n) a b ≤ e n) :
    quadraticAction G V ζ ⇑w a b ≤ L := by
  obtain ⟨l, hl, hle⟩ := exists_quadraticAction_lower_comparison hab hK hG hV hGpos hz hzζ hzK hw
  exact le_of_tendsto_of_tendsto hl he ((hle.and hbound).mono fun _ hn ↦ hn.1.trans hn.2)

/-- Upper bounds on finite sums of quadratic actions pass to the limit if each position
converges uniformly in a compact set and each velocity converges weakly in `L²`. -/
theorem sum_quadraticAction_le_of_tendsto {ι : Type*} (S : Finset ι)
    {G : ι → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {V : ι → ℝ × E → ℝ}
    {a b : ι → ℝ} (hab : ∀ i ∈ S, a i ≤ b i)
    {K : ι → Set E} (hK : ∀ i ∈ S, IsCompact (K i))
    (hG : ∀ i ∈ S, ContinuousOn (G i) (Icc (a i) (b i) ×ˢ K i))
    (hV : ∀ i ∈ S, ContinuousOn (V i) (Icc (a i) (b i) ×ˢ K i))
    (hGpos : ∀ i ∈ S, ∀ p ∈ Icc (a i) (b i) ×ˢ K i, ∀ u, 0 ≤ G i p u u)
    {z : ι → ℕ → ℝ → E} {ζ : ι → ℝ → E}
    (hz : ∀ i ∈ S, ∀ᶠ n in atTop, ContinuousOn (z i n) (Icc (a i) (b i)))
    (hzζ : ∀ i ∈ S, TendstoUniformlyOn (z i) (ζ i) atTop (Icc (a i) (b i)))
    (hzK : ∀ i ∈ S, ∀ᶠ n in atTop, MapsTo (z i n) (Icc (a i) (b i)) (K i))
    {v : ∀ i, ℕ → Lp E 2 (volume.restrict (Icc (a i) (b i)))}
    {w : ∀ i, Lp E 2 (volume.restrict (Icc (a i) (b i)))}
    (hw : ∀ i ∈ S,
      Tendsto (fun n ↦ toWeakSpace ℝ _ (v i n)) atTop (𝓝 (toWeakSpace ℝ _ (w i))))
    {e : ℕ → ℝ} {L : ℝ} (he : Tendsto e atTop (𝓝 L))
    (hbound :
      ∀ᶠ n in atTop, (∑ i ∈ S, quadraticAction (G i) (V i) (z i n) ⇑(v i n) (a i) (b i)) ≤ e n) :
    (∑ i ∈ S, quadraticAction (G i) (V i) (ζ i) ⇑(w i) (a i) (b i)) ≤ L := by
  choose l hlim hle using fun i : S ↦
    exists_quadraticAction_lower_comparison (hab i i.property) (hK i i.property)
      (hG i i.property) (hV i i.property) (hGpos i i.property) (hz i i.property)
      (hzζ i i.property) (hzK i i.property) (hw i i.property)
  have hsum : Tendsto (fun n ↦ ∑ i ∈ S.attach, l i n) atTop
      (𝓝 (∑ i ∈ S.attach, quadraticAction (G i) (V i) (ζ i) ⇑(w i) (a i) (b i))) :=
    tendsto_finsetSum S.attach (fun i _ ↦ hlim i)
  rw [Finset.sum_attach S (fun i ↦
    quadraticAction (G i) (V i) (ζ i) ⇑(w i) (a i) (b i))] at hsum
  apply le_of_tendsto_of_tendsto hsum he
  have hall : ∀ᶠ n in atTop, ∀ i : S, l i n ≤
      quadraticAction (G i) (V i) (z i n) ⇑(v i n) (a i) (b i) :=
    Filter.eventually_all.mpr hle
  refine (hbound.and hall).mono fun n ⟨hn, hnle⟩ ↦ ?_
  have hn' := Finset.sum_le_sum (s := S.attach) fun i _ ↦ hnle i
  rw [Finset.sum_attach S (fun i ↦
    quadraticAction (G i) (V i) (z i n) ⇑(v i n) (a i) (b i))] at hn'
  exact hn'.trans hn

end TauCeti
