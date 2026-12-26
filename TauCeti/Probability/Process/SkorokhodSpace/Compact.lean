/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.StepPath
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
public import TauCeti.Topology.Order.Cadlag.Modulus

import TauCeti.Probability.Process.SkorokhodSpace.Complete
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.J1EDist.Bounds
import TauCeti.Probability.Process.SkorokhodSpace.LogSlope.Limit
import TauCeti.Probability.Process.SkorokhodSpace.Modulus
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Sequences

/-!
# Relative compactness in the Skorokhod space

This is the analogue of the Arzelà–Ascoli theorem for the half-line J1 space of càdlàg paths, with
the càdlàg modulus `w'` (`TauCeti.cadlagModulus`) in place of the modulus of continuity. A set `A`
of paths has compact closure iff, for every horizon `T`, the values of its paths on `[0, T]` stay in
a compact set and, for every `T > 0`, their moduli `w'(x, δ, T)` tend to `0` as `δ ↓ 0`, uniformly
over `A`.

The sufficiency compares paths with step paths. The step path `finStepPath r a` depends
continuously on its jump times `r` and its values `a` together, as long as the jump times are
positive and distinct (`TauCeti.Cadlag.continuousAt_finStepPath`). So, for `δ > 0`, the step paths
with values in a compact set `Γ`, jump times at most `T`, and all gaps, the one before the first
jump included, at least `δ` form a compact set. A path `x` with modulus `w'(x, δ, T) < c` and values
before `T` within `c'` of `Γ` is within `c + c' + exp (-T)` of one of them for the J1 distance; the
last term accounts for the times after `T`. Taking `T` large and then `δ` small makes `A` totally
bounded, and its closure is complete because its paths take values in compact sets; the space of
values need not be complete.

## Main declarations

* `TauCeti.Cadlag.isCompact_closure_iff`: the characterization of relatively compact sets of paths.
* `IsCompact.exists_isCompact_forall_exists_j1EDist_le`: for a compact set `Γ` of values,
  `δ > 0` and a horizon `T`, there is a single compact set of paths such that every path with
  modulus `w'(·, δ, T) < c` and values before `T` within `c'` of `Γ` is within
  `c + c' + exp (-T)` of that set for the J1 distance.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Lemma 6.1, p. 122, Theorem 6.3, p. 123, and Remark 6.4, p. 124.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999,
  Theorem 16.5, p. 172, for real-valued paths.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [PseudoEMetricSpace E]

section Approximation

/-- The step paths with `v` jumps, values in a compact set `Γ`, jump times at most `T`, and gaps at
least `δ > 0`, the gap before the first jump included, form a compact set. -/
private theorem isCompact_image_finStepPath {Γ : Set E} (hΓ : IsCompact Γ) {δ : ℝ≥0} (hδ : 0 < δ)
    (T : ℝ≥0) (v : ℕ) :
    IsCompact ((fun q : (Fin v → ℝ≥0) × (Fin (v + 1) → E) ↦ finStepPath q.1 q.2) ''
      ({r | (∀ j, r j ∈ Icc δ T) ∧ ∀ i j, i < j → r i + δ ≤ r j} ×ˢ univ.pi fun _ ↦ Γ)) := by
  refine IsCompact.image_of_continuousOn (.prod ?_ (isCompact_univ_pi fun _ ↦ hΓ)) ?_
  · refine (isCompact_univ_pi fun _ : Fin v ↦ isCompact_Icc (a := δ) (b := T)).of_isClosed_subset
      ?_ fun r hr j _ ↦ hr.1 j
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_)
    exact isClosed_le ((continuous_apply i).add continuous_const) (continuous_apply j)
  · rintro ⟨r, a⟩ ⟨⟨hr, hgap⟩, -⟩
    have hmono : StrictMono r := fun i j hij ↦ (lt_add_of_pos_right _ hδ).trans_le (hgap i j hij)
    exact (continuousAt_finStepPath (fun j ↦ hδ.trans_le (hr j).1) hmono.injective a)
      |>.continuousWithinAt

/-- **Compact sets of step paths approximate paths of small modulus.** Let `Γ` be a compact set of
values, `δ > 0` and `T` a horizon. There is a compact set `K` of paths such that every path `x`
with `w'(x, δ, T) < c` whose values before `T` are within `c'` of points of `Γ` is within
`c + c' + exp (-T)` of a point of `K` for the J1 distance. The set `K` does not depend on `x`, `c`
or `c'`. -/
theorem _root_.IsCompact.exists_isCompact_forall_exists_j1EDist_le {Γ : Set E}
    (hΓ : IsCompact Γ) {δ : ℝ≥0} (hδ : 0 < δ) (T : ℝ≥0) :
    ∃ K : Set (Cadlag E), IsCompact K ∧ ∀ (x : Cadlag E) (c c' : ℝ≥0∞),
      cadlagModulus x δ T < c → (∀ t < T, ∃ g ∈ Γ, edist (x t) g ≤ c') →
        ∃ y ∈ K, j1EDist x y ≤ c + c' + ENNReal.ofReal (Real.exp (-T)) := by
  refine ⟨_, (finite_Iic ⌈T / δ⌉₊).isCompact_biUnion fun v _ ↦
    isCompact_image_finStepPath hΓ hδ T v, fun x c c' hx hxΓ ↦ ?_⟩
  obtain ⟨n, p, hp0, hgap, hlt, hle, hosc⟩ := cadlagModulus_lt_iff.1 hx
  obtain ⟨v, rfl⟩ : ∃ v, n = v + 1 := Nat.exists_eq_succ_of_ne_zero fun hn ↦ by
    subst hn
    exact hlt.not_ge hle
  rw [Nat.add_sub_cancel] at hlt
  have hmono : StrictMonoOn p (Iic (v + 1)) :=
    strictMonoOn_Iic_of_lt_succ fun k hk ↦ le_self_add.trans_lt (hgap k hk)
  have hpT {k : ℕ} (hk : k ≤ v) : p k < T :=
    (hmono.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) hk).trans_lt hlt
  choose g hgΓ hg using hxΓ
  -- The gaps exceed `δ` and the first `v` of them lie in `[0, T)`, so `v ≤ T / δ`.
  have hv : v ≤ ⌈T / δ⌉₊ := by
    have hk (k : ℕ) (hk : k ≤ v) : k * δ ≤ p k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add_one, add_one_mul]
        exact (add_le_add_left (ih (by omega)) δ).trans (hgap k (by omega)).le
    exact_mod_cast ((le_div_iff₀ hδ).2 ((hk v le_rfl).trans hlt.le)).trans (Nat.le_ceil _)
  refine ⟨_, mem_biUnion (mem_Iic.2 hv) (mem_image_of_mem _ (mk_mem_prod
    (a := fun j : Fin v ↦ p (j + 1))
    (b := fun k : Fin (v + 1) ↦ g (p k) (hpT (Nat.lt_succ_iff.1 k.isLt)))
    ⟨fun j ↦ ⟨?_, (hpT j.isLt).le⟩, fun i j hij ↦ ?_⟩ fun k _ ↦ hgΓ _ _)),
    j1EDist_le_add_exp_of_forall_lt_edist_le fun t ht ↦
      edist_finStepPath_le (p := fun k : Fin (v + 1) ↦ p k) hp0
        (fun i j hij ↦ hmono.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) hij)
        (fun k hk hlt ↦ ?_) fun k ↦ hg _ _⟩
  · exact le_add_self.trans (hgap j (by omega)).le
  · have hij' : (i : ℕ) + 1 ≤ j := Nat.succ_le_of_lt (Fin.lt_def.1 hij)
    exact (add_le_add_left (hmono.monotoneOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) hij')
      δ).trans (hgap j (by omega)).le
  · -- `t` lies in `[p k, p (k + 1))`, where `x` has oscillation less than `c`.
    have htk : t < p (k + 1) := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 k.isLt with hkv | hkv
      · exact hlt ⟨k + 1, by omega⟩ (Fin.lt_def.2 (Nat.lt_succ_self _))
      · exact ht.trans_le (hle.trans_eq (by rw [hkv]))
    refine le_trans ?_ ((iSup₂_le_iff.1 hosc.le) k k.isLt)
    exact Metric.edist_le_ediam_of_mem (mem_image_of_mem x ⟨hk, htk⟩)
      (mem_image_of_mem x ⟨le_rfl, hk.trans_lt htk⟩)

end Approximation

section Compactness

variable {A : Set (Cadlag E)}

/-- **Compact containment.** On each bounded horizon, the values of the paths of a relatively
compact set stay in a compact set. -/
private theorem isCompact_closure_biUnion_image (hA : IsCompact (closure A)) (T : ℝ≥0) :
    IsCompact (closure (⋃ x ∈ A, x '' Iic T)) := by
  refine isCompact_closure_of_forall_exists_tendsto_subseq fun u hu ↦ ?_
  simp only [mem_iUnion, mem_image, mem_Iic, exists_prop] at hu
  choose x hxA t ht hxt using hu
  obtain ⟨y, -, φ, hφ, hy⟩ := hA.tendsto_subseq fun n ↦ subset_closure (hxA n)
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1 hy
  -- Read the values of `y` at the times `s n` that the time changes send to `t (φ n)`.
  let s (n : ℕ) : ℝ≥0 := min ((clocks n).symm (t (φ n))) (T + 1)
  have hs : ∀ᶠ n in atTop, clocks n (s n) = t (φ n) := by
    filter_upwards [(OrderIso.tendsto_apply_of_tendsto_logSlope hlog (T + 1)).eventually_const_lt
      (lt_add_one T)] with n hn
    have hle : (clocks n).symm (t (φ n)) ≤ T + 1 :=
      (clocks n).symm_apply_le.2 ((ht (φ n)).trans hn.le)
    simp only [s, min_eq_left hle, OrderIso.apply_symm_apply]
  obtain ⟨σ, -, ψ, hψ, hσ⟩ := y.isCadlag.tendsto_subseq (isCompact_Icc (a := 0) (b := T + 1))
    (t := s) fun n ↦ ⟨zero_le, min_le_right _ _⟩
  obtain ⟨a, ha⟩ : ∃ a, Tendsto (y ∘ s ∘ ψ) atTop (𝓝 a) := hσ.elim (⟨_, ·⟩) (⟨_, ·⟩)
  refine ⟨a, φ ∘ ψ, hφ.comp hψ, tendsto_iff_edist_tendsto_0.2 ?_⟩
  have hsum := ((hstate (T + 1)).comp hψ.tendsto_atTop).add (tendsto_iff_edist_tendsto_0.1 ha)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hψ.tendsto_atTop.eventually hs] with n hn
  refine (edist_triangle _ (y (s (ψ n))) _).trans (add_le_add ?_ le_rfl)
  simp only [Function.comp_apply, ← hxt, ← hn]
  exact le_iSup₂ (f := fun r (_ : r ∈ Iic (T + 1)) ↦
    edist (x (φ (ψ n)) (clocks (ψ n) r)) (y r)) (s (ψ n)) (min_le_right _ _)

/-- On a relatively compact set of paths, the modulus tends to `0` uniformly. -/
private theorem tendsto_iSup_cadlagModulus (hA : IsCompact (closure A)) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun δ ↦ ⨆ x ∈ A, cadlagModulus x δ T) (𝓝 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have h := hA.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ≥0))
    (P := fun δ x ↦ cadlagModulus x δ T < ε) fun y _ ↦ by
      -- Near `y`, the modulus with a fixed small `δ₀ > 0` is less than `ε`.
      obtain ⟨δ₀, hδ₀, hδ₀pos⟩ := (((y.isCadlag.tendsto_cadlagModulus
        (hT.trans (lt_add_one T))).mono_left nhdsWithin_le_nhds).eventually_lt_const hε
          |>.and (self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[>] 0)).exists
      have hy := (tendsto_id (x := 𝓝 y)).eventually_cadlagModulus_lt hT (lt_add_one T) hδ₀
      rw [nhds_prod_eq]
      filter_upwards [(eventually_lt_nhds hδ₀pos).prod_mk hy] with z hz
      exact (monotone_cadlagModulus z.2 T hz.1.le).trans_lt hz.2
  filter_upwards [h] with δ hδ
  exact iSup₂_le fun x hx ↦ (hδ x (subset_closure hx)).le

/-- Compact containment and a uniformly vanishing modulus make a set of paths totally bounded for
the J1 distance. -/
private theorem totallyBounded_of_forall_tendsto
    (hval : ∀ T : ℝ≥0, IsCompact (closure (⋃ x ∈ A, x '' Iic T)))
    (hmod : ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun δ ↦ ⨆ x ∈ A, cadlagModulus x δ T) (𝓝[>] 0) (𝓝 0)) :
    @TotallyBounded (Cadlag E) (j1PseudoEMetricSpace (E := E)).toUniformSpace A := by
  let := j1PseudoEMetricSpace (E := E)
  refine EMetric.totallyBounded_iff.2 fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  -- Choose a horizon with `exp (-T) < ε / 3`, then `δ` with modulus less than `ε / 3` on `A`.
  have hexp : Tendsto (fun T : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-T))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))
  obtain ⟨T, hTε, hT⟩ := ((hexp.eventually_lt_const hε3).and (eventually_gt_atTop 0)).exists
  obtain ⟨δ, hδε, hδ⟩ := (((hmod T hT).eventually_lt_const hε3).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[>] 0)).exists
  obtain ⟨K, hK, hKA⟩ := (hval T).exists_isCompact_forall_exists_j1EDist_le hδ T
  obtain ⟨N, hN, hKN⟩ := EMetric.totallyBounded_iff.1 hK.totallyBounded (ε / 3) hε3
  refine ⟨N, hN, fun x hx ↦ ?_⟩
  obtain ⟨c, hxc, hcε⟩ := exists_between
    ((le_iSup₂ (f := fun z (_ : z ∈ A) ↦ cadlagModulus z δ T) x hx).trans_lt hδε)
  obtain ⟨y, hyK, hxy⟩ := hKA x c 0 hxc
    fun t ht ↦ ⟨x t, subset_closure (mem_biUnion hx (mem_image_of_mem x ht.le)), by simp⟩
  obtain ⟨z, hzN, hyz⟩ := mem_iUnion₂.1 (hKN hyK)
  refine mem_iUnion₂.2 ⟨z, hzN, Metric.mem_eball.2 ?_⟩
  rw [add_zero, ← edist_j1PseudoEMetricSpace x y] at hxy
  calc edist x z ≤ edist x y + edist y z := edist_triangle x y z
    _ < ε / 3 + ε / 3 + ε / 3 :=
      ENNReal.add_lt_add (hxy.trans_lt (ENNReal.add_lt_add hcε hTε)) (Metric.mem_eball.1 hyz)
    _ = ε := ENNReal.add_thirds ε

/-- **Relative compactness in the Skorokhod space** (Ethier and Kurtz, Theorem 6.3, p. 123, and
Remark 6.4, p. 124). A set `A` of càdlàg paths has compact closure for the J1 topology iff, for
every horizon `T`, the values on `[0, T]` of its paths have compact closure and, for `T > 0`, the
càdlàg modulus `w'(x, δ, T)` tends to `0` as `δ ↓ 0`, uniformly over `x ∈ A`.

Ethier and Kurtz assume that `E` is complete. This is not needed, since the first condition already
confines the paths on each bounded horizon to a compact set. -/
theorem isCompact_closure_iff :
    IsCompact (closure A) ↔ (∀ T : ℝ≥0, IsCompact (closure (⋃ x ∈ A, x '' Iic T))) ∧
      ∀ T : ℝ≥0, 0 < T →
        Tendsto (fun δ ↦ ⨆ x ∈ A, cadlagModulus x δ T) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun hA ↦ ⟨isCompact_closure_biUnion_image hA, fun T hT ↦
    (tendsto_iSup_cadlagModulus hA hT).mono_left nhdsWithin_le_nhds⟩, fun ⟨hval, hmod⟩ ↦ ?_⟩
  let := j1PseudoEMetricSpace (E := E)
  refine isCompact_iff_totallyBounded_isComplete.2
    ⟨(totallyBounded_of_forall_tendsto hval hmod).closure, ?_⟩
  exact isClosed_closure.isComplete_j1PseudoEMetricSpace fun T ↦
    ⟨_, (hval (T + 1)).isComplete, fun y hy t ht ↦
      apply_mem_closure_biUnion_image_Iic_of_mem_closure hy (ht.trans_lt (lt_add_one T))⟩

end Compactness

end TauCeti.Cadlag
