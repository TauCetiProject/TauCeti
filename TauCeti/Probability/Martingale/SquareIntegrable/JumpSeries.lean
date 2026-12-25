/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Complete
public import TauCeti.Probability.Process.SingleJump

/-!
# The jumps of a series of square-integrable martingales

Let `w = ∑ k, Z k` be a convergent series in the space `ℳ²(E)` of square-integrable martingales. The
partial sums converge to `w` almost surely uniformly in time, along a sequence of finite sets of
indices (`HasSum.exists_finset_ae_tendstoUniformly`), so the jump of `w` at a time `t` is the sum of
the jumps of the `Z k` at `t`. In particular, if `Z k` jumps only at a random time `T k`, and no two
of these times coincide where they are finite, then `w` has the jump of `Z k` at the time `T k` and
no other jumps. For the single-jump processes `ξ k 1_{[[T k, ∞[[}`, the sum `w` jumps by `ξ k` at
the time `T k`: this is how a square-integrable martingale with prescribed jumps at a sequence of
stopping times is obtained.

A jump is described here by the left limit of the path: the path `f` jumps by `d` at time `t` if
`f s → f t - d` as `s → t` from the left. When `t` has a predecessor `r`, no time close to `t` is on
its left, and the condition is `f r = f t - d` instead. Every statement contains both conditions, so
that it applies to continuous and to discrete time.

## Main statements

* `TauCeti.SquareIntegrable.ae_jump_of_hasSum`: the jumps of the sum are the sums of the jumps.
* `TauCeti.SquareIntegrable.ae_jump_of_hasSum_of_eq` and
  `TauCeti.SquareIntegrable.ae_jump_of_hasSum_of_forall_ne`: the jumps of the sum when `Z k` jumps
  only at the random time `T k`, at the times `T k` and at the other times.
* `TauCeti.SquareIntegrable.ae_jump_of_hasSum_singleJump` and
  `TauCeti.SquareIntegrable.ae_jump_of_hasSum_singleJump_of_forall_ne`: the case of single jumps.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, 17.7.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter VI, §3.

## Provenance

The statements about the times `T k` are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: lemmas
`ae_jump_of_hasSum` and `ae_jump_tsum_toSquareIntegrable` of file
`BrownianMotion/MartingaleStructure/PredictableJumpPart.lean` by Rémy Degenne. There they are stated
with a jump operator, for sequences of martingales.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti.SquareIntegrable

variable {ι Ω E κ : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Countable κ]
  {Z : κ → SquareIntegrable E P 𝓕} {w : SquareIntegrable E P 𝓕} {T : κ → Ω → WithTop ι}
  {ξ : κ → Ω → E}

/-- **The jumps of a series of square-integrable martingales are the sums of the jumps.** Let `w` be
the sum of the series of the `Z k` in `ℳ²(E)`. Almost surely, for every time `t`, if the path of
`Z k` jumps by `d k` at `t` for every `k`, and if the `d k` have sum `D`, then the path of `w` jumps
by `D` at `t`. The jump is given by the left limit, and by the value at the predecessor of `t` if
there is one. -/
theorem ae_jump_of_hasSum (hw : HasSum Z w) :
    ∀ᵐ ω ∂P, ∀ (t : ι) (d : κ → E) (D : E), HasSum d D →
      ((∀ k, Tendsto (Z k · ω) (𝓝[<] t) (𝓝 (Z k t ω - d k))) →
        Tendsto (w · ω) (𝓝[<] t) (𝓝 (w t ω - D))) ∧
      ∀ r, r ⋖ t → (∀ k, Z k r ω = Z k t ω - d k) → w r ω = w t ω - D := by
  obtain ⟨s, -, hs, hunif⟩ := hw.exists_finset_ae_tendstoUniformly
  filter_upwards [hunif] with ω hω t d D hd
  -- The value at `t` minus the jump at `t`, for the partial sums, converges to that of `w`.
  have hlim : Tendsto (fun n ↦ ∑ k ∈ s n, (Z k t ω - d k)) atTop (𝓝 (w t ω - D)) := by
    have hd' : Tendsto (fun s ↦ ∑ k ∈ s, d k) atTop (𝓝 D) := hd
    simpa only [Finset.sum_sub_distrib, Function.comp_def] using (hω.tendsto_at t).sub (hd'.comp hs)
  refine ⟨fun hleft ↦ hω.tendsto_of_eventually_tendsto
    (.of_forall fun n ↦ tendsto_finsetSum _ fun k _ ↦ hleft k) hlim, fun r _ hr ↦ ?_⟩
  exact tendsto_nhds_unique (hω.tendsto_at r) (by simpa only [hr] using hlim)

/-- **The jumps of a series of martingales which jump at different times.** Let `w` be the sum in
`ℳ²(E)` of the series of the `Z k`. Suppose that almost surely the path of `Z k` jumps only at the
random time `T k`, and that almost surely no two of the times `T k` coincide where they are finite.
Almost surely, at the time `t = T k`, the path of `w` has the same jump as the path of `Z k`. -/
theorem ae_jump_of_hasSum_of_eq (hw : HasSum Z w)
    (hT : Pairwise fun j k ↦ ∀ᵐ ω ∂P, T j ω = T k ω → T j ω = ⊤)
    (hZ : ∀ k, ∀ᵐ ω ∂P, ∀ t : ι, T k ω ≠ t →
      Tendsto (Z k · ω) (𝓝[<] t) (𝓝 (Z k t ω)) ∧ ∀ r, r ⋖ t → Z k r ω = Z k t ω) :
    ∀ᵐ ω ∂P, ∀ (k : κ) (t : ι) (d : E), T k ω = t →
      (Tendsto (Z k · ω) (𝓝[<] t) (𝓝 (Z k t ω - d)) →
        Tendsto (w · ω) (𝓝[<] t) (𝓝 (w t ω - d))) ∧
      ∀ r, r ⋖ t → Z k r ω = Z k t ω - d → w r ω = w t ω - d := by
  classical
  have hT' : ∀ᵐ ω ∂P, ∀ j k, j ≠ k → T j ω = T k ω → T j ω = ⊤ :=
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun k ↦ ae_all_iff.2 fun hjk ↦ hT hjk
  filter_upwards [ae_jump_of_hasSum hw, hT', ae_all_iff.2 hZ] with ω hω hne hZω k t d hk
  have hj (j : κ) (hjk : j ≠ k) := hZω j t fun hj ↦
    WithTop.coe_ne_top (hj.symm.trans (hne j k hjk (hj.trans hk.symm)))
  have h := hω t (Pi.single k d) d (hasSum_pi_single k d)
  refine ⟨fun hd ↦ h.1 fun j ↦ ?_, fun r hr hd ↦ h.2 r hr fun j ↦ ?_⟩ <;>
    rcases eq_or_ne j k with rfl | hjk
  · simpa using hd
  · simpa [hjk] using (hj j hjk).1
  · simpa using hd
  · simpa [hjk] using (hj j hjk).2 r hr

/-- **A series of martingales does not jump where its terms do not.** Let `w` be the sum in `ℳ²(E)`
of the series of the `Z k`, and suppose that almost surely the path of `Z k` jumps only at the
random time `T k`. Almost surely, the path of `w` does not jump at a time which is none of the
`T k`. -/
theorem ae_jump_of_hasSum_of_forall_ne (hw : HasSum Z w)
    (hZ : ∀ k, ∀ᵐ ω ∂P, ∀ t : ι, T k ω ≠ t →
      Tendsto (Z k · ω) (𝓝[<] t) (𝓝 (Z k t ω)) ∧ ∀ r, r ⋖ t → Z k r ω = Z k t ω) :
    ∀ᵐ ω ∂P, ∀ t : ι, (∀ k, T k ω ≠ t) →
      Tendsto (w · ω) (𝓝[<] t) (𝓝 (w t ω)) ∧ ∀ r, r ⋖ t → w r ω = w t ω := by
  filter_upwards [ae_jump_of_hasSum hw, ae_all_iff.2 hZ] with ω hω hZω t ht
  have h := hω t 0 0 hasSum_zero
  simp only [Pi.zero_apply, sub_zero] at h
  exact ⟨h.1 fun k ↦ (hZω k t (ht k)).1, fun r hr ↦ h.2 r hr fun k ↦ (hZω k t (ht k)).2 r hr⟩

omit [SecondCountableTopology ι] [IsFiniteMeasure P] [NormedSpace ℝ E] [CompleteSpace E] in
/-- A process indistinguishable from the single jump `ξ 1_{[[S, ∞[[}` jumps by `ξ 1_{S = t}` at
every time `t`. -/
private theorem ae_jump_of_indistinguishable_singleJump {X : ι → Ω → E} {S : Ω → WithTop ι}
    {ξ : Ω → E} (hX : X ≡ᵐ[P] singleJump S ξ) :
    ∀ᵐ ω ∂P, ∀ t : ι,
      Tendsto (X · ω) (𝓝[<] t) (𝓝 (X t ω - {ω | S ω = t}.indicator ξ ω)) ∧
      ∀ r, r ⋖ t → X r ω = X t ω - {ω | S ω = t}.indicator ξ ω := by
  filter_upwards [hX] with ω hω t
  have h : X t ω - {ω | S ω = t}.indicator ξ ω = {ω | S ω < t}.indicator ξ ω := by
    rw [hω, singleJump_eq_indicator_lt_add_indicator_eq, add_sub_cancel_right]
  rw [h]
  simp only [hω]
  exact ⟨tendsto_singleJump_nhdsLT S ξ t ω, fun r hr ↦ singleJump_of_covBy S ξ ω hr⟩

/-- **The jumps of a series of single jumps.** Let `w` be the sum in `ℳ²(E)` of the single-jump
martingales `ξ k 1_{[[T k, ∞[[}`, and suppose that almost surely no two of the times `T k` coincide
where they are finite. Almost surely, for every `k`, the path of `w` jumps by `ξ k` at the time
`T k`, if it is finite. -/
theorem ae_jump_of_hasSum_singleJump (hw : HasSum Z w)
    (hZ : ∀ k, Z k ≡ᵐ[P] singleJump (T k) (ξ k))
    (hT : Pairwise fun j k ↦ ∀ᵐ ω ∂P, T j ω = T k ω → T j ω = ⊤) :
    ∀ᵐ ω ∂P, ∀ (k : κ) (t : ι), T k ω = t →
      Tendsto (w · ω) (𝓝[<] t) (𝓝 (w t ω - ξ k ω)) ∧ ∀ r, r ⋖ t → w r ω = w t ω - ξ k ω := by
  have hjump := fun k ↦ ae_jump_of_indistinguishable_singleJump (hZ k)
  filter_upwards [ae_jump_of_hasSum_of_eq hw hT fun k ↦ (hjump k).mono fun ω hω t ht ↦ by
    simpa [ht] using hω t, ae_all_iff.2 hjump] with ω hω hZω k t hk
  have h := hZω k t
  rw [indicator_of_mem hk] at h
  exact ⟨(hω k t _ hk).1 h.1, fun r hr ↦ (hω k t _ hk).2 r hr (h.2 r hr)⟩

/-- Let `w` be the sum in `ℳ²(E)` of the single-jump martingales `ξ k 1_{[[T k, ∞[[}`. Almost
surely, the path of `w` does not jump at a time which is none of the `T k`. -/
theorem ae_jump_of_hasSum_singleJump_of_forall_ne (hw : HasSum Z w)
    (hZ : ∀ k, Z k ≡ᵐ[P] singleJump (T k) (ξ k)) :
    ∀ᵐ ω ∂P, ∀ t : ι, (∀ k, T k ω ≠ t) →
      Tendsto (w · ω) (𝓝[<] t) (𝓝 (w t ω)) ∧ ∀ r, r ⋖ t → w r ω = w t ω :=
  ae_jump_of_hasSum_of_forall_ne hw fun k ↦
    (ae_jump_of_indistinguishable_singleJump (hZ k)).mono fun ω hω t ht ↦ by
      simpa [ht] using hω t

end TauCeti.SquareIntegrable
