/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Complete
public import TauCeti.Probability.Process.SingleJump.Basic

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
that it applies to continuous and to discrete time. At the least time, if there is one, both
conditions are empty.

## Main statements

* `TauCeti.SquareIntegrable.ae_apply_eq_of_hasSum`: the values of the sum are the sums of the
  values.
* `TauCeti.SquareIntegrable.ae_apply_eq_of_hasSum_of_forall_eq`: two series coincide at the times at
  which their terms coincide.
* `TauCeti.SquareIntegrable.ae_tendsto_sub_of_hasSum`: limits of the paths of the sum, along any
  filter on the times.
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

The statements about the times `T k` and the comparison of two series are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: lemmas
`ae_jump_of_hasSum` and `ae_jump_tsum_toSquareIntegrable` of file
`BrownianMotion/MartingaleStructure/PredictableJumpPart.lean` by Rémy Degenne, and lemma
`ae_coe_tsum_toSquareIntegrable_eq_of_lt` of file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne. There the jumps are
stated with a jump operator, for sequences of martingales, and the two series are compared strictly
before a random time.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti.SquareIntegrable

variable {ι Ω E κ : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Countable κ]
  {Z : κ → SquareIntegrable E P 𝓕} {w : SquareIntegrable E P 𝓕} {T : κ → Ω → WithTop ι}
  {ξ : κ → Ω → E}

/-- **The values of a series of square-integrable martingales.** Let `w` be the sum of the series of
the `Z k` in `ℳ²(E)`. Almost surely, at every time `t` at which the values of the `Z k` have sum
`D`, the value of `w` is `D`. -/
theorem ae_apply_eq_of_hasSum (hw : HasSum Z w) :
    ∀ᵐ ω ∂P, ∀ (t : ι) (D : E), HasSum (Z · t ω) D → w t ω = D := by
  obtain ⟨s, -, hs, hunif⟩ := hw.exists_finset_ae_tendstoUniformly
  filter_upwards [hunif] with ω hω t D hD
  have hD' : Tendsto (fun s ↦ ∑ k ∈ s, Z k t ω) atTop (𝓝 D) := hD
  exact tendsto_nhds_unique (hω.tendsto_at t) (hD'.comp hs)

/-- **Two series of square-integrable martingales coincide where their terms do.** Let `w` and `w'`
be the sums in `ℳ²(E)` of the series of the `Z k` and of the `Z' k`. Almost surely, `w` and `w'`
have the same value at every time at which `Z k` and `Z' k` have the same value for every `k`. -/
theorem ae_apply_eq_of_hasSum_of_forall_eq {Z' : κ → SquareIntegrable E P 𝓕}
    {w' : SquareIntegrable E P 𝓕} (hw : HasSum Z w) (hw' : HasSum Z' w') :
    ∀ᵐ ω ∂P, ∀ t, (∀ k, Z k t ω = Z' k t ω) → w t ω = w' t ω := by
  filter_upwards [ae_apply_eq_of_hasSum (hw.sub hw'), coeFn_sub w w',
    ae_all_iff.2 fun k ↦ coeFn_sub (Z k) (Z' k)] with ω hω hsub hsubZ t ht
  have h := hω t 0 (by simp [hsubZ _ t, ht])
  rwa [hsub t, Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h

/-- **Limits of the paths of a series of square-integrable martingales.** Let `w` be the sum of the
series of the `Z k` in `ℳ²(E)`. Almost surely, for every time `t` and every filter `l` on the times,
if the path of `Z k` converges along `l` to its value at `t` minus `d k` for every `k`, and if the
`d k` have sum `D`, then the path of `w` converges along `l` to its value at `t` minus `D`. -/
theorem ae_tendsto_sub_of_hasSum (hw : HasSum Z w) :
    ∀ᵐ ω ∂P, ∀ (l : Filter ι) (t : ι) (d : κ → E) (D : E), HasSum d D →
      (∀ k, Tendsto (Z k · ω) l (𝓝 (Z k t ω - d k))) → Tendsto (w · ω) l (𝓝 (w t ω - D)) := by
  obtain ⟨s, -, hs, hunif⟩ := hw.exists_finset_ae_tendstoUniformly
  filter_upwards [hunif] with ω hω l t d D hd hl
  have hd' : Tendsto (fun s ↦ ∑ k ∈ s, d k) atTop (𝓝 D) := hd
  refine hω.tendsto_of_eventually_tendsto
    (.of_forall fun n ↦ tendsto_finsetSum (s n) fun k _ ↦ hl k) ?_
  simpa only [Finset.sum_sub_distrib, Function.comp_def] using (hω.tendsto_at t).sub (hd'.comp hs)

/-- **The jumps of a series of square-integrable martingales are the sums of the jumps.** Let `w` be
the sum of the series of the `Z k` in `ℳ²(E)`. Almost surely, for every time `t`, if the path of
`Z k` jumps by `d k` at `t` for every `k`, and if the `d k` have sum `D`, then the path of `w` jumps
by `D` at `t`. The jump is given by the left limit, and by the value at the predecessor of `t` if
there is one; the statement about values holds for every time `r`, not only for the predecessor. -/
theorem ae_jump_of_hasSum (hw : HasSum Z w) :
    ∀ᵐ ω ∂P, ∀ (t : ι) (d : κ → E) (D : E), HasSum d D →
      ((∀ k, Tendsto (Z k · ω) (𝓝[<] t) (𝓝 (Z k t ω - d k))) →
        Tendsto (w · ω) (𝓝[<] t) (𝓝 (w t ω - D))) ∧
      ∀ r, (∀ k, Z k r ω = Z k t ω - d k) → w r ω = w t ω - D := by
  filter_upwards [ae_tendsto_sub_of_hasSum hw] with ω hω t d D hd
  refine ⟨hω _ t d D hd, fun r hr ↦ pure_le_nhds_iff.1 (hω (pure r) t d D hd fun k ↦ ?_)⟩
  simpa only [hr k] using tendsto_pure_nhds (Z k · ω) r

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
  refine ⟨fun hd ↦ h.1 fun j ↦ ?_, fun r hr hd ↦ h.2 r fun j ↦ ?_⟩ <;>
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
  exact ⟨h.1 fun k ↦ (hZω k t (ht k)).1, fun r hr ↦ h.2 r fun k ↦ (hZω k t (ht k)).2 r hr⟩

/-- **The jumps of a series of single jumps.** Let `w` be the sum in `ℳ²(E)` of the single-jump
martingales `ξ k 1_{[[T k, ∞[[}`, and suppose that almost surely no two of the times `T k` coincide
where they are finite. Almost surely, for every `k`, the path of `w` jumps by `ξ k` at the time
`T k`, if it is finite. -/
theorem ae_jump_of_hasSum_singleJump (hw : HasSum Z w)
    (hZ : ∀ k, Z k ≡ᵐ[P] singleJump (T k) (ξ k))
    (hT : Pairwise fun j k ↦ ∀ᵐ ω ∂P, T j ω = T k ω → T j ω = ⊤) :
    ∀ᵐ ω ∂P, ∀ (k : κ) (t : ι), T k ω = t →
      Tendsto (w · ω) (𝓝[<] t) (𝓝 (w t ω - ξ k ω)) ∧ ∀ r, r ⋖ t → w r ω = w t ω - ξ k ω := by
  have hjump := fun k ↦ (hZ k).ae_jump_singleJump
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
    (hZ k).ae_jump_singleJump.mono fun ω hω t ht ↦ by
      simpa [ht] using hω t

end TauCeti.SquareIntegrable
