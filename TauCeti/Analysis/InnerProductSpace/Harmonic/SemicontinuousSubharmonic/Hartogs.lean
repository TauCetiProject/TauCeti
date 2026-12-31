/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Hartogs
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Representative
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.SmallBalls
import TauCeti.MeasureTheory.Integral.SubMeanValue.Compactness

/-!
# Hartogs' lemma for upper semicontinuous subharmonic functions

Let `E` be a finite-dimensional real inner product space with its volume measure, `U ⊆ E` open,
and `u k : E → EReal` subharmonic on `U` in the sense of `TauCeti.ESubharmonicOn` (upper
semicontinuous, with values in `[-∞, ∞)` and the sub-mean-value inequality on spheres).

* `TauCeti.exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub`: if the real parts of
  the `u k` are bounded in `L¹(K)` for every compact `K ⊆ U`, then along a subsequence `u (φ j)`
  the real parts converge in `L¹_loc(U)` to the real part of a subharmonic function `v` that is
  finite almost everywhere on `U`, and `limsup_j u (φ j) x ≤ v x` at every point `x ∈ U`. When
  each `u k` is finite almost everywhere on `U`, this is convergence of `u (φ j)` to `v` in
  `L¹_loc(U)`.
* `TauCeti.forall_eventually_lt_or_exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub`:
  **Hartogs' lemma.** If `U` is connected and the `u k` are uniformly bounded above on each
  compact subset of `U`, then either `u k → -∞` uniformly on each compact subset of `U`, or some
  subsequence, each term finite almost everywhere on `U`, converges in `L¹_loc(U)` to a
  subharmonic function `v` as above.
* `TauCeti.ESubharmonicOn.eqOn_zero_of_tendsto_setLIntegral_enorm`: if a sequence tends to `0` in
  `L¹_loc(U)` and also to a subharmonic function `v` finite almost everywhere on `U`, then `v = 0`
  at every point of `U`.

The `limsup` inequality can be strict, even on a dense set (`TauCeti.Examples.DenseLogPoles`),
and the passage to a subsequence cannot be avoided: for the constants `0, -1, 0, -2, …` neither
alternative holds for the whole sequence (`TauCeti.Examples.HartogsConstants`).

The proof assembles results stated elsewhere, mostly in the sign of superharmonic functions. The
dichotomy is `TauCeti.forall_eventually_lt_or_exists_strictMono_setLIntegral_eNorm_toReal_le`,
applied to the superharmonic functions `-u k` (`TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`)
along a subsequence that stays at least a constant at some point of a compact set, so that no term
is identically `-∞`. The real parts of the `u k` have the sub-mean-value property almost
everywhere (`TauCeti.ESubharmonicOn.ae_toReal_le_setAverage_toReal`), so a sequence bounded in
`L¹_loc(U)` has a subsequence converging in `L¹_loc(U)`
(`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball`). The negative
of the limit has the super-mean-value property almost everywhere, hence a superharmonic
representative `s` (`TauCeti.exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le`), and
`v = -s` is subharmonic (`TauCeti.IsSuperharmonicOn.eSubharmonicOn_neg`). The `limsup` inequality
is `TauCeti.le_liminf_of_tendsto_setLIntegral_enorm_sub` for `-u k` and `s`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {u : ℕ → E → EReal}

/-- **Compactness of subharmonic functions in `L¹_loc`.** Let `u k` be subharmonic on the open set
`U`, with real parts bounded in `L¹(K)` for every compact `K ⊆ U`, uniformly in `k`. Then there are
a subharmonic function `v` on `U`, finite almost everywhere on `U`, and a subsequence `u (φ j)`
whose real parts converge to the real part of `v` in `L¹_loc(U)`, with
`limsup_j u (φ j) x ≤ v x` at every point `x ∈ U`.

Only the real parts enter: a term that is `-∞` on a set of positive measure has real part `0`
there. When each `u k` is finite almost everywhere on `U`, as it is when `u k` is finite somewhere
on each connected component of `U`, the conclusion is convergence of `u (φ j)` to `v` in
`L¹_loc(U)`; Hartogs' lemma
(`TauCeti.forall_eventually_lt_or_exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub`)
records this finiteness for the subsequence it produces. -/
theorem exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub
    (hu : ∀ k, ESubharmonicOn (u k) U) (hU : IsOpen U)
    (hbdd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ≥0, ∀ k, ∫⁻ x in K, ‖(u k x).toReal‖ₑ ≤ M) :
    ∃ v : E → EReal, ESubharmonicOn v U ∧ (∀ᵐ x, x ∈ U → v x ≠ ⊥) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ K ⊆ U, IsCompact K →
          Tendsto (fun j ↦ ∫⁻ x in K, ‖(u (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) ∧
        ∀ x ∈ U, limsup (fun j ↦ u (φ j) x) atTop ≤ v x := by
  set w : ℕ → E → ℝ := fun k x ↦ (u k x).toReal
  have hw (k : ℕ) : LocallyIntegrableOn (w k) U := (hu k).locallyIntegrableOn hU
  -- A subsequence of the real parts converges in `L¹_loc(U)` to some `g`.
  obtain ⟨g, hg, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball hU hw
      (fun k ↦ (hu k).ae_toReal_le_setAverage_toReal hU) fun K hK hKU ↦ by
        obtain ⟨M, hM⟩ := hbdd K hKU hK
        refine ⟨M, fun k ↦ ?_⟩
        simp_rw [← Real.norm_eq_abs]
        rw [integral_norm_eq_lintegral_eNorm
          ((hw k).integrableOn_compact_subset hKU hK).aestronglyMeasurable]
        exact ENNReal.toReal_le_coe_of_le_coe (hM k)
  -- The negatives `-w (φ j)` have the super-mean-value property and converge to `-g`.
  have hlim' : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖(-w (φ j)) x - (-g) x‖ₑ) atTop (𝓝 0) := fun K hK hKU ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, eNorm_sub_rev] using hlim K hK hKU
  have hsup (j : ℕ) : ∀ᵐ x, x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      ⨍ z in ball x r, (-w (φ j)) z ≤ (-w (φ j)) x := by
    filter_upwards [(hu (φ j)).ae_toReal_le_setAverage_toReal hU] with x hx hxU r hr hsub
    rw [average_neg, Pi.neg_apply, neg_le_neg_iff]
    exact hx hxU r hr hsub
  -- `-g` has a superharmonic representative `s`, and the limit is `v = -s`.
  obtain ⟨s, hs, hsg, hstend, -⟩ := exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le hU
    hg.neg (ae_setAverage_ball_le_of_tendsto_setLIntegral_enorm_sub hU (fun j ↦ (hw (φ j)).neg)
      hg.neg hsup hlim')
  refine ⟨-s, hs.eSubharmonicOn_neg, ?_, φ, hφ, fun K hKU hK ↦ ?_, fun x hx ↦ ?_⟩
  · filter_upwards [hsg] with x hx hxU
    simp [hx hxU]
  · refine (hlim K hK hKU).congr fun j ↦ lintegral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hK.measurableSet).2 (hsg.mono fun x hx hxK ↦ hx (hKU hxK))]
      with x hx
    simp [w, hx]
  · -- Hartogs' `liminf` inequality for the superharmonic functions `-u (φ j)` and `s`.
    have h := le_liminf_of_tendsto_setLIntegral_enorm_sub (b := -fun j ↦ u (φ j) x)
      (fun j ↦ (hw (φ j)).neg) hg.neg hlim' (hU.mem_nhds hx) (hstend x hx)
      fun j r hr hsub ↦ by
        rw [average_neg, Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff]
        exact (hu (φ j)).le_setAverage_toReal hr hsub
    rw [EReal.liminf_neg] at h
    exact EReal.le_neg_of_le_neg h

/-- **Hartogs' lemma.** Let `u k` be subharmonic on a connected open set `U` and uniformly bounded
above on each compact subset of `U`. Then either `u k → -∞` uniformly on each compact subset of
`U`, or there are a subharmonic function `v` on `U`, finite almost everywhere on `U`, and a
subsequence `u (φ j)`, each term finite almost everywhere on `U`, converging to `v` in
`L¹_loc(U)`, with `limsup_j u (φ j) x ≤ v x` at every
point `x ∈ U`. -/
theorem forall_eventually_lt_or_exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub
    (hu : ∀ k, ESubharmonicOn (u k) U) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hbdd : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ k, ∀ x ∈ K, u k x ≤ C) :
    (∀ K ⊆ U, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, u k x < M) ∨
      ∃ v : E → EReal, ESubharmonicOn v U ∧ (∀ᵐ x, x ∈ U → v x ≠ ⊥) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, ∀ᵐ x, x ∈ U → u (φ j) x ≠ ⊥) ∧
          (∀ K ⊆ U, IsCompact K →
            Tendsto (fun j ↦ ∫⁻ x in K, ‖(u (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) ∧
          ∀ x ∈ U, limsup (fun j ↦ u (φ j) x) atTop ≤ v x := by
  refine or_iff_not_imp_left.2 fun hnot ↦ ?_
  push Not at hnot
  obtain ⟨K, hKU, hK, M, hfreq⟩ := hnot
  -- Along a subsequence each term is at least `M` at some point of `K`, so none is `≡ -∞`.
  obtain ⟨ψ, hψ, hψM⟩ := extraction_of_frequently_atTop hfreq
  choose y hyK hyM using hψM
  have hs (j : ℕ) : IsSuperharmonicOn (-u (ψ j)) U :=
    (hu (ψ j)).isSuperharmonicOn_neg fun x hx ↦ ⟨y j,
      by rw [hconn.connectedComponentIn hx]; exact hKU (hyK j),
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hyM j)⟩
  have hsbdd : ∀ L ⊆ U, IsCompact L → ∃ c : ℝ, ∀ j, ∀ x ∈ L, (c : EReal) ≤ (-u (ψ j)) x :=
    fun L hLU hL ↦ by
      obtain ⟨C, hC⟩ := hbdd L hLU hL
      exact ⟨-C, fun j x hx ↦ by
        rw [EReal.coe_neg, Pi.neg_apply, EReal.neg_le_neg_iff]
        exact hC _ x hx⟩
  rcases forall_eventually_lt_or_exists_strictMono_setLIntegral_eNorm_toReal_le hs hU hconn hsbdd
    with h | ⟨φ, hφ, hL1⟩
  · -- The subsequence does not tend to `-∞` uniformly on `K`.
    obtain ⟨j, hj⟩ := (h K hKU hK (-M)).exists
    have hlt := hj (y j) (hyK j)
    rw [EReal.coe_neg, Pi.neg_apply, EReal.neg_lt_neg_iff] at hlt
    exact absurd (hyM j) hlt.not_ge
  -- A further subsequence is bounded in `L¹_loc(U)`, hence has a subharmonic limit.
  obtain ⟨v, hv, hvbot, φ', hφ', hlim, hsup⟩ :=
    exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub (u := fun j ↦ u (ψ (φ j)))
      (fun j ↦ hu _) hU fun L hLU hL ↦ by
        obtain ⟨M, hM⟩ := hL1 L hLU hL
        exact ⟨M, fun j ↦ by simpa [EReal.toReal_neg_eq] using hM j⟩
  refine ⟨v, hv, hvbot, ψ ∘ φ ∘ φ', hψ.comp (hφ.comp hφ'), fun j ↦ ?_, hlim, hsup⟩
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 ((hs (φ (φ' j))).ae_ne_top hU)]
    with x hx hxU
  simpa [EReal.neg_eq_top_iff] using hx hxU

/-- **A Hartogs limit of a sequence tending to `0` is `0`.** Let the real parts of `w j` tend to
`0` in `L¹_loc(U)` on an open set `U`. If they also converge in `L¹_loc(U)` to the real part of a
subharmonic function `v` finite almost everywhere on `U`, as in Hartogs' lemma
(`TauCeti.forall_eventually_lt_or_exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub`),
then `v = 0` at every point of `U`. The real part of `v` vanishes almost everywhere
(`MeasureTheory.tendstoInMeasure_ae_unique`), and a subharmonic function equal to `0` almost
everywhere is `0` (`TauCeti.ESubharmonicOn.eqOn_sub_of_ae_eq`). -/
theorem ESubharmonicOn.eqOn_zero_of_tendsto_setLIntegral_enorm {v : E → EReal}
    (hv : ESubharmonicOn v U) (hU : IsOpen U) (hvbot : ∀ᵐ x, x ∈ U → v x ≠ ⊥)
    {w : ℕ → E → EReal}
    (hw : ∀ j, AEStronglyMeasurable (fun x ↦ (w j x).toReal) (volume.restrict U))
    (hw0 : ∀ K ⊆ U, IsCompact K → Tendsto (fun j ↦ ∫⁻ x in K, ‖(w j x).toReal‖ₑ) atTop (𝓝 0))
    (hlim : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖(w j x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) :
    EqOn v 0 U := by
  intro x hx
  obtain ⟨r, hr, hxr⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hB : ball x r ⊆ U := ball_subset_closedBall.trans hxr
  -- On a closed ball about `x` in `U`, the real part of `v` vanishes almost everywhere: the real
  -- parts of the `w j` tend in measure both to it and to `0`.
  have hwm (j : ℕ) : AEStronglyMeasurable (fun y ↦ (w j y).toReal)
      (volume.restrict (closedBall x r)) :=
    (hw j).mono_measure (Measure.restrict_mono hxr le_rfl)
  have hvm : AEStronglyMeasurable (fun y ↦ (v y).toReal) (volume.restrict (closedBall x r)) :=
    ((hv.locallyIntegrableOn hU).integrableOn_compact_subset hxr
      (isCompact_closedBall x r)).aestronglyMeasurable
  have hK : (fun y ↦ (v y).toReal) =ᵐ[volume.restrict (closedBall x r)] 0 := by
    refine tendstoInMeasure_ae_unique (f := fun j y ↦ (w j y).toReal) (u := atTop)
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_)
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_)
    · simp_rw [eLpNorm_one_eq_lintegral_eNorm ((hwm _).sub hvm), Pi.sub_apply]
      exact hlim _ hxr (isCompact_closedBall x r)
    · simp_rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hwm _)]
      exact hw0 _ hxr (isCompact_closedBall x r)
  -- So `v = 0 - 0` almost everywhere on `ball x r`, hence everywhere there.
  have hae : ∀ᵐ z, z ∈ ball x r → v z = ((0 : ℝ) : EReal) - ((0 : ℝ) : EReal) := by
    rw [← ae_restrict_iff' measurableSet_ball]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hK,
      ae_restrict_of_ae_restrict_of_subset hB ((ae_restrict_iff' hU.measurableSet).2 hvbot),
      ae_restrict_mem measurableSet_ball] with z hz hzbot hzB
    rcases EReal.toReal_eq_zero_iff.1 hz with h | h | h
    · simp [h]
    · exact absurd h (hv.ne_top z (hB hzB))
    · exact absurd h hzbot
  simpa using (hv.mono hB).eqOn_sub_of_ae_eq isOpen_ball
    (InnerProductSpace.harmonicOnNhd_const (0 : ℝ)) (isSuperharmonicOn_const 0) hae
    (mem_ball_self hr)

end TauCeti
