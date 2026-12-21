/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.SmallBalls
import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DensePoles

/-!
# Hartogs' `limsup` inequality can be strict on a dense set

Hartogs' lemma
(`TauCeti.forall_eventually_lt_or_exists_eSubharmonicOn_subseq_tendsto_setLIntegral_enorm_sub`)
says that subharmonic functions `u k` on a connected open set `U`, uniformly bounded above on
compact sets, either tend to `-∞` locally uniformly or have a subsequence `u (φ j)` converging in
`L¹_loc(U)` to a subharmonic function `v`, with `limsup_j u (φ j) x ≤ v x` at every `x ∈ U`. This
file checks that the inequality can be strict on a dense subset of `U`, so that convergence in
`L¹_loc` does not give pointwise convergence anywhere on that set.

On the unit disc `D` of `ℂ`, take a sequence `(q m)` dense in `D` and

`u k x = ∑_m log (‖x - q m‖ / 2) / (2^{m+1} (k + 1))`,

the negatives of the superharmonic functions `s k` of
`TauCeti.exists_isSuperharmonicOn_tendsto_setLIntegral_zero_and_subset_closure_eq_top`. Each `u k`
is subharmonic on `D`, nonpositive and finite almost everywhere on `D`, so Hartogs' lemma applies;
`u k → 0` in `L¹(D)`; and `u k (q m) = -∞` for all `k` and `m`.

* `TauCeti.Examples.DenseLogPoles.eqOn_zero_of_tendsto`: if the `L¹` norms of `u k` on an open set
  `U` tend to `0`, every subharmonic `L¹_loc(U)` limit `v` of a subsequence, as produced by
  Hartogs' lemma, is `0` on `U`. The real part of `v` is a limit in measure of both the `u k` and
  `0`, so it vanishes almost everywhere (`MeasureTheory.tendstoInMeasure_ae_unique`); then `-v` and
  `0` are superharmonic functions equal almost everywhere, hence equal
  (`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`).
* `TauCeti.Examples.DenseLogPoles.exists_eSubharmonicOn_tendsto_and_limsup_lt`: so
  `limsup_j u (φ j) (q m) = -∞ < 0 = v (q m)` at every pole, and the set where Hartogs'
  inequality is strict is dense in `D`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti.Examples.DenseLogPoles

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Hartogs limit is `0`.** Let the `L¹` norms of `u k` on an open set `U` tend to `0`. If a
subsequence `u (φ j)` converges in `L¹_loc(U)` to a subharmonic function `v` finite almost
everywhere on `U`, as in the second alternative of Hartogs' lemma, then `v = 0` on `U`. -/
theorem eqOn_zero_of_tendsto {U : Set E} (hU : IsOpen U) {u : ℕ → E → EReal}
    (hu : ∀ k, AEStronglyMeasurable (fun x ↦ (u k x).toReal) (volume.restrict U))
    (hu0 : Tendsto (fun k ↦ ∫⁻ x in U, ‖(u k x).toReal‖ₑ) atTop (𝓝 0)) {v : E → EReal}
    (hv : ESubharmonicOn v U) (hvbot : ∀ᵐ x, x ∈ U → v x ≠ ⊥) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖(u (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) :
    EqOn v 0 U := by
  intro x hx
  obtain ⟨r, hr, hxr⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hB : ball x r ⊆ U := ball_subset_closedBall.trans hxr
  -- On a closed ball about `x` in `U`, the real part of `v` vanishes almost everywhere: the real
  -- parts of the `u (φ j)` tend in measure both to it and to `0`.
  have hum (j : ℕ) : AEStronglyMeasurable (fun y ↦ (u (φ j) y).toReal)
      (volume.restrict (closedBall x r)) :=
    (hu (φ j)).mono_measure (Measure.restrict_mono hxr le_rfl)
  have hvm : AEStronglyMeasurable (fun y ↦ (v y).toReal) (volume.restrict (closedBall x r)) :=
    ((hv.locallyIntegrableOn hU).integrableOn_compact_subset hxr
      (isCompact_closedBall x r)).aestronglyMeasurable
  have hK : (fun y ↦ (v y).toReal) =ᵐ[volume.restrict (closedBall x r)] 0 := by
    refine tendstoInMeasure_ae_unique (f := fun j y ↦ (u (φ j) y).toReal) (u := atTop)
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_)
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_)
    · simp_rw [eLpNorm_one_eq_lintegral_eNorm ((hum _).sub hvm), Pi.sub_apply]
      exact hlim _ hxr (isCompact_closedBall x r)
    · simp_rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hum _)]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu0.comp hφ)
        (fun _ ↦ zero_le) fun _ ↦ lintegral_mono_set hxr
  -- So `-v` and `0` are superharmonic functions on `ball x r` equal almost everywhere there.
  have hvbot' : ∀ᵐ y ∂volume.restrict (ball x r), v y ≠ ⊥ :=
    ae_restrict_of_ae_restrict_of_subset hB ((ae_restrict_iff' hU.measurableSet).2 hvbot)
  have : (ae (volume.restrict (ball x r))).NeBot :=
    ae_restrict_neBot.2 (measure_ball_pos volume x hr).ne'
  obtain ⟨y, hy, hyB⟩ := (hvbot'.and (ae_restrict_mem measurableSet_ball)).exists
  have hs := (hv.mono hB).isSuperharmonicOn_neg fun z hz ↦ by
    rw [(convex_ball x r).isPreconnected.connectedComponentIn hz]
    exact ⟨y, hyB, hy⟩
  have heq := hs.eqOn_of_ae_eq (isSuperharmonicOn_const 0) isOpen_ball (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hK, hvbot',
      ae_restrict_mem measurableSet_ball] with z hz hzbot hzB
    have hz0 : v z = 0 := by
      rcases EReal.toReal_eq_zero_iff.1 hz with h | h | h
      · exact h
      · exact absurd h (hv.ne_top z (hB hzB))
      · exact absurd h hzbot
    simp [hz0]) (mem_ball_self hr)
  simpa using heq

/-- **Hartogs' inequality can be strict on a dense set.** There are subharmonic functions `u k` on
the unit disc `D` of `ℂ`, nonpositive and finite almost everywhere on `D`, with `u k → 0` in
`L¹(D)` and `u k x = -∞` for all `k` on a dense subset of `D`. For every subsequence converging in
`L¹_loc(D)` to a subharmonic function `v` finite almost everywhere on `D`, as in Hartogs' lemma,
`v = 0` on `D` and the points where `limsup_j u (φ j) x < v x` are dense in `D`. -/
theorem exists_eSubharmonicOn_tendsto_and_limsup_lt :
    ∃ u : ℕ → ℂ → EReal, (∀ k, ESubharmonicOn (u k) (ball 0 1)) ∧ (∀ k x, u k x ≤ 0) ∧
      (∀ k, ∀ᵐ x, x ∈ ball (0 : ℂ) 1 → u k x ≠ ⊥) ∧
      Tendsto (fun k ↦ ∫⁻ x in ball (0 : ℂ) 1, ‖(u k x).toReal‖ₑ) atTop (𝓝 0) ∧
      ball (0 : ℂ) 1 ⊆ closure {x ∈ ball (0 : ℂ) 1 | ∀ k, u k x = ⊥} ∧
      ∀ (v : ℂ → EReal) (φ : ℕ → ℕ), ESubharmonicOn v (ball 0 1) →
        (∀ᵐ x, x ∈ ball (0 : ℂ) 1 → v x ≠ ⊥) → StrictMono φ →
        (∀ K ⊆ ball (0 : ℂ) 1, IsCompact K →
          Tendsto (fun j ↦ ∫⁻ x in K, ‖(u (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) →
        EqOn v 0 (ball 0 1) ∧
          ball (0 : ℂ) 1 ⊆
            closure {x ∈ ball (0 : ℂ) 1 | limsup (fun j ↦ u (φ j) x) atTop < v x} := by
  obtain ⟨s, hs, hs0, hdense⟩ :=
    exists_isSuperharmonicOn_tendsto_setLIntegral_zero_and_subset_closure_eq_top
  set u : ℕ → ℂ → EReal := fun k x ↦ -(s k x : EReal)
  have hu (k : ℕ) : ESubharmonicOn (u k) (ball 0 1) := (hs k).eSubharmonicOn_neg
  -- The norm of the real part of `u k x` is at most `s k x`.
  have hle (k : ℕ) (x : ℂ) : ‖(u k x).toReal‖ₑ ≤ s k x := by
    rcases eq_or_ne (s k x) ⊤ with h | h
    · simp [h]
    · simp [u, EReal.toReal_neg_eq, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal h]
  have hL1 : Tendsto (fun k ↦ ∫⁻ x in ball (0 : ℂ) 1, ‖(u k x).toReal‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs0 (fun _ ↦ zero_le)
      fun k ↦ lintegral_mono (hle k)
  -- The common poles of the `u k` are dense in the disc.
  have hpoles : ball (0 : ℂ) 1 ⊆ closure {x ∈ ball (0 : ℂ) 1 | ∀ k, u k x = ⊥} := by
    refine fun x hx ↦ closure_mono ?_ (isOpen_ball.inter_closure ⟨hx, hdense hx⟩)
    rintro y ⟨hyB, hy⟩
    exact ⟨hyB, fun k ↦ by simp [u, hy k]⟩
  refine ⟨u, hu, fun k x ↦ by
    simpa [u] using EReal.coe_ennreal_nonneg (s k x), fun k ↦ ?_, hL1, hpoles,
    fun v φ hv hvbot hφ hlim ↦ ?_⟩
  · filter_upwards [(ae_restrict_iff' measurableSet_ball).1 ((hs k).ae_ne_top isOpen_ball)]
      with x hx hxB
    simpa [u] using hx hxB
  have hv0 := eqOn_zero_of_tendsto isOpen_ball
    (fun k ↦ ((hu k).locallyIntegrableOn isOpen_ball).aestronglyMeasurable) hL1 hv hvbot
    hφ.tendsto_atTop hlim
  refine ⟨hv0, hpoles.trans (closure_mono fun x ⟨hxB, hx⟩ ↦ ⟨hxB, ?_⟩)⟩
  simp [hx, hv0 hxB]

end TauCeti.Examples.DenseLogPoles
