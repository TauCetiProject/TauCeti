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

Let `E` be a finite-dimensional real inner product space with its volume measure, `Ω ⊆ E` open,
and `u k : E → EReal` subharmonic on `Ω` in the sense of `TauCeti.ESubharmonicOn`.

* `TauCeti.exists_strictMono_eSubharmonicOn_tendsto_setLIntegral_eNorm_sub`: if the real parts of
  the `u k` are bounded in `L¹_loc(Ω)`, then the real parts of a subsequence `u (φ j)` converge in
  `L¹_loc(Ω)` to that of a subharmonic function `v`, finite somewhere on each connected component
  of `Ω`, and `limsup_j u (φ j) x ≤ v x` at every point `x ∈ Ω`. The real part of `⊥` is `0`, so
  this says nothing more about the components where some `u k` is identically `⊥`; on the others
  `u k` is finite almost everywhere (`TauCeti.ESubharmonicOn.ae_ne_bot`).
* `TauCeti.forall_eventually_lt_or_exists_strictMono_eSubharmonicOn_tendsto_setLIntegral_eNorm_sub`,
  **Hartogs' lemma**: if `Ω` is connected and the `u k` are locally uniformly bounded above, then
  either `u k → ⊥` locally uniformly on `Ω`, or some subsequence of functions that are not
  identically `⊥` on `Ω`, hence finite almost everywhere on `Ω`, converges in `L¹_loc(Ω)` to a
  subharmonic `v` as above.

The `limsup` inequality may be strict, even on a dense set of points, and the subsequence is
needed: for the constants `0, -1, 0, -2, 0, -3, …` neither alternative holds for the whole
sequence.

Both results come from the corresponding statements for superharmonic functions, applied to
`-u k` (`TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`): the Hartogs dichotomy in `L¹_loc`
(`TauCeti.forall_eventually_lt_or_exists_strictMono_setLIntegral_eNorm_toReal_le`), compactness
in `L¹_loc` of functions with the sub-mean-value property
(`TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball`), the
superharmonic representative of an `L¹_loc` limit
(`TauCeti.exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le`) and the pointwise `liminf`
inequality (`TauCeti.le_liminf_of_tendsto_setLIntegral_enorm_sub`). The limit is subharmonic by
`TauCeti.IsSuperharmonicOn.eSubharmonicOn_neg`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : ℕ → E → EReal} {Ω : Set E}

/-- **Compactness of subharmonic functions in `L¹_loc`.** Let `u k` be subharmonic on the open set
`Ω`, with real parts bounded in `L¹(K)` for every compact `K ⊆ Ω`, uniformly in `k`. Then there
are a subsequence `u (φ j)` and a function `v`, subharmonic on `Ω` and finite somewhere on each
connected component of `Ω`, such that the real parts of `u (φ j)` converge to that of `v` in
`L¹(K)` for every compact `K ⊆ Ω`, and `limsup_j u (φ j) x ≤ v x` at every `x ∈ Ω`.

The statement is about real parts, and the real part of `⊥` is `0`: a `u k` that is identically
`⊥` on a connected component of `Ω` is allowed, and contributes `0` there. If each `u k` is
finite somewhere on each connected component of `Ω`, then it is finite almost everywhere on `Ω`
(`TauCeti.ESubharmonicOn.ae_ne_bot`), and this is compactness of the `u k` in `L¹_loc(Ω)`. -/
theorem exists_strictMono_eSubharmonicOn_tendsto_setLIntegral_eNorm_sub
    (hu : ∀ k, ESubharmonicOn (u k) Ω) (hΩ : IsOpen Ω)
    (hL1 : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ≥0, ∀ k, ∫⁻ x in K, ‖(u k x).toReal‖ₑ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → EReal, ESubharmonicOn v Ω ∧
      (∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, v y ≠ ⊥) ∧
      (∀ K ⊆ Ω, IsCompact K →
        Tendsto (fun j ↦ ∫⁻ x in K, ‖(u (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) ∧
      ∀ x ∈ Ω, limsup (fun j ↦ u (φ j) x) atTop ≤ v x := by
  have hint (k : ℕ) := (hu k).locallyIntegrableOn hΩ
  -- A subsequence of the real parts converges in `L¹_loc(Ω)` to some `g`.
  obtain ⟨g, hg, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_ae_le_setAverage_ball hΩ hint
      (fun k ↦ (hu k).ae_toReal_le_setAverage_toReal hΩ) fun K hK hKΩ ↦ by
      obtain ⟨M, hM⟩ := hL1 K hKΩ hK
      refine ⟨M, fun k ↦ ?_⟩
      simp_rw [← Real.norm_eq_abs]
      rw [integral_norm_eq_lintegral_eNorm
        ((hint k).integrableOn_compact_subset hKΩ hK).aestronglyMeasurable]
      exact ENNReal.toReal_le_coe_of_le_coe (hM k)
  -- The negatives converge to `-g`, which therefore has the super-mean-value property.
  have hlim' (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      Tendsto (fun j ↦ ∫⁻ x in K, ‖-(u (φ j) x).toReal - -g x‖ₑ) atTop (𝓝 0) := by
    simpa only [← neg_sub', eNorm_neg] using hlim K hK hKΩ
  have hsup := ae_setAverage_ball_le_of_tendsto_setLIntegral_enorm_sub hΩ
    (fun j ↦ (hint (φ j)).neg) hg.neg
    (fun j ↦ by
      filter_upwards [(hu (φ j)).ae_toReal_le_setAverage_toReal hΩ] with x hx hxΩ r hr hsub
      rw [average_neg, Pi.neg_apply, neg_le_neg_iff]
      exact hx hxΩ r hr hsub)
    hlim'
  obtain ⟨s, hs, hsae, hstend, -⟩ :=
    exists_isSuperharmonicOn_ae_eq_of_ae_setAverage_ball_le (μ := volume) hΩ hg.neg hsup
  refine ⟨φ, hφ, -s, hs.eSubharmonicOn_neg hΩ, fun x hx ↦ ?_, fun K hKΩ hK ↦ ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨y, hy, hsy⟩ := hs.exists_ne_top x hx
    exact ⟨y, hy, by simpa [EReal.neg_eq_bot_iff] using hsy⟩
  · -- Almost everywhere on `Ω`, the real part of `-s` is `g`.
    refine (hlim K hK hKΩ).congr fun j ↦ lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hsae, ae_restrict_mem hK.measurableSet] with y hy hyK
    simp [hy (hKΩ hyK)]
  · -- `u (φ j) x` dominates the ball averages of the real part of `u (φ j)`.
    have h := le_liminf_of_tendsto_setLIntegral_enorm_sub (b := fun j ↦ -u (φ j) x)
      (fun j ↦ (hint (φ j)).neg) hg.neg (fun K hK hKΩ ↦ hlim' K hK hKΩ) (hΩ.mem_nhds hx)
      (hstend x hx) fun j r hr hsub ↦ by
        rw [average_neg, EReal.coe_neg, EReal.neg_le_neg_iff]
        exact (hu (φ j)).le_setAverage_toReal hr hsub
    rw [← Pi.neg_def, EReal.liminf_neg] at h
    exact EReal.le_neg_of_le_neg h

/-- **Hartogs' lemma.** Let `u k` be subharmonic on the connected open set `Ω` and uniformly
bounded above on each compact subset of `Ω`. Then either `u k → ⊥` uniformly on each compact
subset of `Ω`, or there are a subsequence `u (φ j)`, none of them identically `⊥` on `Ω`, and a
function `v`, subharmonic on `Ω` and not identically `⊥` there, such that the real parts of
`u (φ j)` converge to that of `v` in `L¹(K)` for every compact `K ⊆ Ω`, and
`limsup_j u (φ j) x ≤ v x` at every `x ∈ Ω`. Since `Ω` is connected, each `u (φ j)` is finite
almost everywhere on `Ω` (`TauCeti.ESubharmonicOn.ae_ne_bot`), so it converges to `v` in
`L¹_loc(Ω)`. -/
theorem forall_eventually_lt_or_exists_strictMono_eSubharmonicOn_tendsto_setLIntegral_eNorm_sub
    (hu : ∀ k, ESubharmonicOn (u k) Ω) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ k, ∀ x ∈ K, u k x ≤ C) :
    (∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, u k x < M) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, ∃ x ∈ Ω, u (φ j) x ≠ ⊥) ∧
        ∃ v : E → EReal, ESubharmonicOn v Ω ∧ (∃ x ∈ Ω, v x ≠ ⊥) ∧
        (∀ K ⊆ Ω, IsCompact K →
          Tendsto (fun j ↦ ∫⁻ x in K, ‖(u (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) ∧
        ∀ x ∈ Ω, limsup (fun j ↦ u (φ j) x) atTop ≤ v x := by
  refine or_iff_not_imp_left.2 fun hnot ↦ ?_
  push Not at hnot
  obtain ⟨K, hKΩ, hK, M, hfreq⟩ := hnot
  -- A subsequence along which each `u (ψ j)` is at least `M` somewhere on `K`.
  obtain ⟨ψ, hψ, hx⟩ := extraction_of_frequently_atTop hfreq
  choose x hxK hxM using hx
  -- The `-u (ψ j)` are superharmonic, since `Ω` is connected and each `u (ψ j)` is finite
  -- somewhere.
  have hs (j : ℕ) : IsSuperharmonicOn (-u (ψ j)) Ω :=
    (hu (ψ j)).isSuperharmonicOn_neg fun y hy ↦ ⟨x j, by
      rw [hconn.connectedComponentIn hy]; exact hKΩ (hxK j),
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hxM j)⟩
  have hbdd' : ∀ L ⊆ Ω, IsCompact L → ∃ c : ℝ, ∀ j, ∀ y ∈ L, (c : EReal) ≤ (-u (ψ j)) y :=
    fun L hLΩ hL ↦ let ⟨C, hC⟩ := hbdd L hLΩ hL; ⟨-C, fun j y hy ↦ by
      rw [Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff]
      exact hC (ψ j) y hy⟩
  rcases forall_eventually_lt_or_exists_strictMono_setLIntegral_eNorm_toReal_le hs hΩ hconn
    hbdd' with h | ⟨φ, hφ, hL1⟩
  · -- Divergence of the `-u (ψ j)` to `⊤` on `K` is excluded by the points `x j`.
    obtain ⟨j, hj⟩ := (h K hKΩ hK (-M)).exists
    have := hj (x j) (hxK j)
    rw [Pi.neg_apply, EReal.coe_neg, EReal.neg_lt_neg_iff] at this
    exact absurd (hxM j) this.not_ge
  · obtain ⟨φ', hφ', v, hv, hvfin, hlim, hlimsup⟩ :=
      exists_strictMono_eSubharmonicOn_tendsto_setLIntegral_eNorm_sub
        (u := fun j ↦ u (ψ (φ j))) (fun j ↦ hu _) hΩ fun L hLΩ hL ↦ by
          simpa [EReal.toReal_neg] using hL1 L hLΩ hL
    obtain ⟨y, hyC, hy⟩ := hvfin _ (hKΩ (hxK 0))
    exact ⟨ψ ∘ φ ∘ φ', hψ.comp (hφ.comp hφ'),
      fun j ↦ ⟨x (φ (φ' j)), hKΩ (hxK _), ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hxM _)⟩, v, hv,
      ⟨y, connectedComponentIn_subset _ _ hyC, hy⟩, hlim, hlimsup⟩

end TauCeti
