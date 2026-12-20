/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Hartogs
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.SmallBalls

/-!
# Hartogs' lemma for upper semicontinuous subharmonic functions

Let `E` be a finite-dimensional real inner product space with its volume measure, and let
`u k : E → EReal` be subharmonic on a connected open set `Ω` in the sense of
`TauCeti.ESubharmonicOn`, uniformly bounded above on each compact subset of `Ω`. **Hartogs' lemma**
(`TauCeti.forall_eventually_lt_or_exists_strictMono_eSubharmonicOn_limsup_le`) says that

* either `u k → -∞` uniformly on each compact subset of `Ω`,
* or a subsequence `u (φ j)`, none of whose members is identically `-∞` on `Ω`, converges in
  `L¹_loc(Ω)` to a subharmonic function `v`, finite somewhere on `Ω`, and
  `limsup_j u (φ j) x ≤ v x` at every point `x ∈ Ω`.

Convergence in `L¹_loc(Ω)` means that the real parts of the `u (φ j)` converge to that of `v` in
`L¹(K)` for every compact `K ⊆ Ω`. A member identically `-∞` has real part `0`, so the clause
that every member is finite somewhere on `Ω` keeps such members out of the subsequence. The
`limsup` inequality can be strict, even on a dense set, so `L¹_loc` convergence does not give
pointwise convergence. The subsequence cannot be avoided: for the constants
`0, -1, 0, -2, 0, -3, …` neither alternative holds for the whole sequence
(`TauCeti.Examples.HartogsConstants`, in the superharmonic sign convention).

Members of the sequence identically `-∞` are harmless: if the first alternative fails, some
compact set `K` and real `M` have infinitely many `u k` reaching `M` on `K`, and along those `k`
the negatives `-u k` are superharmonic in the sense of `TauCeti.IsSuperharmonicOn`
(`TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`). Hartogs' lemma for superharmonic functions
(`TauCeti.forall_eventually_lt_or_exists_strictMono_isSuperharmonicOn_le_liminf`) applies to
them; its first alternative is excluded by the choice of `K` and `M`, and the negative of its
superharmonic limit is subharmonic (`TauCeti.IsSuperharmonicOn.eSubharmonicOn_neg`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Theorem 4.1.9.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, Proposition 4.21.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Hartogs' lemma.** Let `u k` be subharmonic on a connected open set `Ω` and uniformly bounded
above on each compact subset of `Ω`. Either `u k → -∞` uniformly on each compact subset of `Ω`, or
there are a subsequence `u (φ j)`, each member finite somewhere on `Ω`, and a function `v`
subharmonic on `Ω` and finite somewhere on it such that the real parts of the `u (φ j)` converge
to that of `v` in `L¹(K)` for every compact `K ⊆ Ω`, and `limsup_j u (φ j) x ≤ v x` at every
point `x ∈ Ω`. -/
theorem forall_eventually_lt_or_exists_strictMono_eSubharmonicOn_limsup_le
    {u : ℕ → E → EReal} {Ω : Set E} (hu : ∀ k, ESubharmonicOn (u k) Ω) (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω)
    (hbdd : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ k, ∀ x ∈ K, u k x ≤ C) :
    (∀ K ⊆ Ω, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, u k x < M) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, ∃ x ∈ Ω, u (φ j) x ≠ ⊥) ∧
        ∃ v : E → EReal, ESubharmonicOn v Ω ∧ (∃ x ∈ Ω, v x ≠ ⊥) ∧
        (∀ K ⊆ Ω, IsCompact K →
          Tendsto (fun j ↦ ∫⁻ x in K, ‖(u (φ j) x).toReal - (v x).toReal‖ₑ) atTop (𝓝 0)) ∧
        ∀ x ∈ Ω, limsup (fun j ↦ u (φ j) x) atTop ≤ v x := by
  refine or_iff_not_imp_left.2 fun hnot ↦ ?_
  push Not at hnot
  -- A subsequence `u (ψ j)` reaches `M` at a point `x j` of the compact set `K`.
  obtain ⟨K, hKΩ, hK, M, hfreq⟩ := hnot
  obtain ⟨ψ, hψ, hx⟩ := extraction_of_frequently_atTop hfreq
  choose x hxK hxM using hx
  -- Being finite somewhere on the preconnected `Ω`, each `u (ψ j)` has a superharmonic negative.
  have hs (j : ℕ) : IsSuperharmonicOn (-u (ψ j)) Ω :=
    (hu (ψ j)).isSuperharmonicOn_neg fun y hy ↦ ⟨x j,
      (hconn.connectedComponentIn hy).symm ▸ hKΩ (hxK j),
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hxM j)⟩
  rcases forall_eventually_lt_or_exists_strictMono_isSuperharmonicOn_le_liminf hs hΩ hconn
      (fun L hLΩ hL ↦ (hbdd L hLΩ hL).elim fun C hC ↦ ⟨-C, fun j y hy ↦ by
        rw [EReal.coe_neg, Pi.neg_apply, EReal.neg_le_neg_iff]; exact hC (ψ j) y hy⟩) with
    hlim | ⟨φ, hφ, t, ht, hconv, hle⟩
  · -- The negatives cannot tend to `⊤` on `K`, where they stay below `-M` at `x j`.
    obtain ⟨j, hj⟩ := (hlim K hKΩ hK (-M)).exists
    have h := hj (x j) (hxK j)
    rw [Pi.neg_apply, EReal.coe_neg, EReal.neg_lt_neg_iff] at h
    exact absurd (hxM j) h.not_ge
  refine ⟨ψ ∘ φ, hψ.comp hφ, fun j ↦ ⟨x (φ j), hKΩ (hxK (φ j)),
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) (hxM (φ j))⟩, -t, ht.eSubharmonicOn_neg hΩ, ?_,
    fun L hLΩ hL ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨z, hz, hzt⟩ := ht.exists_ne_top _ (hKΩ (hxK 0))
    exact ⟨z, connectedComponentIn_subset _ _ hz, by simpa [EReal.neg_eq_bot_iff] using hzt⟩
  · refine (hconv L hLΩ hL).congr fun j ↦ lintegral_congr fun z ↦ ?_
    rw [← eNorm_neg, Pi.neg_apply, Pi.neg_apply, EReal.toReal_neg_eq, EReal.toReal_neg_eq,
      Function.comp_apply]
    congr 1
    ring
  · have h := hle y hy
    simp only [Pi.neg_apply] at h
    rw [← Pi.neg_def, EReal.liminf_neg] at h
    exact EReal.le_neg_of_le_neg h

end TauCeti
