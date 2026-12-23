/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Hartogs
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.Integrability
import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic.SmallBalls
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

* `TauCeti.Examples.DenseLogPoles.exists_eSubharmonicOn_tendsto_and_limsup_lt`: every
  subharmonic `L¹_loc(D)` limit `v` of a subsequence `u (φ j)`, as produced by Hartogs' lemma, is
  `0` on `D` (`TauCeti.ESubharmonicOn.eqOn_zero_of_tendsto_setLIntegral_enorm`). So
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
  have hv0 := hv.eqOn_zero_of_tendsto_setLIntegral_enorm isOpen_ball hvbot (w := u ∘ φ)
    (fun j ↦ ((hu (φ j)).locallyIntegrableOn isOpen_ball).aestronglyMeasurable)
    (fun K hK _ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hL1.comp hφ.tendsto_atTop) (fun _ ↦ zero_le) fun _ ↦ lintegral_mono_set hK) hlim
  refine ⟨hv0, hpoles.trans (closure_mono fun x ⟨hxB, hx⟩ ↦ ⟨hxB, ?_⟩)⟩
  simp [hx, hv0 hxB]

end TauCeti.Examples.DenseLogPoles
