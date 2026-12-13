/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Calculus.FDeriv.FiniteExceptions
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Singular parts at finitely many isolated singularities

Let `f` be holomorphic on `U ∖ S`, for `U` open and `S` finite. At each point `s` of a finite set
`T ⊆ U` the Laurent expansion of `f` splits off a singular part `q s`, analytic off `s` and tending
to `0` at infinity, and `f - ∑_{s ∈ T} q s` has a removable singularity at each point of `T`, with
the residues of `f` redistributed accordingly (`DifferentiableOn.exists_sum_singularParts`).

Splitting off the singular parts at the points of `S` in `U` off a set `K`, for a function
meromorphic at the points of `S` in `U ∩ K`, leaves a function meromorphic at every point of `S` in
`U`, with the
singular parts analytic on `K`, and splits every weighted residue sum over `S` whose weights vanish
off `U` (`DifferentiableOn.exists_sum_singularParts_off`). With `K` the trace of a curve or a cycle,
this reduces the Hungerbühler–Wasem residue theorem for isolated singularities off the trace to the
meromorphic case.

## Main results

* `DifferentiableOn.exists_sum_singularParts` — the singular parts of a function at finitely many
  isolated singularities split off, leaving a removable singularity at each and the other residues
  intact.
* `DifferentiableOn.exists_sum_singularParts_off` — the singular parts at the points of `S` in `U`
  off a set `K` split off, leaving a function meromorphic at every point of `S` in `U`.

## References

* J. B. Conway, *Functions of One Complex Variable I*, Ch. V §1 (the Laurent expansion at an
  isolated singularity).
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti.Contour

/-- **Splitting off the singular parts at finitely many isolated singularities.** Let `f` be
differentiable on `U ∖ S`, for `U` open and `S` finite, and let `T` be a finite subset of `U`.
Then there are functions `q s`, for `s ∈ T`, each analytic off `s` and tending to `0` at infinity
(the singular part of the Laurent expansion of `f` at `s`), such that `f - ∑_{s ∈ T} q s` is
differentiable on `U ∖ (S ∪ T)` and has a removable singularity at each point of `T`, and the
residue of `f` at each point of `U` is that of `f - ∑_{s ∈ T} q s` plus, at a point `s ∈ T`, that
of `q s`. -/
theorem _root_.DifferentiableOn.exists_sum_singularParts {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} {S T : Finset ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hU : IsOpen U) (hT : ∀ s ∈ T, s ∈ U) :
    ∃ q : ℂ → ℂ → E,
      (∀ s ∈ T, AnalyticOnNhd ℂ (q s) {s}ᶜ ∧ Tendsto (q s) (cocompact ℂ) (𝓝 0)) ∧
      DifferentiableOn ℂ (fun z ↦ f z - ∑ s ∈ T, q s z) (U \ ((S : Set ℂ) ∪ T)) ∧
      (∀ s ∈ T, ∃ g : ℂ → E, AnalyticAt ℂ g s ∧
        (fun z ↦ f z - ∑ s' ∈ T, q s' z) =ᶠ[𝓝[≠] s] g) ∧
      ∀ s ∈ U, residue f s =
        residue (fun z ↦ f z - ∑ s' ∈ T, q s' z) s + if s ∈ T then residue (q s) s else 0 := by
  classical
  choose! q hq hq_lim g hg hfq using fun s (hs : s ∈ T) ↦
    exists_analyticOnNhd_compl_singleton_tendsto_cocompact_sub_analyticAt
      (hf.eventually_differentiableAt_nhdsNE_of_finite (hU.mem_nhds (hT s hs)) S.finite_toSet)
  -- Near a point `s ∈ T`, `f` minus the singular parts is analytic.
  have hrem : ∀ s ∈ T, (fun z ↦ f z - ∑ s' ∈ T, q s' z) =ᶠ[𝓝[≠] s]
      fun z ↦ g s z - ∑ s' ∈ T.erase s, q s' z := fun s hs ↦ by
    filter_upwards [hfq s hs] with z hz
    rw [← Finset.add_sum_erase T _ hs, ← hz]
    abel
  have hremA : ∀ s ∈ T, AnalyticAt ℂ (fun z ↦ g s z - ∑ s' ∈ T.erase s, q s' z) s :=
    fun s hs ↦ (hg s hs).sub (Finset.analyticAt_fun_sum _ fun s' hs' ↦
      hq s' (Finset.mem_of_mem_erase hs') s (Finset.ne_of_mem_erase hs').symm)
  have hQ : ∀ z ∉ (T : Set ℂ), AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) z := fun z hz ↦
    Finset.analyticAt_fun_sum _ fun s hs ↦ hq s hs z fun h ↦ hz (by
      rw [mem_singleton_iff.1 h]
      exact hs)
  refine ⟨q, fun s hs ↦ ⟨hq s hs, hq_lim s hs⟩, (hf.mono (sdiff_subset_sdiff_right
    subset_union_left)).sub fun z hz ↦ (hQ z fun h ↦ hz.2 (Or.inr h)).differentiableAt
      |>.differentiableWithinAt,
    fun s hs ↦ ⟨_, hremA s hs, hrem s hs⟩, fun s hsU ↦ ?_⟩
  have hfs := hf.eventually_differentiableAt_nhdsNE_of_finite (hU.mem_nhds hsU) S.finite_toSet
  by_cases hsT : s ∈ T
  · have hqs : ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ (q s) z :=
      eventually_mem_nhdsWithin.mono fun z hz ↦ (hq s hsT z hz).differentiableAt
    have h2 : residue (f - q s) s = 0 := by
      rw [residue_congr_nhdsNE (f := f - q s) (hfq s hsT),
        residue_eq_zero_of_analyticAt (hg s hsT)]
    rw [residue_sub hfs hqs, sub_eq_zero] at h2
    rw [residue_congr_nhdsNE (hrem s hsT), residue_eq_zero_of_analyticAt (hremA s hsT),
      ite_eq_left hsT, h2, zero_add]
  · have h3 := residue_sub (g := fun z ↦ ∑ s' ∈ T, q s' z) hfs
      (((hQ s hsT).eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono
        fun _ h ↦ h.differentiableAt)
    rw [residue_eq_zero_of_analyticAt (hQ s hsT), sub_zero] at h3
    rw [ite_eq_right hsT, add_zero]
    exact h3.symm

/-- **Splitting off the singular parts off a set.** Let `f` be differentiable on `U ∖ S`, for `U`
open and `S` finite, and meromorphic at the points of `S` in `U ∩ K`, and let `T` consist of the
points of `S` in `U` off `K`. Then there are functions `q s`, for `s ∈ T`, each analytic off `s`,
such that `F = f - ∑_{s ∈ T} q s` is differentiable on `U ∖ S` and meromorphic at every point of
`S` in `U`, the sum of the `q s` is analytic at every point of `K`, and, for weights `w` vanishing
off `U`, `∑_{s ∈ S} w s • Res_s f = ∑_{s ∈ S} w s • Res_s F + ∑_{s ∈ T} w s • Res_s (q s)`. -/
theorem _root_.DifferentiableOn.exists_sum_singularParts_off {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {U K : Set ℂ} {S T : Finset ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hU : IsOpen U)
    (hT : ∀ s, s ∈ T ↔ s ∈ S ∧ s ∈ U ∧ s ∉ K)
    (hmero : ∀ s ∈ S, s ∈ U → s ∈ K → MeromorphicAt f s) :
    ∃ q : ℂ → ℂ → E, (∀ s ∈ T, AnalyticOnNhd ℂ (q s) {s}ᶜ) ∧
      DifferentiableOn ℂ (fun z ↦ f z - ∑ s ∈ T, q s z) (U \ (S : Set ℂ)) ∧
      (∀ s ∈ S, s ∈ U → MeromorphicAt (fun z ↦ f z - ∑ s' ∈ T, q s' z) s) ∧
      (∀ z ∈ K, AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) z) ∧
      ∀ w : ℂ → ℂ, (∀ s ∉ U, w s = 0) → ∑ s ∈ S, w s • residue f s =
        ∑ s ∈ S, w s • residue (fun z ↦ f z - ∑ s' ∈ T, q s' z) s +
          ∑ s ∈ T, w s • residue (q s) s := by
  classical
  obtain ⟨q, hq, hFd, hFm, hres⟩ := hf.exists_sum_singularParts hU fun s hs ↦ ((hT s).1 hs).2.1
  have hQ (z : ℂ) (hz : z ∈ K) : AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) z :=
    Finset.analyticAt_fun_sum _ fun s hs ↦ (hq s hs).1 z fun h ↦
      ((hT s).1 hs).2.2 (mem_singleton_iff.1 h ▸ hz)
  refine ⟨q, fun s hs ↦ (hq s hs).1, ?_, fun s hs hsU ↦ ?_, hQ, fun w hw ↦ ?_⟩
  · rwa [union_eq_left.2 fun s hs ↦ Finset.mem_coe.2 ((hT s).1 hs).1] at hFd
  · -- At a point of `T` the singularity is removable; at the others `f` is meromorphic.
    by_cases hsT : s ∈ T
    · obtain ⟨g, hg, hfg⟩ := hFm s hsT
      exact hg.meromorphicAt.congr hfg.symm
    · have hsK : s ∈ K := by
        by_contra hcon
        exact hsT ((hT s).2 ⟨hs, hsU, hcon⟩)
      exact (hmero s hs hsU hsK).sub (hQ s hsK).meromorphicAt
  · have hterm (s : ℂ) (_ : s ∈ S) : w s • residue f s =
        w s • residue (fun z ↦ f z - ∑ s' ∈ T, q s' z) s +
          if s ∈ T then w s • residue (q s) s else 0 := by
      by_cases hsU : s ∈ U
      · rw [hres s hsU, smul_add, smul_ite, smul_zero]
      · simp [hw s hsU]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 fun s hs ↦ ((hT s).1 hs).1]

end TauCeti.Contour
