/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Kolmogorov
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Process.Kolmogorov.Chentsov
import TauCeti.Probability.Process.Version
import TauCeti.Topology.ContinuousMap.Glue.LowerRays
import TauCeti.Topology.Order.Interval.Compact

/-!
# Kolmogorov–Chentsov for families of continuous processes

Let `X a`, `a : ℝ`, be processes on `[0, ∞)` with values in a complete second-countable metric Borel
space, with almost everywhere measurable evaluations and almost surely continuous paths
`t ↦ X a t ω`. If on every horizon `[0, N]` and for levels `a, b` in `[-N, N]`

`E sup_{t ≤ N} d(X a t, X b t) ^ p ≤ M N * |a - b| ^ q` with `q > 1`,

then the family has a version that is almost surely jointly continuous in `(a, t)`
(`TauCeti.exists_continuous_uncurry_modification`). For each `a` the version is
indistinguishable from `X a`, so it is a version of the whole path and not only of its values at
fixed times. This is the step that turns a family of stochastic integrals depending on a real
parameter, each defined up to a null set of its own, into one random continuous function of the
parameter and the time.

The proof applies the one-dimensional theorem to the process `a ↦ X a` with values in the space of
continuous functions on `[0, N]`, and glues the horizons. The one-dimensional theorem for a
parameter that runs over the whole line is
`TauCeti.exists_continuous_modification_real_of_local_isAEKolmogorovProcess`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Theorem I.2.1 and Chapter VI, §1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {p q : ℝ} {M : ℕ → ℝ≥0}

/-- The restrictions to `[0, N]` of a family of continuous processes satisfy the Kolmogorov
condition in the space of continuous functions. -/
private theorem isAEKolmogorovProcess_continuousMap [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : ℝ → ℝ≥0 → Ω → E}
    (hXm : ∀ a t, Measurable (X a t)) (hXc : ∀ a ω, Continuous (X a · ω)) (hp : 0 < p) (hq : 0 < q)
    (hX : ∀ N : ℕ, ∀ a ∈ Icc (-(N : ℝ)) N, ∀ b ∈ Icc (-(N : ℝ)) N,
      ∫⁻ ω, (⨆ t ≤ (N : ℝ≥0), edist (X a t ω) (X b t ω)) ^ p ∂P ≤ M N * edist a b ^ q)
    (N K : ℕ) :
    IsAEKolmogorovProcess (fun (a : Icc (-(K : ℝ)) K) ω ↦
      (⟨fun t ↦ X a t ω, (hXc a ω).comp continuous_subtypeVal⟩ : C(Iic (N : ℝ≥0), E)))
      P p q (M (max N K)) := by
  refine IsKolmogorovProcess.IsAEKolmogorovProcess (.mk_of_secondCountableTopology
    (fun a ↦ ContinuousMap.measurable_iff_eval.2 fun t ↦ hXm a t) (fun a b ↦ ?_) hp hq)
  have hK : (K : ℝ) ≤ (max N K : ℕ) := by exact_mod_cast le_max_right N K
  have hmem (c : Icc (-(K : ℝ)) K) : (c : ℝ) ∈ Icc (-((max N K : ℕ) : ℝ)) (max N K : ℕ) :=
    ⟨(neg_le_neg hK).trans c.property.1, c.property.2.trans hK⟩
  refine le_trans (lintegral_mono fun ω ↦ ?_) (hX (max N K) a (hmem a) b (hmem b))
  refine ENNReal.rpow_le_rpow ?_ hp.le
  rw [ContinuousMap.edist_eq_iSup]
  refine iSup_le fun t ↦ ?_
  simp only [ContinuousMap.coe_mk]
  exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ (max N K : ℕ)) ↦ edist (X a s ω) (X b s ω)) t
    (t.property.trans (Nat.cast_le.2 (le_max_left N K)))

/-- **Joint continuity of a family of continuous processes.** Let `X a`, `a : ℝ`, be processes
on `[0, ∞)` with values in a complete second-countable metric Borel space, with almost everywhere
measurable evaluations `X a t` and almost surely continuous paths. If for every `N` the `p`-th
moment of the uniform distance of `X a` and `X b` on `[0, N]` is at most `M N * |a - b| ^ q` for
`a, b ∈ [-N, N]`, where `q > 1`, then there are measurable `Y a t` such that almost surely
`(a, t) ↦ Y a t` is continuous, and `Y a` is indistinguishable from `X a` for every `a`. -/
theorem exists_continuous_uncurry_modification [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : ℝ → ℝ≥0 → Ω → E}
    (hXm : ∀ a t, AEMeasurable (X a t) P) (hXc : ∀ a, ∀ᵐ ω ∂P, Continuous (X a · ω))
    (hq : 1 < q)
    (hX : ∀ N : ℕ, ∀ a ∈ Icc (-(N : ℝ)) N, ∀ b ∈ Icc (-(N : ℝ)) N,
      ∫⁻ ω, (⨆ t ≤ (N : ℝ≥0), edist (X a t ω) (X b t ω)) ^ p ∂P ≤ M N * edist a b ^ q) :
    ∃ Y : ℝ → ℝ≥0 → Ω → E, (∀ a t, Measurable (Y a t)) ∧
      (∀ᵐ ω ∂P, Continuous fun x : ℝ × ℝ≥0 ↦ Y x.1 x.2 ω) ∧ ∀ a, Y a ≡ᵐ[P] X a := by
  rcases eq_or_ne P 0 with rfl | hP
  · rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω⟩⟩
    · exact ⟨X, fun _ _ ↦ measurable_of_empty _, by simp, fun _ ↦ .rfl⟩
    · exact ⟨fun _ _ _ ↦ X 0 0 ω, fun _ _ ↦ measurable_const, by simp, fun _ ↦ by
        simp [ProbabilityTheory.Indistinguishable]⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  -- The bound at `a = b` forces `0 ^ p = 0`, hence `0 < p`.
  have hp : 0 < p := by
    have h := hX 0 0 (by simp) 0 (by simp)
    simpa [ENNReal.zero_rpow_of_pos hq0, ENNReal.rpow_eq_zero_iff, hP] using h
  -- Versions with all paths continuous are random elements of `C([0, N], E)`.
  choose X' hX'm hX'c hX'X using fun a ↦
    Probability.exists_stronglyMeasurable_continuous_indist
      (fun t ↦ (hXm a t).aestronglyMeasurable) (hXc a)
  have hX' (N : ℕ) (a : ℝ) (ha : a ∈ Icc (-(N : ℝ)) N) (b : ℝ) (hb : b ∈ Icc (-(N : ℝ)) N) :
      ∫⁻ ω, (⨆ t ≤ (N : ℝ≥0), edist (X' a t ω) (X' b t ω)) ^ p ∂P ≤ M N * edist a b ^ q := by
    refine (lintegral_congr_ae ?_).trans_le (hX N a ha b hb)
    filter_upwards [hX'X a, hX'X b] with ω h₁ h₂
    simp only [h₁, h₂]
  let Z (N : ℕ) (a : ℝ) (ω : Ω) : C(Iic (N : ℝ≥0), E) :=
    ⟨fun t ↦ X' a t ω, (hX'c a ω).comp continuous_subtypeVal⟩
  choose V hVm hVc hVZ using fun N ↦
    exists_continuous_modification_real_of_local_isAEKolmogorovProcess (X := Z N) hq
      (isAEKolmogorovProcess_continuousMap (fun a t ↦ (hX'm a t).measurable) hX'c hp hq0 hX' N)
  refine ⟨fun a t ω ↦ V ⌈t⌉₊ a ω ⟨t, Nat.le_ceil t⟩,
    fun a t ↦ ContinuousMap.measurable_iff_eval.1 (hVm _ a) _, ?_, fun a ↦ ?_⟩
  · -- Off one null set the horizons are consistent, first for rational levels and then for all.
    have hrat : ∀ᵐ ω ∂P, ∀ (N : ℕ) (r : ℚ), V N r ω = Z N r ω :=
      ae_all_iff.2 fun N ↦ ae_all_iff.2 fun r ↦ hVZ N r
    filter_upwards [hrat, ae_all_iff.2 hVc] with ω hω hc
    refine ContinuousMap.continuous_uncurry_of_eq_on_Iic hc fun N K a t hN hK ↦ congr_fun
      (Continuous.ext_on Rat.denseRange_cast
        ((continuous_eval_const (⟨t, hN⟩ : Iic (N : ℝ≥0))).comp (hc N))
        ((continuous_eval_const (⟨t, hK⟩ : Iic (K : ℝ≥0))).comp (hc K)) ?_) a
    rintro _ ⟨r, rfl⟩
    simp [hω, Z]
  · filter_upwards [hX'X a, ae_all_iff.2 fun N ↦ hVZ N a] with ω h₁ h₂ t
    rw [h₂, ← h₁ t]
    rfl

end TauCeti
