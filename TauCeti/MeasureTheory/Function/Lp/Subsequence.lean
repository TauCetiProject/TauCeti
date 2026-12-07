/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Subsequences converging in `Lᵖ` on compact subsets

Let `Ω` be an open subset of a second-countable locally compact Hausdorff space. If a sequence of
functions is relatively compact in `Lᵖ(K)` for every compact `K ⊆ Ω`, then a single subsequence
converges in `Lᵖ(K)` for every such `K`, to the restrictions of one function `v`
(`TauCeti.exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure`). This is the diagonal
argument which turns compactness on each compact subset into sequential compactness in
`Lᵖ_loc(Ω)`, as used by compactness theorems for Sobolev and bounded variation functions.

The subsequence is extracted at once from the countable product of the spaces `Lᵖ(L m)` over a
compact exhaustion `L` of `Ω`, a product which is first countable, so that its compact subsets
are sequentially compact. The limits on the sets `L m` agree almost everywhere where they
overlap, and are glued along the exhaustion
(`TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter`).

## Main results

* `TauCeti.exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure`: a sequence relatively compact
  in `Lᵖ(K)` for every compact `K ⊆ Ω` has a subsequence converging in `Lᵖ_loc(Ω)`.
* `TauCeti.ae_norm_le_of_tendsto_setLIntegral_enorm_sub`: an almost everywhere bound on the norms
  passes to a limit in `L¹_loc`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : Type*} [TopologicalSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
  [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set X} {u : ℕ → X → F}

/-- **Sequential compactness in `Lᵖ_loc`.** Let `Ω` be open, and let `u n` be a sequence of
functions in `Lᵖ(K)` for every compact `K ⊆ Ω` whose classes form a relatively compact subset of
`Lᵖ(K)` for every such `K`. Then there are a function `v`, in `Lᵖ(K)` for every compact `K ⊆ Ω`,
and a subsequence `u ∘ φ` converging to `v` in `Lᵖ(K)` for every compact `K ⊆ Ω`. -/
theorem exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure (hΩ : IsOpen Ω)
    (hu : ∀ n K, IsCompact K → K ⊆ Ω → MemLp (u n) p (μ.restrict K))
    (hcpt : ∀ K, IsCompact K → K ⊆ Ω →
      IsCompact (closure {f : Lp F p (μ.restrict K) | ∃ n, f =ᵐ[μ.restrict K] u n})) :
    ∃ v : X → F, (∀ K, IsCompact K → K ⊆ Ω → MemLp v p (μ.restrict K)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K, IsCompact K → K ⊆ Ω →
        Tendsto (fun j => eLpNorm (u (φ j) - v) p (μ.restrict K)) atTop (𝓝 0) := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  obtain ⟨L, hLc, hLΩ, hLmono, hLsup⟩ :=
    hΩ.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
  have hLm (m : ℕ) : MeasurableSet (L m) := (hLc m).isClosed.measurableSet
  -- A single subsequence converges in every `Lᵖ(L m)`, by sequential compactness of the
  -- product of the compact sets given by `hcpt`.
  let x : ℕ → ∀ m, Lp F p (μ.restrict (L m)) := fun n m =>
    (hu n (L m) (hLc m) (hLΩ m)).toLp (u n)
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun m => hcpt (L m) (hLc m) (hLΩ m)).tendsto_subseq (x := x)
      fun n m _ => subset_closure ⟨n, MemLp.coeFn_toLp _⟩
  have hconv (m : ℕ) :
      Tendsto (fun j => eLpNorm (u (φ j) - ⇑(a m)) p (μ.restrict (L m))) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun j => x (φ j) m) (a m)).1
      (tendsto_pi_nhds.1 hlim m)).congr fun j =>
        eLpNorm_congr_ae ((MemLp.coeFn_toLp (hu (φ j) (L m) (hLc m) (hLΩ m))).sub .rfl)
  -- The limits are compatible: `a k = a m` almost everywhere on `L k` for `k ≤ m`.
  have hcompat_le {k m : ℕ} (hkm : k ≤ m) : (a k : X → F) =ᵐ[μ.restrict (L k)] a m :=
    ae_eq_of_tendsto_eLpNorm_sub (zero_lt_one.trans_le Fact.out).ne'
      (μ.restrict_mono_set (hLmono hkm)) (hconv k) (hconv m)
  have hcompat (k m : ℕ) : (a k : X → F) =ᵐ[μ.restrict (L k ∩ L m)] a m := by
    rcases le_total k m with hkm | hmk
    · rw [inter_eq_left.2 (hLmono hkm)]
      exact hcompat_le hkm
    · rw [inter_eq_right.2 (hLmono hmk)]
      exact (hcompat_le hmk).symm
  -- Glue the limits along the exhaustion.
  obtain ⟨v, hva⟩ := exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter (μ := μ) hLm hcompat
  refine ⟨v, fun K hK hKΩ => ?_, φ, hφ, fun K hK hKΩ => ?_⟩ <;>
    obtain ⟨m, hKm⟩ := hLsup K hK hKΩ
  · exact ((Lp.memLp (a m)).ae_eq (Filter.EventuallyEq.symm (hva m))).mono_measure
      (Measure.restrict_mono hKm le_rfl)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv m)
      (fun _ => zero_le) fun j => ?_
    calc eLpNorm (u (φ j) - v) p (μ.restrict K)
        ≤ eLpNorm (u (φ j) - v) p (μ.restrict (L m)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hKm le_rfl)
      _ = eLpNorm (u (φ j) - ⇑(a m)) p (μ.restrict (L m)) :=
          eLpNorm_congr_ae (EventuallyEq.rfl.sub (hva m))

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
/-- **An almost everywhere bound passes to limits in `L¹_loc`.** In a σ-compact space, if
`‖u n x‖ ≤ Λ` almost everywhere for every `n` and `∫_K ‖u n - v‖ → 0` for every compact `K`, then
`‖v x‖ ≤ Λ` almost everywhere. On each compact set a subsequence converges almost everywhere. -/
theorem ae_norm_le_of_tendsto_setLIntegral_enorm_sub [SigmaCompactSpace X] {v : X → F}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hv : AEStronglyMeasurable v μ) {Λ : ℝ}
    (hΛ : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ Λ)
    (hlim : ∀ K, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ‖v x‖ ≤ Λ := by
  have hK (m : ℕ) : ∀ᵐ x ∂μ.restrict (compactCovering X m), ‖v x‖ ≤ Λ := by
    have hm : TendstoInMeasure (μ.restrict (compactCovering X m)) u atTop v := by
      refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
        ((hlim _ (isCompact_compactCovering X m)).congr fun n => ?_)
      rw [eLpNorm_one_eq_lintegral_eNorm ((hu n).restrict.sub hv.restrict)]
      simp only [Pi.sub_apply]
    obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
    filter_upwards [hns, ae_all_iff.2 fun i => ae_restrict_of_ae (hΛ (ns i))] with x hx hxΛ
    exact le_of_tendsto' hx.norm hxΛ
  have h := (ae_restrict_iUnion_iff (compactCovering X) fun x => ‖v x‖ ≤ Λ).2 hK
  rwa [iUnion_compactCovering, Measure.restrict_univ] at h

end TauCeti
