/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Average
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
* `TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_isCompact_closure`: the same for
  `p = 1`, with the convergence written as set integrals and a locally integrable limit.
* `TauCeti.exists_subseq_ae_tendsto_of_tendsto_setLIntegral_enorm_sub`: in a σ-compact space, a
  sequence converging in `L¹_loc` has an almost everywhere convergent subsequence.
* `TauCeti.ae_norm_le_of_tendsto_setLIntegral_enorm_sub`: an almost everywhere bound on the norms
  passes to a limit in `L¹_loc`.
* `TauCeti.tendsto_setAverage_of_tendsto_setLIntegral_enorm_sub`: convergence in `L¹_loc` gives
  convergence of the averages over every set contained in a compact subset of the domain.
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

/-- **Sequential compactness in `L¹_loc`, with set integrals.** Let `Ω` be open, and let `u n` be
a sequence of functions integrable on every compact `K ⊆ Ω` whose classes form a relatively
compact subset of `L¹(K)` for every such `K`. Then there are a function `v`, locally integrable on
`Ω`, and a subsequence `u ∘ φ` with `∫_K ‖u (φ j) - v‖ → 0` for every compact `K ⊆ Ω`. -/
theorem exists_subseq_tendsto_setLIntegral_enorm_sub_of_isCompact_closure (hΩ : IsOpen Ω)
    (hu : ∀ n K, IsCompact K → K ⊆ Ω → IntegrableOn (u n) K μ)
    (hcpt : ∀ K, IsCompact K → K ⊆ Ω →
      IsCompact (closure {f : Lp F 1 (μ.restrict K) | ∃ n, f =ᵐ[μ.restrict K] u n})) :
    ∃ v : X → F, LocallyIntegrableOn v Ω μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K, IsCompact K → K ⊆ Ω →
        Tendsto (fun j => ∫⁻ x in K, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨v, hv, φ, hφ, hlim⟩ := exists_subseq_tendsto_eLpNorm_sub_of_isCompact_closure hΩ
    (fun n K hK hKΩ => memLp_one_iff_integrable.2 (hu n K hK hKΩ)) hcpt
  refine ⟨v, (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hKΩ hK =>
    memLp_one_iff_integrable.1 (hv K hK hKΩ), φ, hφ, fun K hK hKΩ =>
      (hlim K hK hKΩ).congr fun j => ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm ((hu _ K hK hKΩ).aestronglyMeasurable.sub
    (hv K hK hKΩ).aestronglyMeasurable)]
  simp only [Pi.sub_apply]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
/-- **Convergence in `L¹_loc` gives an almost everywhere convergent subsequence.** In a σ-compact
space, if `∫_K ‖u n - v‖ → 0` for every compact `K`, then a subsequence of `u n` converges to `v`
almost everywhere. -/
theorem exists_subseq_ae_tendsto_of_tendsto_setLIntegral_enorm_sub [SigmaCompactSpace X]
    {v : X → F} (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hv : AEStronglyMeasurable v μ)
    (hlim : ∀ K, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => u (φ j) x) atTop (𝓝 (v x)) := by
  -- Along the subsequence, the error on the `m`-th set of the compact exhaustion is below `2⁻ᵐ`.
  obtain ⟨φ, hφ, hφL⟩ := extraction_forall_of_eventually fun m =>
    (hlim _ (isCompact_compactCovering X m)).eventually_lt_const
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) m : (0 : ℝ≥0∞) < 2⁻¹ ^ m)
  refine ⟨φ, hφ, ?_⟩
  have hL (m : ℕ) : ∀ᵐ x ∂μ.restrict (compactCovering X m),
      Tendsto (fun j => u (φ j) x) atTop (𝓝 (v x)) := by
    -- On the `m`-th set the errors from the `m`-th on have summable integrals, so they are
    -- summable, hence tend to zero, almost everywhere.
    have hmeas (j : ℕ) : AEMeasurable (fun x => ‖u (φ (j + m)) x - v x‖ₑ)
        (μ.restrict (compactCovering X m)) :=
      ((hu _).sub hv).eNorm.restrict
    have hsum : ∫⁻ x in compactCovering X m, ∑' j, ‖u (φ (j + m)) x - v x‖ₑ ∂μ ≠ ∞ := by
      rw [lintegral_tsum hmeas]
      refine ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) ?_ (tsum_le_tsum fun j => ?_)
      · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        exact ENNReal.ofNat_ne_top
      · calc ∫⁻ x in compactCovering X m, ‖u (φ (j + m)) x - v x‖ₑ ∂μ
            ≤ ∫⁻ x in compactCovering X (j + m), ‖u (φ (j + m)) x - v x‖ₑ ∂μ :=
              lintegral_mono_set (compactCovering_subset X (Nat.le_add_left m j))
          _ ≤ 2⁻¹ ^ (j + m) := (hφL (j + m)).le
          _ ≤ 2⁻¹ ^ j := pow_le_pow_right_of_le_one (ENNReal.inv_le_one.2 one_le_two)
              (Nat.le_add_right j m)
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hsum] with x hx
    rw [← tendsto_add_atTop_iff_nat m, tendsto_iff_edist_tendsto_0]
    simpa only [eDist_eq_eNorm_sub] using ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h := (ae_restrict_iUnion_iff (compactCovering X)
    fun x => Tendsto (fun j => u (φ j) x) atTop (𝓝 (v x))).2 hL
  rwa [iUnion_compactCovering, Measure.restrict_univ] at h

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] in
/-- **An almost everywhere bound passes to limits in `L¹_loc`.** In a σ-compact space, if
`‖u n x‖ ≤ Λ` almost everywhere for every `n` and `∫_K ‖u n - v‖ → 0` for every compact `K`, then
`‖v x‖ ≤ Λ` almost everywhere. -/
theorem ae_norm_le_of_tendsto_setLIntegral_enorm_sub [SigmaCompactSpace X] {v : X → F}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ) (hv : AEStronglyMeasurable v μ) {Λ : ℝ}
    (hΛ : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ Λ)
    (hlim : ∀ K, IsCompact K → Tendsto (fun n => ∫⁻ x in K, ‖u n x - v x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ‖v x‖ ≤ Λ := by
  obtain ⟨φ, -, hφ⟩ := exists_subseq_ae_tendsto_of_tendsto_setLIntegral_enorm_sub hu hv hlim
  filter_upwards [hφ, ae_all_iff.2 fun j => hΛ (φ j)] with x hx hxΛ
  exact le_of_tendsto' hx.norm hxΛ

/-- **Averages converge under convergence in `L¹_loc`.** If `f i → g` in `L¹_loc(U)`, that is,
`∫⁻ x in K, ‖f i x - g x‖ₑ ∂μ → 0` for every compact `K ⊆ U`, then the averages of `f i` over any
set `s` contained in a compact subset of `U` converge to the average of `g` over `s`. -/
theorem tendsto_setAverage_of_tendsto_setLIntegral_enorm_sub {Y E : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] {ν : Measure Y} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    {l : Filter ι} {f : ι → Y → E} {g : Y → E} {U K s : Set Y}
    (hf : ∀ i, LocallyIntegrableOn (f i) U ν) (hg : LocallyIntegrableOn g U ν)
    (hlim : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun i ↦ ∫⁻ x in K, ‖f i x - g x‖ₑ ∂ν) l (𝓝 0))
    (hK : IsCompact K) (hKU : K ⊆ U) (hsK : s ⊆ K) :
    Tendsto (fun i ↦ ⨍ x in s, f i x ∂ν) l (𝓝 (⨍ x in s, g x ∂ν)) := by
  simp only [setAverage_eq]
  refine Tendsto.const_smul (tendsto_integral_of_L1 _
    ((hg.integrableOn_compact_subset hKU hK).mono_set hsK).aestronglyMeasurable
    (.of_forall fun i ↦ ((hf i).integrableOn_compact_subset hKU hK).mono_set hsK) ?_) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim _ hK hKU)
    (fun _ ↦ zero_le) fun _ ↦ lintegral_mono_set hsK

end TauCeti
