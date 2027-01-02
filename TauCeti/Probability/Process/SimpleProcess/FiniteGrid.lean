/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.GridNext
public import TauCeti.Probability.Process.SimpleProcess.NormalForm
import TauCeti.Data.Finset.Sort

/-!
# Simple processes on a finite set of times

Let `G` be a finite set of times and write `s⁺ = G.gridNext s` for the successor of `s` in `G`. A
simple process `V` whose intervals have their endpoints in `G` takes on `(s, s⁺]` a value `V s⁺`
known at time `s`, and its elementary integral is the sum over `G` of these values paired with the
increments of the integrator over the intervals `(s, s⁺]`. Conversely `SimpleProcess.ofGrid G c` is
the simple process with value `c s` on `(s, s⁺]`, for bounded `c s` known at time `s`.

This turns statements about elementary integrals into statements about finite sums indexed by the
times of `G`, without a common enumeration of the endpoints.

## Main definitions

* `TauCeti.SimpleProcess.ofGrid G c`: the simple process `∑ s ∈ G, c s 1_{(s, G.gridNext s]}`.

## Main statements

* `TauCeti.SimpleProcess.integral_apply_eq_sum_gridNext`: the elementary integral of a simple
  process with endpoints in `G`, as a sum over `G`.
* `TauCeti.SimpleProcess.stronglyMeasurable_apply_gridNext`: the value of such a process at
  `G.gridNext s` is known at time `s`.
* `TauCeti.SimpleProcess.ofGrid_apply_of_mem_Ioc`: `ofGrid G c` is `c s` on `(s, G.gridNext s]`.
* `TauCeti.SimpleProcess.integral_ofGrid_apply`: the elementary integral of `ofGrid`.
* `TauCeti.SimpleProcess.exists_monotone_integral_apply_eq_sum`: the elementary integral at a given
  time as a sum of predictable heights paired with increments along a monotone sequence of times.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/BichtelerDellacherie/Grid.lean` by Rémy Degenne, section `SimpleProcess`.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.SimpleProcess

variable {ι Ω E F G' : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G'}

/-! ### Simple processes with endpoints in a finite set -/

variable {G : Finset ι} {s : ι}

/-- A simple process whose intervals have their endpoints in `G` takes at `G.gridNext s` the sum of
its heights on the intervals containing `(s, G.gridNext s]`. -/
private theorem apply_gridNext (V : SimpleProcess E 𝓕)
    (hG : V.endpoints ⊆ G) (hs : s < G.gridNext s) (ω : Ω) :
    V (G.gridNext s) ω = ∑ p ∈ V.value.support with p.1 ≤ s ∧ s < p.2, V.value p ω := by
  rw [apply_of_ne_bot _ (bot_le.trans_lt hs).ne', Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 := Finset.lt_gridNext_iff_le (hG (fst_mem_endpoints hp)) hs
  have h2 : G.gridNext s ≤ p.2 ↔ s < p.2 := by
    rw [← not_lt, Finset.lt_gridNext_iff_le (hG (snd_mem_endpoints hp)) hs, not_le]
  simp only [Set.indicator, Set.mem_Ioc, h1, h2]

/-- The value on `(s, G.gridNext s]` of a simple process whose intervals have their endpoints in `G`
is known at time `s`. -/
theorem stronglyMeasurable_apply_gridNext (V : SimpleProcess E 𝓕)
    (hG : V.endpoints ⊆ G) (s : ι) :
    StronglyMeasurable[𝓕 s] (V (G.gridNext s)) :=
  V.stronglyMeasurable_apply_of_notMem_Ioo fun _ he h ↦
    (Finset.gridNext_le (hG he) h.1).not_gt h.2

/-- **The elementary integral along a finite set of times.** For a simple process `V` whose
intervals have their endpoints in `G`, and `s⁺ = G.gridNext s`,
`(V ●[B] X) t = ∑ s ∈ G, B (V s⁺) (X (s⁺ ∧ t) - X (s ∧ t))`. -/
theorem integral_apply_eq_sum_gridNext (V : SimpleProcess E 𝓕)
    (hG : V.endpoints ⊆ G) (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (V ●[B] X) t ω =
      ∑ s ∈ G, B (V (G.gridNext s) ω) (X (min (G.gridNext s) t) ω - X (min s t) ω) := by
  have hterm (s : ι) : B (V (G.gridNext s) ω) (X (min (G.gridNext s) t) ω - X (min s t) ω) =
      ∑ p ∈ V.value.support, if p.1 ≤ s ∧ s < p.2 then
        B (V.value p ω) (X (min (G.gridNext s) t) ω - X (min s t) ω) else 0 := by
    rcases (G.le_gridNext s).eq_or_lt with hs | hs
    · simp [← hs]
    · rw [V.apply_gridNext hG hs, map_sum, _root_.sum_apply, Finset.sum_filter]
  rw [integral_apply, Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.sum_filter, ← map_sum, Finset.sum_gridNext_sub (fun u ↦ X (min u t) ω)
    (hG (fst_mem_endpoints hp)) (hG (snd_mem_endpoints hp)) (V.le_of_mem_support_value p hp)]

/-- **The elementary integral along a sampling sequence.** For a simple process `V` and a time `t`
there is a monotone sequence of times `τ` which reaches `t` at some index `n`, such that for every
`k < n` the value `V (τ (k + 1))` is known at time `τ k` and, for every process `X`,
`(V ●[B] X) t = ∑ k ∈ range n, B (V (τ (k + 1))) (X (τ (k + 1)) - X (τ k))`. This presents the
elementary integral at time `t` as a discrete transform along the filtration sampled at `τ`. -/
theorem exists_monotone_integral_apply_eq_sum (V : SimpleProcess E 𝓕) (t : ι) :
    ∃ (τ : ℕ → ι) (n : ℕ), Monotone τ ∧ τ n = t ∧
      (∀ k < n, StronglyMeasurable[𝓕 (τ k)] (V (τ (k + 1)))) ∧
      ∀ (B : E →L[ℝ] F →L[ℝ] G') (X : ι → Ω → F) (ω : Ω),
        (V ●[B] X) t ω =
          ∑ k ∈ Finset.range n, B (V (τ (k + 1)) ω) (X (τ (k + 1)) ω - X (τ k) ω) := by
  classical
  -- enumerate the end points of `V` together with `t`
  set G : Finset ι := insert t V.endpoints
  have hG : V.endpoints ⊆ G := Finset.subset_insert _ _
  obtain ⟨τ, hτ, hstrict, hmem, himage, -, -⟩ :=
    G.exists_strictMonoOn_Iic_surj (Finset.insert_nonempty _ _)
  obtain ⟨n, hn, hτn⟩ : t ∈ τ '' Set.Iic (G.card - 1) :=
    himage ▸ Finset.mem_coe.2 (Finset.mem_insert_self _ _)
  -- before the last index, the successor in `G` is the next term of the enumeration
  have hnext (k : ℕ) (hk : k < G.card - 1) : G.gridNext (τ k) = τ (k + 1) := by
    have hlt : τ k < τ (k + 1) :=
      hstrict (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 hk) k.lt_succ_self
    refine le_antisymm (Finset.gridNext_le (hmem _) hlt) ?_
    have hgt : τ k < G.gridNext (τ k) := Finset.lt_gridNext_iff.2 ⟨_, hmem _, hlt⟩
    obtain ⟨j, -, hj⟩ : G.gridNext (τ k) ∈ τ '' Set.Iic (G.card - 1) :=
      himage ▸ Finset.mem_coe.2 (Finset.gridNext_mem_of_lt hgt)
    rw [← hj] at hgt ⊢
    exact hτ (Nat.succ_le_of_lt (hτ.reflect_lt hgt))
  refine ⟨τ, n, hτ, hτn, fun k hk ↦ ?_, fun B X ω ↦ ?_⟩
  · rw [← hnext k (hk.trans_le hn)]
    exact V.stronglyMeasurable_apply_gridNext hG _
  have hsum : G = (Finset.range (G.card - 1 + 1)).image τ := by
    refine Finset.coe_injective ?_
    rw [Finset.coe_image, Finset.coe_range, ← himage]
    exact congrArg _ (Set.ext fun _ ↦ Nat.lt_succ_iff.symm)
  have hinj : Set.InjOn τ (Finset.range (G.card - 1 + 1)) :=
    hstrict.injOn.mono fun k hk ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [V.integral_apply_eq_sum_gridNext hG X t ω]
  conv_lhs => arg 1; rw [hsum]
  rw [Finset.sum_image hinj]
  -- the terms from the index of `t` on vanish
  rw [← Finset.sum_subset (Finset.range_mono (hn.trans (Nat.le_succ _))) fun k _ hk ↦ ?_]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk := Finset.mem_range.1 hk
    rw [hnext k (hk.trans_le hn), min_eq_left (hτn ▸ hτ (Nat.succ_le_of_lt hk)),
      min_eq_left (hτn ▸ hτ hk.le)]
  · have htk : t ≤ τ k := hτn ▸ hτ (not_lt.1 (mt Finset.mem_range.2 hk))
    rw [min_eq_right htk, min_eq_right (htk.trans (G.le_gridNext _)), sub_self, map_zero]

/-! ### The simple process of a family of heights on a finite set of times -/

/-- The simple process with value `c s` on `(s, G.gridNext s]` for `s ∈ G`, for uniformly bounded
heights `c s` known at time `s`. -/
def ofGrid (G : Finset ι) (c : ι → Ω → E) (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
    (hC : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) : SimpleProcess E 𝓕 :=
  ofFamily G id G.gridNext c (fun s _ ↦ G.le_gridNext s) hc hC

variable {c : ι → Ω → E} (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
  (hC : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C)

@[simp] theorem valueBot_ofGrid : (ofGrid G c hc hC).valueBot = 0 :=
  valueBot_ofFamily _ hc hC

@[simp] theorem value_ofGrid :
    (ofGrid G c hc hC).value = ∑ s ∈ G, Finsupp.single (s, G.gridNext s) (c s) :=
  value_ofFamily _ hc hC

/-- The intervals of `ofGrid G c` have their endpoints in `G`. -/
theorem endpoints_ofGrid_subset : (ofGrid G c hc hC).endpoints ⊆ G := by
  intro u hu
  obtain ⟨p, hp, hu⟩ := mem_endpoints.1 hu
  obtain ⟨s, hs, rfl⟩ := exists_eq_of_mem_support_ofFamily _ hc hC hp
  rcases hu with rfl | rfl
  exacts [hs, Finset.gridNext_mem hs]

/-- The process of `ofGrid G c` is `∑ s ∈ G, c s 1_{(s, G.gridNext s]}`. -/
theorem ofGrid_apply (t : ι) (ω : Ω) :
    ofGrid G c hc hC t ω =
      ∑ s ∈ G, (Set.Ioc s (G.gridNext s)).indicator (fun _ ↦ c s ω) t :=
  ofFamily_apply _ hc hC t ω

/-- On the interval `(s, G.gridNext s]`, for `s ∈ G`, the simple process `ofGrid G c` is `c s`. -/
theorem ofGrid_apply_of_mem_Ioc (hs : s ∈ G) {t : ι} (ht : t ∈ Set.Ioc s (G.gridNext s))
    (ω : Ω) : ofGrid G c hc hC t ω = c s ω := by
  rw [ofGrid_apply, Finset.sum_eq_single_of_mem s hs, Set.indicator_of_mem ht]
  exact fun s' hs' hne ↦ Set.indicator_of_notMem (fun ht' ↦
    hne (G.pairwiseDisjoint_Ioc_gridNext.elim hs' hs (Set.not_disjoint_iff.2 ⟨t, ht', ht⟩))) _

/-- The process of `ofGrid G c` is bounded by any nonnegative bound of the heights. -/
theorem norm_ofGrid_apply_le {C : ℝ} (hC₀ : 0 ≤ C) {ω : Ω} (hcC : ∀ s ∈ G, ‖c s ω‖ ≤ C) (t : ι) :
    ‖ofGrid G c hc hC t ω‖ ≤ C := by
  by_cases ht : ∃ s ∈ G, t ∈ Set.Ioc s (G.gridNext s)
  · obtain ⟨s, hs, ht⟩ := ht
    rw [ofGrid_apply_of_mem_Ioc hc hC hs ht]
    exact hcC s hs
  · push Not at ht
    rwa [ofGrid_apply, Finset.sum_eq_zero fun s hs ↦ Set.indicator_of_notMem (ht s hs) _,
      norm_zero]

/-- The elementary integral of `ofGrid G c` is the sum over `s ∈ G` of the heights `c s` paired with
the increments of the integrator over `(s ∧ t, G.gridNext s ∧ t]`. -/
theorem integral_ofGrid_apply (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (ofGrid G c hc hC ●[B] X) t ω =
      ∑ s ∈ G, B (c s ω) (X (min (G.gridNext s) t) ω - X (min s t) ω) :=
  integral_ofFamily_apply _ hc hC X t ω

/-- After the last point of `G`, the elementary integral of `ofGrid G c` is the sum over `s ∈ G` of
the heights `c s` paired with the increments of the integrator over `(s, G.gridNext s]`. -/
theorem integral_ofGrid_apply_of_forall_le (X : ι → Ω → F) {t : ι} (ht : ∀ s ∈ G, s ≤ t) (ω : Ω) :
    (ofGrid G c hc hC ●[B] X) t ω = ∑ s ∈ G, B (c s ω) (X (G.gridNext s) ω - X s ω) := by
  rw [integral_ofGrid_apply]
  exact Finset.sum_congr rfl fun s hs ↦ by
    rw [min_eq_left (ht _ (Finset.gridNext_mem hs)), min_eq_left (ht s hs)]

end TauCeti.SimpleProcess
