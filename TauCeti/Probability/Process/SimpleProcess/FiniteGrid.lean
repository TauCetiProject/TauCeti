/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.GridNext
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Data.Finsupp.Single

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

* `TauCeti.SimpleProcess.ofFamily I a b c`: the simple process `∑ i ∈ I, c i 1_{(a i, b i]}`.
* `TauCeti.SimpleProcess.ofGrid G c`: the simple process `∑ s ∈ G, c s 1_{(s, G.gridNext s]}`.

## Main statements

* `TauCeti.SimpleProcess.integral_apply_eq_sum_gridNext`: the elementary integral of a simple
  process with endpoints in `G`, as a sum over `G`.
* `TauCeti.SimpleProcess.stronglyMeasurable_apply_gridNext`: the value of such a process at
  `G.gridNext s` is known at time `s`.
* `TauCeti.SimpleProcess.ofGrid_apply_of_mem_Ioc`: `ofGrid G c` is `c s` on `(s, G.gridNext s]`.
* `TauCeti.SimpleProcess.integral_ofFamily_apply`, `TauCeti.SimpleProcess.integral_ofGrid_apply`:
  the elementary integrals of `ofFamily` and `ofGrid`.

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

/-! ### The simple process of a finite family of intervals -/

section OfFamily

variable {κ ι Ω E : Type*} [Preorder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}

/-- The simple process `∑ i ∈ I, c i 1_{(a i, b i]}` of a finite family of intervals, with value `0`
at `⊥`, for uniformly bounded heights `c i` known at time `a i`. The heights of overlapping
intervals add up. -/
def ofFamily (I : Finset κ) (a b : κ → ι) (c : κ → Ω → E) (hab : ∀ i ∈ I, a i ≤ b i)
    (hc : ∀ i ∈ I, StronglyMeasurable[𝓕 (a i)] (c i)) (hC : ∃ C, ∀ i ∈ I, ∀ ω, ‖c i ω‖ ≤ C) :
    SimpleProcess E 𝓕 where
  valueBot := 0
  value := ∑ i ∈ I, Finsupp.single (a i, b i) (c i)
  le_of_mem_support_value p hp := by
    classical
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finsupp.support_finsetSum_single_subset _ _ _ hp)
    exact hab i hi
  stronglyMeasurable_valueBot := stronglyMeasurable_zero
  stronglyMeasurable_value' p _ := by
    classical
    rw [_root_.sum_apply]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hc i hi
    · exact stronglyMeasurable_zero
  bounded_valueBot := ⟨0, by simp⟩
  bounded_value := by
    classical
    obtain ⟨C, hC⟩ := hC
    refine ⟨∑ _i ∈ I, max 0 C, fun p _ ω ↦ ?_⟩
    rw [_root_.sum_apply, Finset.sum_apply]
    refine norm_sum_le_of_le _ fun i hi ↦ ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact (hC i hi ω).trans (le_max_right _ _)
    · simp

variable {I : Finset κ} {a b : κ → ι} {c : κ → Ω → E} (hab : ∀ i ∈ I, a i ≤ b i)
  (hc : ∀ i ∈ I, StronglyMeasurable[𝓕 (a i)] (c i)) (hC : ∃ C, ∀ i ∈ I, ∀ ω, ‖c i ω‖ ≤ C)

@[simp] theorem valueBot_ofFamily : (ofFamily I a b c hab hc hC).valueBot = 0 := (rfl)

@[simp] theorem value_ofFamily :
    (ofFamily I a b c hab hc hC).value = ∑ i ∈ I, Finsupp.single (a i, b i) (c i) := (rfl)

/-- The intervals of `ofFamily I a b c` are among the intervals `(a i, b i]`. -/
theorem exists_eq_of_mem_support_ofFamily {p : ι × ι}
    (hp : p ∈ (ofFamily I a b c hab hc hC).value.support) : ∃ i ∈ I, (a i, b i) = p := by
  classical
  exact Finset.mem_image.1 (Finsupp.support_finsetSum_single_subset _ _ _ hp)

/-- The process of `ofFamily I a b c` is `∑ i ∈ I, c i 1_{(a i, b i]}`. -/
theorem ofFamily_apply (t : ι) (ω : Ω) :
    ofFamily I a b c hab hc hC t ω =
      ∑ i ∈ I, (Set.Ioc (a i) (b i)).indicator (fun _ ↦ c i ω) t := by
  simp only [coe_apply, valueBot_ofFamily, Pi.zero_apply, Set.indicator_zero, zero_add]
  exact Finsupp.sum_finsetSum_single_index (a := fun i ↦ (a i, b i)) (m := c)
    (g := fun p v ↦ (Set.Ioc p.1 p.2).indicator (fun _ ↦ v ω) t) (fun _ ↦ by simp)
    fun _ _ _ ↦ congrFun (Set.indicator_add _ _ _) _

end OfFamily

variable {κ ι Ω E F G' : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] {𝓕 : Filtration ι mΩ} {B : E →L[ℝ] F →L[ℝ] G'}

/-- The elementary integral of `ofFamily I a b c` is the sum of the heights `c i` paired with the
increments of the integrator over `(a i ∧ t, b i ∧ t]`. -/
theorem integral_ofFamily_apply {I : Finset κ} {a b : κ → ι} {c : κ → Ω → E}
    (hab : ∀ i ∈ I, a i ≤ b i) (hc : ∀ i ∈ I, StronglyMeasurable[𝓕 (a i)] (c i))
    (hC : ∃ C, ∀ i ∈ I, ∀ ω, ‖c i ω‖ ≤ C) (X : ι → Ω → F) (t : ι) (ω : Ω) :
    (ofFamily I a b c hab hc hC ●[B] X) t ω =
      ∑ i ∈ I, B (c i ω) (X (min (b i) t) ω - X (min (a i) t) ω) := by
  rw [integral_apply]
  exact Finsupp.sum_finsetSum_single_index (a := fun i ↦ (a i, b i)) (m := c)
    (g := fun p v ↦ B (v ω) (X (min p.2 t) ω - X (min p.1 t) ω)) (fun _ ↦ by simp)
    fun _ _ _ ↦ by simp

/-! ### Simple processes with endpoints in a finite set -/

variable {G : Finset ι} {s : ι}

/-- A simple process whose intervals have their endpoints in `G` takes at `G.gridNext s` the sum of
its heights on the intervals containing `(s, G.gridNext s]`. -/
private theorem apply_gridNext (V : SimpleProcess E 𝓕)
    (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G) (hs : s < G.gridNext s) (ω : Ω) :
    V (G.gridNext s) ω = ∑ p ∈ V.value.support with p.1 ≤ s ∧ s < p.2, V.value p ω := by
  rw [apply_of_ne_bot _ (bot_le.trans_lt hs).ne', Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have h1 := Finset.lt_gridNext_iff_le (hG p hp).1 hs
  have h2 : G.gridNext s ≤ p.2 ↔ s < p.2 := by
    rw [← not_lt, Finset.lt_gridNext_iff_le (hG p hp).2 hs, not_le]
  simp only [Set.indicator, Set.mem_Ioc, h1, h2]

/-- The value on `(s, G.gridNext s]` of a simple process whose intervals have their endpoints in `G`
is known at time `s`. -/
theorem stronglyMeasurable_apply_gridNext (V : SimpleProcess E 𝓕)
    (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G) (s : ι) :
    StronglyMeasurable[𝓕 s] (V (G.gridNext s)) := by
  rcases (G.le_gridNext s).eq_or_lt with hs | hs
  · -- `V` is adapted, as a predictable process for the order topology
    let : TopologicalSpace ι := Preorder.topology ι
    have : OrderTopology ι := ⟨rfl⟩
    let : MeasurableSpace ι := borel ι
    have : BorelSpace ι := ⟨rfl⟩
    rw [← hs]
    exact V.isStronglyPredictable.stronglyAdapted s
  · rw [funext (V.apply_gridNext hG hs)]
    exact Finset.stronglyMeasurable_fun_sum _ fun p hp ↦
      (V.stronglyMeasurable_value p).mono (𝓕.mono (Finset.mem_filter.1 hp).2.1)

/-- **The elementary integral along a finite set of times.** For a simple process `V` whose
intervals have their endpoints in `G`, and `s⁺ = G.gridNext s`,
`(V ●[B] X) t = ∑ s ∈ G, B (V s⁺) (X (s⁺ ∧ t) - X (s ∧ t))`. -/
theorem integral_apply_eq_sum_gridNext (V : SimpleProcess E 𝓕)
    (hG : ∀ p ∈ V.value.support, p.1 ∈ G ∧ p.2 ∈ G) (X : ι → Ω → F) (t : ι) (ω : Ω) :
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
    (hG p hp).1 (hG p hp).2 (V.le_of_mem_support_value p hp)]

/-! ### The simple process of a family of heights on a finite set of times -/

/-- The simple process with value `c s` on `(s, G.gridNext s]` for `s ∈ G`, for uniformly bounded
heights `c s` known at time `s`. -/
def ofGrid (G : Finset ι) (c : ι → Ω → E) (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
    (hC : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C) : SimpleProcess E 𝓕 :=
  ofFamily G id G.gridNext c (fun s _ ↦ G.le_gridNext s) hc hC

variable {c : ι → Ω → E} (hc : ∀ s ∈ G, StronglyMeasurable[𝓕 s] (c s))
  (hC : ∃ C, ∀ s ∈ G, ∀ ω, ‖c s ω‖ ≤ C)

@[simp] theorem valueBot_ofGrid : (ofGrid G c hc hC).valueBot = 0 := (rfl)

@[simp] theorem value_ofGrid :
    (ofGrid G c hc hC).value = ∑ s ∈ G, Finsupp.single (s, G.gridNext s) (c s) := (rfl)

/-- The intervals of `ofGrid G c` have their endpoints in `G`. -/
theorem mem_of_mem_support_ofGrid {p : ι × ι} (hp : p ∈ (ofGrid G c hc hC).value.support) :
    p.1 ∈ G ∧ p.2 ∈ G := by
  obtain ⟨s, hs, rfl⟩ := exists_eq_of_mem_support_ofFamily _ hc hC hp
  exact ⟨hs, Finset.gridNext_mem hs⟩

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
