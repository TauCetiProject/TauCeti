/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
import TauCeti.Probability.MarkovChain.ClosedClass

/-!
# Escaping from a finite set of vertices

Let `S` be a finite set of vertices of a possibly infinite network `N`, each with summable
conductances. Until it leaves `S`, the walk of `N` moves like that of the finite network
`N.wired S`, in which the vertices outside `S` are merged into `none`, so `escapeProb_eq` applies.
At a vertex of `S` whose conductances are not summable, the walk of `N` stays put. The probability
of stepping out of `S` is `0` for both walks there, but the wired walk may step to other vertices of
`S`.

## Main results, in the namespace `TauCeti.ElectricalNetwork`

* `map_walk_eq_wired_walk`: for `x ∈ S` with summable conductances, a step of the wired walk is a
  step of the walk of `N` in which the vertices outside `S` are replaced by `none`.
* `wired_walk_some_none`: from `x ∈ S`, the wired walk steps to `none` with the probability that the
  walk of `N` steps out of `S`, even if the conductances at `x` are not summable.
* `wired_walk_some_some`: from `x ∈ S` with summable conductances, the wired walk steps to `y ∈ S`
  with the probability that the walk of `N` steps to `y`.
* `lintegral_wired_walk`: for `x ∈ S` with summable conductances, the mean after one step of a
  function that is constant off `S` is the same for both walks.
* `wired_hitBefore_some`: from `x ∈ S`, the walk leaves `S` before it enters `A ⊆ S` with the
  hitting probability of the wired walk.
* `wired_escapeProb_some`: from `x ∈ S`, the walk leaves `S` before it enters `A ⊆ S` at a positive
  time with the escape probability of the wired walk.
* `markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_weight_mul_wiredResistance_inv`
  is the probability `1 / (c a * R)`, for `N.wired S` preconnected, of leaving `S` before returning
  to `a ∈ S`, with `c a` the weight and `R` the wired resistance of `a`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

/-- The map that merges the vertices outside `S` into `none` sends exactly these to `none`. -/
private theorem preimage_none {V : Type*} {S : Finset V} [DecidablePred (· ∈ S)] :
    (fun y => if hy : y ∈ S then some (⟨y, hy⟩ : S) else none) ⁻¹' {none} = (↑S : Set V)ᶜ := by
  ext y
  simp

/-- The map that merges the vertices outside `S` into `none` sends only `x` to `x ∈ S`. -/
private theorem preimage_some {V : Type*} {S : Finset V} [DecidablePred (· ∈ S)] (x : S) :
    (fun y => if hy : y ∈ S then some (⟨y, hy⟩ : S) else none) ⁻¹' {some x} = {(x : V)} := by
  ext y
  by_cases hy : y ∈ S
  · simp [hy, Subtype.ext_iff]
  · simpa [hy] using fun h : y = x => hy (h ▸ x.property)

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (N : ElectricalNetwork V) {S : Finset V} [MeasurableSpace (Option S)]
  [MeasurableSingletonClass (Option S)]

/-- From a vertex `x ∈ S` with summable conductances, the law of a step of the walk of the wired
network `N.wired S` is the image of the law of a step of the walk of `N` under the map that merges
the vertices outside `S` into `none`. -/
theorem map_walk_eq_wired_walk [DecidablePred (· ∈ S)] (x : S) (hsum : Summable (N.cond x)) :
    (N.walk x).map (fun y => if hy : y ∈ S then some ⟨y, hy⟩ else none) =
      (N.wired S).walk (some x) := by
  have hx : (if hx : (x : V) ∈ S then some (⟨x, hx⟩ : S) else none) = some x :=
    dite_eq_left x.property
  have h : (N.walkPMF x).map (fun y => if hy : y ∈ S then some (⟨y, hy⟩ : S) else none) =
      (N.wired S).walkPMF (if hx : (x : V) ∈ S then some (⟨x, hx⟩ : S) else none) := by
    refine N.map_walkPMF fun o => ?_
    rcases o with _ | y
    · rw [hx, preimage_none, ofReal_wired_cond_some_none x hsum]
    · rw [hx, preimage_some, tsum_singleton (y : V) fun z => ENNReal.ofReal (N.cond x z),
        wired_cond_some_some]
  rw [walk_apply, walk_apply, PMF.toMeasure_map _ _ .of_discrete, h, hx]

/-- From a vertex `x ∈ S` with summable conductances, the walk of the wired network `N.wired S`
steps to `y ∈ S` with the same probability as the walk of `N`. -/
theorem wired_walk_some_some (x y : S) (hsum : Summable (N.cond x)) :
    (N.wired S).walk (some x) {some y} = N.walk x {(y : V)} := by
  classical
  rw [← N.map_walk_eq_wired_walk x hsum,
    Measure.map_apply .of_discrete (measurableSet_singleton _), preimage_some]

/-- From a vertex `x ∈ S`, the walk of the wired network `N.wired S` steps to `none` with the
probability that the walk of `N` steps out of `S`. This needs no summability: if the conductances at
`x` are not summable, both probabilities are `0`. -/
theorem wired_walk_some_none (x : S) :
    (N.wired S).walk (some x) {none} = N.walk x (S : Set V)ᶜ := by
  by_cases hsum : Summable (N.cond x)
  · classical
    rw [← N.map_walk_eq_wired_walk x hsum,
      Measure.map_apply .of_discrete (measurableSet_singleton _), preimage_none]
  · have hout : (N.wired S).cond (some x) none = 0 :=
      (((N.wired S).nonneg _ _).eq_or_lt.resolve_right fun h =>
        hsum ((wired_cond_some_none_pos_iff x).1 h).1).symm
    rw [walk_apply_singleton_eq_zero_of_cond_eq_zero _ (Option.some_ne_none x).symm hout,
      N.walk_apply_of_weight_eq_zero (N.weight_eq_zero_of_not_summable hsum)]
    simp

/-- For `x ∈ S` with summable conductances, the mean after one step of the walk of `N` from `x` of a
function with the constant value `c` off `S` is the mean after one step of the wired walk. -/
theorem lintegral_wired_walk (x : S) (hsum : Summable (N.cond x)) {h : V → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : ∀ y ∉ S, h y = c) :
    ∫⁻ o, o.elim c (fun y : S => h y) ∂(N.wired S).walk (some x) = ∫⁻ y, h y ∂N.walk x := by
  classical
  rw [← N.map_walk_eq_wired_walk x hsum, lintegral_map .of_discrete .of_discrete]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ S
  · simp [hy]
  · simp [hy, hc y hy]

/-- **Leaving `S` before entering `A`.** Let `A ⊆ S`, and let every vertex of `S` outside `A` that
`x ∈ S` reaches in `N.wired S` have summable conductances. From `x`, the walk of the wired network
`N.wired S` reaches `none` before `A` with the probability that the walk of `N` leaves `S` before it
enters `A`. -/
theorem wired_hitBefore_some {A : Set S} (x : S) (hsum : ∀ y : S,
      (N.wired S).graph.Reachable (some x) (some y) → y ∉ A → Summable (N.cond y)) :
    (N.wired S).hitBefore {none} (some '' A) (some x) =
      (markovChainLaw (Measure.dirac (x : V)) N.walk).real
        {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω (Subtype.val '' A) 0} := by
  by_cases hx : ∃ b ∈ {none} ∪ some '' A, (N.wired S).graph.Reachable (some x) b
  swap
  · -- Neither walk leaves the component of `x`, so both probabilities are `0`.
    have h1 := (isClosedSet_walk_setOf_reachable _ _).ae_hittingAfter_eq_top .of_discrete
      ((ae_dirac_iff .of_discrete).2 (.refl (some x))) (t := {none})
      (Set.disjoint_singleton_right.2 fun h => hx ⟨none, by simp, h⟩) 0
    have h2 := (isClosedSet_walk_setOf_reachable _ _).ae_hittingAfter_eq_top .of_discrete
      ((ae_dirac_iff .of_discrete).2 (.refl (x : V))) (t := (S : Set V)ᶜ)
      (Set.disjoint_compl_right_iff_subset.2 fun z hz => by
        by_contra hzS
        exact hx (exists_reachable_wired_of_notMem hsum hz hzS)) 0
    rw [hitBefore_def, measureReal_def, measureReal_def,
      measure_eq_zero_iff_ae_notMem.2 (h1.mono fun ω hω => by simp [hω]),
      measure_eq_zero_iff_ae_notMem.2 (h2.mono fun ω hω => by simp [hω])]
  let h (y : V) : ENNReal := markovChainLaw (Measure.dirac y) N.walk
    {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω (Subtype.val '' A) 0}
  -- `h` is `1` off `S`, so it descends to a potential `f` of the wired network.
  let f (o : Option S) : ℝ := (o.elim 1 fun y : S => h y).toReal
  refine (N.wired S).apply_eq_of_eqOn_of_harmonicAt (g := f) (B := {none} ∪ some '' A) _ hx ?_
    (fun v _ hv => harmonicAt_hitBefore_of_notMem_union hv) fun v hxv hv => ?_
  · rintro _ ⟨rfl | ⟨y, hy, rfl⟩, -⟩
    · simp [f]
    · simp [f, h, hy, markovChainLaw_dirac_hittingAfter_lt_eq_zero_of_mem
        (κ := N.walk) (Set.mem_image_of_mem Subtype.val hy)]
  · obtain _ | y := v
    · simp at hv
    have hy : y ∉ A := by simpa using hv
    have h1 (z : V) (hz : z ∉ S) : h z = 1 :=
      markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (by simpa) (by simp [hz])
    rw [harmonicAt_iff_integral_walk, integral_toReal (.of_discrete) (.of_forall ?_),
      N.lintegral_wired_walk y (hsum y hxv hy) h1]
    · exact congrArg _ (markovChainLaw_dirac_hittingAfter_lt_of_notMem .of_discrete .of_discrete
        (by simp) (by simpa)).symm
    · rintro (_ | z) <;> simp [h]

/-- **Leaving `S` before returning to `A`.** Let `A ⊆ S`, and let `x ∈ S` and every vertex of `S`
outside `A` that `x` reaches in `N.wired S` have summable conductances. From `x`, the walk of the
wired network `N.wired S` reaches `none` before it enters `A` at a positive time with the
probability that the walk of `N` leaves `S` before it enters `A` at a positive time. The vertex `x`
may lie in `A` or not, and the wired network need not be connected. -/
theorem wired_escapeProb_some {A : Set S} (x : S) (hx : Summable (N.cond x)) (hsum : ∀ y : S,
      (N.wired S).graph.Reachable (some x) (some y) → y ∉ A → Summable (N.cond y)) :
    (N.wired S).escapeProb (some '' A) {none} (some x) =
      (markovChainLaw (Measure.dirac (x : V)) N.walk).real
        {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω (Subtype.val '' A) 1} := by
  -- Take one step of each walk and compare the hitting probabilities after it.
  rw [escapeProb_def, measureReal_def, measureReal_def,
    markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one .of_discrete .of_discrete (by simp),
    markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one .of_discrete .of_discrete (by simp),
    ← N.lintegral_wired_walk x hx fun y hy =>
      markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (by simpa) (by simp [hy])]
  -- The step of the wired walk stays in the component of `x`.
  have hreach : ∀ᵐ o ∂(N.wired S).walk (some x), (N.wired S).graph.Reachable (some x) o :=
    mem_ae_iff.2 ((Kernel.isClosedSet_def _ _).1
      (isClosedSet_walk_setOf_reachable _ (some x)) _ (.refl (some x)))
  refine congrArg _ (lintegral_congr_ae ?_)
  filter_upwards [hreach] with o ho
  obtain _ | y := o
  · exact markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (by simp) (by simp)
  have hy := N.wired_hitBefore_some y fun z hz => hsum z (ho.trans hz)
  rwa [hitBefore_def, measureReal_eq_measureReal_iff] at hy

omit [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] in
/-- **Leaving `S` before returning to `a`.** Let the vertices of the finite set `S` have summable
conductances and let `N.wired S` be preconnected. From `a ∈ S`, the walk of `N` leaves
`S` before it returns to `a` with probability `1 / (c a * R)`, where `c a` is the weight and `R` the
wired resistance of `a`. -/
theorem
    markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_weight_mul_wiredResistance_inv
    {a : V} (ha : a ∈ S) (hsum : ∀ x ∈ S, Summable (N.cond x))
    (hconn : (N.wired S).graph.Preconnected) :
    markovChainLaw (Measure.dirac a) N.walk
        {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω {a} 1} =
      (ENNReal.ofReal (N.weight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  classical
  let _ : MeasurableSpace (Option S) := ⊤
  have _ : MeasurableSingletonClass (Option S) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hne : some ⟨a, ha⟩ ≠ (none : Option S) := Option.some_ne_none _
  have : Nontrivial (Option S) := ⟨_, _, hne⟩
  have hw := N.weight_wired_some S ⟨a, ha⟩ (hsum a ha)
  have hpos : 0 < N.weight a := hw ▸ (N.wired S).weight_pos_of_preconnected hconn _
  have hR : 0 < N.wiredResistance S a :=
    N.wiredResistance_of_mem ha ▸ (N.wired S).effResistance_pos hconn hne
  have h := N.wired_escapeProb_some (A := {⟨a, ha⟩}) ⟨a, ha⟩ (hsum a ha) fun y _ _ =>
    hsum y y.property
  rw [Set.image_singleton, Set.image_singleton, (N.wired S).escapeProb_eq hconn hne, hw,
    ← N.wiredResistance_of_mem ha] at h
  rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_inv_of_pos (mul_pos hpos hR), h,
    ofReal_measureReal]

end TauCeti.ElectricalNetwork
