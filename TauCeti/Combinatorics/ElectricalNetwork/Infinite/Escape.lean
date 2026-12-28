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

Let `S` be a finite set of vertices of a possibly infinite network `N`, each with finitely many
nonzero conductances. Until it leaves `S`, the walk of `N` moves like that of the finite network
`N.wired S`, in which the vertices outside `S` are merged into `none`, so `escapeProb_eq` applies.

## Main results, in the namespace `TauCeti.ElectricalNetwork`

* `wired_walk_some_some` and `wired_walk_some_none`: from `x ∈ S`, the wired walk steps to `y ∈ S`
  and to `none` with the probabilities that the walk of `N` steps to `y` and out of `S`.
* `wired_hitBefore_some`: from `x ∈ S`, the walk leaves `S` before it enters `A ⊆ S` with the
  hitting probability of the wired walk.
* `markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_weight_mul_wiredResistance_inv`
  is the probability `1 / (c a * R)`, for `N.wired S` preconnected, of leaving `S` before returning
  to `a ∈ S`, with `c a` the weight and `R` the wired resistance of `a`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, §2.2.
-/

public section

open Function MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
  (N : ElectricalNetwork V) {S : Finset V} [MeasurableSpace (Option S)]
  [MeasurableSingletonClass (Option S)]

/-- From a vertex `x ∈ S` with finitely many nonzero conductances, the walk of the wired network
`N.wired S` steps to `y ∈ S` with the same probability as the walk of `N`. -/
theorem wired_walk_some_some (x y : S) (hfin : (support (N.cond x)).Finite) :
    (N.wired S).walk (some x) {some y} = N.walk x {(y : V)} := by
  have hw := N.weight_wired_some S x (summable_of_hasFiniteSupport hfin)
  rcases (N.weight_nonneg x).eq_or_lt with h0 | hpos
  · rw [N.walk_apply_of_weight_eq_zero h0.symm,
      (N.wired S).walk_apply_of_weight_eq_zero (hw.trans h0.symm)]
    classical simp [Set.indicator_apply]
  · rw [(N.wired S).walk_apply_singleton (hw ▸ hpos), N.walk_apply_singleton hpos, hw,
      wired_cond_some_some]

/-- From a vertex `x ∈ S` with finitely many nonzero conductances, the walk of the wired network
`N.wired S` steps to `none` with the probability that the walk of `N` steps out of `S`. -/
theorem wired_walk_some_none (x : S) (hfin : (support (N.cond x)).Finite) :
    (N.wired S).walk (some x) {none} = N.walk x (S : Set V)ᶜ := by
  -- Both are the complement to `1` of the probability of stepping to a vertex of `S`.
  have h1 : (N.wired S).walk (some x) {none} + ∑ y : S, N.walk x {(y : V)} = 1 := by
    simp_rw [← N.wired_walk_some_some x _ hfin]
    rw [← Fintype.sum_option (f := fun o => (N.wired S).walk (some x) {o}), sum_measure_singleton,
      Finset.coe_univ, measure_univ]
  have h2 : N.walk x (S : Set V)ᶜ + ∑ y : S, N.walk x {(y : V)} = 1 := by
    rw [Finset.sum_coe_sort S fun y => N.walk x {y}, sum_measure_singleton, add_comm,
      measure_add_measure_compl .of_discrete, measure_univ]
  exact (ENNReal.add_left_inj (by simp [PMF.apply_ne_top, ENNReal.sum_eq_top])).1 (h1.trans h2.symm)

/-- The mean after one step of the walk of `N` from `x ∈ S` of a function that is `1` off `S` is
the mean after one step of the wired walk. -/
private theorem lintegral_wired_walk (x : S) (hfin : (support (N.cond x)).Finite)
    {h : V → ENNReal} (h1 : ∀ y ∉ S, h y = 1) :
    ∫⁻ o, o.elim 1 (fun y : S => h y) ∂(N.wired S).walk (some x) = ∫⁻ y, h y ∂N.walk x := by
  rw [lintegral_fintype, Fintype.sum_option, wired_walk_some_none _ _ hfin, add_comm,
    ← lintegral_add_compl h (.of_discrete : MeasurableSet (S : Set V)), lintegral_finset,
    setLIntegral_congr_fun (g := 1) .of_discrete fun y hy => h1 y hy]
  simp_rw [Pi.one_apply, setLIntegral_const, ← Finset.sum_coe_sort S, Option.elim_none,
    Option.elim_some, N.wired_walk_some_some x _ hfin]

omit [MeasurableSpace V] [DiscreteMeasurableSpace V] [MeasurableSpace (Option S)]
  [MeasurableSingletonClass (Option S)] in
/-- If `x ∈ S` is joined in `N` to a vertex outside `S`, then it is joined in `N.wired S` to `none`
or to a vertex of `A`. -/
private theorem exists_reachable_wired_of_notMem {A : Set S}
    (hf : ∀ y : S, y ∉ A → (support (N.cond y)).Finite) {x : S} {z : V}
    (hxz : N.graph.Reachable x z) (hz : z ∉ S) :
    ∃ b ∈ {none} ∪ some '' A, (N.wired S).graph.Reachable (some x) b := by
  by_contra! hx
  -- Otherwise every vertex joined to `x` in `N` lies in `S` and is joined to `x` in `N.wired S`.
  suffices h : ∃ hz : z ∈ S, (N.wired S).graph.Reachable (some x) (some ⟨z, hz⟩) from hz h.1
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxz
  clear hz
  induction hxz with
  | refl => exact ⟨x.property, .refl _⟩
  | @tail y z _ hyz ih =>
    obtain ⟨hy, hxy⟩ := ih
    have hyA : (⟨y, hy⟩ : S) ∉ A := fun h => hx _ (.inr ⟨_, h, rfl⟩) hxy
    have hc := N.cond_pos_of_adj hyz
    by_cases hz : z ∈ S
    · exact ⟨hz, hxy.trans ((N.wired S).reachable_of_cond_pos (by simpa using hc))⟩
    · refine absurd (hxy.trans ((N.wired S).reachable_of_cond_pos ?_)) (hx none (by simp))
      rw [wired_cond_some_none]
      exact ((summable_of_hasFiniteSupport (hf _ hyA)).subtype _).tsum_pos
        (fun w => N.nonneg y w) ⟨z, by simpa using hz⟩ hc

/-- **Leaving `S` before entering `A`.** Let every vertex of the finite set `S` outside `A ⊆ S` have
finitely many nonzero conductances. From `x ∈ S`, the walk of the wired network `N.wired S` reaches
`none` before `A` with the probability that the walk of `N` leaves `S` before it enters `A`. -/
theorem wired_hitBefore_some {A : Set S} (hf : ∀ y : S, y ∉ A → (support (N.cond y)).Finite)
    (x : S) :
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
        exact hx (N.exists_reachable_wired_of_notMem hf hz hzS)) 0
    rw [hitBefore_def, measureReal_def, measureReal_def,
      measure_eq_zero_iff_ae_notMem.2 (h1.mono fun ω hω => by simp [hω]),
      measure_eq_zero_iff_ae_notMem.2 (h2.mono fun ω hω => by simp [hω])]
  let h (y : V) : ENNReal := markovChainLaw (Measure.dirac y) N.walk
    {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω (Subtype.val '' A) 0}
  -- `h` is `1` off `S`, so it descends to a potential `f` of the wired network.
  let f (o : Option S) : ℝ := (o.elim 1 fun y : S => h y).toReal
  refine (N.wired S).apply_eq_of_eqOn_of_harmonicAt (g := f) (B := {none} ∪ some '' A) _ hx ?_
    (fun v _ hv => harmonicAt_hitBefore_of_notMem_union hv) fun v _ hv => ?_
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
      N.lintegral_wired_walk y (hf y hy) h1]
    · exact congrArg _ (markovChainLaw_dirac_hittingAfter_lt_of_notMem .of_discrete .of_discrete
        (by simp) (by simpa)).symm
    · rintro (_ | z) <;> simp [h]

omit [MeasurableSpace (Option S)] [MeasurableSingletonClass (Option S)] in
/-- **Leaving `S` before returning to `a`.** Let the vertices of the finite set `S` have finitely
many nonzero conductances and let `N.wired S` be preconnected. From `a ∈ S`, the walk of `N` leaves
`S` before it returns to `a` with probability `1 / (c a * R)`, where `c a` is the weight and `R` the
wired resistance of `a`. -/
theorem
    markovChainLaw_dirac_hittingAfter_compl_lt_hittingAfter_one_eq_weight_mul_wiredResistance_inv
    {a : V} (ha : a ∈ S) (hf : ∀ x ∈ S, (support (N.cond x)).Finite)
    (hconn : (N.wired S).graph.Preconnected) :
    markovChainLaw (Measure.dirac a) N.walk
        {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω {a} 1} =
      (ENNReal.ofReal (N.weight a) * ENNReal.ofReal (N.wiredResistance S a))⁻¹ := by
  classical
  let _ : MeasurableSpace (Option S) := ⊤
  have _ : MeasurableSingletonClass (Option S) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hne : some ⟨a, ha⟩ ≠ (none : Option S) := Option.some_ne_none _
  have : Nontrivial (Option S) := ⟨_, _, hne⟩
  have hw := N.weight_wired_some S ⟨a, ha⟩ (summable_of_hasFiniteSupport (hf a ha))
  have hpos : 0 < N.weight a := hw ▸ (N.wired S).weight_pos_of_preconnected hconn _
  have hR : 0 < N.wiredResistance S a :=
    N.wiredResistance_of_mem ha ▸ (N.wired S).effResistance_pos hconn hne
  have h : (N.wired S).escapeProb {some ⟨a, ha⟩} {none} (some ⟨a, ha⟩) =
      (markovChainLaw (Measure.dirac a) N.walk).real
        {ω | hittingAfter ω (S : Set V)ᶜ 0 < hittingAfter ω {a} 1} := by
    -- Take one step of each walk and compare the hitting probabilities after it.
    rw [escapeProb_def, measureReal_def, measureReal_def,
      markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one .of_discrete .of_discrete (by simp),
      markovChainLaw_dirac_hittingAfter_lt_hittingAfter_one .of_discrete .of_discrete (by simpa),
      ← N.lintegral_wired_walk ⟨a, ha⟩ (hf a ha) fun y hy =>
        markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (by simpa) (by grind)]
    refine congrArg _ (lintegral_congr fun | none => ?_ | some y => ?_)
    · exact markovChainLaw_dirac_hittingAfter_lt_eq_one_of_mem_of_notMem (by simp) (by simp)
    have hy := N.wired_hitBefore_some (A := {⟨a, ha⟩}) (fun z _ => hf z z.property) y
    rwa [Set.image_singleton, Set.image_singleton, hitBefore_def,
      measureReal_eq_measureReal_iff] at hy
  rw [(N.wired S).escapeProb_eq hconn hne, hw, ← N.wiredResistance_of_mem ha] at h
  rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_inv_of_pos (mul_pos hpos hR), h,
    ofReal_measureReal]

end TauCeti.ElectricalNetwork
