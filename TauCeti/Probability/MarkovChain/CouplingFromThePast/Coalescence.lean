/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import Mathlib.Probability.Kernel.Invariance
import TauCeti.Data.ENat.LeastBound
import TauCeti.MeasureTheory.MeasurableSpace.LeastENatBound
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Coalescence times and the exactness theorem of Propp and Wilson

For an update `f : S → ξ → S` and a noise sequence `u : ℕ → ξ`, the backward composition
`F_t = backwardMap f u t` and the forward composition `G_t = forwardMap f u t` are random
self-maps of `S`. The backward coalescence time `T` is the least `t` at which `F_t` is constant,
and `⊤` if there is none; the forward coalescence time is the same for `G_t`.

Once `F_t` is constant, every `F_s` with `s ≥ t` is constant with the same value, since the
later maps act first. So the value `F_T x` does not depend on `x`. Once `G_t` is constant, every
`G_s` with `s ≥ t` is constant, but its value can change.

The exactness theorem of Propp and Wilson: if `f` is a random mapping representation of a
kernel `κ`, the noise is independent and identically distributed, and `T` is almost surely
finite, then `F_T x` has law `π` for every invariant probability measure `π` of `κ`. Here
`F_T x` is `backwardMap f u T.toNat x`, which is the junk value `x` on the event `T = ⊤`. Under
the same hypotheses, without an invariant measure given in advance, the law of `F_T x` is itself
invariant for `κ`. The tail of `T` is submultiplicative: `P (s + t < T) ≤ P (s < T) P (t < T)`,
so `T` is almost surely finite exactly when some `F_t` is constant with positive probability.

## Main definitions

* `TauCeti.Probability.backwardCoalescenceTime f u`: the least `t` in `ℕ∞` at which the backward
  composition `F_t` is constant.
* `TauCeti.Probability.forwardCoalescenceTime f u`: the least `t` in `ℕ∞` at which the forward
  composition `G_t` is constant.

## Main statements

* `TauCeti.Probability.backwardMap_apply_eq_of_le`: a constant backward composition stays
  constant, with the same value, when more maps act first.
* `TauCeti.Probability.forwardMap_apply_eq_of_le`: a constant forward composition stays
  constant when more maps act after it.
* `TauCeti.Probability.backwardCoalescenceTime_le_iff`,
  `TauCeti.Probability.forwardCoalescenceTime_le_iff`: the coalescence time is at most `t`
  exactly when the composition of `t` maps is constant.
* `TauCeti.Probability.backwardCoalescenceTime_eq_zero_iff`,
  `TauCeti.Probability.forwardCoalescenceTime_eq_zero_iff`: the coalescence time is `0` exactly
  when `S` has at most one element.
* `TauCeti.Probability.measurable_backwardCoalescenceTime`,
  `TauCeti.Probability.measurable_forwardCoalescenceTime`: on a countable state space with
  measurable singletons, the coalescence times depend measurably on the noise.
* `TauCeti.Probability.measure_lt_backwardCoalescenceTime_add_le`,
  `TauCeti.Probability.measureReal_lt_backwardCoalescenceTime_add_le`: the tail of the backward
  coalescence time is submultiplicative.
* `TauCeti.Probability.measure_lt_backwardCoalescenceTime_mul_le`: the geometric tail
  `P (m t < T) ≤ P (t < T) ^ m`.
* `TauCeti.Probability.ae_backwardCoalescenceTime_lt_top_iff`: the backward compositions coalesce
  almost surely exactly when some `F_t` is constant with positive probability.
* `TauCeti.Probability.hasLaw_backwardMap_backwardCoalescenceTime`: the exactness theorem of
  Propp and Wilson.
* `TauCeti.Probability.invariant_map_backwardMap_backwardCoalescenceTime`: the law of the value
  at the backward coalescence time is invariant.

## References

* J. G. Propp and D. B. Wilson, Exact sampling with coupled Markov chains and applications to
  statistical mechanics, *Random Structures and Algorithms* 9 (1996), 223-252.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Chapter 25, written by J. G. Propp and
  D. B. Wilson, §25.3.
-/

public section

open MeasureTheory ProbabilityTheory Function Filter Topology

namespace TauCeti.Probability

variable {S ξ Ω : Type*}

/-! ### The coalescence times -/

section Deterministic

variable (f : S → ξ → S) (u : ℕ → ξ)

/-- The **backward coalescence time**: the least `t` at which the backward composition
`F_t = backwardMap f u t` is constant, and `⊤` if there is none. -/
noncomputable def backwardCoalescenceTime : ℕ∞ :=
  leastENatBound fun t => ∀ x y, backwardMap f u t x = backwardMap f u t y

/-- The **forward coalescence time**: the least `t` at which the forward composition
`G_t = forwardMap f u t` is constant, and `⊤` if there is none. -/
noncomputable def forwardCoalescenceTime : ℕ∞ :=
  leastENatBound fun t => ∀ x y, forwardMap f u t x = forwardMap f u t y

/-- The backward coalescence time is the infimum in `ℕ∞` of the times at which the backward
composition is constant. -/
theorem backwardCoalescenceTime_eq_iInf :
    backwardCoalescenceTime f u =
      ⨅ (t : ℕ) (_ : ∀ x y, backwardMap f u t x = backwardMap f u t y), (t : ℕ∞) :=
  le_antisymm (le_iInf₂ fun _ ht => leastENatBound_le ht)
    (le_leastENatBound_iff.2 fun t ht => iInf₂_le t ht)

/-- The forward coalescence time is the infimum in `ℕ∞` of the times at which the forward
composition is constant. -/
theorem forwardCoalescenceTime_eq_iInf :
    forwardCoalescenceTime f u =
      ⨅ (t : ℕ) (_ : ∀ x y, forwardMap f u t x = forwardMap f u t y), (t : ℕ∞) :=
  le_antisymm (le_iInf₂ fun _ ht => leastENatBound_le ht)
    (le_leastENatBound_iff.2 fun t ht => iInf₂_le t ht)

variable {f u}

/-- Once the backward composition `F_t` is constant, every `F_s` with `t ≤ s` is constant with
the same value: the maps of the times after `t` act first. -/
theorem backwardMap_apply_eq_of_le {s t : ℕ}
    (h : ∀ x y, backwardMap f u t x = backwardMap f u t y) (hts : t ≤ s) (x y : S) :
    backwardMap f u s x = backwardMap f u t y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
  rw [backwardMap_add, comp_apply]
  exact h _ _

/-- Once the forward composition `G_t` is constant, every `G_s` with `t ≤ s` is constant. Its
value can change, since the maps of the times after `t` act last. -/
theorem forwardMap_apply_eq_of_le {s t : ℕ}
    (h : ∀ x y, forwardMap f u t x = forwardMap f u t y) (hts : t ≤ s) (x y : S) :
    forwardMap f u s x = forwardMap f u s y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
  rw [forwardMap_add, comp_apply, comp_apply, h x y]

/-- The backward coalescence time is at most `t` exactly when the backward composition `F_t` is
constant. -/
theorem backwardCoalescenceTime_le_iff {t : ℕ} :
    backwardCoalescenceTime f u ≤ t ↔ ∀ x y, backwardMap f u t x = backwardMap f u t y :=
  leastENatBound_le_iff_of_monotone (fun _ _ hts h x y =>
    (backwardMap_apply_eq_of_le h hts x y).trans (backwardMap_apply_eq_of_le h hts y y).symm) t

/-- The forward coalescence time is at most `t` exactly when the forward composition `G_t` is
constant. -/
theorem forwardCoalescenceTime_le_iff {t : ℕ} :
    forwardCoalescenceTime f u ≤ t ↔ ∀ x y, forwardMap f u t x = forwardMap f u t y :=
  leastENatBound_le_iff_of_monotone (fun _ _ hts h => forwardMap_apply_eq_of_le h hts) t

/-- The backward coalescence time is `⊤` exactly when no backward composition is constant. -/
theorem backwardCoalescenceTime_eq_top_iff :
    backwardCoalescenceTime f u = ⊤ ↔
      ∀ t : ℕ, ¬∀ x y, backwardMap f u t x = backwardMap f u t y :=
  leastENatBound_eq_top_iff

/-- The forward coalescence time is `⊤` exactly when no forward composition is constant. -/
theorem forwardCoalescenceTime_eq_top_iff :
    forwardCoalescenceTime f u = ⊤ ↔ ∀ t : ℕ, ¬∀ x y, forwardMap f u t x = forwardMap f u t y :=
  leastENatBound_eq_top_iff

/-- The backward coalescence time is `0` exactly when `S` has at most one element, since `F_0`
is the identity. -/
theorem backwardCoalescenceTime_eq_zero_iff : backwardCoalescenceTime f u = 0 ↔ Subsingleton S :=
  leastENatBound_eq_zero_iff.trans (by simp [subsingleton_iff])

/-- The forward coalescence time is `0` exactly when `S` has at most one element, since `G_0`
is the identity. -/
theorem forwardCoalescenceTime_eq_zero_iff : forwardCoalescenceTime f u = 0 ↔ Subsingleton S :=
  leastENatBound_eq_zero_iff.trans (by simp [subsingleton_iff])

/-- If the backward coalescence time `T` is at most `t`, then the value of `F_T` at any state is
the value of `F_t` at any state. In particular `F_T x` does not depend on `x`. -/
theorem backwardMap_toNat_backwardCoalescenceTime_eq_of_le {t : ℕ}
    (h : backwardCoalescenceTime f u ≤ t) (x y : S) :
    backwardMap f u (backwardCoalescenceTime f u).toNat x = backwardMap f u t y := by
  have hne : backwardCoalescenceTime f u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) h
  have hT := backwardCoalescenceTime_le_iff.1 (ENat.natCast_toNat hne).ge
  exact (backwardMap_apply_eq_of_le hT (ENat.toNat_le_of_le_natCast h) y x).symm

/-- If the backward coalescence time `T'` of the noise shifted by one place is finite, then the
value `F_T x` at the backward coalescence time `T` of `u` is `f (F'_{T'} x) (u 0)`, where `F'` is
the backward composition of the shifted noise: `F_{T' + 1} = f (·) (u 0) ∘ F'_{T'}` is constant,
so `T ≤ T' + 1`. -/
theorem backwardMap_toNat_backwardCoalescenceTime_eq_apply_shift
    (h : backwardCoalescenceTime f (fun i => u (i + 1)) ≠ ⊤) (x : S) :
    backwardMap f u (backwardCoalescenceTime f u).toNat x =
      f (backwardMap f (fun i => u (i + 1))
        (backwardCoalescenceTime f (fun i => u (i + 1))).toNat x) (u 0) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have hc := backwardCoalescenceTime_le_iff.1 hn.ge
  have hc1 : ∀ x y, backwardMap f u (n + 1) x = backwardMap f u (n + 1) y := fun x y => by
    rw [backwardMap_succ', backwardMap_succ', hc x y]
  rw [← hn, ENat.toNat_natCast,
    backwardMap_toNat_backwardCoalescenceTime_eq_of_le (backwardCoalescenceTime_le_iff.2 hc1) x x,
    backwardMap_succ']

/-- If the backward coalescence time exceeds `s + t`, then it exceeds `s`, and the backward
coalescence time of the noise shifted by `s` places exceeds `t`: since
`F_{s + t} = F_s ∘ F'_t`, where `F'` is the backward composition of the shifted noise, the
composition `F_{s + t}` is constant as soon as `F_s` or `F'_t` is. -/
theorem lt_backwardCoalescenceTime_of_add_lt {s t : ℕ}
    (h : ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f u) :
    (s : ℕ∞) < backwardCoalescenceTime f u ∧
      (t : ℕ∞) < backwardCoalescenceTime f (fun k => u (s + k)) := by
  simp only [← not_le, backwardCoalescenceTime_le_iff] at h ⊢
  refine ⟨fun hs => h fun x y => ?_, fun ht => h fun x y => ?_⟩
  · exact (backwardMap_apply_eq_of_le hs (Nat.le_add_right s t) x y).trans
      (backwardMap_apply_eq_of_le hs (Nat.le_add_right s t) y y).symm
  · rw [backwardMap_add, comp_apply, comp_apply, ht x y]

variable (f) in
/-- On the event `T ≤ t`, the value `F_T x` is `F_t y`. So `F_T x ∈ A` implies `F_t y ∈ A` or
`t < T`. -/
private theorem setOfPred_backwardMap_toNat_mem_subset (A : Set S) (t : ℕ)
    (x y : S) :
    {u | backwardMap f u (backwardCoalescenceTime f u).toNat x ∈ A} ⊆
      {u | backwardMap f u t y ∈ A} ∪ {u | (t : ℕ∞) < backwardCoalescenceTime f u} := by
  intro u hu
  rcases le_or_gt (backwardCoalescenceTime f u) t with h | h
  · left
    rwa [Set.mem_ofPred_eq, ← backwardMap_toNat_backwardCoalescenceTime_eq_of_le h x y]
  · exact Or.inr h

end Deterministic

/-! ### Measurability in the noise -/

section Measurable

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace ξ]
  {f : S → ξ → S}

/-- On a countable state space with measurable singletons, the backward coalescence time of a
jointly measurable update depends measurably on the noise. -/
@[fun_prop]
theorem measurable_backwardCoalescenceTime (hf : Measurable (uncurry f)) :
    Measurable (backwardCoalescenceTime f) := by
  refine measurable_leastENatBound fun t => ?_
  simp only [Set.ofPred_forall]
  exact .iInter fun x => .iInter fun y =>
    measurableSet_eq_fun ((measurable_pi_apply x).comp (measurable_backwardMap hf t))
      ((measurable_pi_apply y).comp (measurable_backwardMap hf t))

/-- On a countable state space with measurable singletons, the forward coalescence time of a
jointly measurable update depends measurably on the noise. -/
@[fun_prop]
theorem measurable_forwardCoalescenceTime (hf : Measurable (uncurry f)) :
    Measurable (forwardCoalescenceTime f) := by
  refine measurable_leastENatBound fun t => ?_
  simp only [Set.ofPred_forall]
  exact .iInter fun x => .iInter fun y =>
    measurableSet_eq_fun ((measurable_pi_apply x).comp (measurable_forwardMap hf t))
      ((measurable_pi_apply y).comp (measurable_forwardMap hf t))

/-- On a countable state space with measurable singletons, the value `F_T x` of the backward
composition at the backward coalescence time depends measurably on the noise. -/
@[fun_prop]
theorem measurable_backwardMap_toNat_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (x : S) : Measurable fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x :=
  (measurable_from_prod_countable_left (f := fun p : (ℕ → ξ) × ℕ => backwardMap f p.1 p.2 x)
    fun t => (measurable_pi_apply x).comp (measurable_backwardMap hf t)).comp
    (measurable_id.prodMk ((Measurable.of_discrete (f := ENat.toNat)).comp
      (measurable_backwardCoalescenceTime hf)))

/-- The event that the backward coalescence time exceeds `n` is measurable. -/
private theorem measurableSet_lt_backwardCoalescenceTime (hf : Measurable (uncurry f)) (n : ℕ) :
    MeasurableSet {u | (n : ℕ∞) < backwardCoalescenceTime f u} :=
  measurable_backwardCoalescenceTime hf
    (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (n : ℕ∞)))

end Measurable

/-! ### The exactness theorem -/

section Law

variable [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- **The exactness theorem of Propp and Wilson.** Let `f` be a jointly measurable random
mapping representation of `κ` on a countable state space with measurable singletons, driven by
independent noise with a common law. If the backward coalescence time `T` is almost surely
finite, then for every invariant probability measure `π` of `κ` and every state `x`, the value
`F_T x` of the backward composition at time `T` has law `π`. -/
theorem hasLaw_backwardMap_backwardCoalescenceTime [Countable S] [MeasurableSingletonClass S]
    (hf : Measurable (uncurry f)) (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤)
    (x : S) :
    HasLaw (fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) π P := by
  have := hindep.isProbabilityMeasure
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hY : AEMeasurable (fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) P :=
    (measurable_backwardMap_toNat_backwardCoalescenceTime hf x).comp_aemeasurable hU
  have hTU : AEMeasurable (fun ω => backwardCoalescenceTime f (fun i => U i ω)) P :=
    (measurable_backwardCoalescenceTime hf).comp_aemeasurable hU
  have := (Measure.isProbabilityMeasure_map_iff hY).2 this
  -- The tail `P (t < T)` tends to `0`, by continuity from above and `T < ⊤` almost surely.
  have htail : Tendsto (fun t : ℕ =>
      P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (s := fun t : ℕ => {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)})
      (fun t => hTU.nullMeasurable
        (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (t : ℕ∞))))
      (fun s t hst ω hω => (ENat.natCast_le_natCast.2 hst).trans_lt hω) ⟨0, measure_ne_top _ _⟩
    rwa [measure_mono_null (fun ω hω => (ENat.eq_top_iff_forall_gt.2
      (Set.mem_iInter.1 hω)).not_lt) (ae_iff.1 hT)] at h
  refine ⟨hY, Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.2 fun A hA => ?_)⟩
  rw [Measure.map_apply_of_aemeasurable hY hA]
  refine ge_of_tendsto' (by simpa using tendsto_const_nhds.add htail) fun t => ?_
  -- For each state `y`, `P (F_T x ∈ A) ≤ P (F_t y ∈ A) + P (t < T)`; average over `y` under `π`.
  have hpt : ∀ y, P ((fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) ⁻¹' A) ≤
      (κ ^ t) y A + P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := fun y => by
    have hFt : AEMeasurable (fun ω => backwardMap f (fun i => U i ω) t y) P :=
      ((measurable_pi_apply y).comp (measurable_backwardMap hf t)).comp_aemeasurable hU
    rw [← map_backwardMap_apply hf hindep hlaw hrep t y, Measure.map_apply_of_aemeasurable hFt hA]
    refine (measure_mono (Set.preimage_mono (f := fun ω i => U i ω)
      (setOfPred_backwardMap_toNat_mem_subset f A t x y))).trans ?_
    rw [Set.preimage_union]
    exact measure_union_le _ _
  calc _ = ∫⁻ _, P ((fun ω => backwardMap f (fun i => U i ω)
        (backwardCoalescenceTime f (fun i => U i ω)).toNat x) ⁻¹' A) ∂π := by
          rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ y, ((κ ^ t) y A +
        P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)}) ∂π := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        ← Measure.bind_apply hA (κ ^ t).measurable.aemeasurable, (hπ.pow t).def]

/-- The tail of the backward coalescence time under the product of copies of the noise law is
submultiplicative. -/
private theorem measure_lt_backwardCoalescenceTime_add_le_infinitePi [Countable S]
    [MeasurableSingletonClass S] [IsProbabilityMeasure ρ] (hf : Measurable (uncurry f))
    (s t : ℕ) :
    Measure.infinitePi (fun _ : ℕ => ρ) {u | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f u} ≤
      Measure.infinitePi (fun _ : ℕ => ρ) {u | (s : ℕ∞) < backwardCoalescenceTime f u} *
        Measure.infinitePi (fun _ : ℕ => ρ) {u | (t : ℕ∞) < backwardCoalescenceTime f u} := by
  classical
  rcases isEmpty_or_nonempty ξ with hξ | hξ
  · simp [Set.eq_empty_of_isEmpty]
  -- `F_s` depends only on the first `s` coordinates; extend them to a noise sequence.
  let ext : (Fin s → ξ) → ℕ → ξ := fun v k => if h : k < s then v ⟨k, h⟩ else Classical.arbitrary ξ
  have hext : Measurable ext := measurable_pi_iff.mpr fun k => by
    by_cases h : k < s
    · simpa [ext, h] using measurable_pi_apply (⟨k, h⟩ : Fin s)
    · simp [ext, h]
  have hTm := measurableSet_lt_backwardCoalescenceTime hf
  have hdisj : Disjoint (Set.range (Fin.val : Fin s → ℕ)) (Set.range (s + ·)) :=
    Set.disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ => by
      have := a.isLt
      simp only at hb
      omega
  have hind : IndepFun (fun u : ℕ → ξ => ext fun a : Fin s => u a) (fun u k => u (s + k))
      (Measure.infinitePi fun _ : ℕ => ρ) :=
    (indepFun_comp_infinitePi (fun _ : ℕ => ρ) hdisj).comp hext measurable_id
  have hev : {u : ℕ → ξ | (s : ℕ∞) < backwardCoalescenceTime f u} =
      (fun u => ext fun a : Fin s => u a) ⁻¹' {v | (s : ℕ∞) < backwardCoalescenceTime f v} := by
    have hFs : ∀ u : ℕ → ξ, backwardMap f (ext fun a : Fin s => u a) s = backwardMap f u s :=
      fun u => backwardMap_congr fun k hk => by simp [ext, hk]
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← not_le, backwardCoalescenceTime_le_iff, hFs]
  have hshift : (Measure.infinitePi fun _ : ℕ => ρ).map (fun u k => u (s + k)) =
      Measure.infinitePi fun _ : ℕ => ρ :=
    Measure.map_infinitePi_infinitePi_of_inj (add_right_injective s)
  calc _ ≤ Measure.infinitePi (fun _ : ℕ => ρ)
        ((fun u => ext fun a : Fin s => u a) ⁻¹' {v | (s : ℕ∞) < backwardCoalescenceTime f v} ∩
          (fun u k => u (s + k)) ⁻¹' {v | (t : ℕ∞) < backwardCoalescenceTime f v}) :=
        measure_mono fun u hu => ⟨hev.subset (lt_backwardCoalescenceTime_of_add_lt hu).1,
          (lt_backwardCoalescenceTime_of_add_lt hu).2⟩
    _ = _ := by
      rw [hind.measure_inter_preimage_eq_mul _ _ (hTm s) (hTm t), ← hev,
        ← Measure.map_apply (measurable_pi_iff.mpr fun k => measurable_pi_apply (s + k)) (hTm t),
        hshift]

/-- **The tail of the backward coalescence time is submultiplicative**:
`P (s + t < T) ≤ P (s < T) * P (t < T)`, for a jointly measurable update on a countable state
space with measurable singletons, driven by independent noise with a common law. -/
theorem measure_lt_backwardCoalescenceTime_add_le [Countable S] [MeasurableSingletonClass S]
    (hf : Measurable (uncurry f)) (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    (s t : ℕ) :
    P {ω | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P {ω | (s : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} *
        P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hμ := (hindep.hasLaw_infinitePi hlaw hU).map_eq
  have hev : ∀ n : ℕ, P {ω | (n : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} =
      Measure.infinitePi (fun _ : ℕ => ρ) {v | (n : ℕ∞) < backwardCoalescenceTime f v} :=
    fun n => by
      rw [← hμ, Measure.map_apply_of_aemeasurable hU
        (measurableSet_lt_backwardCoalescenceTime hf n)]
      rfl
  rw [hev, hev, hev]
  exact measure_lt_backwardCoalescenceTime_add_le_infinitePi hf s t

/-- **The tail of the backward coalescence time is submultiplicative**, in real form:
`P (s + t < T) ≤ P (s < T) * P (t < T)`. -/
theorem measureReal_lt_backwardCoalescenceTime_add_le [Countable S]
    [MeasurableSingletonClass S] (hf : Measurable (uncurry f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (s t : ℕ) :
    P.real {ω | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P.real {ω | (s : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} *
        P.real {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := by
  have := hindep.isProbabilityMeasure
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_lt_backwardCoalescenceTime_add_le hf hindep hlaw s t)

/-- **Geometric tail of the backward coalescence time**: `P (m t < T) ≤ P (t < T) ^ m`. -/
theorem measure_lt_backwardCoalescenceTime_mul_le [Countable S] [MeasurableSingletonClass S]
    (hf : Measurable (uncurry f)) (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    (m t : ℕ) :
    P {ω | ((m * t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ^ m := by
  have := hindep.isProbabilityMeasure
  induction m with
  | zero => simpa using prob_le_one
  | succ m ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (measure_lt_backwardCoalescenceTime_add_le hf hindep hlaw (m * t) t).trans
      (by gcongr)

/-- **Almost sure coalescence.** The backward compositions coalesce almost surely if and only if
some composition of finitely many maps is constant with positive probability. -/
theorem ae_backwardCoalescenceTime_lt_top_iff [Countable S] [MeasurableSingletonClass S]
    (hf : Measurable (uncurry f)) (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    (∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) ↔
      ∃ t : ℕ, 0 < P {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t} := by
  have := hindep.isProbabilityMeasure
  refine ⟨fun hT => ?_, fun ⟨t, ht⟩ => ?_⟩
  · -- `{T < ⊤}` is the union of the events `{T ≤ t}`, and it has probability one.
    by_contra! h
    have h0 : P {ω | backwardCoalescenceTime f (fun i => U i ω) < ⊤} = 0 :=
      measure_mono_null (fun ω hω => Set.mem_iUnion.2 ⟨_, (ENat.natCast_toNat hω.ne).ge⟩)
        (measure_iUnion_null fun t => nonpos_iff_eq_zero.1 (h t))
    obtain ⟨ω, h1, h2⟩ := (hT.and (measure_eq_zero_iff_ae_notMem.1 h0)).exists
    exact h2 h1
  · -- `P (t < T) < 1`, and `P (T = ⊤) ≤ P (m t < T) ≤ P (t < T) ^ m` for every `m`.
    have hU : AEMeasurable (fun ω i => U i ω) P :=
      aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
    have hle : NullMeasurableSet {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t} P :=
      ((measurable_backwardCoalescenceTime hf).comp_aemeasurable hU).nullMeasurable
        (MeasurableSet.of_discrete : MeasurableSet (Set.Iic (t : ℕ∞)))
    have hq : P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} < 1 := by
      have hc : {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} =
          {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t}ᶜ := by
        ext
        simp
      rw [hc, prob_compl_eq_one_sub₀ hle]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ht.ne'
    rw [ae_iff]
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      fun m => ?_)
    refine (measure_mono fun ω hω => ?_).trans (measure_lt_backwardCoalescenceTime_mul_le hf
      hindep hlaw m t)
    rw [Set.mem_ofPred_eq, not_lt_top_iff.1 hω]
    exact ENat.natCast_lt_top _

/-- The law of `F_T x` under the product of copies of the noise law is invariant for `κ`. -/
private theorem invariant_map_infinitePi [Countable S] [MeasurableSingletonClass S]
    [IsProbabilityMeasure ρ] (hf : Measurable (uncurry f)) {κ : Kernel S S}
    (hrep : ∀ x, ρ.map (f x) = κ x)
    (hT : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => ρ), backwardCoalescenceTime f u < ⊤) (x : S) :
    κ.Invariant ((Measure.infinitePi fun _ : ℕ => ρ).map
      fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x) := by
  have hΦ := measurable_backwardMap_toNat_backwardCoalescenceTime hf x
  have hσ : Measurable fun u : ℕ → ξ => fun i => u (i + 1) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1)
  have hg : Measurable fun u : ℕ → ξ => (u 0, fun i => u (i + 1)) :=
    (measurable_pi_apply 0).prodMk hσ
  have hh : Measurable fun p : ξ × (ℕ → ξ) =>
      f (backwardMap f p.2 (backwardCoalescenceTime f p.2).toNat x) p.1 :=
    hf.comp ((hΦ.comp measurable_snd).prodMk measurable_fst)
  have hfy : ∀ y, Measurable (f y) := fun y => hf.comp measurable_prodMk_left
  -- The shifted noise has the law of the noise, so its coalescence time is a.s. finite.
  have hshift : (Measure.infinitePi fun _ : ℕ => ρ).map (fun u i => u (i + 1)) =
      Measure.infinitePi fun _ : ℕ => ρ :=
    Measure.map_infinitePi_infinitePi_of_inj (add_left_injective 1)
  have hT' := ae_of_ae_map hσ.aemeasurable (by rw [hshift]; exact hT)
  have hae : (fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x)
      =ᵐ[Measure.infinitePi fun _ : ℕ => ρ]
      (fun p : ξ × (ℕ → ξ) => f (backwardMap f p.2 (backwardCoalescenceTime f p.2).toNat x) p.1) ∘
        fun u => (u 0, fun i => u (i + 1)) := by
    filter_upwards [hT'] with u hu
    exact backwardMap_toNat_backwardCoalescenceTime_eq_apply_shift hu.ne x
  rw [Kernel.Invariant]
  refine Measure.ext fun A hA => ?_
  rw [Measure.bind_apply hA κ.measurable.aemeasurable, lintegral_map (κ.measurable_coe hA) hΦ,
    Measure.map_congr hae, ← Measure.map_map hh hg,
    TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ, Measure.map_apply hh hA,
    Measure.prod_apply_symm (hh hA)]
  refine lintegral_congr fun v => ?_
  rw [← hrep, Measure.map_apply (hfy _) hA]
  rfl

/-- **Invariance of the law of the value at the coalescence time.** Let `f` be a jointly
measurable random mapping representation of `κ` on a countable state space with measurable
singletons, driven by independent noise with a common law. If the backward coalescence time `T`
is almost surely finite, then for every state `x` the law of `F_T x` is invariant for `κ`. -/
theorem invariant_map_backwardMap_backwardCoalescenceTime [Countable S]
    [MeasurableSingletonClass S] (hf : Measurable (uncurry f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x)
    (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) (x : S) :
    κ.Invariant (P.map fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hμ := (hindep.hasLaw_infinitePi hlaw hU).map_eq
  have hΦ := measurable_backwardMap_toNat_backwardCoalescenceTime hf x
  have hmap := AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hU
  rw [hμ] at hmap
  rw [← comp_def (fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x)
    fun ω i => U i ω, ← hmap]
  refine invariant_map_infinitePi hf hrep ?_ x
  rw [← hμ]
  exact (ae_map_iff hU ((measurable_backwardCoalescenceTime hf)
    (MeasurableSet.of_discrete : MeasurableSet (Set.Iio (⊤ : ℕ∞))))).2 hT

end Law

end TauCeti.Probability
