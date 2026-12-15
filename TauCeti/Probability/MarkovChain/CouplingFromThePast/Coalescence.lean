/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.MeasureTheory.MeasurableSpace.LeastENatBound
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Process.HittingTime.GeometricTail
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Coalescence times and the exactness theorem of Propp and Wilson

For an update `f : S → ξ → S` and a noise sequence `u : ℕ → ξ`, the backward composition
`F_t = backwardMap f u t` and the forward composition `G_t = forwardMap f u t` are random
self-maps of `S`. The backward coalescence time `T` is the least `t` at which `F_t` is constant,
and `⊤` if there is none; the forward coalescence time is the same for `G_t`.

Once `F_t` is constant, every `F_s` with `s ≥ t` is constant with the same value, since the
later maps act first. So if `T < ⊤`, the value `F_T x` is the same for every starting state `x`.
Once `G_t` is constant, every
`G_s` with `s ≥ t` is constant, but its value can change.

The exactness theorem of Propp and Wilson: if `f` is a jointly measurable random mapping
representation of a kernel `κ` with a measurable backward coalescence time `T`, the noise is
independent and identically distributed, and `T` is almost surely finite, then `F_T x` has law `π`
for every invariant probability measure `π` of `κ`. Here
`F_T x` is `backwardMap f u T.toNat x`, which is the junk value `x` on the event `T = ⊤`. Under
the same hypotheses, without an invariant measure given in advance, the law of `F_T x` is itself
invariant for `κ`. If `T` is measurable and the noise is independent and identically
distributed, then the tail of `T` is submultiplicative: `P (s + t < T) ≤ P (s < T) P (t < T)`,
so `T` is almost surely finite exactly when some `F_t` is constant with positive probability.

## Main definitions

* `TauCeti.Probability.backwardCoalescenceTime f u`: the least `t` in `ℕ∞` at which the backward
  composition `F_t` is constant.
* `TauCeti.Probability.forwardCoalescenceTime f u`: the least `t` in `ℕ∞` at which the forward
  composition `G_t` is constant.

## Main statements

* `TauCeti.Probability.backwardCoalescenceTime_le_iff`,
  `TauCeti.Probability.forwardCoalescenceTime_le_iff`: the coalescence time is at most `t`
  exactly when the composition of `t` maps is constant.
* `TauCeti.Probability.backwardCoalescenceTime_eq_natCast_iff`,
  `TauCeti.Probability.forwardCoalescenceTime_eq_natCast_iff`: the coalescence time is `t`
  exactly when the composition of `t` maps is constant and no earlier composition is.
* `TauCeti.Probability.backwardMap_toNat_backwardCoalescenceTime_apply_eq`,
  `TauCeti.Probability.forwardMap_toNat_forwardCoalescenceTime_apply_eq`: if the coalescence time
  `T` is finite, then the composition of `T` maps is constant.
* `TauCeti.Probability.backwardCoalescenceTime_le_congr`,
  `TauCeti.Probability.forwardCoalescenceTime_le_congr`: the event `T ≤ t` depends only on the
  first `t` noise coordinates.
* `TauCeti.Probability.backwardCoalescenceTime_eq_zero_iff`,
  `TauCeti.Probability.forwardCoalescenceTime_eq_zero_iff`: the coalescence time is `0` exactly
  when `S` has at most one element.
* `TauCeti.Probability.measurable_backwardCoalescenceTime`,
  `TauCeti.Probability.measurable_forwardCoalescenceTime`: on a countable state space with
  measurable singletons, the coalescence times depend measurably on the noise.
* `TauCeti.Probability.measure_lt_backwardCoalescenceTime_add_le`,
  `TauCeti.Probability.measureReal_lt_backwardCoalescenceTime_add_le`: the tail of the backward
  coalescence time is submultiplicative.
* `TauCeti.Probability.measureReal_natCast_mul_lt_backwardCoalescenceTime_le_pow`: the geometric
  tail `P (m t < T) ≤ (1 - P (T ≤ t)) ^ m`.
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

open MeasureTheory ProbabilityTheory Function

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
  leastENatBound_eq_iInf _

/-- The forward coalescence time is the infimum in `ℕ∞` of the times at which the forward
composition is constant. -/
theorem forwardCoalescenceTime_eq_iInf :
    forwardCoalescenceTime f u =
      ⨅ (t : ℕ) (_ : ∀ x y, forwardMap f u t x = forwardMap f u t y), (t : ℕ∞) :=
  leastENatBound_eq_iInf _

variable {f u}

/-- The backward coalescence time is at most `t` exactly when the backward composition `F_t` is
constant. -/
@[simp]
theorem backwardCoalescenceTime_le_iff {t : ℕ} :
    backwardCoalescenceTime f u ≤ t ↔ ∀ x y, backwardMap f u t x = backwardMap f u t y :=
  leastENatBound_le_iff_of_monotone (fun _ _ hts h x y =>
    (backwardMap_apply_eq_of_le h hts x y).trans (backwardMap_apply_eq_of_le h hts y y).symm) t

/-- The forward coalescence time is at most `t` exactly when the forward composition `G_t` is
constant. -/
@[simp]
theorem forwardCoalescenceTime_le_iff {t : ℕ} :
    forwardCoalescenceTime f u ≤ t ↔ ∀ x y, forwardMap f u t x = forwardMap f u t y :=
  leastENatBound_le_iff_of_monotone (fun _ _ hts h => forwardMap_apply_eq_of_le h hts) t

/-- The backward coalescence time is `t` exactly when the backward composition `F_t` is constant
and no `F_s` with `s < t` is constant. -/
theorem backwardCoalescenceTime_eq_natCast_iff {t : ℕ} :
    backwardCoalescenceTime f u = t ↔ (∀ x y, backwardMap f u t x = backwardMap f u t y) ∧
      ∀ s < t, ¬∀ x y, backwardMap f u s x = backwardMap f u s y :=
  leastENatBound_eq_natCast_iff

/-- The forward coalescence time is `t` exactly when the forward composition `G_t` is constant
and no `G_s` with `s < t` is constant. -/
theorem forwardCoalescenceTime_eq_natCast_iff {t : ℕ} :
    forwardCoalescenceTime f u = t ↔ (∀ x y, forwardMap f u t x = forwardMap f u t y) ∧
      ∀ s < t, ¬∀ x y, forwardMap f u s x = forwardMap f u s y :=
  leastENatBound_eq_natCast_iff

/-- The event that the backward coalescence time is at most `t` depends only on the first `t`
noise coordinates. -/
theorem backwardCoalescenceTime_le_congr {v : ℕ → ξ} {t : ℕ} (h : ∀ k < t, u k = v k) :
    backwardCoalescenceTime f u ≤ t ↔ backwardCoalescenceTime f v ≤ t := by
  rw [backwardCoalescenceTime_le_iff, backwardCoalescenceTime_le_iff, backwardMap_congr h]

/-- The event that the forward coalescence time is at most `t` depends only on the first `t`
noise coordinates. -/
theorem forwardCoalescenceTime_le_congr {v : ℕ → ξ} {t : ℕ} (h : ∀ k < t, u k = v k) :
    forwardCoalescenceTime f u ≤ t ↔ forwardCoalescenceTime f v ≤ t := by
  rw [forwardCoalescenceTime_le_iff, forwardCoalescenceTime_le_iff, forwardMap_congr h]

/-- The backward coalescence time is `⊤` exactly when no backward composition is constant. -/
@[simp]
theorem backwardCoalescenceTime_eq_top_iff :
    backwardCoalescenceTime f u = ⊤ ↔
      ∀ t : ℕ, ¬∀ x y, backwardMap f u t x = backwardMap f u t y :=
  leastENatBound_eq_top_iff

/-- The forward coalescence time is `⊤` exactly when no forward composition is constant. -/
@[simp]
theorem forwardCoalescenceTime_eq_top_iff :
    forwardCoalescenceTime f u = ⊤ ↔ ∀ t : ℕ, ¬∀ x y, forwardMap f u t x = forwardMap f u t y :=
  leastENatBound_eq_top_iff

/-- The backward coalescence time is `0` exactly when `S` has at most one element, since `F_0`
is the identity. -/
@[simp]
theorem backwardCoalescenceTime_eq_zero_iff : backwardCoalescenceTime f u = 0 ↔ Subsingleton S :=
  leastENatBound_eq_zero_iff.trans (by simp [subsingleton_iff])

/-- The forward coalescence time is `0` exactly when `S` has at most one element, since `G_0`
is the identity. -/
@[simp]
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

/-- If the backward coalescence time `T` is finite, then the backward composition `F_T` is
constant. -/
theorem backwardMap_toNat_backwardCoalescenceTime_apply_eq (h : backwardCoalescenceTime f u ≠ ⊤)
    (x y : S) :
    backwardMap f u (backwardCoalescenceTime f u).toNat x =
      backwardMap f u (backwardCoalescenceTime f u).toNat y :=
  backwardCoalescenceTime_le_iff.1 (ENat.natCast_toNat h).ge x y

/-- If the forward coalescence time `T` is finite, then the forward composition `G_T` is
constant. -/
theorem forwardMap_toNat_forwardCoalescenceTime_apply_eq (h : forwardCoalescenceTime f u ≠ ⊤)
    (x y : S) :
    forwardMap f u (forwardCoalescenceTime f u).toNat x =
      forwardMap f u (forwardCoalescenceTime f u).toNat y :=
  forwardCoalescenceTime_le_iff.1 (ENat.natCast_toNat h).ge x y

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

/-- If the backward coalescence time exceeds `s + t`, then the backward coalescence time of the
noise shifted by `s` places exceeds `t`: since `F_{s + t} = F_s ∘ F'_t`, where `F'` is the
backward composition of the shifted noise, the composition `F_{s + t}` is constant as soon as
`F'_t` is. -/
theorem lt_backwardCoalescenceTime_shift_of_add_lt {s t : ℕ}
    (h : ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f u) :
    (t : ℕ∞) < backwardCoalescenceTime f (fun k => u (s + k)) := by
  simp only [← not_le, backwardCoalescenceTime_le_iff] at h ⊢
  exact fun ht => h fun x y => by rw [backwardMap_add, comp_apply, comp_apply, ht x y]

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

variable [MeasurableSpace S] [MeasurableSpace ξ] {f : S → ξ → S}

/-- On a countable state space with measurable singletons, the backward coalescence time of a
jointly measurable update depends measurably on the noise. -/
@[fun_prop]
theorem measurable_backwardCoalescenceTime [Countable S] [MeasurableSingletonClass S]
    (hf : Measurable (uncurry f)) : Measurable (backwardCoalescenceTime f) :=
  measurable_leastENatBound fun t => measurableSet_forall_apply_eq (measurable_backwardMap hf t)

/-- On a countable state space with measurable singletons, the forward coalescence time of a
jointly measurable update depends measurably on the noise. -/
@[fun_prop]
theorem measurable_forwardCoalescenceTime [Countable S] [MeasurableSingletonClass S]
    (hf : Measurable (uncurry f)) : Measurable (forwardCoalescenceTime f) :=
  measurable_leastENatBound fun t => measurableSet_forall_apply_eq (measurable_forwardMap hf t)

/-- If the update is jointly measurable and the backward coalescence time depends measurably on
the noise, then the value `F_T x` of the backward composition at the backward coalescence time
depends measurably on the noise. -/
@[fun_prop]
theorem measurable_backwardMap_toNat_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (hTm : Measurable (backwardCoalescenceTime f)) (x : S) :
    Measurable fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x :=
  Measurable.eval_index (g := fun u t => backwardMap f u t x)
    (measurable_pi_iff.mpr fun t => (measurable_pi_apply x).comp (measurable_backwardMap hf t))
    ((Measurable.of_discrete (f := ENat.toNat)).comp hTm)

omit [MeasurableSpace S] in
/-- The event that the backward coalescence time exceeds `n` is measurable. -/
private theorem measurableSet_lt_backwardCoalescenceTime
    (hTm : Measurable (backwardCoalescenceTime f)) (n : ℕ) :
    MeasurableSet {u | (n : ℕ∞) < backwardCoalescenceTime f u} :=
  hTm (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (n : ℕ∞)))

end Measurable

/-! ### The exactness theorem -/

section Law

variable [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- **The exactness theorem of Propp and Wilson.** Let `f` be a jointly measurable random
mapping representation of `κ` with a measurable backward coalescence time, driven by
independent noise with a common law. If the backward coalescence time `T` is almost surely
finite, then for every invariant probability measure `π` of `κ` and every state `x`, the value
`F_T x` of the backward composition at time `T` has law `π`. -/
theorem hasLaw_backwardMap_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (hTm : Measurable (backwardCoalescenceTime f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P)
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
    (measurable_backwardMap_toNat_backwardCoalescenceTime hf hTm x).comp_aemeasurable hU
  have hTU : AEMeasurable (fun ω => backwardCoalescenceTime f (fun i => U i ω)) P :=
    hTm.comp_aemeasurable hU
  have := (Measure.isProbabilityMeasure_map_iff hY).2 this
  have htail := tendsto_measure_natCast_lt_of_ae_lt_top ⟨0, measure_ne_top _ _⟩ hTU hT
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
  -- Stationarity of `π`: averaging `(κ ^ t) y A` over `y` under `π` gives `π A`.
  have hstat : ∫⁻ y, (κ ^ t) y A ∂π = π A := by
    rw [← Measure.bind_apply hA (κ ^ t).measurable.aemeasurable, (hπ.pow t).def]
  calc _ = ∫⁻ _, P ((fun ω => backwardMap f (fun i => U i ω)
        (backwardCoalescenceTime f (fun i => U i ω)).toNat x) ⁻¹' A) ∂π := by simp
    _ ≤ ∫⁻ y, ((κ ^ t) y A +
        P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)}) ∂π := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, hstat]
      simp

end Law

/-! ### The tail of the backward coalescence time -/

section Tail

variable [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- The tail of the backward coalescence time under the product of copies of the noise law is
submultiplicative. -/
private theorem measure_lt_backwardCoalescenceTime_add_le_infinitePi [IsProbabilityMeasure ρ]
    (hTm : Measurable (backwardCoalescenceTime f)) (s t : ℕ) :
    Measure.infinitePi (fun _ : ℕ => ρ) {u | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f u} ≤
      Measure.infinitePi (fun _ : ℕ => ρ) {u | (s : ℕ∞) < backwardCoalescenceTime f u} *
        Measure.infinitePi (fun _ : ℕ => ρ) {u | (t : ℕ∞) < backwardCoalescenceTime f u} := by
  classical
  have : Nonempty ξ := nonempty_of_isProbabilityMeasure ρ
  -- `F_s` depends only on the first `s` coordinates; extend them to a noise sequence.
  let extend : (Finset.range s → ξ) → ℕ → ξ :=
    updateFinset (fun _ => Classical.arbitrary ξ) (Finset.range s)
  have hext : Measurable extend := measurable_updateFinset
  have hTs := measurableSet_lt_backwardCoalescenceTime hTm
  have hdisj : Disjoint (Set.range (Subtype.val : Finset.range s → ℕ)) (Set.range (s + ·)) := by
    rw [show Set.range (Subtype.val : Finset.range s → ℕ) = Set.Iio s from
        Subtype.range_coe_subtype.trans (Finset.coe_range s),
      show Set.range (s + ·) = Set.Ici s by
        simpa [add_comm] using Set.range_add_eq_image_Ici (f := id) (k := s)]
    exact Set.Iio_disjoint_Ici le_rfl
  have hind : IndepFun (fun u : ℕ → ξ => extend fun a : Finset.range s => u a)
      (fun u k => u (s + k)) (Measure.infinitePi fun _ : ℕ => ρ) :=
    (indepFun_comp_infinitePi (fun _ : ℕ => ρ) hdisj).comp hext measurable_id
  have hev : {u : ℕ → ξ | (s : ℕ∞) < backwardCoalescenceTime f u} =
      (fun u => extend fun a : Finset.range s => u a) ⁻¹'
        {v | (s : ℕ∞) < backwardCoalescenceTime f v} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← not_le]
    exact not_congr (backwardCoalescenceTime_le_congr fun k hk =>
      (congrFun (restrict_updateFinset (fun _ => Classical.arbitrary ξ)
        (fun a : Finset.range s => u a)) ⟨k, Finset.mem_range.2 hk⟩).symm)
  have hshift : MeasurePreserving (fun u k => u (s + k)) (Measure.infinitePi fun _ : ℕ => ρ)
      (Measure.infinitePi fun _ : ℕ => ρ) :=
    measurePreserving_infinitePi_comp_of_injective _ (add_right_injective s)
  calc _ ≤ Measure.infinitePi (fun _ : ℕ => ρ)
        ((fun u => extend fun a : Finset.range s => u a) ⁻¹'
            {v | (s : ℕ∞) < backwardCoalescenceTime f v} ∩
          (fun u k => u (s + k)) ⁻¹' {v | (t : ℕ∞) < backwardCoalescenceTime f v}) :=
        measure_mono fun u hu => ⟨hev.subset
          ((ENat.natCast_le_natCast.2 (Nat.le_add_right s t)).trans_lt hu),
          lt_backwardCoalescenceTime_shift_of_add_lt hu⟩
    _ = _ := by
      rw [hind.measure_inter_preimage_eq_mul _ _ (hTs s) (hTs t), ← hev,
        hshift.measure_preimage (hTs t).nullMeasurableSet]

/-- **The tail of the backward coalescence time is submultiplicative**:
`P (s + t < T) ≤ P (s < T) * P (t < T)`, for an update with a measurable backward coalescence
time, driven by independent noise with a common law. -/
theorem measure_lt_backwardCoalescenceTime_add_le (hTm : Measurable (backwardCoalescenceTime f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (s t : ℕ) :
    P {ω | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P {ω | (s : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} *
        P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hlawU := hindep.hasLaw_infinitePi hlaw hU
  rw [hlawU.measure_eq (measurableSet_lt_backwardCoalescenceTime hTm (s + t)),
    hlawU.measure_eq (measurableSet_lt_backwardCoalescenceTime hTm s),
    hlawU.measure_eq (measurableSet_lt_backwardCoalescenceTime hTm t)]
  exact measure_lt_backwardCoalescenceTime_add_le_infinitePi hTm s t

/-- **The tail of the backward coalescence time is submultiplicative**, in real form:
`P (s + t < T) ≤ P (s < T) * P (t < T)`, for an update with a measurable backward coalescence
time, driven by independent noise with a common law. -/
theorem measureReal_lt_backwardCoalescenceTime_add_le
    (hTm : Measurable (backwardCoalescenceTime f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (s t : ℕ) :
    P.real {ω | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P.real {ω | (s : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} *
        P.real {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := by
  have := hindep.isProbabilityMeasure
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_lt_backwardCoalescenceTime_add_le hTm hindep hlaw s t)

/-- The event that the backward coalescence time is at most `t` is null measurable. -/
private theorem nullMeasurableSet_backwardCoalescenceTime_le
    (hTm : Measurable (backwardCoalescenceTime f)) (hlaw : ∀ i, HasLaw (U i) ρ P)
    (t : ℕ) : NullMeasurableSet {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t} P :=
  (hTm.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable)).nullMeasurable
    (MeasurableSet.of_discrete : MeasurableSet (Set.Iic (t : ℕ∞)))

/-- **Geometric tail of the backward coalescence time**:
`P (m t < T) ≤ (1 - P (T ≤ t)) ^ m`, for an update with a measurable backward coalescence time,
driven by independent noise with a common law. -/
theorem measureReal_natCast_mul_lt_backwardCoalescenceTime_le_pow
    (hTm : Measurable (backwardCoalescenceTime f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (m t : ℕ) :
    P.real {ω | ((m * t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      (1 - P.real {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t}) ^ m := by
  have := hindep.isProbabilityMeasure
  exact Measure.measureReal_natCast_mul_lt_le_pow_of_submultiplicative P
    (measureReal_lt_backwardCoalescenceTime_add_le hTm hindep hlaw) m
    (nullMeasurableSet_backwardCoalescenceTime_le hTm hlaw t)

/-- **Almost sure coalescence.** For an update with a measurable backward coalescence time,
driven by independent noise with a common law, the backward compositions coalesce almost surely
if and only if some composition of finitely many maps is constant with positive probability. -/
theorem ae_backwardCoalescenceTime_lt_top_iff (hTm : Measurable (backwardCoalescenceTime f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    (∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) ↔
      ∃ t : ℕ, 0 < P {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t} := by
  have := hindep.isProbabilityMeasure
  refine (Measure.ae_lt_top_iff_of_submultiplicative_tail P
    (measureReal_lt_backwardCoalescenceTime_add_le hTm hindep hlaw)
    (nullMeasurableSet_backwardCoalescenceTime_le hTm hlaw)).trans (exists_congr fun t => ?_)
  rw [measureReal_def, ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _)]

end Tail

/-! ### Invariance of the law of the value at the coalescence time -/

section Invariance

variable [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- The law of `F_T x` under the product of copies of the noise law is invariant for `κ`. -/
private theorem invariant_map_infinitePi [IsProbabilityMeasure ρ] (hf : Measurable (uncurry f))
    (hTm : Measurable (backwardCoalescenceTime f)) {κ : Kernel S S}
    (hrep : ∀ x, ρ.map (f x) = κ x)
    (hT : ∀ᵐ u ∂Measure.infinitePi (fun _ : ℕ => ρ), backwardCoalescenceTime f u < ⊤) (x : S) :
    κ.Invariant ((Measure.infinitePi fun _ : ℕ => ρ).map
      fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x) := by
  have hΦ := measurable_backwardMap_toNat_backwardCoalescenceTime hf hTm x
  -- The shifted noise has the law of the noise, so its coalescence time is a.s. finite.
  have hshift : MeasurePreserving (fun u : ℕ → ξ => fun i => u (i + 1))
      (Measure.infinitePi fun _ : ℕ => ρ) (Measure.infinitePi fun _ : ℕ => ρ) :=
    measurePreserving_infinitePi_comp_of_injective _ (add_left_injective 1)
  have hσ := hshift.measurable
  have hg : Measurable fun u : ℕ → ξ => (u 0, fun i => u (i + 1)) :=
    (measurable_pi_apply 0).prodMk hσ
  have hh : Measurable fun p : ξ × (ℕ → ξ) =>
      f (backwardMap f p.2 (backwardCoalescenceTime f p.2).toNat x) p.1 :=
    hf.comp ((hΦ.comp measurable_snd).prodMk measurable_fst)
  have hT' := hshift.quasiMeasurePreserving.ae hT
  have hae : (fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x)
      =ᵐ[Measure.infinitePi fun _ : ℕ => ρ]
      (fun p : ξ × (ℕ → ξ) => f (backwardMap f p.2 (backwardCoalescenceTime f p.2).toNat x) p.1) ∘
        fun u => (u 0, fun i => u (i + 1)) := by
    filter_upwards [hT'] with u hu
    exact backwardMap_toNat_backwardCoalescenceTime_eq_apply_shift hu.ne x
  -- The law of `F_T x` is the law of `f (F_T x) v` for a noise value `v` independent of it.
  have hprod : (Measure.infinitePi fun _ : ℕ => ρ).map
      (fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x) =
      (((Measure.infinitePi fun _ : ℕ => ρ).map
        fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x).prod ρ).map
          (uncurry f) := by
    -- The head and the shifted noise are independent with the noise law and the product law.
    have hjoint : (Measure.infinitePi fun _ : ℕ => ρ).map (fun u => (u 0, fun i => u (i + 1))) =
        ρ.prod (Measure.infinitePi fun _ : ℕ => ρ) :=
      TauCeti.MeasureTheory.Measure.infinitePi_map_zero_succ _
    -- After the swap of the two factors, the shifted sample is `f` applied to the pair.
    have hcomp : (fun p : ξ × (ℕ → ξ) =>
        f (backwardMap f p.2 (backwardCoalescenceTime f p.2).toNat x) p.1) ∘ Prod.swap =
        uncurry f ∘
          Prod.map (fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x) id := by
      funext ⟨v, a⟩
      simp only [comp_apply, Prod.swap_prod_mk, Prod.map_apply, id_eq, uncurry_apply_pair]
    calc _ = ((Measure.infinitePi fun _ : ℕ => ρ).prod ρ).map
          (uncurry f ∘ Prod.map (fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x)
            id) := by
          rw [Measure.map_congr hae, ← Measure.map_map hh hg, hjoint,
            ← Measure.prod_swap (μ := Measure.infinitePi fun _ : ℕ => ρ) (ν := ρ),
            Measure.map_map hh measurable_swap, hcomp]
      _ = _ := by
          rw [← Measure.map_map hf (hΦ.prodMap measurable_id),
            ← Measure.map_prod_map _ _ hΦ measurable_id, Measure.map_id]
  rw [Kernel.Invariant]
  conv_rhs => rw [hprod, Measure.map_uncurry_prod_eq_bind_map _ _ hf.aemeasurable]
  simp only [hrep]

/-- **Invariance of the law of the value at the coalescence time.** Let `f` be a jointly
measurable random mapping representation of `κ` with a measurable backward coalescence time,
driven by independent noise with a common law. If the backward coalescence time `T`
is almost surely finite, then for every state `x` the law of `F_T x` is invariant for `κ`. -/
theorem invariant_map_backwardMap_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (hTm : Measurable (backwardCoalescenceTime f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x)
    (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) (x : S) :
    κ.Invariant (P.map fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hlawU := hindep.hasLaw_infinitePi hlaw hU
  have hΦ := measurable_backwardMap_toNat_backwardCoalescenceTime hf hTm x
  have hfin : Measurable fun v : ℕ → ξ => backwardCoalescenceTime f v < ⊤ :=
    measurableSet_setOfPred.1 (hTm (MeasurableSet.of_discrete : MeasurableSet (Set.Iio (⊤ : ℕ∞))))
  rw [((hasLaw_map hΦ.aemeasurable).fun_comp hlawU).map_eq]
  exact invariant_map_infinitePi hf hTm hrep ((hlawU.ae_iff hfin).1 hT) x

end Invariance

end TauCeti.Probability
