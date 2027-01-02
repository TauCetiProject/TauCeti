/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.IdentDistrib
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Constructions.BorelSpace.ENat
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.MeasureTheory.MeasurableSpace.LeastENatBound
import TauCeti.MeasureTheory.Integral.Indicator
import TauCeti.MeasureTheory.Measure.AEMeasurable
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
`G_s` with `s ≥ t` is constant, but its value can change. On a countable state space with
measurable singletons, for a jointly measurable update driven by independent noise with a common
law, the two coalescence times nevertheless have the same law, because `F_t` and `G_t` do.

The exactness theorem of Propp and Wilson: if `f` is a jointly measurable random mapping
representation of a kernel `κ`, the noise is independent and identically distributed, and the
backward coalescence time `T` is almost surely finite, then `F_T x` has law `π`
for every invariant probability measure `π` of `κ`. Here
`F_T x` is `backwardMap f u T.toNat x`, which is the junk value `x` on the event `T = ⊤`. Under
the same hypotheses, without an invariant measure given in advance, the law of `F_T x` is itself
invariant for `κ`. Thus on a nonempty state space it is the unique invariant probability.

If the noise is independent and identically distributed and the events
`s < T` and `t < T` are null measurable for the product of copies of the noise law, then
`P (s + t < T) ≤ P (s < T) P (t < T)`. If `T` is almost everywhere measurable for that product,
then `T` is almost surely finite exactly when some `F_t` is constant with positive probability.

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
* `TauCeti.Probability.eventually_backwardMap_eq_backwardMap_toNat_backwardCoalescenceTime`: if
  the backward coalescence time `T` is finite, then `F_t y` is eventually `F_T x`.
* `TauCeti.Probability.backwardCoalescenceTime_le_congr`,
  `TauCeti.Probability.forwardCoalescenceTime_le_congr`: the event `T ≤ t` depends only on the
  first `t` noise coordinates.
* `TauCeti.Probability.backwardCoalescenceTime_eq_zero_iff`,
  `TauCeti.Probability.forwardCoalescenceTime_eq_zero_iff`: the coalescence time is `0` exactly
  when `S` has at most one element.
* `TauCeti.Probability.backwardCoalescenceTime_eq_top_of_injective`,
  `TauCeti.Probability.forwardCoalescenceTime_eq_top_of_injective`: injective updates on a
  nontrivial state space never coalesce in either direction.
* `TauCeti.Probability.measurable_backwardCoalescenceTime`,
  `TauCeti.Probability.measurable_forwardCoalescenceTime`: on a countable state space with
  measurable singletons, the coalescence times of a jointly measurable update depend measurably
  on the noise.
* `TauCeti.Probability.lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime`:
  the corresponding means are equal even when infinite.
* `TauCeti.Probability.identDistrib_backwardCoalescenceTime_forwardCoalescenceTime` and
  `TauCeti.Probability.map_backwardCoalescenceTime_eq_map_forwardCoalescenceTime`: on a
  countable state space with measurable singletons, for a jointly measurable update driven by
  independent noise with a common law, the backward and forward coalescence times have the same
  law.
* `TauCeti.Probability.measurable_backwardMap_toNat_backwardCoalescenceTime`,
  `TauCeti.Probability.measurable_forwardMap_toNat_forwardCoalescenceTime`: if the update is
  jointly measurable and the coalescence time depends measurably on the noise, then the value of
  the composition at the coalescence time depends measurably on the noise.
* `TauCeti.Probability.aemeasurable_backwardMap_toNat_backwardCoalescenceTime`: if the update is
  jointly measurable, the noise sequence is almost everywhere measurable under `P` and the
  backward coalescence time `T` is almost surely finite, then `F_T x` is almost everywhere
  measurable under `P`.
* `TauCeti.Probability.tendsto_pow_apply_backwardCoalescenceTime`: for a jointly measurable
  random mapping representation of `κ` driven by independent noise with a common law, if the
  backward coalescence time `T` is almost surely finite, then `(κ ^ t) y A` tends to the
  probability that `F_T x` lies in `A`.
* `TauCeti.Probability.measure_lt_backwardCoalescenceTime_add_le`,
  `TauCeti.Probability.measureReal_lt_backwardCoalescenceTime_add_le`: the tail of the backward
  coalescence time is submultiplicative at levels where it is null measurable.
* `TauCeti.Probability.measureReal_natCast_mul_lt_backwardCoalescenceTime_le_pow`: the geometric
  tail `P (m t < T) ≤ (1 - P (T ≤ t)) ^ m`, if the event `T ≤ t` is null measurable.
* `TauCeti.Probability.ae_backwardCoalescenceTime_lt_top_iff`: the backward compositions coalesce
  almost surely exactly when some `F_t` is constant with positive probability.
* `TauCeti.Probability.hasLaw_backwardMap_backwardCoalescenceTime`: the exactness theorem of
  Propp and Wilson.
* `TauCeti.Probability.invariant_map_backwardMap_backwardCoalescenceTime`: the law of the value
  at the backward coalescence time is invariant.
* `Measurable.existsUnique_invariant_probability_of_ae_backwardCoalescenceTime_lt_top`:
  on a nonempty state space, almost sure coalescence of a jointly measurable representation
  driven by independent noise with a common law implies uniqueness of the invariant probability.

## References

* J. G. Propp and D. B. Wilson, Exact sampling with coupled Markov chains and applications to
  statistical mechanics, *Random Structures and Algorithms* 9 (1996), 223-252.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Chapter 25, written by J. G. Propp and
  D. B. Wilson, §25.3.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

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

/-- On a nontrivial state space, injective updates never coalesce backward. -/
theorem backwardCoalescenceTime_eq_top_of_injective [Nontrivial S]
    (hf : ∀ a : ξ, Injective fun x => f x a) (u : ℕ → ξ) :
    backwardCoalescenceTime f u = ⊤ := by
  rw [backwardCoalescenceTime_eq_top_iff]
  intro t
  rw [← isConst_iff, (injective_backwardMap hf u t).isConst_iff]
  exact not_subsingleton S

/-- On a nontrivial state space, injective updates never coalesce forward. -/
theorem forwardCoalescenceTime_eq_top_of_injective [Nontrivial S]
    (hf : ∀ a : ξ, Injective fun x => f x a) (u : ℕ → ξ) :
    forwardCoalescenceTime f u = ⊤ := by
  rw [forwardCoalescenceTime_eq_top_iff]
  intro t
  rw [← isConst_iff, (injective_forwardMap hf u t).isConst_iff]
  exact not_subsingleton S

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

/-- If the backward coalescence time `T` is finite, then for every state `y` the value `F_t y` is
eventually the value `F_T x`. -/
theorem eventually_backwardMap_eq_backwardMap_toNat_backwardCoalescenceTime
    (h : backwardCoalescenceTime f u ≠ ⊤) (x y : S) :
    ∀ᶠ t in Filter.atTop,
      backwardMap f u t y = backwardMap f u (backwardCoalescenceTime f u).toNat x := by
  filter_upwards [Filter.eventually_ge_atTop (backwardCoalescenceTime f u).toNat] with t ht
  refine (backwardMap_toNat_backwardCoalescenceTime_eq_of_le ?_ x y).symm
  rw [← ENat.natCast_toNat h]
  exact_mod_cast ht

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

/-- If the update is jointly measurable and the forward coalescence time depends measurably on
the noise, then the value `G_T x` of the forward composition at the forward coalescence time
depends measurably on the noise. -/
@[fun_prop]
theorem measurable_forwardMap_toNat_forwardCoalescenceTime (hf : Measurable (uncurry f))
    (hTm : Measurable (forwardCoalescenceTime f)) (x : S) :
    Measurable fun u => forwardMap f u (forwardCoalescenceTime f u).toNat x :=
  Measurable.eval_index (g := fun u t => forwardMap f u t x)
    (measurable_pi_iff.mpr fun t => (measurable_pi_apply x).comp (measurable_forwardMap hf t))
    ((Measurable.of_discrete (f := ENat.toNat)).comp hTm)

omit [MeasurableSpace S] in
/-- If the backward coalescence time is almost everywhere measurable, then the event that it
exceeds `n` is null measurable. -/
private theorem nullMeasurableSet_lt_backwardCoalescenceTime {μ : Measure (ℕ → ξ)}
    (hTm : AEMeasurable (backwardCoalescenceTime f) μ) (n : ℕ) :
    NullMeasurableSet {u | (n : ℕ∞) < backwardCoalescenceTime f u} μ :=
  hTm.nullMeasurable (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (n : ℕ∞)))

end Measurable

/-! ### The laws of the two coalescence times -/

section LawOfTime

variable [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- **The backward and forward coalescence times have the same law.** On a countable state space
with measurable singletons, for a jointly measurable update driven by independent noise with a
common law, the backward coalescence time `T` and the forward coalescence time have the same law
as random elements of `ℕ∞`. Indeed `T ≤ t` and its forward analogue are the events that `F_t`,
respectively `G_t`, is constant, and `F_t` and `G_t` have the same law. The values of the two
compositions at their coalescence times need not have the same law. -/
theorem identDistrib_backwardCoalescenceTime_forwardCoalescenceTime [Countable S]
    [MeasurableSingletonClass S] (hf : Measurable (uncurry f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) :
    IdentDistrib (fun ω => backwardCoalescenceTime f (fun i => U i ω))
      (fun ω => forwardCoalescenceTime f (fun i => U i ω)) P P := by
  have := hindep.isProbabilityMeasure
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hTb : AEMeasurable (fun ω => backwardCoalescenceTime f (fun i => U i ω)) P :=
    (measurable_backwardCoalescenceTime hf).comp_aemeasurable hU
  have hTf : AEMeasurable (fun ω => forwardCoalescenceTime f (fun i => U i ω)) P :=
    (measurable_forwardCoalescenceTime hf).comp_aemeasurable hU
  refine ⟨hTb, hTf, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff hTb).2 ‹_›
  have := (Measure.isProbabilityMeasure_map_iff hTf).2 ‹_›
  -- The set of constant self-maps of `S` is measurable.
  have hC : MeasurableSet {g : S → S | ∀ x y, g x = g y} :=
    measurableSet_forall_apply_eq measurable_id
  refine Measure.ext_of_Iic _ _ fun a => ?_
  induction a using ENat.recTopCoe with
  | top => simp only [Set.Iic_top, measure_univ]
  | coe t =>
    rw [Measure.map_apply_of_aemeasurable hTb .of_discrete,
      Measure.map_apply_of_aemeasurable hTf .of_discrete]
    -- `T ≤ t` is the event that `F_t` is constant, and likewise for `G_t`.
    have hb : (fun ω => backwardCoalescenceTime f (fun i => U i ω)) ⁻¹' Set.Iic (t : ℕ∞) =
        (fun ω => backwardMap f (fun i => U i ω) t) ⁻¹' {g | ∀ x y, g x = g y} := by
      ext ω
      simp
    have hg : (fun ω => forwardCoalescenceTime f (fun i => U i ω)) ⁻¹' Set.Iic (t : ℕ∞) =
        (fun ω => forwardMap f (fun i => U i ω) t) ⁻¹' {g | ∀ x y, g x = g y} := by
      ext ω
      simp
    have hFb : AEMeasurable (fun ω => backwardMap f (fun i => U i ω) t) P :=
      (measurable_backwardMap hf t).comp_aemeasurable hU
    have hFf : AEMeasurable (fun ω => forwardMap f (fun i => U i ω) t) P :=
      (measurable_forwardMap hf t).comp_aemeasurable hU
    rw [hb, hg, ← Measure.map_apply_of_aemeasurable hFb hC,
      map_backwardMap_eq_map_forwardMap hf hindep hlaw t, Measure.map_apply_of_aemeasurable hFf hC]

/-- The distributions of the two coalescence times agree for i.i.d. noise. -/
theorem map_backwardCoalescenceTime_eq_map_forwardCoalescenceTime [Countable S]
    [MeasurableSingletonClass S] (hf : Measurable (uncurry f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) :
    P.map (fun ω => backwardCoalescenceTime f (fun i => U i ω)) =
      P.map (fun ω => forwardCoalescenceTime f (fun i => U i ω)) :=
  (identDistrib_backwardCoalescenceTime_forwardCoalescenceTime hf hindep hlaw).map_eq

/-- For i.i.d. noise, the forward and backward coalescence times have equal expectations,
including when the expectation is infinite. -/
theorem lintegral_forwardCoalescenceTime_eq_lintegral_backwardCoalescenceTime [Countable S]
    [MeasurableSingletonClass S] (hf : Measurable (uncurry f)) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) :
    ∫⁻ ω, (forwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω, (backwardCoalescenceTime f (fun i => U i ω) : ℝ≥0∞) ∂P :=
  ((identDistrib_backwardCoalescenceTime_forwardCoalescenceTime hf hindep hlaw).comp
    (Measurable.of_discrete (f := ENat.toENNReal))).lintegral_eq.symm

end LawOfTime

/-! ### The exactness theorem -/

section Law

variable [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

open Filter Topology

/-- If the update is jointly measurable, the noise sequence is almost everywhere measurable under
`P` and the backward coalescence time `T` is almost surely finite, then the value `F_T x` of the
backward composition at time `T` is almost everywhere measurable under `P`. -/
theorem aemeasurable_backwardMap_toNat_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (hU : AEMeasurable (fun ω i => U i ω) P)
    (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) (x : S) :
    AEMeasurable (fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) P :=
  AEMeasurable.of_ae_eventually_eq
    (fun t => ((measurable_pi_apply x).comp (measurable_backwardMap hf t)).comp_aemeasurable hU)
    (hT.mono fun _ hω =>
      eventually_backwardMap_eq_backwardMap_toNat_backwardCoalescenceTime hω.ne x x)

/-- Let `f` be a jointly measurable random mapping representation of `κ`, driven by independent
noise with a common law. If the backward coalescence time `T` is almost surely finite, then for
every state `y` and every measurable set `A`, the probability `(κ ^ t) y A` that `F_t y` lies in
`A` tends to the probability that `F_T x` lies in `A`. -/
theorem tendsto_pow_apply_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) {κ : Kernel S S}
    (hrep : ∀ x, ρ.map (f x) = κ x)
    (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) (x y : S) {A : Set S}
    (hA : MeasurableSet A) :
    Tendsto (fun t => (κ ^ t) y A) atTop (𝓝 (P.map (fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) A)) := by
  have := hindep.isProbabilityMeasure
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hFt : ∀ t, AEMeasurable (fun ω => backwardMap f (fun i => U i ω) t y) P := fun t =>
    ((measurable_pi_apply y).comp (measurable_backwardMap hf t)).comp_aemeasurable hU
  rw [Measure.map_apply_of_aemeasurable
    (aemeasurable_backwardMap_toNat_backwardCoalescenceTime hf hU hT x) hA]
  refine (tendsto_measure_preimage_of_ae_eventually_eq hFt (hT.mono fun _ hω =>
    eventually_backwardMap_eq_backwardMap_toNat_backwardCoalescenceTime hω.ne x y) hA).congr
    fun t => ?_
  rw [← map_backwardMap_apply hf hindep hlaw hrep t y, Measure.map_apply_of_aemeasurable (hFt t) hA]

/-- **The exactness theorem of Propp and Wilson.** Let `f` be a jointly measurable random
mapping representation of `κ`, driven by independent noise with a common law. If the backward
coalescence time `T` is almost surely finite, then for every invariant probability measure `π` of
`κ` and every state `x`, the value `F_T x` of the backward composition at time `T` has law `π`. -/
theorem hasLaw_backwardMap_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤)
    (x : S) :
    HasLaw (fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) π P := by
  have := hindep.isProbabilityMeasure
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  refine ⟨aemeasurable_backwardMap_toNat_backwardCoalescenceTime hf hU hT x, ?_⟩
  symm
  simpa only [measure_univ, one_smul] using
    hπ.eq_smul_of_tendsto_pow_apply (bound := fun _ ↦ 1) (fun n => ae_of_all _ fun y => by
      rw [← map_backwardMap_apply hf hindep hlaw hrep n y]
      exact prob_le_one) (by simp) fun _ hA => ae_of_all _ fun y =>
      tendsto_pow_apply_backwardCoalescenceTime hf hindep hlaw hrep hT x y hA

end Law

/-! ### The tail of the backward coalescence time -/

section Tail

variable [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

omit [MeasurableSpace ξ] in
/-- The event `n < T` depends only on the first `n` noise coordinates. -/
private theorem lt_backwardCoalescenceTime_congr {n : ℕ} (u v : ℕ → ξ)
    (h : ∀ k < n, u k = v k) :
    u ∈ {u | (n : ℕ∞) < backwardCoalescenceTime f u} ↔
      v ∈ {u | (n : ℕ∞) < backwardCoalescenceTime f u} := by
  simp only [Set.mem_ofPred_eq, ← not_le]
  exact not_congr (backwardCoalescenceTime_le_congr h)

/-- **The tail of the backward coalescence time is submultiplicative**:
`P (s + t < T) ≤ P (s < T) * P (t < T)`, for independent noise with a common law, if the events
`s < T` and `t < T` are null measurable for the product of copies of the noise law. -/
theorem measure_lt_backwardCoalescenceTime_add_le (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (s t : ℕ)
    (hs : NullMeasurableSet {u | (s : ℕ∞) < backwardCoalescenceTime f u}
      (Measure.infinitePi fun _ : ℕ => ρ))
    (ht : NullMeasurableSet {u | (t : ℕ∞) < backwardCoalescenceTime f u}
      (Measure.infinitePi fun _ : ℕ => ρ)) :
    P {ω | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P {ω | (s : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} *
        P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := by
  have : IsProbabilityMeasure ρ :=
    (hlaw 0).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  have hshift : MeasurePreserving (fun u k => u (s + k)) (Measure.infinitePi fun _ : ℕ => ρ)
      (Measure.infinitePi fun _ : ℕ => ρ) :=
    measurePreserving_infinitePi_comp_of_injective _ (add_right_injective s)
  calc _ ≤ P ((fun ω i => U i ω) ⁻¹' ({u | (s : ℕ∞) < backwardCoalescenceTime f u} ∩
        (fun u k => u (s + k)) ⁻¹' {v | (t : ℕ∞) < backwardCoalescenceTime f v})) :=
        measure_mono fun ω hω => ⟨(ENat.natCast_le_natCast.2 (Nat.le_add_right s t)).trans_lt hω,
          lt_backwardCoalescenceTime_shift_of_add_lt (u := fun i => U i ω) hω⟩
    _ = _ := by
      rw [hindep.measure_preimage_eq_infinitePi hlaw
          (hs.inter (ht.preimage hshift.quasiMeasurePreserving)),
        infinitePi_inter_preimage_shift_eq_mul (lt_backwardCoalescenceTime_congr (f := f)),
        ← hindep.measure_preimage_eq_infinitePi hlaw hs,
        ← hindep.measure_preimage_eq_infinitePi hlaw ht, Set.preimage_ofPred_eq,
        Set.preimage_ofPred_eq]

/-- **The tail of the backward coalescence time is submultiplicative**, in real form:
`P (s + t < T) ≤ P (s < T) * P (t < T)`, for independent noise with a common law, if the events
`s < T` and `t < T` are null measurable for the product of copies of the noise law. -/
theorem measureReal_lt_backwardCoalescenceTime_add_le (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (s t : ℕ)
    (hs : NullMeasurableSet {u | (s : ℕ∞) < backwardCoalescenceTime f u}
      (Measure.infinitePi fun _ : ℕ => ρ))
    (ht : NullMeasurableSet {u | (t : ℕ∞) < backwardCoalescenceTime f u}
      (Measure.infinitePi fun _ : ℕ => ρ)) :
    P.real {ω | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P.real {ω | (s : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} *
        P.real {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := by
  have := hindep.isProbabilityMeasure
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_lt_backwardCoalescenceTime_add_le hindep hlaw s t hs ht)

/-- The event that the backward coalescence time is at most `t` is null measurable. -/
private theorem nullMeasurableSet_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (t : ℕ) :
    NullMeasurableSet {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t} P := by
  have := hindep.isProbabilityMeasure
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hT : AEMeasurable (backwardCoalescenceTime f) (P.map fun ω i => U i ω) := by
    rw [(hindep.hasLaw_infinitePi hlaw hU).map_eq]
    exact hTm
  exact (hT.comp_aemeasurable hU).nullMeasurable
    (MeasurableSet.of_discrete : MeasurableSet (Set.Iic (t : ℕ∞)))

/-- **Geometric tail of the backward coalescence time**:
`P (m t < T) ≤ (1 - P (T ≤ t)) ^ m`, for independent noise with a common law, if the event
`T ≤ t` is null measurable for the product of copies of the noise law. The event `m t < T` lies
in the event that none of the `m` consecutive blocks of `t` noise coordinates coalesces. -/
theorem measureReal_natCast_mul_lt_backwardCoalescenceTime_le_pow (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (m t : ℕ)
    (ht : NullMeasurableSet {u | backwardCoalescenceTime f u ≤ t}
      (Measure.infinitePi fun _ : ℕ => ρ)) :
    P.real {ω | ((m * t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      (1 - P.real {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t}) ^ m := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hlt : NullMeasurableSet {u | (t : ℕ∞) < backwardCoalescenceTime f u}
      (Measure.infinitePi fun _ : ℕ => ρ) := by
    simpa only [Set.compl_ofPred, not_le] using ht.compl
  have hshift : MeasurePreserving (fun u k => u (t + k)) (Measure.infinitePi fun _ : ℕ => ρ)
      (Measure.infinitePi fun _ : ℕ => ρ) :=
    measurePreserving_infinitePi_comp_of_injective _ (add_right_injective t)
  -- The event `m t < T` lies in a null measurable event `B` of measure `P (t < T) ^ m`.
  have hblock : ∀ m : ℕ, ∃ B : Set (ℕ → ξ), NullMeasurableSet B
      (Measure.infinitePi fun _ : ℕ => ρ) ∧
      {u | ((m * t : ℕ) : ℕ∞) < backwardCoalescenceTime f u} ⊆ B ∧
      Measure.infinitePi (fun _ : ℕ => ρ) B =
        Measure.infinitePi (fun _ : ℕ => ρ) {u | (t : ℕ∞) < backwardCoalescenceTime f u} ^ m := by
    intro m
    induction m with
    | zero => exact ⟨Set.univ, .univ, Set.subset_univ _, by rw [measure_univ, pow_zero]⟩
    | succ m ih =>
      obtain ⟨B, hB, hsub, hμB⟩ := ih
      refine ⟨{u | (t : ℕ∞) < backwardCoalescenceTime f u} ∩ (fun u k => u (t + k)) ⁻¹' B,
        hlt.inter (hB.preimage hshift.quasiMeasurePreserving), fun u hu => ?_, by
          rw [infinitePi_inter_preimage_shift_eq_mul (lt_backwardCoalescenceTime_congr (f := f)),
            hμB, pow_succ']⟩
      rw [Set.mem_ofPred_eq, show (m + 1) * t = t + m * t by ring] at hu
      exact ⟨(ENat.natCast_le_natCast.2 (Nat.le_add_right t _)).trans_lt hu,
        hsub (a := fun k => u (t + k)) (lt_backwardCoalescenceTime_shift_of_add_lt hu)⟩
  obtain ⟨B, hB, hsub, hμB⟩ := hblock m
  have hcompl : (Measure.infinitePi fun _ : ℕ => ρ).real
      {u | (t : ℕ∞) < backwardCoalescenceTime f u} =
      1 - (Measure.infinitePi fun _ : ℕ => ρ).real {u | backwardCoalescenceTime f u ≤ t} := by
    simpa only [Set.compl_ofPred, not_le] using probReal_compl_eq_one_sub₀ ht
  calc _ ≤ P.real ((fun ω i => U i ω) ⁻¹' B) :=
        measureReal_mono fun ω hω => hsub (a := fun i => U i ω) hω
    _ = (Measure.infinitePi fun _ : ℕ => ρ).real
        {u | (t : ℕ∞) < backwardCoalescenceTime f u} ^ m := by
      rw [measureReal_def P, hindep.measure_preimage_eq_infinitePi hlaw hB, hμB, ENNReal.toReal_pow,
        ← measureReal_def]
    _ = _ := by
      rw [hcompl, measureReal_def (Measure.infinitePi fun _ : ℕ => ρ),
        ← hindep.measure_preimage_eq_infinitePi hlaw ht, Set.preimage_ofPred_eq, measureReal_def P]

/-- **Almost sure coalescence.** For an update whose backward coalescence time is almost
everywhere measurable for the product of copies of the noise law, driven by independent noise with
a common law, the backward compositions coalesce almost surely if and only if some composition of
finitely many maps is constant with positive probability. -/
theorem ae_backwardCoalescenceTime_lt_top_iff
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    (∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) ↔
      ∃ t : ℕ, 0 < P {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t} := by
  have := hindep.isProbabilityMeasure
  refine (Measure.ae_lt_top_iff_of_submultiplicative_tail P
    (fun s t => measureReal_lt_backwardCoalescenceTime_add_le hindep hlaw s t
      (nullMeasurableSet_lt_backwardCoalescenceTime hTm s)
      (nullMeasurableSet_lt_backwardCoalescenceTime hTm t))
    (nullMeasurableSet_backwardCoalescenceTime_le hTm hindep hlaw)).trans (exists_congr fun t => ?_)
  rw [measureReal_def, ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _)]

end Tail

/-! ### Invariance of the law of the value at the coalescence time -/

section Invariance

variable [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

open Filter Topology

/-- **Invariance of the law of the value at the coalescence time.** Let `f` be a jointly
measurable random mapping representation of `κ`, driven by independent noise with a common law. If
the backward coalescence time `T` is almost surely finite, then for every state `x` the law of
`F_T x` is invariant for `κ`. -/
theorem invariant_map_backwardMap_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) {κ : Kernel S S}
    (hrep : ∀ x, ρ.map (f x) = κ x)
    (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) (x : S) :
    κ.Invariant (P.map fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hY := aemeasurable_backwardMap_toNat_backwardCoalescenceTime hf hU hT x
  refine κ.invariant_of_tendsto_pow_apply (x := x)
    (fun _ hA => tendsto_pow_apply_backwardCoalescenceTime hf hindep hlaw hrep hT x x hA) ?_
  intro A hA
  rw [lintegral_map' (κ.measurable_coe hA).aemeasurable hY]
  refine hindep.tendsto_lintegral_pow_of_ae_eventually_eq_backwardMap hf hlaw hrep
    (hT.mono fun _ hω =>
      eventually_backwardMap_eq_backwardMap_toNat_backwardCoalescenceTime hω.ne x x)
    (κ.measurable_coe hA) ENNReal.one_ne_top ?_
  intro y
  rw [← hrep y]
  exact prob_le_one

/-- A kernel on a nonempty state space has a unique invariant probability if it admits a
jointly measurable random mapping representation whose backward compositions coalesce almost
surely under independent noise with a common law. -/
theorem _root_.Measurable.existsUnique_invariant_probability_of_ae_backwardCoalescenceTime_lt_top
    [Nonempty S]
    (hf : Measurable (uncurry f)) (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x)
    (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨x⟩ := ‹Nonempty S›
  have := hindep.isProbabilityMeasure
  refine ⟨_, ⟨?_, invariant_map_backwardMap_backwardCoalescenceTime hf hindep hlaw hrep hT x⟩, ?_⟩
  · infer_instance
  rintro π ⟨hπ, hinv⟩
  exact (hasLaw_backwardMap_backwardCoalescenceTime hf hindep hlaw hrep hinv hT x).map_eq.symm

end Invariance

end TauCeti.Probability
