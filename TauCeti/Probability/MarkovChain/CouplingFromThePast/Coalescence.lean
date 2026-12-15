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
import TauCeti.MeasureTheory.Measure.AEEventuallyEq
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
representation of a kernel `κ`, the noise is independent and identically distributed, and the
backward coalescence time `T` is almost surely finite, then `F_T x` has law `π`
for every invariant probability measure `π` of `κ`. Here
`F_T x` is `backwardMap f u T.toNat x`, which is the junk value `x` on the event `T = ⊤`. Under
the same hypotheses, without an invariant measure given in advance, the law of `F_T x` is itself
invariant for `κ`. If `T` is almost everywhere measurable for the product of copies of the noise
law and the noise is independent and identically distributed, then the tail of `T` is
submultiplicative: `P (s + t < T) ≤ P (s < T) P (t < T)`,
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

omit [MeasurableSpace S] in
/-- If the backward coalescence time is almost everywhere measurable, then the event that it
exceeds `n` is null measurable. -/
private theorem nullMeasurableSet_lt_backwardCoalescenceTime {μ : Measure (ℕ → ξ)}
    (hTm : AEMeasurable (backwardCoalescenceTime f) μ) (n : ℕ) :
    NullMeasurableSet {u | (n : ℕ∞) < backwardCoalescenceTime f u} μ :=
  hTm.nullMeasurable (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (n : ℕ∞)))

end Measurable

/-! ### The exactness theorem -/

section Law

variable [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

open Filter Topology

/-- If the backward coalescence time `T` is almost surely finite, then the value `F_T x` of the
backward composition at time `T` is almost everywhere measurable in the noise. -/
theorem aemeasurable_backwardMap_toNat_backwardCoalescenceTime (hf : Measurable (uncurry f))
    (hU : AEMeasurable (fun ω i => U i ω) P)
    (hT : ∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) (x : S) :
    AEMeasurable (fun ω => backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) P :=
  AEMeasurable.of_ae_eventually_eq
    (fun t => ((measurable_pi_apply x).comp (measurable_backwardMap hf t)).comp_aemeasurable hU)
    (hT.mono fun _ hω =>
      eventually_backwardMap_eq_backwardMap_toNat_backwardCoalescenceTime hω.ne x x)

/-- If the backward coalescence time `T` is almost surely finite, then for every state `y` and
every measurable set `A`, the probability `(κ ^ t) y A` that `F_t y` lies in `A` tends to the
probability that `F_T x` lies in `A`. -/
private theorem tendsto_pow_apply_backwardCoalescenceTime (hf : Measurable (uncurry f))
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
  refine ⟨aemeasurable_backwardMap_toNat_backwardCoalescenceTime hf hU hT x,
    Measure.ext fun A hA => ?_⟩
  -- For each `t`, the average of `(κ ^ t) y A` over `y` under `π` is `π A`, by stationarity.
  have hstat : ∀ t, ∫⁻ y, (κ ^ t) y A ∂π = π A := fun t => by
    rw [← Measure.bind_apply hA (κ ^ t).measurable.aemeasurable, (hπ.pow t).def]
  -- The probabilities `(κ ^ t) y A` are at most `1` and tend to `P (F_T x ∈ A)` for each `y`.
  have hle : ∀ t y, (κ ^ t) y A ≤ 1 := fun t y => by
    rw [← map_backwardMap_apply hf hindep hlaw hrep t y]
    exact prob_le_one
  have hconv := tendsto_lintegral_of_dominated_convergence (μ := π) (fun _ => 1)
    (fun t => (κ ^ t).measurable_coe hA) (fun t => ae_of_all _ (hle t)) (by simp)
    (ae_of_all _ fun y => tendsto_pow_apply_backwardCoalescenceTime hf hindep hlaw hrep hT x y hA)
  simp only [hstat, lintegral_const, measure_univ, mul_one] at hconv
  exact tendsto_nhds_unique tendsto_const_nhds hconv |>.symm

end Law

/-! ### The tail of the backward coalescence time -/

section Tail

variable [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- The first `s` coordinates of the noise and the noise shifted by `s` places have laws `ν` and
the noise law, and the gluing map sends the product of these laws back to the noise law. -/
private theorem exists_map_glue_prod_infinitePi [IsProbabilityMeasure ρ] [Nonempty ξ] (s : ℕ) :
    ∃ (ν : Measure (ℕ → ξ)) (glue : (ℕ → ξ) × (ℕ → ξ) → ℕ → ξ), IsFiniteMeasure ν ∧
      Measurable glue ∧
      (ν.prod (Measure.infinitePi fun _ : ℕ => ρ)).map glue = Measure.infinitePi (fun _ => ρ) ∧
      (∀ v w k, k < s → glue (v, w) k = v k) ∧ ∀ v w k, glue (v, w) (s + k) = w k := by
  -- `F_s` depends only on the first `s` coordinates; extend them to a noise sequence.
  have hext : Measurable (updateFinset (fun _ : ℕ => Classical.arbitrary ξ) (Finset.range s)) :=
    measurable_updateFinset
  have hE : Measurable fun u : ℕ → ξ =>
      updateFinset (fun _ => Classical.arbitrary ξ) (Finset.range s)
        fun a : Finset.range s => u a :=
    hext.comp (Measurable.of_eval fun a : Finset.range s => measurable_pi_apply (a : ℕ))
  have hdisj : Disjoint (Set.range (Subtype.val : Finset.range s → ℕ)) (Set.range (s + ·)) := by
    rw [show Set.range (Subtype.val : Finset.range s → ℕ) = Set.Iio s from
        Subtype.range_coe_subtype.trans (Finset.coe_range s),
      show Set.range (s + ·) = Set.Ici s by
        simpa [add_comm] using Set.range_add_eq_image_Ici (f := id) (k := s)]
    exact Set.Iio_disjoint_Ici le_rfl
  have hind : IndepFun (fun u : ℕ → ξ =>
      updateFinset (fun _ => Classical.arbitrary ξ) (Finset.range s) fun a : Finset.range s => u a)
      (fun u k => u (s + k)) (Measure.infinitePi fun _ : ℕ => ρ) :=
    (indepFun_comp_infinitePi (fun _ : ℕ => ρ) hdisj).comp hext measurable_id
  have hshift : MeasurePreserving (fun u k => u (s + k)) (Measure.infinitePi fun _ : ℕ => ρ)
      (Measure.infinitePi fun _ : ℕ => ρ) :=
    measurePreserving_infinitePi_comp_of_injective _ (add_right_injective s)
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable
    hshift.measurable.aemeasurable).1 hind
  rw [hshift.map_eq] at hjoint
  have hglue : Measurable fun (p : (ℕ → ξ) × (ℕ → ξ)) (k : ℕ) =>
      if k < s then p.1 k else p.2 (k - s) := measurable_pi_iff.2 fun k => by
    by_cases hk : k < s <;> simp only [hk, ↓reduceIte] <;> fun_prop
  refine ⟨(Measure.infinitePi fun _ : ℕ => ρ).map fun u : ℕ → ξ =>
      updateFinset (fun _ => Classical.arbitrary ξ) (Finset.range s) fun a : Finset.range s => u a,
    _, inferInstance, hglue, ?_, fun v w k hk => by simp [hk], fun v w k => by simp⟩
  rw [← hjoint, Measure.map_map hglue (hE.prodMk hshift.measurable)]
  convert Measure.map_id
  funext u k
  by_cases hk : k < s
  · simp only [comp_apply, id_eq, hk, ↓reduceIte]
    exact congrFun (restrict_updateFinset (fun _ => Classical.arbitrary ξ)
      (fun a : Finset.range s => u a)) ⟨k, Finset.mem_range.2 hk⟩
  · simp only [comp_apply, id_eq, hk, ↓reduceIte, Nat.add_sub_of_le (not_lt.1 hk)]

/-- The tail of the backward coalescence time under the product of copies of the noise law is
submultiplicative. The events need only be null measurable, since the gluing map sends the product
of the laws of the first `s` coordinates and of the shifted noise to the noise law. -/
private theorem measure_lt_backwardCoalescenceTime_add_le_infinitePi [IsProbabilityMeasure ρ]
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (s t : ℕ) :
    Measure.infinitePi (fun _ : ℕ => ρ) {u | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f u} ≤
      Measure.infinitePi (fun _ : ℕ => ρ) {u | (s : ℕ∞) < backwardCoalescenceTime f u} *
        Measure.infinitePi (fun _ : ℕ => ρ) {u | (t : ℕ∞) < backwardCoalescenceTime f u} := by
  have : Nonempty ξ := nonempty_of_isProbabilityMeasure ρ
  obtain ⟨ν, glue, _, hglue, hΦ, hfst, hsnd⟩ := exists_map_glue_prod_infinitePi (ρ := ρ) s
  have hshift : MeasurePreserving (fun u k => u (s + k)) (Measure.infinitePi fun _ : ℕ => ρ)
      (Measure.infinitePi fun _ : ℕ => ρ) :=
    measurePreserving_infinitePi_comp_of_injective _ (add_right_injective s)
  have hnull := nullMeasurableSet_lt_backwardCoalescenceTime hTm
  have hpre : ∀ v w : ℕ → ξ, (s : ℕ∞) < backwardCoalescenceTime f (glue (v, w)) ↔
      (s : ℕ∞) < backwardCoalescenceTime f v := fun v w => by
    simp only [← not_le]
    exact not_congr (backwardCoalescenceTime_le_congr fun k hk => hfst v w k hk)
  have happ : ∀ A : Set (ℕ → ξ), NullMeasurableSet A (Measure.infinitePi fun _ : ℕ => ρ) →
      Measure.infinitePi (fun _ : ℕ => ρ) A =
        (ν.prod (Measure.infinitePi fun _ : ℕ => ρ)) (glue ⁻¹' A) := fun A hA => by
    conv_lhs => rw [← hΦ]
    exact Measure.map_apply₀ hglue.aemeasurable (by rw [hΦ]; exact hA)
  have h1 : glue ⁻¹' ({u | (s : ℕ∞) < backwardCoalescenceTime f u} ∩
      (fun u k => u (s + k)) ⁻¹' {v | (t : ℕ∞) < backwardCoalescenceTime f v}) =
      {v | (s : ℕ∞) < backwardCoalescenceTime f v} ×ˢ
        {w | (t : ℕ∞) < backwardCoalescenceTime f w} := by
    ext ⟨v, w⟩
    change (s : ℕ∞) < backwardCoalescenceTime f (glue (v, w)) ∧
        (t : ℕ∞) < backwardCoalescenceTime f (fun k => glue (v, w) (s + k)) ↔
      (s : ℕ∞) < backwardCoalescenceTime f v ∧ (t : ℕ∞) < backwardCoalescenceTime f w
    rw [funext (hsnd v w), hpre]
  have h2 : glue ⁻¹' {u | (s : ℕ∞) < backwardCoalescenceTime f u} =
      {v | (s : ℕ∞) < backwardCoalescenceTime f v} ×ˢ Set.univ := by
    ext ⟨v, w⟩
    exact ⟨fun h => ⟨(hpre v w).1 h, trivial⟩, fun h => (hpre v w).2 h.1⟩
  calc _ ≤ Measure.infinitePi (fun _ : ℕ => ρ)
        ({u | (s : ℕ∞) < backwardCoalescenceTime f u} ∩
          (fun u k => u (s + k)) ⁻¹' {v | (t : ℕ∞) < backwardCoalescenceTime f v}) :=
        measure_mono fun u hu => ⟨(ENat.natCast_le_natCast.2 (Nat.le_add_right s t)).trans_lt hu,
          lt_backwardCoalescenceTime_shift_of_add_lt hu⟩
    _ = _ := by
      rw [happ _ ((hnull s).inter ((hnull t).preimage hshift.quasiMeasurePreserving)),
        happ _ (hnull s), h1, h2, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

/-- The tail `P (n < T)` under the noise is the tail under the product of copies of the noise
law, for a backward coalescence time that is almost everywhere measurable for that product. -/
private theorem measure_lt_backwardCoalescenceTime_eq_infinitePi
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (n : ℕ) :
    P {ω | (n : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} =
      Measure.infinitePi (fun _ : ℕ => ρ) {u | (n : ℕ∞) < backwardCoalescenceTime f u} := by
  have := hindep.isProbabilityMeasure
  have hU : AEMeasurable (fun ω i => U i ω) P :=
    aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hlawU := hindep.hasLaw_infinitePi hlaw hU
  rw [← hlawU.map_eq, Measure.map_apply₀ hU
    (by rw [hlawU.map_eq]; exact nullMeasurableSet_lt_backwardCoalescenceTime hTm n)]
  rfl

/-- **The tail of the backward coalescence time is submultiplicative**:
`P (s + t < T) ≤ P (s < T) * P (t < T)`, for an update whose backward coalescence time is almost
everywhere measurable for the product of copies of the noise law, driven by independent noise
with a common law. -/
theorem measure_lt_backwardCoalescenceTime_add_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (s t : ℕ) :
    P {ω | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P {ω | (s : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} *
        P {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := by
  have : IsProbabilityMeasure ρ :=
    (hlaw 0).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  rw [measure_lt_backwardCoalescenceTime_eq_infinitePi hTm hindep hlaw (s + t),
    measure_lt_backwardCoalescenceTime_eq_infinitePi hTm hindep hlaw s,
    measure_lt_backwardCoalescenceTime_eq_infinitePi hTm hindep hlaw t]
  exact measure_lt_backwardCoalescenceTime_add_le_infinitePi hTm s t

/-- **The tail of the backward coalescence time is submultiplicative**, in real form:
`P (s + t < T) ≤ P (s < T) * P (t < T)`, for an update whose backward coalescence time is almost
everywhere measurable for the product of copies of the noise law, driven by independent noise
with a common law. -/
theorem measureReal_lt_backwardCoalescenceTime_add_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (s t : ℕ) :
    P.real {ω | ((s + t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      P.real {ω | (s : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} *
        P.real {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} := by
  have := hindep.isProbabilityMeasure
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_lt_backwardCoalescenceTime_add_le hTm hindep hlaw s t)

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
`P (m t < T) ≤ (1 - P (T ≤ t)) ^ m`, for an update whose backward coalescence time is almost
everywhere measurable for the product of copies of the noise law, driven by independent noise
with a common law. -/
theorem measureReal_natCast_mul_lt_backwardCoalescenceTime_le_pow
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (m t : ℕ) :
    P.real {ω | ((m * t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      (1 - P.real {ω | backwardCoalescenceTime f (fun i => U i ω) ≤ t}) ^ m := by
  have := hindep.isProbabilityMeasure
  exact Measure.measureReal_natCast_mul_lt_le_pow_of_submultiplicative P
    (measureReal_lt_backwardCoalescenceTime_add_le hTm hindep hlaw) m
    (nullMeasurableSet_backwardCoalescenceTime_le hTm hindep hlaw t)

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
    (measureReal_lt_backwardCoalescenceTime_add_le hTm hindep hlaw)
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
  have hFt : ∀ t, AEMeasurable (fun ω => backwardMap f (fun i => U i ω) t x) P := fun t =>
    ((measurable_pi_apply x).comp (measurable_backwardMap hf t)).comp_aemeasurable hU
  rw [Kernel.Invariant]
  ext A hA
  rw [Measure.bind_apply hA κ.measurable.aemeasurable,
    lintegral_map' (κ.measurable_coe hA).aemeasurable hY]
  -- Pass to the limit in `(κ ^ (t + 1)) x A = ∫⁻ ω, κ (F_t x) A ∂P`.
  have hstep : ∀ t, (κ ^ (t + 1)) x A =
      ∫⁻ ω, κ (backwardMap f (fun i => U i ω) t x) A ∂P := fun t => by
    rw [pow_succ', Kernel.mul_def, Kernel.comp_apply,
      Measure.bind_apply hA κ.measurable.aemeasurable,
      ← map_backwardMap_apply hf hindep hlaw hrep t x,
      lintegral_map' (κ.measurable_coe hA).aemeasurable (hFt t)]
  have hle : ∀ y, κ y A ≤ 1 := fun y => by
    rw [← hrep y]
    exact prob_le_one
  have hlim := tendsto_lintegral_of_dominated_convergence' (μ := P)
    (F := fun t ω => κ (backwardMap f (fun i => U i ω) t x) A)
    (f := fun ω => κ (backwardMap f (fun i => U i ω)
      (backwardCoalescenceTime f (fun i => U i ω)).toNat x) A) (fun _ => 1)
    (fun t => (κ.measurable_coe hA).comp_aemeasurable (hFt t))
    (fun t => ae_of_all _ fun _ => hle _) (by simp)
    (hT.mono fun ω hω => tendsto_const_nhds.congr'
      ((eventually_backwardMap_eq_backwardMap_toNat_backwardCoalescenceTime hω.ne x x).mono
        fun t ht => by simp only [ht]))
  exact tendsto_nhds_unique (hlim.congr fun t => (hstep t).symm)
    ((tendsto_add_atTop_iff_nat (f := fun t => (κ ^ t) x A) 1).2
      (tendsto_pow_apply_backwardCoalescenceTime hf hindep hlaw hrep hT x x hA))

end Invariance

end TauCeti.Probability
