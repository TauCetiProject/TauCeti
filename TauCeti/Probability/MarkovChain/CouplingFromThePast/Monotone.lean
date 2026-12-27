/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Order.KrullDimension
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.MeasurableSpace.Ne
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.Order.KrullDimension
import TauCeti.Order.Monotone.Basic
import TauCeti.Probability.MarkovChain.CouplingFromThePast.TotalVariation
import TauCeti.Probability.Process.HittingTime.GeometricTail

/-!
# Monotone updates: the extreme trajectories of coupling from the past

Let `S` carry a partial order with a least element `⊥` and a greatest element `⊤`, and let the
update `f : S → ξ → S` be monotone in the state for every noise value. Then every backward
composition `F_t = backwardMap f u t` and every forward composition `G_t = forwardMap f u t` is
monotone, so `F_t ⊥ ≤ F_t x ≤ F_t ⊤` for every state `x`. Consequently `F_t` is constant exactly
when the two *extreme trajectories* `F_t ⊥` and `F_t ⊤` agree, and likewise for `G_t`: to decide
whether the random maps have coalesced it is enough to follow the trajectories started at `⊥` and
at `⊤`.

Suppose also that `S` is finite with measurable singletons and `f` is a jointly measurable
random mapping representation of a kernel `κ` driven by independent noise with a common law.
Then `(F_t ⊥, F_t ⊤)` is a coupling of the rows
`(κ ^ t) ⊥` and `(κ ^ t) ⊤` whose first coordinate lies below its second. Where the two
coordinates differ the second is strictly larger, so its height is larger by at least one, and the
probability that they differ is at most `ℓ` times the distance between the two rows, where
`ℓ = Order.height ⊤` is the largest number of strict steps in a chain of states. Hence

```text
P(F_t ⊥ ≠ F_t ⊤) ≤ ℓ · D(t),
```

with `D(t) = κ.tvBetweenStarts t` the largest distance between two rows of `κ ^ t`. Since `F_t`
is constant exactly when `F_t ⊥ = F_t ⊤`, the left side is the probability that `F_t` is not
constant, that is, that the backward compositions have not coalesced by time `t`. Combined with
the submultiplicativity of `D` and the comparison `D(t) ≤ 2 d(t)` with the distance `d(t)` to a
finite reference measure, this gives `P(F_{j t} ⊥ ≠ F_{j t} ⊤) ≤ ℓ (2 ε) ^ j` once `t` is at least
the mixing time `t_mix(ε)`.

The lower bound `D(t) ≤ P(T > t)` for the backward coalescence time `T` now gives a
criterion for almost sure coalescence. The tail probabilities tend to `P(T = ⊤)`, so
`T` is finite almost surely exactly when `D(t)` tends to zero. Of the two extrema, the equivalence
requires only a least element. Compare each trajectory with the one from `⊥`. Each such pair
disagrees with probability at most `|S| · D(t)`, since every height is less than `|S|`.
Taking the union over starts gives `P(T > t) ≤ |S|² · D(t)`.

## Main statements

* `TauCeti.Probability.monotone_backwardMap`, `TauCeti.Probability.monotone_forwardMap`: for a
  monotone update, the compositions are monotone.
* `TauCeti.Probability.forall_backwardMap_eq_iff_bot_eq_top`,
  `TauCeti.Probability.forall_forwardMap_eq_iff_bot_eq_top`: for a monotone update, a composition
  is constant exactly when it agrees at `⊥` and `⊤`.
* `TauCeti.Probability.measureReal_backwardMap_ne_le_mul_tvDist_div_two_of_le` bounds the
  disagreement probability for two ordered starts by `ℓ` times their row distance. This holds
  on countable partial orders with measurable singletons and heights bounded by `ℓ`.
* `TauCeti.Probability.measureReal_backwardMap_bot_ne_top_le_height_mul`: for a monotone random
  mapping representation on a finite order, `P(F_t ⊥ ≠ F_t ⊤) ≤ ℓ · D(t)`.
* `TauCeti.Probability.measureReal_backwardMap_bot_ne_top_le_height_mul_pow`: if moreover
  `t_mix(ε) ≤ t` for a finite reference measure, then `P(F_{j t} ⊥ ≠ F_{j t} ⊤) ≤ ℓ (2 ε) ^ j`.
* `TauCeti.Probability.backwardCoalescenceTime_eq_iInf_bot_eq_top`,
  `TauCeti.Probability.forwardCoalescenceTime_eq_iInf_bot_eq_top` identify the coalescence times
  of monotone updates with the first agreement of the respective extreme trajectories.
* `TauCeti.Probability.backwardCoalescenceTime_le_iff_bot_eq_top`,
  `TauCeti.Probability.forwardCoalescenceTime_le_iff_bot_eq_top`: for a monotone update on an
  order with `⊥` and `⊤`, the coalescence time is at most `t` iff the extreme trajectories agree
  at time `t`.
* `TauCeti.Probability.lt_backwardCoalescenceTime_iff_bot_ne_top` and
  `TauCeti.Probability.lt_forwardCoalescenceTime_iff_bot_ne_top` characterize each strict tail
  by disagreement of the respective extreme trajectories at the given time.
* `TauCeti.Probability.measureReal_lt_backwardCoalescenceTime_le_height_mul` and
  `TauCeti.Probability.measureReal_lt_backwardCoalescenceTime_mul_le` give the two bounds above
  for the tail of the backward coalescence time `T`.
* `TauCeti.Probability.measureReal_lt_backwardCoalescenceTime_le_card_sq_mul` gives
  `P(T > t) ≤ |S|² · D(t)` without assuming a greatest element.
* `TauCeti.Probability.ae_backwardCoalescenceTime_lt_top_iff_tendsto_tvBetweenStarts` states
  that for a monotone representation on a finite partial order with a least element and
  measurable singletons, driven by independent noise with a common law, `T` is almost surely
  finite exactly when `D(t)` tends to zero.

## References

* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223–252.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, §22.3 (monotone chains), Theorem 22.26, and
  §25.2 (monotone coupling from the past, by J. G. Propp and D. B. Wilson).
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace TauCeti.Probability

variable {S ξ Ω : Type*}

/-! ### Monotone compositions -/

section Deterministic

variable {f : S → ξ → S}

/-- For an update that is monotone in the state for every noise value, the backward composition
`F_t` is monotone. -/
theorem monotone_backwardMap [Preorder S] (hmono : ∀ a : ξ, Monotone fun x => f x a) (u : ℕ → ξ)
    (t : ℕ) : Monotone (backwardMap f u t) := by
  induction t with
  | zero =>
    rw [backwardMap_zero]
    exact monotone_id
  | succ t ih =>
    rw [funext (backwardMap_succ f u t)]
    exact ih.comp (hmono (u t))

/-- For an update that is monotone in the state for every noise value, the forward composition
`G_t` is monotone. -/
theorem monotone_forwardMap [Preorder S] (hmono : ∀ a : ξ, Monotone fun x => f x a) (u : ℕ → ξ)
    (t : ℕ) : Monotone (forwardMap f u t) := by
  rw [forwardMap_eq_backwardMap]
  exact monotone_backwardMap hmono _ t

variable [PartialOrder S] [OrderBot S] [OrderTop S]

/-- **The extreme trajectories decide backward coalescence.** For an update that is monotone in the
state, on a partial order with a least and a greatest element, the backward composition `F_t` is
constant exactly when `F_t ⊥ = F_t ⊤`. -/
theorem forall_backwardMap_eq_iff_bot_eq_top (hmono : ∀ a : ξ, Monotone fun x => f x a)
    (u : ℕ → ξ) (t : ℕ) :
    (∀ x y, backwardMap f u t x = backwardMap f u t y) ↔
      backwardMap f u t ⊥ = backwardMap f u t ⊤ :=
  (monotone_backwardMap hmono u t).forall_apply_eq_iff_apply_bot_eq_apply_top

/-- **The extreme trajectories decide forward coalescence.** For an update that is monotone in the
state, on a partial order with a least and a greatest element, the forward composition `G_t` is
constant exactly when `G_t ⊥ = G_t ⊤`: the chains started from all states have met once the chains
started at `⊥` and `⊤` have. -/
theorem forall_forwardMap_eq_iff_bot_eq_top (hmono : ∀ a : ξ, Monotone fun x => f x a)
    (u : ℕ → ξ) (t : ℕ) :
    (∀ x y, forwardMap f u t x = forwardMap f u t y) ↔
      forwardMap f u t ⊥ = forwardMap f u t ⊤ :=
  (monotone_forwardMap hmono u t).forall_apply_eq_iff_apply_bot_eq_apply_top

/-- For monotone updates, the backward coalescence time is the first time the backward
compositions agree at the extremes, or `⊤` if they never agree. -/
theorem backwardCoalescenceTime_eq_iInf_bot_eq_top (hmono : ∀ a : ξ, Monotone fun x => f x a)
    (u : ℕ → ξ) :
    backwardCoalescenceTime f u =
      ⨅ (t : ℕ) (_ : backwardMap f u t ⊥ = backwardMap f u t ⊤), (t : ℕ∞) := by
  simp only [backwardCoalescenceTime_eq_iInf, forall_backwardMap_eq_iff_bot_eq_top hmono]

/-- For monotone updates, the forward coalescence time is the first time the forward
compositions agree at the extremes, or `⊤` if they never agree. -/
theorem forwardCoalescenceTime_eq_iInf_bot_eq_top (hmono : ∀ a : ξ, Monotone fun x => f x a)
    (u : ℕ → ξ) :
    forwardCoalescenceTime f u =
      ⨅ (t : ℕ) (_ : forwardMap f u t ⊥ = forwardMap f u t ⊤), (t : ℕ∞) := by
  simp only [forwardCoalescenceTime_eq_iInf, forall_forwardMap_eq_iff_bot_eq_top hmono]

/-- For a monotone update on a partial order with `⊥` and `⊤`, the backward coalescence time is at
most `t` exactly when the extreme trajectories `F_t ⊥` and `F_t ⊤` agree. -/
theorem backwardCoalescenceTime_le_iff_bot_eq_top
    (hmono : ∀ v : ξ, Monotone fun x => f x v) (u : ℕ → ξ) (t : ℕ) :
    backwardCoalescenceTime f u ≤ t ↔ backwardMap f u t ⊥ = backwardMap f u t ⊤ :=
  backwardCoalescenceTime_le_iff.trans (forall_backwardMap_eq_iff_bot_eq_top hmono u t)

/-- For a monotone update on a partial order with `⊥` and `⊤`, the forward coalescence time is at
most `t` exactly when the extreme trajectories `G_t ⊥` and `G_t ⊤` agree. -/
theorem forwardCoalescenceTime_le_iff_bot_eq_top
    (hmono : ∀ v : ξ, Monotone fun x => f x v) (u : ℕ → ξ) (t : ℕ) :
    forwardCoalescenceTime f u ≤ t ↔ forwardMap f u t ⊥ = forwardMap f u t ⊤ :=
  forwardCoalescenceTime_le_iff.trans (forall_forwardMap_eq_iff_bot_eq_top hmono u t)

/-- Under monotone updates the backward coalescence time exceeds `t` exactly when the
two extreme trajectories still differ at `t`. -/
theorem lt_backwardCoalescenceTime_iff_bot_ne_top (hmono : ∀ a : ξ, Monotone fun x => f x a)
    (u : ℕ → ξ) (t : ℕ) :
    (t : ℕ∞) < backwardCoalescenceTime f u ↔ backwardMap f u t ⊥ ≠ backwardMap f u t ⊤ := by
  rw [← not_le, backwardCoalescenceTime_le_iff_bot_eq_top hmono]

/-- Under monotone updates the forward coalescence time exceeds `t` exactly when the
two extreme trajectories still differ at `t`. -/
theorem lt_forwardCoalescenceTime_iff_bot_ne_top (hmono : ∀ a : ξ, Monotone fun x => f x a)
    (u : ℕ → ξ) (t : ℕ) :
    (t : ℕ∞) < forwardCoalescenceTime f u ↔ forwardMap f u t ⊥ ≠ forwardMap f u t ⊤ := by
  rw [← not_le, forwardCoalescenceTime_le_iff_bot_eq_top hmono]

end Deterministic

/-! ### Disagreement of ordered trajectories -/

section Law

variable [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S] [PartialOrder S]
  [OrderBot S] [OrderTop S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ} {κ : Kernel S S}

omit [Finite S] [OrderBot S] [OrderTop S] in
/-- For a monotone random mapping representation on a countable partial order with measurable
singletons and heights bounded by `ℓ`, driven by independent noise with a common law, the
probability that the backward trajectories from `a ≤ b` differ at time `t` is at most `ℓ`
times half the `tvDist` between the two time-`t` laws. -/
theorem measureReal_backwardMap_ne_le_mul_tvDist_div_two_of_le [Countable S]
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    {a b : S} (hab : a ≤ b) {ℓ : ℕ} (hℓ : ∀ x : S, Order.height x ≤ ℓ) (t : ℕ) :
    P.real {ω | backwardMap f (fun i => U i ω) t a ≠ backwardMap f (fun i => U i ω) t b} ≤
      ℓ * (tvDist ((κ ^ t) a) ((κ ^ t) b) / 2) := by
  have := hindep.isProbabilityMeasure
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hev (x : S) : AEMeasurable (fun ω => backwardMap f (fun i => U i ω) t x) P :=
    ((measurable_pi_apply x).comp (measurable_backwardMap hf t)).comp_aemeasurable hU
  have hγ := isCoupling_map_prodMk_of_aemeasurable (hev a) (hev b) rfl rfl
  have hle : ∀ᵐ z ∂P.map fun ω => (backwardMap f (fun i => U i ω) t a,
      backwardMap f (fun i => U i ω) t b), z.1 ≤ z.2 :=
    (ae_map_iff ((hev a).prodMk (hev b)) (Set.to_countable _).measurableSet).mpr
      (ae_of_all _ fun _ => monotone_backwardMap hmono _ t hab)
  have hne : MeasurableSet {z : S × S | z.1 ≠ z.2} :=
    measurableSet_ne_fun measurable_fst measurable_snd
  rw [← map_backwardMap_apply hf hindep hlaw hrep t a,
    ← map_backwardMap_apply hf hindep hlaw hrep t b]
  simpa only [Set.preimage_ofPred_eq] using
    (map_measureReal_apply_of_aemeasurable ((hev a).prodMk (hev b)) hne).symm.le.trans
      (hγ.measureReal_ne_le_mul_tvDist_div_two_of_ae_le hle hℓ)

/-- **Propp and Wilson's bound for monotone updates.** For a monotone random mapping
representation `f` of `κ` on a finite partial order with a least and a greatest element, driven by
independent noise with a common law, the backward compositions of `t` maps started at `⊥` and at
`⊤` differ with probability at most `ℓ · D(t)`, where `ℓ` is the height of `⊤` and
`D(t) = κ.tvBetweenStarts t`. -/
theorem measureReal_backwardMap_bot_ne_top_le_height_mul
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (t : ℕ) :
    P.real {ω | backwardMap f (fun i => U i ω) t ⊥ ≠ backwardMap f (fun i => U i ω) t ⊤} ≤
      (Order.height (⊤ : S)).toNat * κ.tvBetweenStarts t := by
  have : Fintype S := Fintype.ofFinite S
  have htop := (Order.height_lt_card (⊤ : S)).ne_top
  refine (measureReal_backwardMap_ne_le_mul_tvDist_div_two_of_le hmono hf hindep hlaw hrep
    (bot_le : (⊥ : S) ≤ ⊤) (ℓ := (Order.height (⊤ : S)).toNat) ?_ t).trans ?_
  · intro x
    rw [ENat.natCast_toNat htop]
    exact Order.height_mono le_top
  · gcongr
    exact κ.tvDist_pow_apply_div_two_le_tvBetweenStarts ⊥ ⊤

/-- **A geometric bound past the mixing time.** For a monotone random mapping representation `f`
of `κ` on a finite partial order with a least and a greatest element, driven by independent noise
with a common law, and a finite reference measure `π`, if the mixing time `t_mix(ε)` is at most
`t`, then the backward compositions of `j t` maps started at `⊥` and at `⊤` differ with
probability at most `ℓ (2 ε) ^ j`, where `ℓ` is the height of `⊤`. When `ε < 1 / 2` this bound
decays geometrically in `j`. -/
theorem measureReal_backwardMap_bot_ne_top_le_height_mul_pow
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (π : Measure S) [IsFiniteMeasure π] {ε : ℝ} {t : ℕ} (ht : κ.mixingTime π ε ≤ t) (j : ℕ) :
    P.real {ω | backwardMap f (fun i => U i ω) (j * t) ⊥ ≠
        backwardMap f (fun i => U i ω) (j * t) ⊤} ≤
      (Order.height (⊤ : S)).toNat * (2 * ε) ^ j := by
  have : IsProbabilityMeasure ρ :=
    (hlaw 0).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  have : IsMarkovKernel κ := ⟨fun y => by rw [← hrep y]; infer_instance⟩
  refine (measureReal_backwardMap_bot_ne_top_le_height_mul hmono hf hindep hlaw hrep _).trans ?_
  gcongr
  exact Kernel.tvBetweenStarts_mul_le_two_mul_pow ht j

/-- **Propp and Wilson's tail bound.** For a monotone random mapping representation on a
finite bounded order with measurable singletons, driven by independent noise with a common law,
`P(T > t) ≤ ℓ · D(t)`, where `ℓ` counts strict steps in a longest chain and `D(t)` is the
worst-case total variation distance between starts. -/
theorem measureReal_lt_backwardCoalescenceTime_le_height_mul
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (t : ℕ) :
    P.real {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      (Order.height (⊤ : S)).toNat * κ.tvBetweenStarts t := by
  simp only [lt_backwardCoalescenceTime_iff_bot_ne_top hmono]
  exact measureReal_backwardMap_bot_ne_top_le_height_mul hmono hf hindep hlaw hrep t

/-- For a monotone random mapping representation on a finite bounded order with measurable
singletons, driven by independent noise with a common law, if `t` is at least the mixing time
at accuracy `ε` relative to a finite measure, then `P(T > j t) ≤ ℓ (2 ε)^j`, with `ℓ` the
height of the greatest state. -/
theorem measureReal_lt_backwardCoalescenceTime_mul_le
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (π : Measure S) [IsFiniteMeasure π] {ε : ℝ} {t : ℕ} (ht : κ.mixingTime π ε ≤ t) (j : ℕ) :
    P.real {ω | ((j * t : ℕ) : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      (Order.height (⊤ : S)).toNat * (2 * ε) ^ j := by
  simp only [lt_backwardCoalescenceTime_iff_bot_ne_top hmono]
  exact measureReal_backwardMap_bot_ne_top_le_height_mul_pow hmono hf hindep hlaw hrep π ht j

omit [Finite S] [OrderTop S] in
/-- For a monotone random mapping representation on a finite partial order with a least
element and measurable singletons, driven by independent noise with a common law, the
backward tail is at most the squared number of states times the worst row distance. No greatest
element is assumed. When one exists, `measureReal_lt_backwardCoalescenceTime_le_height_mul`
gives a sharper bound. -/
theorem measureReal_lt_backwardCoalescenceTime_le_card_sq_mul [Fintype S]
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x)
    (t : ℕ) :
    P.real {ω | (t : ℕ∞) < backwardCoalescenceTime f (fun i => U i ω)} ≤
      (Fintype.card S : ℝ) ^ 2 * κ.tvBetweenStarts t := by
  have := hindep.isProbabilityMeasure
  rw [sq, mul_assoc]
  let F (ω : Ω) := backwardMap f (fun i => U i ω) t
  refine le_trans ?_ (P.measureReal_iUnion_fintype_le_card_mul
    (E := fun x => {ω | F ω ⊥ ≠ F ω x}) fun x => ?_)
  · refine measureReal_mono ?_
    intro ω hω
    rw [Set.mem_ofPred_eq, ← not_le, backwardCoalescenceTime_le_iff, ← isConst_iff] at hω
    obtain ⟨x, hx⟩ := exists_apply_ne_of_not_isConst hω (F ω ⊥)
    exact Set.mem_iUnion.mpr ⟨x, hx.symm⟩
  · refine (measureReal_backwardMap_ne_le_mul_tvDist_div_two_of_le hmono hf hindep hlaw hrep
      (bot_le : ⊥ ≤ x) (fun y => (Order.height_lt_card y).le) t).trans ?_
    gcongr
    exact κ.tvDist_pow_apply_div_two_le_tvBetweenStarts ⊥ x

open Filter Topology

omit [OrderTop S] in
/-- **Almost sure coalescence and mixing.** For a monotone random mapping representation on a
finite partial order with a least element and measurable singletons, driven by independent noise
with a common law, the backward coalescence time is almost surely finite if and only if the
worst-case total variation distance between starts tends to zero. -/
theorem ae_backwardCoalescenceTime_lt_top_iff_tendsto_tvBetweenStarts
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x) :
    (∀ᵐ ω ∂P, backwardCoalescenceTime f (fun i => U i ω) < ⊤) ↔
      Tendsto κ.tvBetweenStarts atTop (𝓝 0) := by
  have := hindep.isProbabilityMeasure
  have hT := (measurable_backwardCoalescenceTime hf).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable)
  rw [P.ae_lt_top_iff_tendsto_measureReal_natCast_lt (fun t => by
    simpa only [Set.Ioi, Set.preimage_ofPred_eq, comp_def] using
      hT.nullMeasurable (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (t : ℕ∞))))
    ⟨0, measure_ne_top _ _⟩]
  constructor
  · exact squeeze_zero (fun _ => Kernel.tvBetweenStarts_nonneg)
      (tvBetweenStarts_le_measureReal_lt_backwardCoalescenceTime hf hindep hlaw hrep)
  · intro h
    have : Fintype S := Fintype.ofFinite S
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (measureReal_lt_backwardCoalescenceTime_le_card_sq_mul hmono hf hindep hlaw hrep) ?_
    simpa only [mul_zero] using h.const_mul ((Fintype.card S : ℝ) ^ 2)

end Law

end TauCeti.Probability
