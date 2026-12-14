/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Order.KrullDimension
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Composition
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Order.Monotone.Basic

/-!
# Monotone updates: the extreme trajectories of coupling from the past

Let `S` carry a partial order with a least element `⊥` and a greatest element `⊤`, and let the
update `f : S → ξ → S` be monotone in the state for every noise value. Then every backward
composition `F_t = backwardMap f u t` and every forward composition `G_t = forwardMap f u t` is
monotone, so `F_t ⊥ ≤ F_t x ≤ F_t ⊤` for every state `x`. Consequently `F_t` is constant exactly
when the two *extreme trajectories* `F_t ⊥` and `F_t ⊤` agree, and likewise for `G_t`: to decide
whether the random maps have coalesced it is enough to follow the trajectories started at `⊥` and
at `⊤`.

When moreover `S` is finite and `f` is a random mapping representation of a kernel `κ` driven by
independent noise with a common law, the pair `(F_t ⊥, F_t ⊤)` is a coupling of the rows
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
reference measure, this gives `P(F_{j t} ⊥ ≠ F_{j t} ⊤) ≤ ℓ (2 ε) ^ j` once `t` is at least the
mixing time `t_mix(ε)`.

## Main statements

* `TauCeti.Probability.monotone_backwardMap`, `TauCeti.Probability.monotone_forwardMap`: for a
  monotone update, the compositions are monotone.
* `TauCeti.Probability.forall_backwardMap_eq_iff_bot_eq_top`,
  `TauCeti.Probability.forall_forwardMap_eq_iff_bot_eq_top`: for a monotone update, a composition
  is constant exactly when it agrees at `⊥` and `⊤`.
* `TauCeti.Probability.measureReal_backwardMap_bot_ne_top_le_height_mul`: for a monotone random
  mapping representation on a finite order, `P(F_t ⊥ ≠ F_t ⊤) ≤ ℓ · D(t)`.
* `TauCeti.Probability.measureReal_backwardMap_bot_ne_top_le_height_mul_pow`: if moreover
  `t_mix(ε) ≤ t` for a finite reference measure, then `P(F_{j t} ⊥ ≠ F_{j t} ⊤) ≤ ℓ (2 ε) ^ j`.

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
    intro x y hxy
    rw [backwardMap_succ, backwardMap_succ]
    exact ih (hmono (u t) hxy)

/-- For an update that is monotone in the state for every noise value, the forward composition
`G_t` is monotone. -/
theorem monotone_forwardMap [Preorder S] (hmono : ∀ a : ξ, Monotone fun x => f x a) (u : ℕ → ξ)
    (t : ℕ) : Monotone (forwardMap f u t) := by
  induction t with
  | zero =>
    rw [forwardMap_zero]
    exact monotone_id
  | succ t ih =>
    intro x y hxy
    rw [forwardMap_succ, forwardMap_succ]
    exact hmono (u t) (ih hxy)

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

end Deterministic

/-! ### The probability that the extreme trajectories differ -/

section Law

variable [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S] [PartialOrder S]
  [OrderBot S] [OrderTop S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ} {κ : Kernel S S}

/-- **Propp and Wilson's bound for monotone updates.** For a monotone random mapping
representation `f` of `κ` on a finite partial order with a least and a greatest element, driven by
independent noise with a common law, the backward compositions of `t` maps started at `⊥` and at
`⊤` differ with probability at most `ℓ · D(t)`, where `ℓ` is the height of `⊤` and
`D(t) = κ.tvBetweenStarts t`. -/
theorem measureReal_backwardMap_bot_ne_top_le_height_mul (hf : Measurable (uncurry f))
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x) (t : ℕ) :
    P.real {ω | backwardMap f (fun i => U i ω) t ⊥ ≠ backwardMap f (fun i => U i ω) t ⊤} ≤
      (Order.height (⊤ : S)).toNat * κ.tvBetweenStarts t := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsMarkovKernel κ := ⟨fun y => by rw [← hrep y]; infer_instance⟩
  have : Fintype S := Fintype.ofFinite S
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hev (x : S) : AEMeasurable (fun ω => backwardMap f (fun i => U i ω) t x) P :=
    ((measurable_pi_apply x).comp (measurable_backwardMap hf t)).comp_aemeasurable hU
  -- The two extreme trajectories form a coupling of the rows of `κ ^ t` at `⊥` and `⊤`.
  have hγ := isCoupling_map_prodMk_of_aemeasurable (hev ⊥) (hev ⊤)
    (map_backwardMap_apply hf hindep hlaw hrep t ⊥) (map_backwardMap_apply hf hindep hlaw hrep t ⊤)
  -- On a finite order every height is at most that of `⊤`, which is finite.
  have htop : Order.height (⊤ : S) ≠ ⊤ :=
    ((Order.height_le fun p _ => by exact_mod_cast p.length_lt_card.le).trans_lt
      (ENat.natCast_lt_top (Fintype.card S))).ne
  have hℓ (x : S) : Order.height x ≤ (Order.height (⊤ : S)).toNat := by
    rw [ENat.natCast_toNat htop]
    exact Order.height_mono le_top
  have hle : ∀ᵐ z ∂P.map fun ω => (backwardMap f (fun i => U i ω) t ⊥,
      backwardMap f (fun i => U i ω) t ⊤), z.1 ≤ z.2 :=
    (ae_map_iff ((hev ⊥).prodMk (hev ⊤)) (Set.to_countable _).measurableSet).mpr
      (ae_of_all _ fun _ => monotone_backwardMap hmono _ t bot_le)
  have hne : MeasurableSet {z : S × S | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  calc P.real {ω | backwardMap f (fun i => U i ω) t ⊥ ≠ backwardMap f (fun i => U i ω) t ⊤}
      = (P.map fun ω => (backwardMap f (fun i => U i ω) t ⊥,
          backwardMap f (fun i => U i ω) t ⊤)).real {z | z.1 ≠ z.2} :=
        (map_measureReal_apply_of_aemeasurable ((hev ⊥).prodMk (hev ⊤)) hne).symm
    _ ≤ (Order.height (⊤ : S)).toNat * (tvDist ((κ ^ t) ⊥) ((κ ^ t) ⊤) / 2) :=
        hγ.measureReal_ne_le_mul_tvDist_div_two_of_ae_le hle hℓ
    _ ≤ (Order.height (⊤ : S)).toNat * κ.tvBetweenStarts t := by
        gcongr
        exact κ.tvDist_pow_apply_div_two_le_tvBetweenStarts ⊥ ⊤

/-- **Geometric decay past the mixing time.** For a monotone random mapping representation `f` of
`κ` on a finite partial order with a least and a greatest element, driven by independent noise with
a common law, and a finite reference measure `π`, if the mixing time `t_mix(ε)` is at most `t`,
then the backward compositions of `j t` maps started at `⊥` and at `⊤` differ with probability at
most `ℓ (2 ε) ^ j`, where `ℓ` is the height of `⊤`. -/
theorem measureReal_backwardMap_bot_ne_top_le_height_mul_pow (hf : Measurable (uncurry f))
    (hmono : ∀ a : ξ, Monotone fun x => f x a) (hindep : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) ρ P) (hrep : ∀ x, ρ.map (f x) = κ x) (π : Measure S)
    [IsFiniteMeasure π] {ε : ℝ} {t : ℕ} (ht : κ.mixingTime π ε ≤ t) (j : ℕ) :
    P.real {ω | backwardMap f (fun i => U i ω) (j * t) ⊥ ≠
        backwardMap f (fun i => U i ω) (j * t) ⊤} ≤
      (Order.height (⊤ : S)).toNat * (2 * ε) ^ j := by
  have : IsProbabilityMeasure ρ :=
    (hlaw 0).isProbabilityMeasure_iff.mp hindep.isProbabilityMeasure
  have : IsMarkovKernel κ := ⟨fun y => by rw [← hrep y]; infer_instance⟩
  refine (measureReal_backwardMap_bot_ne_top_le_height_mul hf hmono hindep hlaw hrep _).trans ?_
  gcongr
  calc κ.tvBetweenStarts (j * t) ≤ κ.tvBetweenStarts t ^ j := Kernel.tvBetweenStarts_mul_le j
    _ ≤ (2 * ε) ^ j := by
      gcongr
      · exact Kernel.tvBetweenStarts_nonneg
      · exact Kernel.tvBetweenStarts_le_two_mul_tvToStationary.trans
          (by gcongr; exact Kernel.mixingTime_le_iff.mp ht)

end Law

end TauCeti.Probability
