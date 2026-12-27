/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.Simulation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Backward and forward compositions of random maps

A map `f : S → ξ → S` and a noise sequence `u : ℕ → ξ` give the maps `f (·) (u k) : S → S`.
This file composes the first `t` of them in the two possible orders.

* `TauCeti.Probability.backwardMap f u t` is
  `F_t = f (·) (u 0) ∘ f (·) (u 1) ∘ ⋯ ∘ f (·) (u (t - 1))`: the map `f (·) (u (t - 1))`, built
  from the oldest noise, acts first. This is the composition used by coupling from the past,
  where `u k` drives the step from time `-(k + 1)` to time `-k`.
* `TauCeti.Probability.forwardMap f u t` is
  `G_t = f (·) (u (t - 1)) ∘ ⋯ ∘ f (·) (u 0)`: the map `f (·) (u 0)` acts first. For each start
  `x`, `t ↦ G_t x` is the chain started at `x` and driven by `u`, so the family of these chains
  over all starting states, all driven by the same noise, is the grand coupling of the chains.

The two compositions differ in general, but `F_t` is `G_t` for the reversed noise
`u (t - 1), …, u 0`. When `f` is jointly measurable and the noise is a sequence of independent
random variables with a common law, reversing the first `t` coordinates does not change the law of
the sequence, so `F_t` and `G_t` have the same law as random self-maps of `S`. If moreover `f` is a
random mapping representation of a kernel `κ`, that is, a jointly measurable update satisfying
`ρ.map (f x) = κ x` for the noise law `ρ`, then both `F_t x` and `G_t x` have law `(κ ^ t) x`.

## Main definitions

* `TauCeti.Probability.backwardMap`: the backward composition `F_t`.
* `TauCeti.Probability.forwardMap`: the forward composition `G_t`.

## Main statements

* `TauCeti.Probability.backwardMap_add`, `TauCeti.Probability.forwardMap_add`: the compositions
  of `s + t` maps split into the compositions of the first `s` maps and of the next `t` maps.
* `TauCeti.Probability.backwardMap_apply_eq_of_le`: a constant backward composition stays
  constant, with the same value, when more maps act first.
* `TauCeti.Probability.forwardMap_apply_eq_of_le`: a constant forward composition stays
  constant when more maps act after it.
* `TauCeti.Probability.backwardMap_eq_forwardMap`: `F_t` is the forward composition of the
  reversed noise.
* `TauCeti.Probability.injective_backwardMap`, `TauCeti.Probability.injective_forwardMap`:
  if each update is injective in the state, both compositions are injective at every time.
* `TauCeti.Probability.randomizedChain_const_eq_forwardMap`: the chain started at `x` and driven
  by a noise sequence is the forward composition of the noise shifted by one place, applied to
  `x`.
* `TauCeti.Probability.measurable_backwardMap`, `TauCeti.Probability.measurable_forwardMap`: for
  a jointly measurable `f`, the compositions depend measurably on the noise.
* `TauCeti.Probability.map_backwardMap_eq_map_forwardMap`: for independent identically
  distributed noise and a jointly measurable update, `F_t` and `G_t` have the same law.
* `TauCeti.Probability.map_forwardMap_apply`, `TauCeti.Probability.map_backwardMap_apply`: for a
  jointly measurable random mapping representation of `κ`, `G_t x` and `F_t x` have law
  `(κ ^ t) x`.

## References

* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223–252.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, §5.4 (the grand coupling) and §25.3
  (the backward composition).
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace TauCeti.Probability

variable {S ξ Ω : Type*}

/-! ### The two compositions -/

/-- The **backward composition** `F_t = f (·) (u 0) ∘ f (·) (u 1) ∘ ⋯ ∘ f (·) (u (t - 1))` of the
random maps `f (·) (u k)`. The map `f (·) (u (t - 1))`, built from the oldest noise, acts first. -/
def backwardMap (f : S → ξ → S) (u : ℕ → ξ) : ℕ → S → S
  | 0 => id
  | t + 1 => fun x => backwardMap f u t (f x (u t))

/-- The **forward composition** `G_t = f (·) (u (t - 1)) ∘ ⋯ ∘ f (·) (u 0)` of the random maps
`f (·) (u k)`. Applied to all starting states at once, it is the grand coupling of the chains
driven by the same noise. -/
def forwardMap (f : S → ξ → S) (u : ℕ → ξ) : ℕ → S → S
  | 0 => id
  | t + 1 => fun x => f (forwardMap f u t x) (u t)

section Deterministic

variable (f : S → ξ → S) (u : ℕ → ξ)

/-- The backward composition of no maps is the identity. -/
@[simp]
theorem backwardMap_zero : backwardMap f u 0 = id := (rfl)

/-- The backward composition of `t + 1` maps applies `f (·) (u t)`, built from the oldest noise,
first. -/
@[simp]
theorem backwardMap_succ (t : ℕ) (x : S) :
    backwardMap f u (t + 1) x = backwardMap f u t (f x (u t)) := (rfl)

/-- The forward composition of no maps is the identity. -/
@[simp]
theorem forwardMap_zero : forwardMap f u 0 = id := (rfl)

/-- The forward composition of `t + 1` maps applies `f (·) (u t)` last. -/
@[simp]
theorem forwardMap_succ (t : ℕ) (x : S) :
    forwardMap f u (t + 1) x = f (forwardMap f u t x) (u t) := (rfl)

/-- The backward composition of one map is `f (·) (u 0)`. -/
theorem backwardMap_one (x : S) : backwardMap f u 1 x = f x (u 0) := (rfl)

/-- The forward composition of one map is `f (·) (u 0)`. -/
theorem forwardMap_one (x : S) : forwardMap f u 1 x = f x (u 0) := (rfl)

/-- **Composition law for the backward composition**: `F_{s + t}` is `F_s` applied after the
backward composition of `t` maps built from the shifted noise `k ↦ u (s + k)`. -/
theorem backwardMap_add (s t : ℕ) :
    backwardMap f u (s + t) = backwardMap f u s ∘ backwardMap f (fun k => u (s + k)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [← add_assoc, backwardMap_succ, ih]
    simp only [comp_apply, backwardMap_succ]

/-- **Composition law for the forward composition**: `G_{s + t}` is the forward composition of
`t` maps built from the shifted noise `k ↦ u (s + k)`, applied after `G_s`. -/
theorem forwardMap_add (s t : ℕ) :
    forwardMap f u (s + t) = forwardMap f (fun k => u (s + k)) t ∘ forwardMap f u s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [← add_assoc, forwardMap_succ, ih]
    simp only [comp_apply, forwardMap_succ]

variable {f u} in
/-- Once the backward composition `F_t` is constant, every `F_s` with `t ≤ s` is constant with
the same value: the maps of the times after `t` act first. -/
theorem backwardMap_apply_eq_of_le {s t : ℕ}
    (h : ∀ x y, backwardMap f u t x = backwardMap f u t y) (hts : t ≤ s) (x y : S) :
    backwardMap f u s x = backwardMap f u t y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
  rw [backwardMap_add, comp_apply]
  exact h _ _

variable {f u} in
/-- Once the forward composition `G_t` is constant, every `G_s` with `t ≤ s` is constant. Its
value can change, since the maps of the times after `t` act last. -/
theorem forwardMap_apply_eq_of_le {s t : ℕ}
    (h : ∀ x y, forwardMap f u t x = forwardMap f u t y) (hts : t ≤ s) (x y : S) :
    forwardMap f u s x = forwardMap f u s y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
  rw [forwardMap_add, comp_apply, comp_apply, h x y]

/-- The backward composition of `t + 1` maps applies `f (·) (u 0)` last, after the backward
composition of the noise shifted by one place. -/
theorem backwardMap_succ' (t : ℕ) (x : S) :
    backwardMap f u (t + 1) x = f (backwardMap f (fun k => u (k + 1)) t x) (u 0) := by
  rw [add_comm, backwardMap_add]
  simp only [comp_apply, add_comm 1, backwardMap_one]

/-- The forward composition of `t + 1` maps applies `f (·) (u 0)` first, before the forward
composition of the noise shifted by one place. -/
theorem forwardMap_succ' (t : ℕ) (x : S) :
    forwardMap f u (t + 1) x = forwardMap f (fun k => u (k + 1)) t (f x (u 0)) := by
  rw [add_comm, forwardMap_add]
  simp only [comp_apply, add_comm 1, forwardMap_one]

variable {f} in
/-- The backward composition of `t` maps depends only on the noise coordinates `u 0`, …,
`u (t - 1)`. -/
theorem backwardMap_congr {u v : ℕ → ξ} {t : ℕ} (h : ∀ k < t, u k = v k) :
    backwardMap f u t = backwardMap f v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [backwardMap_succ, backwardMap_succ, h t t.lt_succ_self,
      ih fun k hk => h k (hk.trans t.lt_succ_self)]

variable {f} in
/-- The forward composition of `t` maps depends only on the noise coordinates `u 0`, …,
`u (t - 1)`. -/
theorem forwardMap_congr {u v : ℕ → ξ} {t : ℕ} (h : ∀ k < t, u k = v k) :
    forwardMap f u t = forwardMap f v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [forwardMap_succ, forwardMap_succ, h t t.lt_succ_self,
      ih fun k hk => h k (hk.trans t.lt_succ_self)]

/-- **The backward composition is the forward composition of the reversed noise**: `F_t` is the
forward composition of `u (t - 1), …, u 0`. -/
theorem backwardMap_eq_forwardMap (t : ℕ) :
    backwardMap f u t = forwardMap f (fun k => u (t - 1 - k)) t := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [backwardMap_succ', ih, forwardMap_succ, Nat.add_sub_cancel, Nat.sub_self]
    congr 1
    refine congrFun (forwardMap_congr fun k hk => ?_) x
    congr 1
    omega

/-- **The forward composition is the backward composition of the reversed noise**: `G_t` is the
backward composition of `u (t - 1), …, u 0`. -/
theorem forwardMap_eq_backwardMap (t : ℕ) :
    forwardMap f u t = backwardMap f (fun k => u (t - 1 - k)) t := by
  rw [backwardMap_eq_forwardMap]
  exact forwardMap_congr fun k hk => by
    congr 1
    omega

variable {f} in
/-- Backward compositions of injective updates are injective. -/
theorem injective_backwardMap (hf : ∀ a : ξ, Injective fun x => f x a) (u : ℕ → ξ)
    (t : ℕ) : Injective (backwardMap f u t) := by
  induction t with
  | zero =>
    rw [backwardMap_zero]
    exact injective_id
  | succ t ih =>
    simpa only [comp_def, funext (backwardMap_succ f u t)] using ih.comp (hf (u t))

variable {f} in
/-- Forward compositions of injective updates are injective. -/
theorem injective_forwardMap (hf : ∀ a : ξ, Injective fun x => f x a) (u : ℕ → ξ)
    (t : ℕ) : Injective (forwardMap f u t) := by
  rw [forwardMap_eq_backwardMap]
  exact injective_backwardMap hf _ t

/-- **The forward compositions are the grand coupling**: the chain started at `x` and driven by
`w` is the forward composition of the noise shifted by one place, applied to `x`. The coordinate
`w 0`, which `randomizedChain` uses only to sample its initial state, plays no role. -/
theorem randomizedChain_const_eq_forwardMap (x : S) (w : ℕ → ξ) (t : ℕ) :
    randomizedChain (fun _ => x) f w t = forwardMap f (fun k => w (k + 1)) t x := by
  induction t with
  | zero => simp
  | succ t ih => rw [randomizedChain_succ, ih, forwardMap_succ]

end Deterministic

/-! ### Measurability in the noise -/

section Measurable

variable [MeasurableSpace S] [MeasurableSpace ξ] {f : S → ξ → S}

/-- For a jointly measurable update, the forward composition of `t` maps depends measurably on the
noise, as a random element of `S → S` with the product σ-algebra. -/
@[fun_prop]
theorem measurable_forwardMap (hf : Measurable (uncurry f)) (t : ℕ) :
    Measurable fun u : ℕ → ξ => forwardMap f u t := by
  refine measurable_pi_iff.mpr fun x => ?_
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact hf.comp (ih.prodMk (measurable_pi_apply t))

/-- For a jointly measurable update, the backward composition of `t` maps depends measurably on
the noise, as a random element of `S → S` with the product σ-algebra. -/
@[fun_prop]
theorem measurable_backwardMap (hf : Measurable (uncurry f)) (t : ℕ) :
    Measurable fun u : ℕ → ξ => backwardMap f u t := by
  simp_rw [backwardMap_eq_forwardMap]
  exact (measurable_forwardMap hf t).comp (measurable_pi_iff.mpr fun k => measurable_pi_apply _)

end Measurable

/-! ### Laws of the compositions -/

section Law

variable [MeasurableSpace S] [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {U : ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- **The backward and forward compositions have the same law**: for independent noise with a
common law and a jointly measurable update, the random maps `F_t` and `G_t` have the same law as
random elements of `S → S`. -/
theorem map_backwardMap_eq_map_forwardMap (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P)
    (t : ℕ) :
    P.map (fun ω => backwardMap f (fun i => U i ω) t) =
      P.map (fun ω => forwardMap f (fun i => U i ω) t) := by
  let σ : Equiv.Perm ℕ := Fin.revPerm.viaFintypeEmbedding (Fin.valEmbedding (n := t))
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  -- `F_t` is `G_t` evaluated at the reindexed noise, which has the same law as the noise.
  have hback : (fun ω => backwardMap f (fun i => U i ω) t) =
      (fun u => forwardMap f u t) ∘ fun ω k => U (σ k) ω := by
    funext ω
    rw [comp_apply, backwardMap_eq_forwardMap]
    exact forwardMap_congr fun k hk => by
      have hσ : σ k = t - 1 - k := by
        simpa only [Fin.valEmbedding_apply, Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub,
          Nat.add_comm] using Equiv.Perm.viaFintypeEmbedding_apply_image
            (e := Fin.revPerm) (Fin.valEmbedding (n := t)) ⟨k, hk⟩
      exact congrArg (fun k => U k ω) hσ.symm
  have hnoise : IdentDistrib (fun ω k => U (σ k) ω) (fun ω k => U k ω) P P :=
    ⟨(measurable_pi_iff.mpr fun k => measurable_pi_apply (σ k)).comp_aemeasurable hU,
      hU, hindep.map_fun_comp_eq_map_fun hU hlaw σ.injective⟩
  rw [hback]
  exact (hnoise.comp (measurable_forwardMap hf t)).map_eq

/-- **The one-point laws of the grand coupling**: for a random mapping representation of `κ`
driven by independent noise with a common law, the forward composition of `t` maps sends `x` to a
random state of law `(κ ^ t) x`. -/
theorem map_forwardMap_apply (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) {κ : Kernel S S}
    (hrep : ∀ x, ρ.map (f x) = κ x) (t : ℕ) (x : S) :
    P.map (fun ω => forwardMap f (fun i => U i ω) t x) = (κ ^ t) x := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have : IsMarkovKernel κ := ⟨fun y => by rw [← hrep y]; infer_instance⟩
  have hev : Measurable fun u : ℕ → ξ => forwardMap f u t x :=
    (measurable_pi_apply x).comp (measurable_forwardMap hf t)
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  -- Shifting the noise by one place does not change its law.
  have hnoise : IdentDistrib (fun ω i => U i ω) (fun ω i => U (i + 1) ω) P P :=
    ⟨hU, (measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1)).comp_aemeasurable hU,
      (hindep.map_fun_comp_eq_map_fun hU hlaw (add_left_injective 1)).symm⟩
  -- Construct the chain on the canonical noise space, then transfer its law to `U`.
  have hchain := hasLaw_randomizedChain measurable_const hf (fun i => measurable_pi_apply i)
    (iIndepFun_eval_infinitePi (fun _ : ℕ => ρ))
    (fun i => ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ _⟩)
    (Measure.dirac x) κ (by rw [Measure.map_const, measure_univ, one_smul]) hrep
  have hchainU := HasLaw.comp_of_hasLaw_comp
    (measurable_randomizedChain measurable_const hf).aemeasurable
    HasLaw.id (hindep.hasLaw_infinitePi hlaw hU) hchain
  have heval := (hasLaw_map (measurable_pi_apply t).aemeasurable).fun_comp hchainU
  exact (hnoise.comp hev).map_eq.trans (by
    simpa only [comp_def, randomizedChain_const_eq_forwardMap, Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (κ ^ t).measurable] using heval.map_eq)

/-- **Propp and Wilson's one-point law**: for a random mapping representation of `κ` driven by
independent noise with a common law, the backward composition of `t` maps sends `x` to a random
state of law `(κ ^ t) x`. -/
theorem map_backwardMap_apply (hf : Measurable (uncurry f))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) {κ : Kernel S S}
    (hrep : ∀ x, ρ.map (f x) = κ x) (t : ℕ) (x : S) :
    P.map (fun ω => backwardMap f (fun i => U i ω) t x) = (κ ^ t) x := by
  have hU := aemeasurable_pi_iff.mpr fun i => (hlaw i).aemeasurable
  have hmaps : IdentDistrib (fun ω => backwardMap f (fun i => U i ω) t)
      (fun ω => forwardMap f (fun i => U i ω) t) P P :=
    ⟨(measurable_backwardMap hf t).comp_aemeasurable hU,
      (measurable_forwardMap hf t).comp_aemeasurable hU,
      map_backwardMap_eq_map_forwardMap hf hindep hlaw t⟩
  exact (hmaps.comp (measurable_pi_apply x)).map_eq.trans
    (map_forwardMap_apply hf hindep hlaw hrep t x)

open Filter Topology
open scoped ENNReal

/-- For a random mapping representation driven by i.i.d. noise, eventual agreement of the
backward compositions from a fixed state with `Y` gives convergence of bounded nonnegative
test integrals. The stabilization time may depend on the starting state. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_lintegral_pow_of_ae_eventually_eq_backwardMap
    (hindep : iIndepFun U P) (hf : Measurable (uncurry f)) (hlaw : ∀ i, HasLaw (U i) ρ P)
    {κ : Kernel S S} (hrep : ∀ x, ρ.map (f x) = κ x) {x : S} {Y : Ω → S}
    (hY : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, backwardMap f (fun i => U i ω) n x = Y ω)
    {g : S → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0∞} (hC : C ≠ ∞) (hbound : ∀ z, g z ≤ C) :
    Tendsto (fun n : ℕ => ∫⁻ z, g z ∂(κ ^ n) x) atTop (𝓝 (∫⁻ ω, g (Y ω) ∂P)) := by
  have := hindep.isProbabilityMeasure
  let F (n : ℕ) (ω : Ω) := backwardMap f (fun i => U i ω) n x
  have hF (n) : AEMeasurable (F n) P :=
    ((measurable_pi_apply x).comp (measurable_backwardMap hf n)).comp_aemeasurable
      (AEMeasurable.of_eval fun i => (hlaw i).aemeasurable)
  have hconv : Tendsto (fun n => ∫⁻ ω, g (F n ω) ∂P) atTop (𝓝 (∫⁻ ω, g (Y ω) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => C)
      (fun n => hg.comp_aemeasurable (hF n)) (fun n => ae_of_all _ fun _ => hbound _)
      (by simp [hC]) ?_
    exact hY.mono fun _ h => tendsto_const_nhds.congr' (h.mono fun _ he => congrArg g he.symm)
  refine hconv.congr fun n => ?_
  rw [← map_backwardMap_apply hf hindep hlaw hrep n x, lintegral_map' hg.aemeasurable (hF n)]

end Law

end TauCeti.Probability
