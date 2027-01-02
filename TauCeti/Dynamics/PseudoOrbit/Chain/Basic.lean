/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Chains of a map

An `ε`-*chain* of a map `g` of a metric space from `x` to `y` is a finite pseudo-orbit: a sequence
`x = x₀, x₁, …, x_m = y` with `dist (g (x n)) (x (n + 1)) < ε` for `n < m`. The point `y` is *chain
reachable* from `x` if there is an `ε`-chain from `x` to `y` for every `ε > 0`. The relation is
reflexive and transitive. A shadowing lemma turns chains into orbits.

## Main definitions

* `TauCeti.EpsilonChain g ε x y`: there is an `ε`-chain of `g` from `x` to `y`.
* `TauCeti.ChainReachable g x y`: there are `ε`-chains from `x` to `y` for every `ε > 0`.

## Main results

* `TauCeti.epsilonChain_iff_exists_seq`: chains as sequences.
* `TauCeti.chainReachable_iterate`, `TauCeti.chainReachable_iterate_self`: the points of the orbit
  of `x` are chain reachable from `x`, and a periodic point is chain reachable from its iterates.
* `TauCeti.ChainReachable.map`: a uniformly continuous semiconjugacy from `g` to `g'` carries chain
  reachability under `g` to chain reachability under `g'`.
* `TauCeti.ChainReachable.symm_of_dense_periodicPts`: if the periodic points of a continuous map are
  dense and close points are chain reachable from each other, chain reachability is symmetric.
* `TauCeti.ChainReachable.of_iterate`: chain reachability for `g^[k]`, `k > 0`, implies it for `g`.
-/

public section

open Function Relation

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {g : X → X} {g' : Y → Y} {ε : ℝ}
  {x y z : X}

/-! ### Chains of a given precision -/

/-- There is an `ε`-chain of `g` from `x` to `y`: a finite sequence starting at `x` and ending at
`y` in which each point is `ε`-close to the image under `g` of the previous one. The empty chain
joins every point to itself. -/
def EpsilonChain (g : X → X) (ε : ℝ) : X → X → Prop :=
  ReflTransGen fun a b ↦ dist (g a) b < ε

@[refl]
theorem EpsilonChain.refl (g : X → X) (ε : ℝ) (x : X) : EpsilonChain g ε x x := ReflTransGen.refl

@[trans]
theorem EpsilonChain.trans (h₁ : EpsilonChain g ε x y) (h₂ : EpsilonChain g ε y z) :
    EpsilonChain g ε x z := ReflTransGen.trans h₁ h₂

/-- A chain can be extended by one step. -/
theorem EpsilonChain.step (h : EpsilonChain g ε x y) (hz : dist (g y) z < ε) :
    EpsilonChain g ε x z :=
  ReflTransGen.tail h hz

/-- Induction along a chain: a property of `x` that passes along each step of the chains starting at
`x` holds at the end of every such chain. -/
@[elab_as_elim]
theorem EpsilonChain.induction_on {motive : ∀ y, EpsilonChain g ε x y → Prop}
    (h : EpsilonChain g ε x y) (refl : motive x (.refl g ε x))
    (step : ∀ a b (ha : EpsilonChain g ε x a) (hab : dist (g a) b < ε), motive a ha →
      motive b (ha.step hab)) : motive y h :=
  ReflTransGen.rec (motive := motive) refl (fun ha hab ih ↦ step _ _ ha hab ih) h

/-- A semiconjugacy `h` from `g` to `g'` that sends `ε`-close points to `ε'`-close points carries
`ε`-chains of `g` to `ε'`-chains of `g'`. -/
theorem EpsilonChain.map {h : X → Y} {ε' : ℝ} (hh : ∀ a b, dist a b < ε → dist (h a) (h b) < ε')
    (hgh : Semiconj h g g') (hxy : EpsilonChain g ε x y) :
    EpsilonChain g' ε' (h x) (h y) :=
  ReflTransGen.lift h (fun a b hab ↦ by simpa only [hgh.eq] using hh _ _ hab) _ _ hxy

theorem EpsilonChain.mono {ε' : ℝ} (hε : ε ≤ ε') (h : EpsilonChain g ε x y) :
    EpsilonChain g ε' x y :=
  ReflTransGen.mono (fun _ _ hab ↦ hab.trans_le hε) _ _ h

/-- An `ε`-chain from `x` to `y` is a finite pseudo-orbit from `x` to `y`. -/
theorem epsilonChain_iff_exists_seq :
    EpsilonChain g ε x y ↔ ∃ (m : ℕ) (u : ℕ → X), u 0 = x ∧ u m = y ∧
      ∀ n < m, dist (g (u n)) (u (n + 1)) < ε := by
  refine ⟨fun h ↦ ?_, fun ⟨m, u, hu₀, hum, hu⟩ ↦ ?_⟩
  · induction h using EpsilonChain.induction_on with
    | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, by simp⟩
    | step b c _ hbc ih =>
      obtain ⟨m, u, hu₀, hum, hu⟩ := ih
      refine ⟨m + 1, fun n ↦ if n ≤ m then u n else c, by simpa using hu₀, by simp,
        fun n hn ↦ ?_⟩
      rcases (Nat.lt_succ_iff.1 hn).lt_or_eq with hn | rfl
      · simpa [hn.le, Nat.succ_le_iff.2 hn] using hu n hn
      · simpa [hum] using hbc
  · have h (k : ℕ) (hk : k ≤ m) : EpsilonChain g ε x (u k) := by
      induction k with
      | zero => rw [hu₀]
      | succ k ih => exact (ih (by omega)).step (hu k hk)
    exact hum ▸ h m le_rfl

/-- A chain starting at a fixed point of `g` can be delayed: it is a finite pseudo-orbit of every
sufficiently large length. -/
theorem EpsilonChain.exists_seq_of_isFixedPt (hε : 0 < ε) (hx : IsFixedPt g x)
    (h : EpsilonChain g ε x y) :
    ∃ m, ∀ k ≥ m, ∃ u : ℕ → X, u 0 = x ∧ u k = y ∧ ∀ n < k, dist (g (u n)) (u (n + 1)) < ε := by
  obtain ⟨m, u, hu₀, hum, hu⟩ := epsilonChain_iff_exists_seq.1 h
  refine ⟨m, fun k hk ↦ ⟨fun n ↦ u (n - (k - m)), by simpa using hu₀, ?_, fun n hn ↦ ?_⟩⟩
  · simpa [Nat.sub_sub_self hk] using hum
  · rcases lt_or_ge n (k - m) with h | h
    · simp only [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le (Nat.succ_le_iff.2 h), hu₀,
        hx.eq, dist_self, hε]
    · simpa only [Nat.sub_add_comm h] using hu (n - (k - m)) (by omega)

/-! ### Chain reachability -/

/-- The point `y` is chain reachable from `x` under `g`: for every `ε > 0` there is an `ε`-chain of
`g` from `x` to `y`. -/
def ChainReachable (g : X → X) (x y : X) : Prop :=
  ∀ ε > 0, EpsilonChain g ε x y

theorem chainReachable_iff : ChainReachable g x y ↔ ∀ ε > 0, EpsilonChain g ε x y :=
  Iff.rfl

theorem ChainReachable.epsilonChain (h : ChainReachable g x y) (hε : 0 < ε) :
    EpsilonChain g ε x y :=
  h ε hε

@[refl]
theorem ChainReachable.refl (g : X → X) (x : X) : ChainReachable g x x := fun ε _ ↦ .refl g ε x

@[trans]
theorem ChainReachable.trans (h₁ : ChainReachable g x y) (h₂ : ChainReachable g y z) :
    ChainReachable g x z := fun ε hε ↦ (h₁ ε hε).trans (h₂ ε hε)

/-- The points of the orbit of `x` are chain reachable from `x`. -/
theorem chainReachable_iterate (g : X → X) (x : X) (n : ℕ) : ChainReachable g x (g^[n] x) := by
  intro ε hε
  induction n with
  | zero => exact .refl _ _ _
  | succ n ih => exact ih.step (by rwa [iterate_succ_apply', dist_self])

/-- A periodic point is chain reachable from its iterates. -/
theorem chainReachable_iterate_self (hx : x ∈ periodicPts g) (n : ℕ) :
    ChainReachable g (g^[n] x) x := by
  obtain ⟨P, hP, hx⟩ := hx
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_right n hP)
  have h := chainReachable_iterate g (g^[n] x) m
  rwa [← iterate_add_apply, ← hm, (hx.const_mul n).eq] at h

/-- The point before a periodic point in its cycle is chain reachable from it. -/
theorem exists_chainReachable_apply_eq (hx : x ∈ periodicPts g) :
    ∃ a, ChainReachable g x a ∧ g a = x := by
  obtain ⟨P, hP, hx⟩ := hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  exact ⟨g^[m] x, chainReachable_iterate g x m, (iterate_succ_apply' g m x).symm.trans hx⟩

/-- A uniformly continuous semiconjugacy `h` from `g` to `g'` carries chain reachability under `g`
to chain reachability under `g'`. -/
theorem ChainReachable.map {h : X → Y} (hh : UniformContinuous h) (hgh : Semiconj h g g')
    (hxy : ChainReachable g x y) : ChainReachable g' (h x) (h y) := by
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1 hh ε hε
  exact (hxy η hη).map (fun _ _ hab ↦ hηε hab) hgh

/-- If the periodic points of a continuous map `g` are dense and any two points at distance less
than `e` are chain reachable from each other, then chain reachability under `g` is symmetric. -/
theorem ChainReachable.symm_of_dense_periodicPts (hg : Continuous g) (hper : Dense (periodicPts g))
    {e : ℝ} (he : 0 < e) (h : ∀ x y : X, dist x y < e → ChainReachable g x y)
    (hxy : ChainReachable g x y) : ChainReachable g y x := by
  -- go back from `g a` to `a` along the cycle of a periodic point `p` close to `a`, with `g p`
  -- close to `g a`
  have hback (a : X) : ChainReachable g (g a) a := by
    obtain ⟨p, ⟨hpa, hpg⟩, hp⟩ := hper.inter_open_nonempty
      (Metric.ball a e ∩ g ⁻¹' Metric.ball (g a) e)
      (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hg))
      ⟨a, Metric.mem_ball_self he, Metric.mem_ball_self he⟩
    exact (h _ _ (Metric.mem_ball'.1 hpg)).trans ((chainReachable_iterate_self hp 1).trans
      (h _ _ (Metric.mem_ball.1 hpa)))
  have hxy' := hxy.epsilonChain he
  clear hxy
  induction hxy' using EpsilonChain.induction_on with
  | refl => exact .refl _ _
  | step b c _ hbc ih => exact ((h _ _ (by rwa [dist_comm])).trans (hback b)).trans ih

/-- Chain reachability under `g^[k]`, `k > 0`, implies chain reachability under `g`. -/
theorem ChainReachable.of_iterate {k : ℕ} (hk : 0 < k) (h : ChainReachable g^[k] x y) :
    ChainReachable g x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact fun ε hε ↦ ReflTransGen.lift' id (fun a b hab ↦
    (chainReachable_iterate g a k ε hε).step (by rwa [← iterate_succ_apply' g])) _ _ (h ε hε)

end TauCeti
