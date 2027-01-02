/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Congestion
public import TauCeti.GameTheory.CorrelatedEquilibrium.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smooth games and the price of anarchy of affine congestion games

Roughgarden's smoothness framework bounds the price of anarchy of cost games uniformly across pure
Nash equilibria, correlated equilibria, and coarse correlated equilibria. A cost game
`C : N → (∀ i, A i) → R` has social cost `TauCeti.socialCost C a = ∑ i, C i a` and is
`(lam, mu)`-smooth (`TauCeti.IsSmooth C lam mu`) if for all profiles `a` and `o`,
`∑ i, C i (Function.update a i (o i)) ≤ lam * socialCost C o + mu * socialCost C a`.

When `mu < 1`, every pure Nash equilibrium has social cost at most `lam / (1 - mu)` times that of
every profile (`TauCeti.socialCost_le_of_isPureNash_of_isSmooth`), and over `ℝ` with finite
strategy sets every coarse correlated equilibrium of the utility game `-C` with tolerances `ε` has
expected social cost at most `(lam * socialCost C o + ∑ i, ε i) / (1 - mu)`
(`TauCeti.expectedSocialCost_le_of_isSmooth`).

Every atomic congestion game with affine resource costs `α e * k + β e` (`0 ≤ α e`, `0 ≤ β e`) is
`(5 / 3, 1 / 3)`-smooth (`TauCeti.CongestionGame.isSmooth_of_affine`), via the discrete inequality
`y * (x + 1) ≤ (5 / 3) * y ^ 2 + (1 / 3) * x ^ 2` for integers `x, y`
(`TauCeti.natCast_mul_add_one_le`). Consequently, its pure Nash equilibria and coarse correlated
equilibria have social cost at most `5 / 2` times that of every profile
(`TauCeti.CongestionGame.socialCost_le_of_isPureNash_of_affine`,
`TauCeti.CongestionGame.expectedSocialCost_le_of_affine`).

## Main definitions

* `TauCeti.socialCost C a`: the sum `∑ i, C i a` of all players' costs at profile `a`.
* `TauCeti.IsSmooth C lam mu`: Roughgarden's `(lam, mu)`-smoothness condition for a cost game.

## Main statements

* `TauCeti.socialCost_le_of_isPureNash_of_isSmooth`: pure Nash equilibrium price of anarchy bound
  `socialCost C a ≤ lam / (1 - mu) * socialCost C o` for `(lam, mu)`-smooth games with `mu < 1`.
* `TauCeti.expectedSocialCost_le_of_isSmooth`: Roughgarden's extension theorem for `ε`-approximate
  coarse correlated equilibria of `-C`.
* `TauCeti.natCast_mul_add_one_le` and `TauCeti.intCast_mul_add_one_le`: the discrete quadratic
  inequality `y * (x + 1) ≤ (5 / 3) * y ^ 2 + (1 / 3) * x ^ 2`.
* `TauCeti.CongestionGame.isSmooth_of_affine`: affine congestion games with nonnegative
  coefficients are `(5 / 3, 1 / 3)`-smooth, without requiring finitely many resources or finite
  strategy sets.
* `TauCeti.CongestionGame.socialCost_le_of_isPureNash_of_affine`: pure Nash equilibria of affine
  congestion games cost at most `5 / 2` times any profile.
* `TauCeti.CongestionGame.expectedSocialCost_le_of_affine`: coarse correlated equilibria of affine
  congestion games cost at most `5 / 2` times any profile in expectation (and
  `TauCeti.CongestionGame.expectedSocialCost_le_of_isCoarseCorrelatedEq_of_affine` with
  per-player tolerances `ε`).

## References

* T. Roughgarden, *Intrinsic robustness of the price of anarchy*, Journal of the ACM 62 (2015),
  no. 5, article 32, Definition 2.1, Section 2.1, Example 2.5, Theorem 3.2, and Section 3.2.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes, Stanford University, Fall 2013,
  Lecture 12, Theorem 2.1, and Lecture 14, Theorem 4.2.
* B. Awerbuch, Y. Azar, and A. Epstein, *The price of routing unsplittable flow* (2005);
  G. Christodoulou and E. Koutsoupias, *The price of anarchy of finite congestion games* (2005),
  as cited in Roughgarden (2015).
-/

public section

namespace TauCeti

open Finset Function

section Smooth

variable {N R : Type*} [Fintype N] {A : N → Type*}

/-- The social cost of a pure strategy profile `a`: the sum of all players' costs. -/
def socialCost [AddCommMonoid R] (C : N → (∀ i, A i) → R) (a : ∀ i, A i) : R :=
  ∑ i, C i a

/-- Unfolding lemma for `socialCost`. -/
theorem socialCost_def [AddCommMonoid R] (C : N → (∀ i, A i) → R) (a : ∀ i, A i) :
    socialCost C a = ∑ i, C i a :=
  (rfl)

/-- Roughgarden's `(lam, mu)`-smoothness of a cost game: for all profiles `a` and `o`, the costs
of the unilateral deviations of each player from `a` to its strategy in `o` sum to at most
`lam * socialCost C o + mu * socialCost C a`. -/
def IsSmooth [DecidableEq N] [AddCommMonoid R] [Mul R] [LE R]
    (C : N → (∀ i, A i) → R) (lam mu : R) : Prop :=
  ∀ a o : ∀ i, A i,
    ∑ i, C i (update a i (o i)) ≤ lam * socialCost C o + mu * socialCost C a

/-- Unfolding lemma for `IsSmooth`. -/
theorem isSmooth_iff [DecidableEq N] [AddCommMonoid R] [Mul R] [LE R]
    {C : N → (∀ i, A i) → R} {lam mu : R} :
    IsSmooth C lam mu ↔
      ∀ a o : ∀ i, A i,
        ∑ i, C i (update a i (o i)) ≤ lam * socialCost C o + mu * socialCost C a :=
  Iff.rfl

/-- Applying `(lam, mu)`-smoothness to a pair of profiles `a` and `o`. -/
theorem IsSmooth.sum_update_le [DecidableEq N] [AddCommMonoid R] [Mul R] [LE R]
    {C : N → (∀ i, A i) → R} {lam mu : R} (hC : IsSmooth C lam mu) (a o : ∀ i, A i) :
    ∑ i, C i (update a i (o i)) ≤ lam * socialCost C o + mu * socialCost C a :=
  hC a o

omit [Fintype N] in
/-- Minimizing costs `C` (via `OrderDual.toDual`) is equivalent to maximizing negated costs `-C`
in `IsPureNashEquilibrium`. -/
theorem isPureNashEquilibrium_toDual_iff_neg [DecidableEq N] [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {S : ∀ i, Set (A i)} {C : N → (∀ i, A i) → R} {a : ∀ i, A i} :
    IsPureNashEquilibrium S (fun i x ↦ OrderDual.toDual (C i x)) a ↔
      IsPureNashEquilibrium S (fun i x ↦ -C i x) a := by
  simp only [isPureNashEquilibrium_iff, OrderDual.toDual_le_toDual, neg_le_neg_iff]

/-- In a `(lam, mu)`-smooth cost game, every pure Nash equilibrium `a` satisfies the un-divided
bound `(1 - mu) * socialCost C a ≤ lam * socialCost C o` for every profile `o`. -/
theorem one_sub_mul_socialCost_le_of_isPureNash_of_isSmooth [DecidableEq N]
    [Ring R] [PartialOrder R] [IsOrderedRing R] (C : N → (∀ i, A i) → R) {lam mu : R}
    (hC : IsSmooth C lam mu) {a : ∀ i, A i}
    (ha : IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a)
    (o : ∀ i, A i) :
    (1 - mu) * socialCost C a ≤ lam * socialCost C o := by
  have hne : socialCost C a ≤ ∑ i, C i (update a i (o i)) :=
    sum_le_sum fun i _ ↦ OrderDual.toDual_le_toDual.mp (ha.deviation_le (Set.mem_univ (o i)))
  rw [sub_mul, one_mul]
  exact sub_le_iff_le_add.mpr (hne.trans (hC.sum_update_le a o))

/-- In a `(lam, mu)`-smooth cost game with `mu < 1`, every pure Nash equilibrium `a` has social
cost at most `lam / (1 - mu)` times that of every profile `o`. No finiteness of strategy sets and
no sign hypothesis on `lam` or the costs is assumed. -/
theorem socialCost_le_of_isPureNash_of_isSmooth [DecidableEq N]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (C : N → (∀ i, A i) → R) {lam mu : R}
    (hmu : mu < 1) (hC : IsSmooth C lam mu) {a : ∀ i, A i}
    (ha : IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a)
    (o : ∀ i, A i) :
    socialCost C a ≤ lam / (1 - mu) * socialCost C o := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hmu), mul_comm]
  exact one_sub_mul_socialCost_le_of_isPureNash_of_isSmooth C hC ha o

/-- A point mass `Pi.single a 1` is a zero-tolerance coarse correlated equilibrium of the utility
game `-C` if and only if `a` is a pure Nash equilibrium of the cost game `C`. -/
theorem isCoarseCorrelatedEq_single_iff [DecidableEq N] [∀ i, Fintype (A i)]
    [DecidableEq (∀ i, A i)] {C : N → (∀ i, A i) → ℝ} {a : ∀ i, A i} :
    IsCoarseCorrelatedEq (fun i x ↦ -C i x) (Pi.single a 1) 0 ↔
      IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a := by
  rw [isCoarseCorrelatedEq_iff, isPureNashEquilibrium_univ_iff]
  simp only [single_mem_simplex a, true_and, Pi.zero_apply, add_zero, OrderDual.toDual_le_toDual]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    neg_le_neg_iff]

/-- **Roughgarden's extension theorem**: in a `(lam, mu)`-smooth cost game with `mu < 1`, every
coarse correlated equilibrium `ν` of the utility game `-C` with tolerances `ε` has expected social
cost at most `(lam * socialCost C o + ∑ i, ε i) / (1 - mu)` for every profile `o`. -/
theorem expectedSocialCost_le_of_isSmooth [DecidableEq N] [∀ i, Fintype (A i)]
    (C : N → (∀ i, A i) → ℝ) {lam mu : ℝ} (hmu : mu < 1) (hC : IsSmooth C lam mu)
    {ν : (∀ i, A i) → ℝ} {ε : N → ℝ}
    (hν : IsCoarseCorrelatedEq (fun i a ↦ -C i a) ν ε) (o : ∀ i, A i) :
    ∑ a, ν a * socialCost C a ≤ (lam * socialCost C o + ∑ i, ε i) / (1 - mu) := by
  obtain ⟨hmem, hdev⟩ := isCoarseCorrelatedEq_iff.mp hν
  obtain ⟨hnonneg, hsum⟩ := mem_simplex_iff.mp hmem
  have hdev_cost (i : N) :
      ∑ a, ν a * C i a ≤ ∑ a, ν a * C i (update a i (o i)) + ε i := by
    have hi := hdev i (o i)
    simp only [mul_neg, sum_neg_distrib] at hi
    linarith
  have hsum_dev :
      ∑ a, ν a * socialCost C a ≤
        (∑ a, ν a * ∑ i, C i (update a i (o i))) + ∑ i, ε i := by
    have h := sum_le_sum fun i (_ : i ∈ univ) ↦ hdev_cost i
    rw [sum_add_distrib, sum_comm, sum_comm (s := univ) (t := univ)
      (f := fun i a ↦ ν a * C i (update a i (o i)))] at h
    simpa only [socialCost_def, mul_sum] using h
  have hsmooth :
      ∑ a, ν a * ∑ i, C i (update a i (o i)) ≤
        lam * socialCost C o + mu * ∑ a, ν a * socialCost C a := by
    calc ∑ a, ν a * ∑ i, C i (update a i (o i))
        ≤ ∑ a, ν a * (lam * socialCost C o + mu * socialCost C a) :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hC.sum_update_le a o) (hnonneg a)
      _ = (∑ a, ν a) * (lam * socialCost C o) + mu * ∑ a, ν a * socialCost C a := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (ν _) mu, ← mul_sum]
      _ = lam * socialCost C o + mu * ∑ a, ν a * socialCost C a := by rw [hsum, one_mul]
  rw [le_div_iff₀ (sub_pos.mpr hmu)]
  linarith

/-- Every correlated equilibrium of `-C` with tolerances `ε` satisfies the same smoothness bound as
coarse correlated equilibria. -/
theorem expectedSocialCost_le_of_isCorrelatedEq_of_isSmooth [DecidableEq N] [∀ i, Fintype (A i)]
    (C : N → (∀ i, A i) → ℝ) {lam mu : ℝ} (hmu : mu < 1) (hC : IsSmooth C lam mu)
    {ν : (∀ i, A i) → ℝ} {ε : N → ℝ}
    (hν : IsCorrelatedEq (fun i a ↦ -C i a) ν ε) (o : ∀ i, A i) :
    ∑ a, ν a * socialCost C a ≤ (lam * socialCost C o + ∑ i, ε i) / (1 - mu) :=
  expectedSocialCost_le_of_isSmooth C hmu hC hν.isCoarseCorrelatedEq o

end Smooth

section Arithmetic

/-- Discrete quadratic inequality of Christodoulou–Koutsoupias / Roughgarden over `ℤ`:
`3 * (y * (x + 1)) ≤ 5 * y ^ 2 + x ^ 2` for all integers `x` and `y`. -/
theorem three_mul_mul_add_one_le_int (x y : ℤ) :
    3 * (y * (x + 1)) ≤ 5 * y ^ 2 + x ^ 2 := by
  by_cases hy : y = 1
  · subst hy
    have hprod : 0 ≤ (x - 1) * (x - 2) := by
      rcases le_or_gt x 1 with hx | hx
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have : 5 * 1 ^ 2 + x ^ 2 - 3 * (1 * (x + 1)) = (x - 1) * (x - 2) := by ring
    linarith
  · have hsq : 0 ≤ (2 * x - 3 * y) ^ 2 := sq_nonneg _
    have hlin : 0 ≤ y * (11 * y - 12) := by
      rcases le_or_gt y 0 with hle | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos hle (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have : 4 * (5 * y ^ 2 + x ^ 2 - 3 * (y * (x + 1))) =
        (2 * x - 3 * y) ^ 2 + y * (11 * y - 12) := by ring
    linarith

/-- Discrete quadratic inequality over `ℕ`: `3 * (y * (x + 1)) ≤ 5 * y ^ 2 + x ^ 2`. -/
theorem three_mul_mul_add_one_le (x y : ℕ) :
    3 * (y * (x + 1)) ≤ 5 * y ^ 2 + x ^ 2 := by
  have h := three_mul_mul_add_one_le_int (x : ℤ) (y : ℤ)
  exact_mod_cast h

/-- Scalar smoothness inequality for integers in any linearly ordered field `R`:
`y * (x + 1) ≤ (5 / 3) * y ^ 2 + (1 / 3) * x ^ 2`. -/
theorem intCast_mul_add_one_le {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x y : ℤ) :
    (y : R) * ((x : R) + 1) ≤ 5 / 3 * (y : R) ^ 2 + 1 / 3 * (x : R) ^ 2 := by
  have h : ((3 * (y * (x + 1)) : ℤ) : R) ≤ ((5 * y ^ 2 + x ^ 2 : ℤ) : R) :=
    Int.cast_le.mpr (three_mul_mul_add_one_le_int x y)
  push_cast at h
  linarith

/-- Scalar smoothness inequality for natural numbers in any linearly ordered field `R`
(in particular `R = ℝ`): `y * (x + 1) ≤ (5 / 3) * y ^ 2 + (1 / 3) * x ^ 2`. -/
theorem natCast_mul_add_one_le {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x y : ℕ) :
    (y : R) * ((x : R) + 1) ≤ 5 / 3 * (y : R) ^ 2 + 1 / 3 * (x : R) ^ 2 := by
  simpa using intCast_mul_add_one_le (R := R) (x : ℤ) (y : ℤ)

end Arithmetic

namespace CongestionGame

variable {N E R : Type*} {A : N → Type*} [Fintype N] [DecidableEq E]

/-- Summing a resource weight `w` over all players' used resources equals summing `load a e • w e`
over any finite set `s` containing every resource used at `a`. -/
theorem sum_uses_eq_sum_of_subset [AddCommMonoid R] (G : CongestionGame N E A R)
    (a : ∀ i, A i) {s : Finset E} (hs : ∀ i, G.uses i (a i) ⊆ s) (w : E → R) :
    ∑ i, ∑ e ∈ G.uses i (a i), w e = ∑ e ∈ s, G.load a e • w e := by
  rw [sum_comm' (t' := s) (s' := fun e ↦ {i | e ∈ G.uses i (a i)})]
  · simp only [sum_const, load_def]
  · intro i e
    simp only [mem_univ, true_and, mem_filter]
    exact ⟨fun he ↦ ⟨he, hs i he⟩, fun ⟨he, _⟩ ↦ he⟩

/-- The social cost of a congestion game equals the load-weighted resource cost summed over any
finite set containing every resource used at `a`. -/
theorem socialCost_playerCost_eq_sum_of_subset [AddCommMonoid R] (G : CongestionGame N E A R)
    (a : ∀ i, A i) {s : Finset E} (hs : ∀ i, G.uses i (a i) ⊆ s) :
    socialCost G.playerCost a = ∑ e ∈ s, G.load a e • G.resourceCost e (G.load a e) := by
  rw [socialCost_def]
  simp only [playerCost_def]
  exact G.sum_uses_eq_sum_of_subset a hs fun e ↦ G.resourceCost e (G.load a e)

/-- With finitely many resources, the social cost of a congestion game is
`∑ e, G.load a e • G.resourceCost e (G.load a e)`. -/
theorem socialCost_playerCost [AddCommMonoid R] [Fintype E] (G : CongestionGame N E A R)
    (a : ∀ i, A i) :
    socialCost G.playerCost a = ∑ e, G.load a e • G.resourceCost e (G.load a e) :=
  G.sum_playerCost a

/-- Pointwise resource inequality behind `(5 / 3, 1 / 3)`-smoothness of affine congestion games. -/
private theorem affine_load_ineq [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {α β : R} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x y : ℕ) :
    (y : R) * (α * ((x : R) + 1) + β) ≤
      5 / 3 * ((y : R) * (α * (y : R) + β)) + 1 / 3 * ((x : R) * (α * (x : R) + β)) := by
  have h1 := mul_le_mul_of_nonneg_left (natCast_mul_add_one_le (R := R) x y) hα
  have h2 : 0 ≤ β * (y : R) := mul_nonneg hβ (Nat.cast_nonneg y)
  have h3 : 0 ≤ β * (x : R) := mul_nonneg hβ (Nat.cast_nonneg x)
  linarith

omit [DecidableEq E] in
/-- If a resource has affine cost at every positive load up to `|N|`, then `k * resourceCost e k`
equals `k * (α e * k + β e)` for every `k ≤ |N|` (including `k = 0`). -/
private theorem natCast_mul_resourceCost_eq [Semiring R] (G : CongestionGame N E A R)
    (α β : E → R) (hG : ∀ e k, 1 ≤ k → k ≤ Fintype.card N → G.resourceCost e k = α e * k + β e)
    (e : E) {k : ℕ} (hk : k ≤ Fintype.card N) :
    (k : R) * G.resourceCost e k = (k : R) * (α e * (k : R) + β e) := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp
  · rw [hG e k hpos hk]

/-- Upper bound on the sum of unilateral deviation costs in an affine congestion game, expressed
as a sum over any finite resource set covering `o`. -/
private theorem sum_playerCost_update_le_of_affine [DecidableEq N]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] (G : CongestionGame N E A R)
    (α β : E → R) (hα : ∀ e, 0 ≤ α e)
    (hG : ∀ e k, 1 ≤ k → k ≤ Fintype.card N → G.resourceCost e k = α e * k + β e)
    (a o : ∀ i, A i) {s : Finset E} (hs : ∀ i, G.uses i (o i) ⊆ s) :
    ∑ i, G.playerCost i (update a i (o i)) ≤
      ∑ e ∈ s, (G.load o e : R) * (α e * ((G.load a e : R) + 1) + β e) := by
  calc ∑ i, G.playerCost i (update a i (o i))
      ≤ ∑ i, ∑ e ∈ G.uses i (o i), (α e * ((G.load a e : R) + 1) + β e) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [playerCost_def, update_self]
        refine sum_le_sum fun e he ↦ ?_
        have hpos : 1 ≤ G.load (update a i (o i)) e := by
          rw [load_def]
          exact card_pos.mpr ⟨i, by simp [update_self, he]⟩
        rw [hG e _ hpos (G.load_le_card _ e)]
        have hle : (G.load (update a i (o i)) e : R) ≤ (G.load a e : R) + 1 := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            Nat.mono_cast (α := R) (G.load_update_le a i (o i) e)
        exact add_le_add (mul_le_mul_of_nonneg_left hle (hα e)) le_rfl
    _ = ∑ e ∈ s, (G.load o e : R) * (α e * ((G.load a e : R) + 1) + β e) := by
        rw [G.sum_uses_eq_sum_of_subset o hs]
        simp only [nsmul_eq_mul]

/-- A congestion game whose resource costs agree with `α e * k + β e` (`0 ≤ α e`, `0 ≤ β e`) on
positive loads `1 ≤ k ≤ |N|` is `(5 / 3, 1 / 3)`-smooth. Neither the resource type `E` nor the
strategy types `A i` need be finite. -/
theorem isSmooth_of_affine_on_pos [DecidableEq N] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : CongestionGame N E A R) (α β : E → R) (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e)
    (hG : ∀ e k, 1 ≤ k → k ≤ Fintype.card N → G.resourceCost e k = α e * k + β e) :
    IsSmooth G.playerCost (5 / 3) (1 / 3) := by
  intro a o
  let s : Finset E :=
    (univ.biUnion fun i ↦ G.uses i (a i)) ∪ (univ.biUnion fun i ↦ G.uses i (o i))
  have ha : ∀ i, G.uses i (a i) ⊆ s := fun i ↦
    (subset_biUnion_of_mem (fun j ↦ G.uses j (a j)) (mem_univ i)).trans subset_union_left
  have ho : ∀ i, G.uses i (o i) ⊆ s := fun i ↦
    (subset_biUnion_of_mem (fun j ↦ G.uses j (o j)) (mem_univ i)).trans subset_union_right
  calc ∑ i, G.playerCost i (update a i (o i))
      ≤ ∑ e ∈ s, (G.load o e : R) * (α e * ((G.load a e : R) + 1) + β e) :=
        G.sum_playerCost_update_le_of_affine α β hα hG a o ho
    _ ≤ ∑ e ∈ s, (5 / 3 * ((G.load o e : R) * (α e * (G.load o e : R) + β e)) +
          1 / 3 * ((G.load a e : R) * (α e * (G.load a e : R) + β e))) :=
        sum_le_sum fun e _ ↦ affine_load_ineq (hα e) (hβ e) (G.load a e) (G.load o e)
    _ = ∑ e ∈ s, (5 / 3 * ((G.load o e : R) * G.resourceCost e (G.load o e)) +
          1 / 3 * ((G.load a e : R) * G.resourceCost e (G.load a e))) := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [G.natCast_mul_resourceCost_eq α β hG e (G.load_le_card o e),
          G.natCast_mul_resourceCost_eq α β hG e (G.load_le_card a e)]
    _ = 5 / 3 * socialCost G.playerCost o + 1 / 3 * socialCost G.playerCost a := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum,
          G.socialCost_playerCost_eq_sum_of_subset o ho,
          G.socialCost_playerCost_eq_sum_of_subset a ha]
        simp only [nsmul_eq_mul]

/-- **Christodoulou–Koutsoupias, Awerbuch–Azar–Epstein, Roughgarden**: a congestion game with
affine resource costs `α e * k + β e` (`0 ≤ α e`, `0 ≤ β e`) is `(5 / 3, 1 / 3)`-smooth. -/
theorem isSmooth_of_affine [DecidableEq N] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : CongestionGame N E A R) (α β : E → R) (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e)
    (hG : ∀ e k, G.resourceCost e k = α e * k + β e) :
    IsSmooth G.playerCost (5 / 3) (1 / 3) :=
  G.isSmooth_of_affine_on_pos α β hα hβ fun e k _ _ ↦ hG e k

/-- **Awerbuch–Azar–Epstein, Christodoulou–Koutsoupias**: in a congestion game with affine
resource costs with nonnegative coefficients, every pure Nash equilibrium has social cost at most
`5 / 2` times that of every profile. -/
theorem socialCost_le_of_isPureNash_of_affine [DecidableEq N] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (G : CongestionGame N E A R) (α β : E → R)
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (hG : ∀ e k, G.resourceCost e k = α e * k + β e)
    {a : ∀ i, A i}
    (ha : IsPureNashEquilibrium (fun _ ↦ Set.univ)
      (fun i x ↦ OrderDual.toDual (G.playerCost i x)) a) (o : ∀ i, A i) :
    socialCost G.playerCost a ≤ 5 / 2 * socialCost G.playerCost o := by
  have h := socialCost_le_of_isPureNash_of_isSmooth G.playerCost (by norm_num : (1 / 3 : R) < 1)
    (G.isSmooth_of_affine α β hα hβ hG) ha o
  have hfrac : (5 / 3 : R) / (1 - 1 / 3) = 5 / 2 := by norm_num
  rwa [hfrac] at h

/-- **Roughgarden**: in an affine congestion game with nonnegative coefficients and finite strategy
sets, every coarse correlated equilibrium `ν` of `-playerCost` with tolerances `ε` has expected
social cost at most `(5 / 2) * socialCost G.playerCost o + (3 / 2) * ∑ i, ε i`. -/
theorem expectedSocialCost_le_of_isCoarseCorrelatedEq_of_affine [DecidableEq N]
    [∀ i, Fintype (A i)] (G : CongestionGame N E A ℝ) (α β : E → ℝ)
    (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e) (hG : ∀ e k, G.resourceCost e k = α e * k + β e)
    {ν : (∀ i, A i) → ℝ} {ε : N → ℝ}
    (hν : IsCoarseCorrelatedEq (fun i a ↦ -G.playerCost i a) ν ε) (o : ∀ i, A i) :
    ∑ a, ν a * socialCost G.playerCost a ≤
      5 / 2 * socialCost G.playerCost o + 3 / 2 * ∑ i, ε i := by
  have h := expectedSocialCost_le_of_isSmooth G.playerCost (by norm_num : (1 / 3 : ℝ) < 1)
    (G.isSmooth_of_affine α β hα hβ hG) hν o
  have hdiv :
      (5 / 3 * socialCost G.playerCost o + ∑ i, ε i) / (1 - 1 / 3) =
        5 / 2 * socialCost G.playerCost o + 3 / 2 * ∑ i, ε i := by ring
  rwa [hdiv] at h

/-- **Roughgarden**: in an affine congestion game with nonnegative coefficients and finite strategy
sets, every zero-tolerance coarse correlated equilibrium `ν` of `-playerCost` has expected social
cost at most `5 / 2` times the social cost of every profile. -/
theorem expectedSocialCost_le_of_affine [DecidableEq N] [∀ i, Fintype (A i)]
    (G : CongestionGame N E A ℝ) (α β : E → ℝ) (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e)
    (hG : ∀ e k, G.resourceCost e k = α e * k + β e) {ν : (∀ i, A i) → ℝ}
    (hν : IsCoarseCorrelatedEq (fun i a ↦ -G.playerCost i a) ν 0) (o : ∀ i, A i) :
    ∑ a, ν a * socialCost G.playerCost a ≤ 5 / 2 * socialCost G.playerCost o := by
  simpa using G.expectedSocialCost_le_of_isCoarseCorrelatedEq_of_affine α β hα hβ hG hν o

end CongestionGame

section Sharpness

/-! ## Sharpness and hypothesis minimality checks -/

/-- The discrete quadratic inequality `natCast_mul_add_one_le` is attained with equality at
`(x, y) = (1, 1)` and `(x, y) = (2, 1)`. -/
example :
    ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) =
        5 / 3 * ((1 : ℕ) : ℝ) ^ 2 + 1 / 3 * ((1 : ℕ) : ℝ) ^ 2 ∧
      ((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) =
        5 / 3 * ((1 : ℕ) : ℝ) ^ 2 + 1 / 3 * ((2 : ℕ) : ℝ) ^ 2 := by
  norm_num

/-- Any `(lam, mu)` with `mu < 1` satisfying `y * (x + 1) ≤ lam * y ^ 2 + mu * x ^ 2` for all
natural numbers `x, y` must satisfy `5 / 2 ≤ lam / (1 - mu)` (certified at `(1, 1)` and `(2, 1)`),
so `(5 / 3, 1 / 3)` achieves the optimal smoothness ratio `5 / 2`. -/
example {lam mu : ℝ} (hmu : mu < 1)
    (h : ∀ x y : ℕ, (y : ℝ) * ((x : ℝ) + 1) ≤ lam * (y : ℝ) ^ 2 + mu * (x : ℝ) ^ 2) :
    5 / 2 ≤ lam / (1 - mu) := by
  have h11 := h 1 1
  have h21 := h 2 1
  norm_num at h11 h21
  rw [le_div_iff₀ (sub_pos.mpr hmu)]
  linarith

/-- Integrality is necessary in `natCast_mul_add_one_le`: at `x = 0`, `y = 1 / 2`, the inequality
fails (`1 / 2 > 5 / 12`). -/
example : ¬ ((1 / 2 : ℝ) * (0 + 1) ≤ 5 / 3 * (1 / 2 : ℝ) ^ 2 + 1 / 3 * (0 : ℝ) ^ 2) := by
  norm_num

/-- `mu < 1` is necessary in `socialCost_le_of_isPureNash_of_isSmooth` and
`expectedSocialCost_le_of_isSmooth`: a one-player, one-strategy game of cost `1` is
`(0, 1)`-smooth, its unique profile is a pure Nash equilibrium and zero-tolerance CCE, yet its
social cost `1` exceeds `0 / (1 - 1) * 1 = 0`. -/
example :
    let C : Unit → (Unit → Unit) → ℝ := fun _ _ ↦ 1
    let a : Unit → Unit := fun _ ↦ ()
    IsSmooth C 0 1 ∧
      IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (C i x)) a ∧
      ¬ (socialCost C a ≤ 0 / (1 - 1) * socialCost C a) := by
  refine ⟨fun _ _ ↦ ?_, isPureNashEquilibrium_univ_iff.mpr fun _ _ ↦ le_rfl, ?_⟩ <;>
    simp [socialCost_def]

/-- `0 ≤ β e` is necessary in `CongestionGame.isSmooth_of_affine` and
`CongestionGame.socialCost_le_of_isPureNash_of_affine`: a one-player game with constant resource
cost `-1` fails `(5 / 3, 1 / 3)`-smoothness and has a pure Nash equilibrium with `-1 > -5 / 2`. -/
example :
    let G : CongestionGame Unit Unit (fun _ ↦ Unit) ℝ :=
      { uses := fun _ _ ↦ {()}, resourceCost := fun _ _ ↦ -1 }
    let a : Unit → Unit := fun _ ↦ ()
    ¬ IsSmooth G.playerCost (5 / 3) (1 / 3) ∧
      IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (G.playerCost i x)) a ∧
      ¬ (socialCost G.playerCost a ≤ 5 / 2 * socialCost G.playerCost a) := by
  intro G a
  have hcost : socialCost G.playerCost a = -1 := by
    simp [G, socialCost_def, CongestionGame.playerCost_def]
  refine ⟨fun hs ↦ ?_, isPureNashEquilibrium_univ_iff.mpr fun _ _ ↦ le_rfl, ?_⟩
  · have h := hs.sum_update_le a a
    have hupd : ∑ i, G.playerCost i (update a i (a i)) = -1 := by
      simpa [update_eq_self, socialCost_def] using hcost
    linarith
  · linarith

/-- `0 ≤ α e` is necessary in `CongestionGame.isSmooth_of_affine` and
`CongestionGame.socialCost_le_of_isPureNash_of_affine`: with two players and two single-resource
strategies of costs `4 - 2k` and `k`, both on `true` is a pure Nash equilibrium of social cost `4`
while both on `false` has social cost `0`. -/
example :
    let G : CongestionGame (Fin 2) Bool (fun _ ↦ Bool) ℝ :=
      { uses := fun _ b ↦ {b}
        resourceCost := fun e k ↦ if e then (k : ℝ) else 4 - 2 * (k : ℝ) }
    let a : Fin 2 → Bool := fun _ ↦ true
    let o : Fin 2 → Bool := fun _ ↦ false
    IsPureNashEquilibrium (fun _ ↦ Set.univ) (fun i x ↦ OrderDual.toDual (G.playerCost i x)) a ∧
      ¬ IsSmooth G.playerCost (5 / 3) (1 / 3) ∧
      ¬ (socialCost G.playerCost a ≤ 5 / 2 * socialCost G.playerCost o) := by
  intro G a o
  have hca : ∀ i, G.playerCost i a = 2 := fun i ↦ by
    fin_cases i <;> simp [G, a, CongestionGame.playerCost_def, CongestionGame.load_def]
  have hco : ∀ i, G.playerCost i o = 0 := fun i ↦ by
    fin_cases i <;>
      simp [G, o, CongestionGame.playerCost_def, CongestionGame.load_def] <;>
      norm_num
  have hdev : ∀ i, G.playerCost i (update a i false) = 2 := fun i ↦ by
    simp only [G, CongestionGame.playerCost_def, CongestionGame.load_def, update_self,
      sum_singleton, Bool.false_eq_true, ↓reduceIte, mem_singleton]
    rw [card_filter, Fin.sum_univ_two]
    fin_cases i <;> simp [a] <;> norm_num
  have ha : socialCost G.playerCost a = 4 := by
    simp [socialCost_def, hca]; norm_num
  have ho : socialCost G.playerCost o = 0 := by
    simp [socialCost_def, hco]
  refine ⟨isPureNashEquilibrium_univ_iff.mpr fun i b ↦ ?_, fun hs ↦ ?_, ?_⟩
  · cases b
    · rw [OrderDual.toDual_le_toDual, hca, hdev]
    · simp [a, update_eq_self]
  · have h := hs.sum_update_le a o
    have hsum : ∑ i, G.playerCost i (update a i (o i)) = 4 := by
      simp [o, hdev]; norm_num
    linarith
  · linarith

/-- The tolerance term in `expectedSocialCost_le_of_isSmooth` is tight: for one player with two
strategies of costs `0` and `1`, the game is `(1, 0)`-smooth, the uniform distribution is a coarse
correlated equilibrium with tolerance `1 / 2`, and the bound holds with equality `1 / 2 = 1 / 2`. -/
example :
    let C : Unit → (Unit → Bool) → ℝ := fun _ a ↦ if a () then 1 else 0
    let ν : (Unit → Bool) → ℝ := fun _ ↦ 1 / 2
    let ε : Unit → ℝ := fun _ ↦ 1 / 2
    let o : Unit → Bool := fun _ ↦ false
    IsSmooth C 1 0 ∧ IsCoarseCorrelatedEq (fun i a ↦ -C i a) ν ε ∧
      ∑ a, ν a * socialCost C a = (1 * socialCost C o + ∑ i, ε i) / (1 - 0) := by
  intro C ν ε o
  have hsum : ∑ a : Unit → Bool, C () a = 1 :=
    (Fintype.sum_equiv (Equiv.funUnique Unit Bool) (fun a ↦ C () a)
      (fun b ↦ if b then (1 : ℝ) else 0) fun _ ↦ rfl).trans (by simp)
  refine ⟨fun a o' ↦ ?_, isCoarseCorrelatedEq_iff.mpr ⟨mem_simplex_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [socialCost_def, Fintype.sum_unique, one_mul, zero_mul, add_zero, C, update_self,
      le_rfl]
  · intro _; norm_num [ν]
  · simp [ν]
  · intro i b
    have h1 : ∑ a : Unit → Bool, ν a * (-C i a) = -(1 / 2) := by
      simp [ν, ← mul_sum, mul_neg, sum_neg_distrib, hsum]
    have h2 : ∑ a : Unit → Bool, ν a * (-C i (update a i b)) = -(if b then (1 : ℝ) else 0) := by
      have hupd : ∀ a : Unit → Bool, C i (update a i b) = if b then 1 else 0 := fun a ↦ by
        simp [C]
      simp [hupd, ν]
    rw [h1, h2]
    cases b <;> norm_num [ε]
  · simp only [ν, ε, o, socialCost_def, Fintype.sum_unique, ← mul_sum, hsum]
    simp [C]

/-- The three-player affine congestion game (Christodoulou–Koutsoupias, Awerbuch–Azar–Epstein)
attaining the price of anarchy `5 / 2`: players `i : Fin 3` choose `{hᵢ, gᵢ}` (`false`) or
`{hᵢ₊₁, hᵢ₊₂, gᵢ₊₁}` (`true`) with linear resource cost `k` at load `k`. -/
private def tightAffineGame : CongestionGame (Fin 3) (Fin 3 × Bool) (fun _ ↦ Bool) ℝ where
  uses i b := if b then {(i + 1, false), (i + 2, false), (i + 1, true)} else {(i, false), (i, true)}
  resourceCost _ k := (k : ℝ)

/-- Unfolds `tightAffineGame.playerCost` as the cast of an explicit natural-number sum of loads. -/
private theorem tightAffineGame_playerCost (i : Fin 3) (x : Fin 3 → Bool) :
    tightAffineGame.playerCost i x =
      ((∑ e ∈ tightAffineGame.uses i (x i),
        #{j | e ∈ tightAffineGame.uses j (x j)} : ℕ) : ℝ) := by
  rw [CongestionGame.playerCost_def, Nat.cast_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [CongestionGame.load_def]
  rfl

/-- In `tightAffineGame`, everyone playing `true` is a pure Nash equilibrium of social cost `15`
while everyone playing `false` has social cost `6`, attaining `15 = (5 / 2) * 6` and equality in
`(5 / 3, 1 / 3)`-smoothness. -/
example :
    let a : Fin 3 → Bool := fun _ ↦ true
    let o : Fin 3 → Bool := fun _ ↦ false
    IsPureNashEquilibrium (fun _ ↦ Set.univ)
        (fun i x ↦ OrderDual.toDual (tightAffineGame.playerCost i x)) a ∧
      socialCost tightAffineGame.playerCost a = 15 ∧
      socialCost tightAffineGame.playerCost o = 6 ∧
      ∑ i, tightAffineGame.playerCost i (update a i (o i)) =
        5 / 3 * socialCost tightAffineGame.playerCost o +
          1 / 3 * socialCost tightAffineGame.playerCost a := by
  intro a o
  have hca : ∀ i, tightAffineGame.playerCost i a = 5 := fun i ↦ by
    rw [tightAffineGame_playerCost]
    exact_mod_cast (by revert i; decide :
      ∀ i : Fin 3, ∑ e ∈ tightAffineGame.uses i (a i),
        #{j | e ∈ tightAffineGame.uses j (a j)} = 5) i
  have hco : ∀ i, tightAffineGame.playerCost i o = 2 := fun i ↦ by
    rw [tightAffineGame_playerCost]
    exact_mod_cast (by revert i; decide :
      ∀ i : Fin 3, ∑ e ∈ tightAffineGame.uses i (o i),
        #{j | e ∈ tightAffineGame.uses j (o j)} = 2) i
  have hdev : ∀ i, tightAffineGame.playerCost i (update a i false) = 5 := fun i ↦ by
    rw [tightAffineGame_playerCost]
    exact_mod_cast (by revert i; decide :
      ∀ i : Fin 3, ∑ e ∈ tightAffineGame.uses i (update a i false i),
        #{j | e ∈ tightAffineGame.uses j (update a i false j)} = 5) i
  have ha : socialCost tightAffineGame.playerCost a = 15 := by
    simp [socialCost_def, hca]; norm_num
  have ho : socialCost tightAffineGame.playerCost o = 6 := by
    simp [socialCost_def, hco]; norm_num
  refine ⟨isPureNashEquilibrium_univ_iff.mpr fun i b ↦ ?_, ha, ho, ?_⟩
  · cases b
    · rw [OrderDual.toDual_le_toDual, hca, hdev]
    · simp [a, update_eq_self]
  · simp [o, hdev, ha, ho]; norm_num

end Sharpness

end TauCeti
