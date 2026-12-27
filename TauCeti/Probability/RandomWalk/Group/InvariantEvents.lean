/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Basic
public import TauCeti.Probability.MarkovChain.Harmonic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
import TauCeti.MeasureTheory.Integral.Bochner.Markov
import TauCeti.Probability.MarkovChain.TailInvariants
import TauCeti.Probability.RandomWalk.Group.TailEntropy

/-!
# Tail events of a random walk are invariant events

Let `M` be a countable discrete monoid, `μ` a probability measure on `M`, and `X` the random walk
that starts at a point `x` and multiplies its position on the right by independent steps of law
`μ`. An event of path space invariant under the shift is a tail event. This file proves the
converse up to null sets: every tail event of the walk agrees almost surely with an invariant
event, provided `x` can be cancelled on the left, as in a group. No assumption is made on `μ`: the
walk may be periodic, as the simple random walk on `ℤ` is, and its step law may have infinite
entropy.

Two features matter here. The walk starts at a point: if the simple random walk on `ℤ` starts from
`0` or `1` with probability `1 / 2` each, the parity of `X n - n` is a tail variable that no
invariant event determines. And the transition probabilities are the same from every point: some
Markov chains started at a point have tail events that are not invariant events, even though all
their invariant events have probability `0` or `1` (Lyons–Peres, Example 14.15).

## The argument

A bounded tail function `f` is the almost sure limit of `Λ n (X n)` for a bounded family `Λ` that is
space–time harmonic, `Λ n y = ∫ Λ (n + 1) (y * g) dμ(g)`. Suppose that `μ^{*m}` and `μ^{*(m+d)}`
both charge a point `a`. Then `Λ (n + d) = Λ n` for every `n`. Indeed, let `S` be the supremum of
`D n z = Λ (n + d) z - Λ n z`, and choose `n` and `z` with `D n z` close to `S`. Since `D` is
space–time harmonic too, it is close to `S` at every later point of space–time that the walk
reaches from `(n, z)` with probability bounded below. For fixed `J`, the points
`(n + J m + i d, z * a ^ J)` with `i < J` are of this kind, and the sum of the values of `D` there
telescopes to a difference of two values of `Λ`. So `J S` is bounded uniformly in `J`, and `S ≤ 0`.

Hence, for the walk started at `x`, the value `Λ n y` is the same for all times `n` at which `y` can
be reached. Calling it `u y`, we get `u (X n) = Λ n (X n) → f` almost surely, and `limsup u (X n)`
is an invariant function.

## Main results

All declarations are in the namespace `MeasureTheory.Measure`.

* `eq_of_eq_integral_succ_of_mconvolutionPower_apply_singleton_ne_zero`: if `μ^{*m}` and `μ^{*n}`
  charge a common point, then `Λ m = Λ n` for every bounded space–time harmonic family `Λ` of the
  walk.
* `exists_measurableSet_invariants_ae_eq_multiplicativeWalk`: every tail event of the walk started
  at a left-regular point agrees almost surely with a shift-invariant event.
* `pathTail_trivial_iff_invariants_trivial_multiplicativeWalk`: the tail σ-algebra is trivial
  exactly when the invariant σ-algebra is.
* `tfae_hasLiouvilleProperty_multiplicativeWalk`: the theorem of Kaimanovich, Vershik and
  Derriennic. For an irreducible walk on a countable group whose step law has finite entropy, the
  following are equivalent: triviality of the invariant σ-algebra, the Liouville property, vanishing
  of the Avez entropy, and triviality of the tail σ-algebra.
* `hasLiouvilleProperty_iff_pathTail_trivial_multiplicativeWalk`: the equivalence of the Liouville
  property with triviality of the tail, which does not need finite entropy.

## References

* V. A. Kaimanovich, Measure-theoretic boundaries of Markov chains, 0–2 laws and entropy, in
  *Harmonic Analysis and Discrete Potential Theory* (Frascati, 1991), Plenum, 1992, 145–180, for
  the coincidence of the tail and invariant σ-algebras of a random walk started at a point.
* Y. Derriennic, Lois « zéro ou deux » pour les processus de Markov. Applications aux marches
  aléatoires, *Ann. Inst. H. Poincaré Sect. B* 12 (1976), 111–129.
* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.2, Example 14.15 and Theorem 14.20, pp. 479–481. The proof of Theorem 14.20 there passes to
  the lazy walk; the comparison of tail and invariant events here replaces that step.
-/

public section

open ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

section Monoid

variable {M : Type*} [Monoid M] [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M]
  {μ : Measure M} [IsProbabilityMeasure μ]

section SpaceTime

variable {Λ : ℕ → M → ℝ} {C : ℝ}

/-- A nonnegative bounded space–time harmonic family `E` loses at most a factor `μ^{*k} {a}` when
the walk moves from `z` to `z * a` in `k` steps. -/
private theorem real_mul_le_of_eq_integral_succ {E : ℕ → M → ℝ} (hE0 : ∀ n y, 0 ≤ E n y)
    (hC : ∀ n y, |E n y| ≤ C) (hE : ∀ n y, E n y = ∫ z, E (n + 1) z ∂multiplicativeWalk μ y)
    (k n : ℕ) (z a : M) : (μ.mconvolutionPower k).real {a} * E (n + k) (z * a) ≤ E n z := by
  have : MeasurableMul₂ M := ⟨measurable_of_countable _⟩
  have hm (n : ℕ) : Measurable (E n) := measurable_of_countable _
  rw [Kernel.eq_integral_pow_of_eq_integral_succ hm hC hE k n z, multiplicativeWalk_pow_apply,
    integral_map (by fun_prop) (hm _).aestronglyMeasurable]
  exact measureReal_singleton_mul_le_integral (g := fun g => E (n + k) (z * g))
    (ae_of_all _ fun g => hE0 _ _) (.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (ae_of_all _ fun g => hC _ _)) a

/-- The bound `real_mul_le_of_eq_integral_succ` along `J` moves by `a`, of which `i` last `m + d`
steps and the others `m` steps. -/
private theorem pow_mul_le_of_eq_integral_succ {E : ℕ → M → ℝ} (hE0 : ∀ n y, 0 ≤ E n y)
    (hC : ∀ n y, |E n y| ≤ C) (hE : ∀ n y, E n y = ∫ z, E (n + 1) z ∂multiplicativeWalk μ y)
    {m d : ℕ} {a : M} {r : ℝ} (hr : 0 ≤ r) (hm : r ≤ (μ.mconvolutionPower m).real {a})
    (hd : r ≤ (μ.mconvolutionPower (m + d)).real {a}) {J i : ℕ} (hi : i ≤ J) (n : ℕ) (z : M) :
    r ^ J * E (n + (J * m + i * d)) (z * a ^ J) ≤ E n z := by
  induction J generalizing i n z with
  | zero => simp [Nat.le_zero.1 hi]
  | succ J ih =>
    -- Make the first move last `m` or `m + d` steps, leaving `i` or `i - 1` long moves.
    obtain ⟨k, i', hi', hk, hrk⟩ : ∃ k i', i' ≤ J ∧ k + (J * m + i' * d) = (J + 1) * m + i * d ∧
        r ≤ (μ.mconvolutionPower k).real {a} := by
      rcases i with _ | i
      · exact ⟨m, 0, J.zero_le, by ring, hm⟩
      · exact ⟨m + d, i, by omega, by ring, hd⟩
    have h := ih hi' (n + k) (z * a)
    rw [mul_assoc, ← pow_succ', add_assoc, hk] at h
    calc r ^ (J + 1) * E (n + ((J + 1) * m + i * d)) (z * a ^ (J + 1))
        = r * (r ^ J * E (n + ((J + 1) * m + i * d)) (z * a ^ (J + 1))) := by ring
      _ ≤ (μ.mconvolutionPower k).real {a} * E (n + k) (z * a) :=
        mul_le_mul hrk h (mul_nonneg (pow_nonneg hr _) (hE0 _ _)) measureReal_nonneg
      _ ≤ E n z := real_mul_le_of_eq_integral_succ hE0 hC hE k n z a

/-- Let `S` bound the time increments `Λ (n + d) - Λ n` from above. An increment close to `S` forces
`J` consecutive increments close to `S`, whose sum is at most `2 C`. -/
private theorem pow_mul_sub_le_of_forall_sub_le (hC : ∀ n y, |Λ n y| ≤ C)
    (hΛ : ∀ n y, Λ n y = ∫ z, Λ (n + 1) z ∂multiplicativeWalk μ y) {m d : ℕ} {a : M} {r S : ℝ}
    (hr : 0 ≤ r) (hm : r ≤ (μ.mconvolutionPower m).real {a})
    (hd : r ≤ (μ.mconvolutionPower (m + d)).real {a})
    (hS : ∀ n y, Λ (n + d) y - Λ n y ≤ S) (J n : ℕ) (z : M) :
    r ^ J * (J * S - 2 * C) ≤ J * (S - (Λ (n + d) z - Λ n z)) := by
  have : MeasurableMul₂ M := ⟨measurable_of_countable _⟩
  have hint (n : ℕ) (y : M) : Integrable (Λ n) (multiplicativeWalk μ y) :=
    .of_bound (measurable_of_countable _).aestronglyMeasurable C (ae_of_all _ fun z => hC _ z)
  -- The amount `E` by which the increments fall short of `S` is space–time harmonic.
  let E (n : ℕ) (y : M) : ℝ := S - (Λ (n + d) y - Λ n y)
  have hEC (n : ℕ) (y : M) : |E n y| ≤ |S| + 2 * C :=
    (abs_sub _ _).trans (by linarith [abs_sub (Λ (n + d) y) (Λ n y), hC (n + d) y, hC n y])
  have hE (n : ℕ) (y : M) : E n y = ∫ z, E (n + 1) z ∂multiplicativeWalk μ y := by
    have h := integral_sub (integrable_const S) ((hint (n + d + 1) y).sub (hint (n + 1) y))
    simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at h
    simp only [E, add_right_comm n 1 d]
    rw [h, integral_sub (hint _ y) (hint _ y), ← hΛ, ← hΛ]
  have htel : ∑ i ∈ Finset.range J, E (n + (J * m + i * d)) (z * a ^ J) =
      J * S - (Λ (n + J * m + J * d) (z * a ^ J) - Λ (n + J * m) (z * a ^ J)) := by
    have h := Finset.sum_range_sub (fun i => Λ (n + J * m + i * d) (z * a ^ J)) J
    simp only [zero_mul, add_zero] at h
    rw [← h, Finset.sum_sub_distrib]
    simp [add_mul, add_assoc]
  calc r ^ J * (J * S - 2 * C)
      ≤ ∑ i ∈ Finset.range J, r ^ J * E (n + (J * m + i * d)) (z * a ^ J) := by
        rw [← Finset.mul_sum, htel]
        gcongr
        linarith [(abs_le.1 (hC (n + J * m + J * d) (z * a ^ J))).2,
          (abs_le.1 (hC (n + J * m) (z * a ^ J))).1]
    _ ≤ ∑ _i ∈ Finset.range J, E n z := Finset.sum_le_sum fun i hi =>
        pow_mul_le_of_eq_integral_succ (fun n y => sub_nonneg.2 (hS n y)) hEC hE hr hm hd
          (Finset.mem_range.1 hi).le n z
    _ = J * (S - (Λ (n + d) z - Λ n z)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- If `μ^{*m}` and `μ^{*(m+d)}` charge `a`, then the time increments `Λ (n + d) - Λ n` of a bounded
space–time harmonic family are nonpositive. -/
private theorem add_le_of_eq_integral_succ_of_mconvolutionPower_apply_singleton_ne_zero
    (hC : ∀ n y, |Λ n y| ≤ C)
    (hΛ : ∀ n y, Λ n y = ∫ z, Λ (n + 1) z ∂multiplicativeWalk μ y) {m d : ℕ} {a : M}
    (hm : μ.mconvolutionPower m {a} ≠ 0) (hd : μ.mconvolutionPower (m + d) {a} ≠ 0) (n : ℕ)
    (z : M) : Λ (n + d) z ≤ Λ n z := by
  set S : ℝ := ⨆ p : ℕ × M, (Λ (p.1 + d) p.2 - Λ p.1 p.2)
  have hS (n : ℕ) (y : M) : Λ (n + d) y - Λ n y ≤ S := by
    refine le_ciSup (f := fun p : ℕ × M => Λ (p.1 + d) p.2 - Λ p.1 p.2) ⟨2 * C, ?_⟩ (n, y)
    rintro _ ⟨p, rfl⟩
    linarith [(abs_le.1 (hC (p.1 + d) p.2)).2, (abs_le.1 (hC p.1 p.2)).1]
  set r : ℝ := min ((μ.mconvolutionPower m).real {a}) ((μ.mconvolutionPower (m + d)).real {a})
  have hr : 0 < r :=
    lt_min (ENNReal.toReal_pos hm (measure_ne_top _ _)) (ENNReal.toReal_pos hd (measure_ne_top _ _))
  have hsum := pow_mul_sub_le_of_forall_sub_le hC hΛ hr.le (min_le_left _ _) (min_le_right _ _) hS
  -- If `S > 0`, take `J` with `J S > 2 C`: then the increments stay away from their supremum.
  suffices S ≤ 0 by linarith [hS n z]
  by_contra! hS0
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * C / S)
  rw [div_lt_iff₀ hS0] at hJ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC n z)
  have hJ0 : (0 : ℝ) < J := pos_of_mul_pos_left (by linarith) hS0.le
  have hδ : 0 < r ^ J * (J * S - 2 * C) / J :=
    div_pos (mul_pos (pow_pos hr _) (sub_pos.2 hJ)) hJ0
  have : Nonempty (ℕ × M) := ⟨(n, z)⟩
  have hSle : S ≤ S - r ^ J * (J * S - 2 * C) / J := ciSup_le fun p => by
    linarith [(div_le_iff₀' hJ0).2 (hsum J p.1 p.2)]
  linarith

/-- **Space–time harmonic functions of a random walk.** Let `Λ` be a bounded family with
`Λ n y = ∫ Λ (n + 1) dκ(y)` for the kernel `κ` of the random walk with step law `μ` on a countable
discrete monoid. If the walk can reach a common point `a` from `1` in `m` steps and in `n` steps,
then `Λ m = Λ n`. -/
theorem eq_of_eq_integral_succ_of_mconvolutionPower_apply_singleton_ne_zero
    (hC : ∀ n y, |Λ n y| ≤ C)
    (hΛ : ∀ n y, Λ n y = ∫ z, Λ (n + 1) z ∂multiplicativeWalk μ y) {m n : ℕ} {a : M}
    (hm : μ.mconvolutionPower m {a} ≠ 0) (hn : μ.mconvolutionPower n {a} ≠ 0) : Λ m = Λ n := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this hn hm (le_of_not_ge hmn)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine funext fun z => le_antisymm ?_
    (add_le_of_eq_integral_succ_of_mconvolutionPower_apply_singleton_ne_zero hC hΛ hm hn m z)
  have h := add_le_of_eq_integral_succ_of_mconvolutionPower_apply_singleton_ne_zero
    (Λ := fun n y => -Λ n y) (fun n y => (abs_neg _).trans_le (hC n y))
    (fun n y => by rw [integral_neg, ← hΛ]) hm hn m z
  exact neg_le_neg_iff.1 h

end SpaceTime

variable (μ) in
/-- **Tail events of a random walk are invariant events.** Let `μ` be a probability measure on a
countable discrete monoid and `x` a left-regular element, for instance any element of a group. For
the random walk with step law `μ` started at `x`, every tail event agrees up to a null set with a
shift-invariant event. -/
theorem exists_measurableSet_invariants_ae_eq_multiplicativeWalk {x : M} (hx : IsLeftRegular x)
    {A : Set (ℕ → M)} (hA : MeasurableSet[pathTail M] A) :
    ∃ B : Set (ℕ → M), MeasurableSet[MeasurableSpace.invariants (shift M)] B ∧
      A =ᵐ[markovChainLaw (dirac x) (multiplicativeWalk μ)] B := by
  classical
  have : MeasurableMul₂ M := ⟨measurable_of_countable _⟩
  obtain ⟨Λ, -, hΛC, hΛ, hlim⟩ :=
    Kernel.exists_eq_integral_succ_ae_tendsto_of_measurable_pathTail (κ := multiplicativeWalk μ)
      (f := A.indicator 1) (measurable_const.indicator hA) (C := 1) fun ω => by
        by_cases h : ω ∈ A <;> simp [h]
  -- `u y` is the common value of `Λ n y` over the times `n` at which the walk can be at `y`.
  let u (y : M) : ℝ :=
    if h : ∃ n a, x * a = y ∧ μ.mconvolutionPower n {a} ≠ 0 then Λ h.choose y else 0
  have hu {n : ℕ} {a : M} (ha : μ.mconvolutionPower n {a} ≠ 0) : u (x * a) = Λ n (x * a) := by
    have h : ∃ n b, x * b = x * a ∧ μ.mconvolutionPower n {b} ≠ 0 := ⟨n, a, rfl, ha⟩
    obtain ⟨b, hb, hb0⟩ := h.choose_spec
    obtain rfl := hx hb
    simp only [u, dite_eq_left h]
    exact congrFun
      (eq_of_eq_integral_succ_of_mconvolutionPower_apply_singleton_ne_zero hΛC hΛ hb0 ha) _
  have hae : ∀ᵐ ω ∂markovChainLaw (dirac x) (multiplicativeWalk μ), ∀ n, u (ω n) = Λ n (ω n) := by
    refine ae_all_iff.2 fun n => ae_of_ae_map (f := fun ω : ℕ → M => ω n)
      (measurable_pi_apply n).aemeasurable (p := fun y => u y = Λ n y) ?_
    rw [markovChainLaw_multiplicativeWalk_map_eval,
      ae_map_iff (by fun_prop) (Set.to_countable _).measurableSet]
    exact ae_iff_of_countable.2 fun a ha => hu ha
  refine ⟨{ω | limsup (fun n => u (ω n)) atTop = 1},
    measurable_invariants_shift_limsup (measurable_of_countable u) (measurableSet_singleton 1),
    eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [hlim (dirac x), hae] with ω hω hu
  rw [Set.mem_ofPred_eq, (hω.congr fun n => (hu n).symm).limsup_eq]
  by_cases h : ω ∈ A <;> simp [h]

variable (μ) in
/-- For a random walk on a countable discrete monoid started at a left-regular element `x`, every
tail event has probability `0` or `1` exactly when every shift-invariant event does. -/
theorem pathTail_trivial_iff_invariants_trivial_multiplicativeWalk {x : M}
    (hx : IsLeftRegular x) :
    (∀ A, MeasurableSet[pathTail M] A → markovChainLaw (dirac x) (multiplicativeWalk μ) A = 0 ∨
        markovChainLaw (dirac x) (multiplicativeWalk μ) A = 1) ↔
      ∀ A, MeasurableSet[MeasurableSpace.invariants (shift M)] A →
        markovChainLaw (dirac x) (multiplicativeWalk μ) A = 0 ∨
          markovChainLaw (dirac x) (multiplicativeWalk μ) A = 1 := by
  refine ⟨fun h A hA => h A (invariants_shift_le_pathTail A hA), fun h A hA => ?_⟩
  obtain ⟨B, hB, hAB⟩ := exists_measurableSet_invariants_ae_eq_multiplicativeWalk μ hx hA
  rw [measure_congr hAB]
  exact h B hB

end Monoid

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
  (μ : Measure G) [IsProbabilityMeasure μ] [(multiplicativeWalk μ).IsIrreducible count]

/-- **The Liouville property is triviality of the tail.** For an irreducible random walk on a
countable group and any start `x`, every bounded harmonic function is constant exactly when every
tail event has probability `0` or `1`. The step law may have infinite entropy. -/
theorem hasLiouvilleProperty_iff_pathTail_trivial_multiplicativeWalk (x : G) :
    (multiplicativeWalk μ).HasLiouvilleProperty ↔ ∀ A, MeasurableSet[pathTail G] A →
      markovChainLaw (dirac x) (multiplicativeWalk μ) A = 0 ∨
        markovChainLaw (dirac x) (multiplicativeWalk μ) A = 1 := by
  have : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  exact (Kernel.hasLiouvilleProperty_iff_invariants_trivial x).trans
    (pathTail_trivial_iff_invariants_trivial_multiplicativeWalk μ (IsLeftRegular.all x)).symm

/-- **Kaimanovich–Vershik, Derriennic.** For an irreducible random walk on a countable group whose
step law `μ` has finite entropy, and for any start `x`, the following are equivalent: every
shift-invariant event has probability `0` or `1`; every bounded harmonic function is constant; the
Avez entropy of `μ` is `0`; every tail event has probability `0` or `1`. -/
theorem tfae_hasLiouvilleProperty_multiplicativeWalk
    (hH : countablePartitionEntropy μ id ≠ ∞) (x : G) :
    List.TFAE [
      ∀ A, MeasurableSet[MeasurableSpace.invariants (shift G)] A →
        markovChainLaw (dirac x) (multiplicativeWalk μ) A = 0 ∨
          markovChainLaw (dirac x) (multiplicativeWalk μ) A = 1,
      (multiplicativeWalk μ).HasLiouvilleProperty,
      μ.avezEntropy = 0,
      ∀ A, MeasurableSet[pathTail G] A →
        markovChainLaw (dirac x) (multiplicativeWalk μ) A = 0 ∨
          markovChainLaw (dirac x) (multiplicativeWalk μ) A = 1] := by
  have : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  tfae_have 2 ↔ 1 := Kernel.hasLiouvilleProperty_iff_invariants_trivial x
  tfae_have 2 ↔ 4 := hasLiouvilleProperty_iff_pathTail_trivial_multiplicativeWalk μ x
  tfae_have 4 ↔ 3 := forall_pathTail_markovChainLaw_eq_zero_or_one_iff_avezEntropy_eq_zero μ x hH
  tfae_finish

end Group

end MeasureTheory.Measure
