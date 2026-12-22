/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import TauCeti.Dynamics.Expansive
public import TauCeti.Dynamics.Specification.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

/-!
# Weak specification and positive topological entropy

An expansive map with weak specification on an infinite space has positive topological entropy.

By expansivity, at a fixed scale `δ` there are arbitrarily large finite sets of points whose orbits
are pairwise separated before a common time `L`. Let `τ` be the gap bound of weak specification at
the scale `δ / 4`, and take `2 (τ + 1)` such points. For every word of length `k` in these points,
weak specification gives an orbit following the corresponding `k` segments of length `L`, with gaps
at most `τ`. There are `(2 (τ + 1)) ^ k` words and at most `(τ + 1) ^ k` lists of gaps, so some
`2 ^ k` words have the same gaps. Their shadowing orbits are separated before the time `k (L + τ)`,
so the entropy is at least `log 2 / (L + τ)`.

## Main results

* `TauCeti.HasWeakSpecification.coverEntropy_pos_of_isExpansive`: positive entropy for an expansive
  permutation of an infinite space with weak specification.
* `TauCeti.HasWeakSpecification.coverEntropy_pos_of_isPositivelyExpansive`: the same for a
  positively expansive map.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Remark 4.4.
-/

public section

open Dynamics ExpGrowth Function Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {δ : ℝ}

/-- If the orbits of `y` and `y'` follow two different words in points that are pairwise separated
before the time `L`, with the same gaps `gap i ≤ τ`, then they are separated. -/
private theorem exists_lt_dist_of_shadowing {τ L k : ℕ} {ι : Type*} {x : ι → X}
    (hx : ∀ i j, i ≠ j → ∃ n < L, δ < dist (T^[n] (x i)) (T^[n] (x j)))
    {w w' : Fin k → ι} (hne : w ≠ w') {gap : Fin k → ℕ} (hgap : ∀ i, gap i ≤ τ) {y y' : X}
    (hy : ∀ i, ∀ n < L,
      dist (T^[(∑ l ∈ Finset.Iio i, (L + gap l)) + n] y) (T^[n] (x (w i))) < δ / 4)
    (hy' : ∀ i, ∀ n < L,
      dist (T^[(∑ l ∈ Finset.Iio i, (L + gap l)) + n] y') (T^[n] (x (w' i))) < δ / 4) :
    ∃ t < (L + τ) * k, δ / 2 < dist (T^[t] y) (T^[t] y') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  obtain ⟨n, hn, hlt⟩ := hx _ _ hi
  refine ⟨(∑ l ∈ Finset.Iio i, (L + gap l)) + n, ?_, ?_⟩
  · have hsum : ∑ l ∈ Finset.Iio i, (L + gap l) ≤ i * (L + τ) :=
      (Finset.sum_le_card_nsmul _ _ (L + τ) fun l _ ↦
        Nat.add_le_add_left (hgap l) L).trans_eq (by simp)
    nlinarith [i.isLt]
  · linarith [hy i n hn, hy' i n hn,
      dist_triangle4_left (T^[(∑ l ∈ Finset.Iio i, (L + gap l)) + n] y)
        (T^[(∑ l ∈ Finset.Iio i, (L + gap l)) + n] y') (T^[n] (x (w i))) (T^[n] (x (w' i)))]

/-- With weak specification, `2 (τ + 1)` points that are pairwise separated before the time `L`
give nets of `2 ^ k` points at the times `(L + τ) k`. -/
private theorem two_pow_le_netMaxcard (hδ : 0 < δ) {τ L : ℕ}
    (hspec : ∀ (k : ℕ) (x : Fin k → X) (length : Fin k → ℕ),
      ∃ (y : X) (gap : Fin k → ℕ), (∀ i, gap i ≤ τ) ∧
        ∀ i n, n < length i →
          dist (T^[(∑ l ∈ Finset.Iio i, (length l + gap l)) + n] y) (T^[n] (x i)) < δ / 4)
    {x : Fin (2 * (τ + 1)) → X}
    (hx : ∀ i j, i ≠ j → ∃ n < L, δ < dist (T^[n] (x i)) (T^[n] (x j))) (k : ℕ) :
    ((2 ^ k : ℕ) : ℕ∞) ≤ netMaxcard T univ {p | dist p.1 p.2 < δ / 4} ((L + τ) * k) := by
  classical
  -- the shadowing points `y w` of the words `w`, and their gaps
  choose y gap hgap hy using fun w : Fin k → Fin (2 * (τ + 1)) ↦ hspec k (x ∘ w) fun _ ↦ L
  let g (w : Fin k → Fin (2 * (τ + 1))) (i : Fin k) : Fin (τ + 1) :=
    ⟨gap w i, Nat.lt_succ_iff.2 (hgap w i)⟩
  obtain ⟨c, hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card g (n := 2 ^ k)
    (by simp [mul_pow, mul_comm])
  have hsep {w w' : Fin k → Fin (2 * (τ + 1))} (hw : g w = g w') (hne : w ≠ w') :
      ∃ t < (L + τ) * k, δ / 2 < dist (T^[t] (y w)) (T^[t] (y w')) :=
    exists_lt_dist_of_shadowing hx hne (hgap w) (hy w) fun i n hn ↦ by
      rw [show gap w = gap w' from funext fun l ↦ congrArg Fin.val (congrFun hw l)]
      exact hy w' i n hn
  let s : Finset (Fin k → Fin (2 * (τ + 1))) := {w | g w = c}
  have hs {w : Fin k → Fin (2 * (τ + 1))} (hw : w ∈ s) : g w = c := (Finset.mem_filter.1 hw).2
  have hdisj {w w' : Fin k → Fin (2 * (τ + 1))} (hw : w ∈ s) (hw' : w' ∈ s) (hne : w ≠ w')
      (z : X) (h₁ : ∀ t < (L + τ) * k, dist (T^[t] (y w)) (T^[t] z) < δ / 4)
      (h₂ : ∀ t < (L + τ) * k, dist (T^[t] (y w')) (T^[t] z) < δ / 4) : False := by
    obtain ⟨t, ht, hlt⟩ := hsep ((hs hw).trans (hs hw').symm) hne
    linarith [h₁ t ht, h₂ t ht, dist_triangle_right (T^[t] (y w)) (T^[t] (y w')) (T^[t] z)]
  have hinj : InjOn y s := fun w hw w' hw' h ↦ by
    by_contra hne
    obtain ⟨t, -, hlt⟩ := hsep ((hs hw).trans (hs hw').symm) hne
    rw [h, dist_self] at hlt
    linarith
  have hnet : IsDynNetIn T univ {p | dist p.1 p.2 < δ / 4} ((L + τ) * k)
      (s.image y : Set X) := by
    refine ⟨subset_univ _, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
    refine Set.disjoint_left.2 fun z hz hz' ↦ hdisj hw hw' (fun h ↦ hne (h ▸ rfl)) z ?_ ?_
    · simpa only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_ofPred_eq] using hz
    · simpa only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_ofPred_eq] using hz'
  refine le_trans ?_ hnet.card_le_netMaxcard
  rw [Finset.card_image_of_injOn hinj]
  exact_mod_cast hc

/-- A map with weak specification, such that at some scale `δ > 0` there are arbitrarily large
finite sets of points with pairwise separated orbits, has positive topological entropy. -/
private theorem coverEntropy_pos_of_separated (h : HasWeakSpecification T) (hδ : 0 < δ)
    (hsep : ∀ q : ℕ, ∃ (x : Fin q → X) (L : ℕ),
      ∀ i j, i ≠ j → ∃ n < L, δ < dist (T^[n] (x i)) (T^[n] (x j))) :
    0 < coverEntropy T univ := by
  obtain ⟨τ, hτ⟩ := hasWeakSpecification_iff.1 h (δ / 4) (by positivity)
  obtain ⟨x, L, hx⟩ := hsep (2 * (τ + 1))
  have hL : L ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn, -⟩ := hx ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    omega
  refine lt_of_lt_of_le ?_ (netEntropyEntourage_le_coverEntropy (T := T) (F := univ)
    (Metric.dist_mem_uniformity (show 0 < δ / 4 by positivity)))
  refine lt_of_lt_of_le ?_ (netEntropyInfEntourage_le_netEntropyEntourage _ _ _)
  by_contra! hle
  have hmono : Monotone fun n : ℕ ↦
      (netMaxcard T univ {p | dist p.1 p.2 < δ / 4} n : ℝ≥0∞) :=
    fun _ _ hmn ↦ ENat.toENNReal_mono (netMaxcard_monotone_time _ _ _ hmn)
  have hgrow : ENNReal.log 2 ≤ ((L + τ : ℕ) : EReal) *
      netEntropyInfEntourage T univ {p | dist p.1 p.2 < δ / 4} := by
    rw [netEntropyInfEntourage, ← hmono.expGrowthInf_comp_mul (by omega), ← expGrowthInf_pow]
    refine expGrowthInf_monotone fun k ↦ ?_
    simpa using ENat.toENNReal_le.2 (two_pow_le_netMaxcard hδ hτ hx k)
  have hlog : 0 < ENNReal.log 2 := ENNReal.zero_lt_log_iff.2 (by norm_num)
  exact absurd (hgrow.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)) hlog.not_ge

/-- **Positive entropy.** An expansive permutation with weak specification of an infinite space has
positive topological entropy. -/
theorem HasWeakSpecification.coverEntropy_pos_of_isExpansive [Infinite X] {T : Equiv.Perm X}
    (h : HasWeakSpecification T) (hexp : IsExpansive T δ) (hδ : 0 < δ) :
    0 < coverEntropy T univ := by
  refine coverEntropy_pos_of_separated h hδ fun q ↦ ?_
  let x : Fin q ↪ X := (Fin.valEmbedding).trans (Infinite.natEmbedding X)
  choose n hn using fun p : {p : Fin q × Fin q // p.1 ≠ p.2} ↦
    hexp.exists_lt_dist (x.injective.ne p.property)
  -- all separation times lie in `[-N, N]`; start the orbits at the time `-N`
  obtain ⟨N, hN⟩ := (finite_range fun p ↦ (n p).natAbs).bddAbove
  refine ⟨fun i ↦ (T ^ (-(N : ℤ))) (x i), 2 * N + 1, fun i j hij ↦ ?_⟩
  have hle : (n ⟨(i, j), hij⟩).natAbs ≤ N := hN (mem_range_self _)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n ⟨(i, j), hij⟩ + N :=
    ⟨(n ⟨(i, j), hij⟩ + N).toNat, by omega⟩
  have hT (z : X) : T^[m] ((T ^ (-(N : ℤ))) z) = (T ^ n ⟨(i, j), hij⟩) z := by
    rw [Equiv.Perm.iterate_eq_pow, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, hm,
      add_neg_cancel_right]
  refine ⟨m, by omega, ?_⟩
  rw [hT, hT]
  exact hn ⟨(i, j), hij⟩

/-- A positively expansive map with weak specification of an infinite space has positive topological
entropy. -/
theorem HasWeakSpecification.coverEntropy_pos_of_isPositivelyExpansive [Infinite X]
    (h : HasWeakSpecification T) (hexp : IsPositivelyExpansive T δ) (hδ : 0 < δ) :
    0 < coverEntropy T univ := by
  refine coverEntropy_pos_of_separated h hδ fun q ↦ ?_
  let x : Fin q ↪ X := (Fin.valEmbedding).trans (Infinite.natEmbedding X)
  choose n hn using fun p : {p : Fin q × Fin q // p.1 ≠ p.2} ↦
    hexp.exists_lt_dist (x.injective.ne p.property)
  obtain ⟨N, hN⟩ := (finite_range n).bddAbove
  exact ⟨x, N + 1, fun i j hij ↦
    ⟨_, Nat.lt_succ_iff.2 (hN (mem_range_self ⟨(i, j), hij⟩)), hn ⟨(i, j), hij⟩⟩⟩

end TauCeti
