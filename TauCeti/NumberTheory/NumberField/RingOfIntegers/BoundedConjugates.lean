/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.FractionalIdeal.Operations
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Few integral vectors have bounded conjugates

Let `K` be a number field with `f′` infinite places and `ι` a finite set. A set of vectors in
`(𝓞 K) ^ ι` all of whose entries have absolute value at most `r` at every infinite place of `K` has
at most `(1 + 2r) ^ (2 · #ι · f′)` elements.

The proof is a pigeonhole argument. Put `m = ⌊2r⌋₊ + 1`. Two such vectors that are congruent
modulo `m` are equal: an entry of their difference is `m y` with `y ∈ 𝓞 K`, it has absolute value at
most `2r < m` at every place, while a nonzero `y` has a conjugate of absolute value at least `1`
(`NumberField.exists_conjugate_one_le_norm`). So the set injects into `(𝓞 K / m) ^ ι`, which has
`m ^ (#ι · [K : ℚ])` elements (`NumberField.RingOfIntegers.natCard_quotient_span_natCast`), and
`[K : ℚ] ≤ 2 f′`.

For a finitely generated `𝓞 K`-submodule of `K`, bounding the absolute values separately at each
infinite place also leaves a finite set. Clearing a common denominator reduces this to
finiteness of algebraic integers with bounded conjugates.

## Main results

* `NumberField.RingOfIntegers.finite_of_forall_infinitePlace_le`: such a set is finite.
* `NumberField.RingOfIntegers.ncard_le_floor_add_one_pow`: such a set has at most
  `(⌊2r⌋₊ + 1) ^ (#ι · [K : ℚ])` elements.
* `NumberField.RingOfIntegers.ncard_le_one_add_two_mul_pow`: such a set has at most
  `(1 + 2r) ^ (2 · #ι · f′)` elements.
* `NumberField.RingOfIntegers.encard_le_pow_of_forall_infinitePlace_le`: for `b ≥ 3`, when
  `r = b ^ m`, such a set has `encard` at most `b ^ ((m + 1) · 2 · #ι · f′)`.
* `NumberField.RingOfIntegers.encard_matrix_le_pow_of_forall_infinitePlace_le`: for `b ≥ 3`, a
  set of `ι₁ × ι₂` matrices over `𝓞 K` with entries bounded by `b ^ m` at every infinite place
  has `encard` at most `b ^ ((m + 1) · 2 · #ι₁ · #ι₂ · f′)`.
* `Submodule.FG.finite_setOf_forall_infinitePlace_le`: finitely generated submodules have finite
  subsets of elements bounded at every infinite place.

## References

* The statement is the count of integral vectors with bounded conjugates used in the folder `grh`
  of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (`New/Spanning/RemainingTerms/Box.lean`, `New.Filling.encard_le_of_isIntegral_norm_le`).
-/

public section

open Module
open scoped NumberField

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K] [NumberField K]

variable {ι : Type*} {S : Set (ι → 𝓞 K)} {r : ℝ}

/-- Two vectors over `𝓞 K` whose entries have absolute value at most `r` at every infinite place
and which are congruent modulo `⌊2r⌋₊ + 1` are equal. -/
private theorem eq_of_forall_sub_mem_span {v v' : ι → 𝓞 K}
    (hv : ∀ i (w : InfinitePlace K), w (v i) ≤ r) (hv' : ∀ i (w : InfinitePlace K), w (v' i) ≤ r)
    (h : ∀ i, v i - v' i ∈ Ideal.span {((⌊2 * r⌋₊ + 1 : ℕ) : 𝓞 K)}) : v = v' := by
  funext i
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (h i)
  by_contra hne
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (by rw [← hy, zero_mul]))
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm hy0
  have hsub : ‖σ (v i : K)‖ + ‖σ (v' i : K)‖ ≤ 2 * r := by
    linarith [hv i (.mk σ), hv' i (.mk σ), InfinitePlace.apply σ (v i : K),
      InfinitePlace.apply σ (v' i : K)]
  have hm : ((⌊2 * r⌋₊ + 1 : ℕ) : ℝ) ≤ ‖σ (v i : K) - σ (v' i : K)‖ := by
    have hyK : (v i : K) - v' i = y * ((⌊2 * r⌋₊ + 1 : ℕ) : K) := by
      simpa using congrArg (algebraMap (𝓞 K) K) hy.symm
    rw [← map_sub, hyK, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hσ
  push_cast at hm
  linarith [Nat.lt_floor_add_one (2 * r), norm_sub_le (σ (v i : K)) (σ (v' i : K))]

/-- Reduction modulo `⌊2r⌋₊ + 1` is injective on vectors over `𝓞 K` whose entries have absolute
value at most `r` at every infinite place. -/
private theorem injOn_quotient (hS : ∀ v ∈ S, ∀ i (w : InfinitePlace K), w (v i) ≤ r) :
    S.InjOn fun v i ↦ Ideal.Quotient.mk (Ideal.span {((⌊2 * r⌋₊ + 1 : ℕ) : 𝓞 K)}) (v i) :=
  fun _ hv _ hv' h ↦ eq_of_forall_sub_mem_span (hS _ hv) (hS _ hv') fun i ↦
    Ideal.Quotient.eq.mp (congr_fun h i)

variable [Finite ι]

/-- A set of vectors over `𝓞 K` whose entries have absolute value at most `r` at every infinite
place of `K` is finite. -/
theorem finite_of_forall_infinitePlace_le
    (hS : ∀ v ∈ S, ∀ i (w : InfinitePlace K), w (v i) ≤ r) : S.Finite :=
  Set.Finite.of_injOn (fun _ _ ↦ Set.mem_univ _) (injOn_quotient hS) Set.finite_univ

/-- A set of vectors in `(𝓞 K) ^ ι` whose entries have absolute value at most `r` at every
infinite place of `K` has at most `(⌊2r⌋₊ + 1) ^ (#ι · [K : ℚ])` elements. -/
theorem ncard_le_floor_add_one_pow (hS : ∀ v ∈ S, ∀ i (w : InfinitePlace K), w (v i) ≤ r) :
    S.ncard ≤ (⌊2 * r⌋₊ + 1) ^ (Nat.card ι * finrank ℚ K) := by
  calc S.ncard ≤ (Set.univ : Set (ι → 𝓞 K ⧸ Ideal.span {((⌊2 * r⌋₊ + 1 : ℕ) : 𝓞 K)})).ncard :=
        Set.ncard_le_ncard_of_injOn _ (fun _ _ ↦ Set.mem_univ _) (injOn_quotient hS)
    _ = (⌊2 * r⌋₊ + 1) ^ (Nat.card ι * finrank ℚ K) := by
        rw [Set.ncard_univ, Nat.card_fun, natCard_quotient_span_natCast, ← pow_mul']

/-- **Few integral vectors have bounded conjugates.** If `K` has `f′` infinite places, a set of
vectors in `(𝓞 K) ^ ι` whose entries have absolute value at most `r` at every infinite place of `K`
has at most `(1 + 2r) ^ (2 · #ι · f′)` elements. -/
theorem ncard_le_one_add_two_mul_pow (hS : ∀ v ∈ S, ∀ i (w : InfinitePlace K), w (v i) ≤ r) :
    (S.ncard : ℝ) ≤ (1 + 2 * r) ^ (2 * Nat.card ι * Fintype.card (InfinitePlace K)) := by
  rcases lt_or_ge r 0 with hr | hr
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have := ncard_le_floor_add_one_pow hS
      simp only [Nat.card_of_isEmpty, mul_zero, zero_mul, pow_zero] at this ⊢
      exact_mod_cast this
    · -- for `r < 0` no vector satisfies the bound, since absolute values are nonnegative
      have hS0 : S = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦
        (hr.trans_le (apply_nonneg (Classical.arbitrary (InfinitePlace K)) _)).not_ge
          (hS v hv hι.some _)
      rw [hS0, Set.ncard_empty, Nat.cast_zero]
      exact ((even_two_mul _).mul_right _).pow_nonneg _
  have hdeg : Nat.card ι * finrank ℚ K ≤ 2 * Nat.card ι * Fintype.card (InfinitePlace K) := by
    rw [mul_comm 2, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
    omega
  calc (S.ncard : ℝ) ≤ ((⌊2 * r⌋₊ + 1 : ℕ) : ℝ) ^ (Nat.card ι * finrank ℚ K) := by
        exact_mod_cast ncard_le_floor_add_one_pow hS
    _ ≤ (1 + 2 * r) ^ (Nat.card ι * finrank ℚ K) := by
        gcongr
        push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ 2 * r)]
    _ ≤ (1 + 2 * r) ^ (2 * Nat.card ι * Fintype.card (InfinitePlace K)) :=
        pow_le_pow_right₀ (by linarith) hdeg

/-- For a finite index type `ι` and a real base `b ≥ 3`, any set of vectors in `(𝓞 K) ^ ι` whose
entries have absolute value at most `b ^ m` at every infinite place of `K` has at most
`b ^ ((m + 1) · 2 · #ι · f′)` elements, where `f′` is the number of infinite places of `K`. -/
theorem encard_le_pow_of_forall_infinitePlace_le {b : ℝ} (hb : 3 ≤ b) {m : ℕ}
    (hS : ∀ v ∈ S, ∀ i (w : InfinitePlace K), w (v i) ≤ b ^ m) :
    S.encard ≤
      ENNReal.ofReal (b ^ ((m + 1) * (2 * Nat.card ι * Fintype.card (InfinitePlace K)))) := by
  have hfin : S.Finite := finite_of_forall_infinitePlace_le hS
  have hrad : 1 + 2 * b ^ m ≤ b ^ (m + 1) := by
    nlinarith [pow_succ b m, one_le_pow₀ (by linarith : 1 ≤ b) (n := m)]
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (S.ncard : ℝ)
      ≤ (1 + 2 * b ^ m) ^ (2 * Nat.card ι * Fintype.card (InfinitePlace K)) :=
        ncard_le_one_add_two_mul_pow hS
    _ ≤ (b ^ (m + 1)) ^ (2 * Nat.card ι * Fintype.card (InfinitePlace K)) :=
        pow_le_pow_left₀ (by positivity) hrad _
    _ = b ^ ((m + 1) * (2 * Nat.card ι * Fintype.card (InfinitePlace K))) := by
        rw [← pow_mul]

/-- For finite row and column index types `ι₁` and `ι₂` and a real base `b ≥ 3`, any set of
`ι₁ × ι₂` matrices over `𝓞 K` whose entries have absolute value at most `b ^ m` at every infinite
place of `K` has at most `b ^ ((m + 1) · 2 · #ι₁ · #ι₂ · f′)` elements, where `f′` is the number
of infinite places of `K`. -/
theorem encard_matrix_le_pow_of_forall_infinitePlace_le {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {b : ℝ} (hb : 3 ≤ b) {m : ℕ} {A : Set (Matrix ι₁ ι₂ (𝓞 K))}
    (hA : ∀ Z ∈ A, ∀ i j (w : InfinitePlace K), w (Z i j) ≤ b ^ m) :
    A.encard ≤ ENNReal.ofReal
      (b ^ ((m + 1) * (2 * (Nat.card ι₁ * Nat.card ι₂) * Fintype.card (InfinitePlace K)))) := by
  have hcount := encard_le_pow_of_forall_infinitePlace_le hb (S := Matrix.vec '' A) (m := m)
    fun _ hZ ⟨j, i⟩ w ↦ by
      obtain ⟨Z, hZA, rfl⟩ := hZ
      simp only [Matrix.vec_eq_uncurry, Function.uncurry_apply_pair]
      exact hA Z hZA i j w
  rw [Matrix.vec_bijective.injective.encard_image, Nat.card_prod,
    mul_comm (Nat.card ι₂)] at hcount
  exact hcount

end NumberField.RingOfIntegers

namespace Submodule.FG

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Within a finitely generated submodule over the ring of integers, bounds at all infinite
places leave only finitely many elements. -/
theorem finite_setOf_forall_infinitePlace_le {M : Submodule (𝓞 K) K} (hM : M.FG)
    (C : InfinitePlace K → ℝ) : {x ∈ M | ∀ w, w x ≤ C w}.Finite := by
  classical
  obtain ⟨r, hr, hclear⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors (𝓞 K)) hM
  let d := algebraMap (𝓞 K) K r
  let B := ∑ w : InfinitePlace K, max (w d * C w) 0
  apply Set.Finite.of_injOn (f := fun x : K ↦ d * x) _
    (mul_right_injective₀ ((IsFractionRing.injective (𝓞 K) K).ne
      (nonZeroDivisors.ne_zero hr))).injOn
    (Embeddings.finite_of_norm_le K ℂ B)
  rintro x ⟨hx, hbound⟩
  obtain ⟨y, hy⟩ := hclear x hx
  refine ⟨?_, fun σ ↦ ?_⟩
  · have h : (y : K) = d * x := by simpa [Algebra.smul_def, d] using hy
    simpa only [h] using y.isIntegral_coe
  · let w := InfinitePlace.mk σ
    rw [← InfinitePlace.apply σ, map_mul]
    calc w d * w x ≤ w d * C w := mul_le_mul_of_nonneg_left (hbound w) (apply_nonneg _ _)
      _ ≤ max (w d * C w) 0 := le_max_left _ _
      _ ≤ B := Finset.single_le_sum (fun w _ ↦ le_max_right (w d * C w) 0)
        (Finset.mem_univ w)

end Submodule.FG
