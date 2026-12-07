/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Cumulant.Series
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.NoncrossingPartition.Catalan

/-!
# Free cumulants of order three and four

Let `φ : A → R` be a function on a monoid (in free probability, a linear functional on an
algebra). The free cumulants of order one and two are the mean and the covariance
(`TauCeti.freeCumulant_singleton`, `TauCeti.freeCumulant_pair`). This file gives the closed forms
of the cumulants of order three and four in terms of the moments of `φ`, for distinct arguments
and for a single repeated argument, together with the inverse formulas expressing the third and
fourth moments of an element through its cumulants. These are the expansions
`κ_n = ∑_{π ∈ NC(n)} μ(π, 1_n) φ_π` of `TauCeti.freeCumulant_eq_sum_mu_mul_partitionMoment` made
explicit for `n = 3` and `n = 4`.

For three arguments every partition is noncrossing, and the formula has the shape of the classical
third joint cumulant. For four arguments the crossing partition `{1, 3}{2, 4}` is missing from
`NC(4)`, so no term `φ(a₁a₃)φ(a₂a₄)` occurs, and the coefficients are the values `μ(π, 1₄)` of the
Möbius function of `NC(4)`: `1` for the partition into one part, `-1` for the four partitions with
a part of size three and for `{1, 2}{3, 4}` and `{1, 4}{2, 3}`, `2` for the four partitions into a
pair of cyclically adjacent positions and two singletons, `1` for the two partitions into `{1, 3}`
or `{2, 4}` and two singletons, and `-5` for the partition into singletons. For a single centred
element this gives `κ₄ = m₄ - 2m₂²`, against the classical fourth cumulant `m₄ - 3m₂²`.

## Main results

* `TauCeti.freeCumulant_triple`, `TauCeti.freeCumulant_quadruple` — the free cumulants of three and
  four letters at positions `i < j < k` and `i < j < k < l`, in terms of moments.
* `TauCeti.freeCumulant_const_of_card_eq_three`, `TauCeti.freeCumulant_const_of_card_eq_four` —
  for a constant word, `κ₃ = m₃ - 3m₂m₁ + 2m₁³` and `κ₄ = m₄ - 4m₃m₁ - 2m₂² + 10m₂m₁² - 5m₁⁴`
  with `mₖ = φ (x ^ k)`.
* `TauCeti.coeff_three_freeCumulantSeries`, `TauCeti.coeff_four_freeCumulantSeries` — the same
  formulas for the coefficients of the free cumulant series.
* `TauCeti.apply_pow_three_eq_coeff_freeCumulantSeries`,
  `TauCeti.apply_pow_four_eq_coeff_freeCumulantSeries` — conversely, `m₃ = κ₃ + 3κ₂κ₁ + κ₁³` and
  `m₄ = κ₄ + 4κ₃κ₁ + 2κ₂² + 6κ₂κ₁² + κ₁⁴`.

## Implementation notes

`NC(3)` and `NC(4)` are listed explicitly (five and fourteen partitions, a complete list since
`|NC(n)| = catalan n`), and the moment–cumulant formula is solved for the cumulant of the partition
into one part. The general positions are reduced to `Fin 3` and `Fin 4` by
`TauCeti.freeCumulant_comp_of_strictMonoOn`.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 11.
-/

public section

open Finset PowerSeries

namespace TauCeti

variable {R A α : Type*} [CommRing R] [Monoid A] [LinearOrder α] (φ : A → R)

/-- The five noncrossing partitions of three positions. -/
private def nc3 : Fin 5 → NoncrossingPartition (univ : Finset (Fin 3)) :=
  ![⟨⟨{{0}, {1}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 2}, {1}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1, 2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{univ}, by decide, by decide, by decide⟩, by decide⟩]

/-- The list `nc3` is all of `NC(3)`: its five entries are distinct and `|NC(3)| = catalan 3 = 5`.
-/
private theorem nc3_bijective : Function.Bijective nc3 :=
  (Fintype.bijective_iff_injective_and_card nc3).2
    ⟨by decide, by rw [NoncrossingPartition.card_fin_eq_catalan, catalan_three, Fintype.card_fin]⟩

/-- The fourteen noncrossing partitions of four positions: all partitions of four positions except
the crossing pairing `{0, 2}{1, 3}`. -/
private def nc4 : Fin 14 → NoncrossingPartition (univ : Finset (Fin 4)) :=
  ![⟨⟨{{0}, {1}, {2}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1}, {2}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 2}, {1}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 3}, {1}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1, 2}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1, 3}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1}, {2, 3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1}, {2, 3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 3}, {1, 2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1, 2}, {3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 1, 3}, {2}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0, 2, 3}, {1}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{{0}, {1, 2, 3}}, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨{univ}, by decide, by decide, by decide⟩, by decide⟩]

/-- The list `nc4` is all of `NC(4)`: its fourteen entries are distinct and
`|NC(4)| = catalan 4 = 14`. -/
private theorem nc4_bijective : Function.Bijective nc4 :=
  (Fintype.bijective_iff_injective_and_card nc4).2
    ⟨by decide, by
      rw [NoncrossingPartition.card_fin_eq_catalan, Nat.catalan_four, Fintype.card_fin]⟩

/-- The third free cumulant `κ₃(a₀, a₁, a₂)` of a word indexed by `Fin 3`. -/
private theorem freeCumulant_univ_fin_three (a : Fin 3 → A) :
    freeCumulant φ a univ = φ (a 0 * a 1 * a 2) - φ (a 0 * a 1) * φ (a 2) -
      φ (a 0 * a 2) * φ (a 1) - φ (a 0) * φ (a 1 * a 2) + 2 * φ (a 0) * φ (a 1) * φ (a 2) := by
  -- Expand the moment–cumulant formula over the five partitions of `nc3` and solve for the term
  -- of the partition into one part.
  have h := apply_prod_ofFn_eq_sum_prod_freeCumulant φ (n := 3) (by norm_num) a
  rw [← Fintype.sum_bijective nc3 nc3_bijective _ _ fun _ => rfl] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nc3, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.reduceSucc] at h
  simp (disch := decide) only [prod_insert, prod_singleton] at h
  simp only [freeCumulant_singleton,
    freeCumulant_pair φ a (by decide : (0 : Fin 3) < 1),
    freeCumulant_pair φ a (by decide : (0 : Fin 3) < 2),
    freeCumulant_pair φ a (by decide : (1 : Fin 3) < 2)] at h
  -- Reassociate the products inside `φ` so that both sides use the same atoms.
  simp only [mul_assoc] at h ⊢
  linear_combination -h

/-- The third free cumulant: for positions `i < j < k`,
`κ₃(a_i, a_j, a_k) = φ(a_i a_j a_k) - φ(a_i a_j)φ(a_k) - φ(a_i a_k)φ(a_j) - φ(a_i)φ(a_j a_k)
+ 2φ(a_i)φ(a_j)φ(a_k)`. -/
theorem freeCumulant_triple (a : α → A) {i j k : α} (hij : i < j) (hjk : j < k) :
    freeCumulant φ a {i, j, k} = φ (a i * a j * a k) - φ (a i * a j) * φ (a k) -
      φ (a i * a k) * φ (a j) - φ (a i) * φ (a j * a k) + 2 * φ (a i) * φ (a j) * φ (a k) := by
  have he : StrictMono ![i, j, k] := by
    simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hij, hjk]
  have himg : (univ : Finset (Fin 3)).image ![i, j, k] = {i, j, k} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [← himg, ← freeCumulant_comp_of_strictMonoOn φ (he.strictMonoOn _),
    freeCumulant_univ_fin_three]
  simp only [Function.comp_apply, Matrix.cons_val]

/-- The fourth free cumulant `κ₄(a₀, a₁, a₂, a₃)` of a word indexed by `Fin 4`. -/
private theorem freeCumulant_univ_fin_four (a : Fin 4 → A) :
    freeCumulant φ a univ = φ (a 0 * a 1 * a 2 * a 3)
      - φ (a 0 * a 1 * a 2) * φ (a 3) - φ (a 0 * a 1 * a 3) * φ (a 2)
      - φ (a 0 * a 2 * a 3) * φ (a 1) - φ (a 0) * φ (a 1 * a 2 * a 3)
      - φ (a 0 * a 1) * φ (a 2 * a 3) - φ (a 0 * a 3) * φ (a 1 * a 2)
      + 2 * φ (a 0 * a 1) * φ (a 2) * φ (a 3) + 2 * φ (a 0) * φ (a 1 * a 2) * φ (a 3)
      + 2 * φ (a 0) * φ (a 1) * φ (a 2 * a 3) + 2 * φ (a 0 * a 3) * φ (a 1) * φ (a 2)
      + φ (a 0 * a 2) * φ (a 1) * φ (a 3) + φ (a 0) * φ (a 1 * a 3) * φ (a 2)
      - 5 * φ (a 0) * φ (a 1) * φ (a 2) * φ (a 3) := by
  -- Expand the moment–cumulant formula over the fourteen partitions of `nc4`, write the cumulants
  -- of the proper parts through moments, and solve for the term of the partition into one part.
  have h := apply_prod_ofFn_eq_sum_prod_freeCumulant φ (n := 4) (by norm_num) a
  rw [← Fintype.sum_bijective nc4 nc4_bijective _ _ fun _ => rfl] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, nc4, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Fin.reduceSucc] at h
  simp (disch := decide) only [prod_insert, prod_singleton] at h
  simp only [freeCumulant_singleton,
    freeCumulant_pair φ a (by decide : (0 : Fin 4) < 1),
    freeCumulant_pair φ a (by decide : (0 : Fin 4) < 2),
    freeCumulant_pair φ a (by decide : (0 : Fin 4) < 3),
    freeCumulant_pair φ a (by decide : (1 : Fin 4) < 2),
    freeCumulant_pair φ a (by decide : (1 : Fin 4) < 3),
    freeCumulant_pair φ a (by decide : (2 : Fin 4) < 3),
    freeCumulant_triple φ a (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2),
    freeCumulant_triple φ a (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3),
    freeCumulant_triple φ a (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3),
    freeCumulant_triple φ a (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)] at h
  -- Reassociate the products inside `φ` so that both sides use the same atoms.
  simp only [mul_assoc] at h ⊢
  linear_combination -h

/-- The fourth free cumulant: for positions `i < j < k < l`, `κ₄(a_i, a_j, a_k, a_l)` is the
explicit form of `∑_{π ∈ NC(4)} μ(π, 1₄) φ_π`. The partition into one part has coefficient `1`;
the four partitions with a part of size three and the pairings `{i, j}{k, l}` and `{i, l}{j, k}`
have coefficient `-1`; a pair of cyclically adjacent positions with two singletons has
coefficient `2`; the pairs `{i, k}` and `{j, l}` with two singletons have coefficient `1`; the
partition into singletons has coefficient `-5`. The crossing pairing `{i, k}{j, l}` does not
occur. -/
theorem freeCumulant_quadruple (a : α → A) {i j k l : α} (hij : i < j) (hjk : j < k)
    (hkl : k < l) :
    freeCumulant φ a {i, j, k, l} = φ (a i * a j * a k * a l)
      - φ (a i * a j * a k) * φ (a l) - φ (a i * a j * a l) * φ (a k)
      - φ (a i * a k * a l) * φ (a j) - φ (a i) * φ (a j * a k * a l)
      - φ (a i * a j) * φ (a k * a l) - φ (a i * a l) * φ (a j * a k)
      + 2 * φ (a i * a j) * φ (a k) * φ (a l) + 2 * φ (a i) * φ (a j * a k) * φ (a l)
      + 2 * φ (a i) * φ (a j) * φ (a k * a l) + 2 * φ (a i * a l) * φ (a j) * φ (a k)
      + φ (a i * a k) * φ (a j) * φ (a l) + φ (a i) * φ (a j * a l) * φ (a k)
      - 5 * φ (a i) * φ (a j) * φ (a k) * φ (a l) := by
  have he : StrictMono ![i, j, k, l] := by
    simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hij, hjk, hkl]
  have himg : (univ : Finset (Fin 4)).image ![i, j, k, l] = {i, j, k, l} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [← himg, ← freeCumulant_comp_of_strictMonoOn φ (he.strictMonoOn _),
    freeCumulant_univ_fin_four]
  simp only [Function.comp_apply, Matrix.cons_val]

/-- The third coefficient of the free cumulant series is
`κ₃(a, a, a) = φ (a ^ 3) - 3 φ (a ^ 2) φ a + 2 (φ a) ^ 3`. -/
theorem coeff_three_freeCumulantSeries (a : A) :
    coeff 3 (freeCumulantSeries φ a) = φ (a ^ 3) - 3 * φ (a ^ 2) * φ a + 2 * φ a ^ 3 := by
  rw [coeff_freeCumulantSeries, freeCumulant_univ_fin_three]
  simp only [pow_succ, pow_zero, one_mul]
  ring

/-- The fourth coefficient of the free cumulant series is
`κ₄(a, a, a, a) = φ (a ^ 4) - 4 φ (a ^ 3) φ a - 2 φ (a ^ 2) ^ 2 + 10 φ (a ^ 2) (φ a) ^ 2
- 5 (φ a) ^ 4`. -/
theorem coeff_four_freeCumulantSeries (a : A) :
    coeff 4 (freeCumulantSeries φ a) = φ (a ^ 4) - 4 * φ (a ^ 3) * φ a - 2 * φ (a ^ 2) ^ 2 +
      10 * φ (a ^ 2) * φ a ^ 2 - 5 * φ a ^ 4 := by
  rw [coeff_freeCumulantSeries, freeCumulant_univ_fin_four]
  simp only [pow_succ, pow_zero, one_mul]
  ring

/-- The third free cumulant of a constant word is
`κ₃(x, x, x) = φ (x ^ 3) - 3 φ (x ^ 2) φ x + 2 (φ x) ^ 3`. -/
theorem freeCumulant_const_of_card_eq_three (x : A) {B : Finset α} (hB : #B = 3) :
    freeCumulant φ (fun _ => x) B = φ (x ^ 3) - 3 * φ (x ^ 2) * φ x + 2 * φ x ^ 3 := by
  rw [freeCumulant_const_eq_coeff_freeCumulantSeries, hB, coeff_three_freeCumulantSeries]

/-- The fourth free cumulant of a constant word is
`κ₄(x, x, x, x) = φ (x ^ 4) - 4 φ (x ^ 3) φ x - 2 φ (x ^ 2) ^ 2 + 10 φ (x ^ 2) (φ x) ^ 2
- 5 (φ x) ^ 4`. -/
theorem freeCumulant_const_of_card_eq_four (x : A) {B : Finset α} (hB : #B = 4) :
    freeCumulant φ (fun _ => x) B = φ (x ^ 4) - 4 * φ (x ^ 3) * φ x - 2 * φ (x ^ 2) ^ 2 +
      10 * φ (x ^ 2) * φ x ^ 2 - 5 * φ x ^ 4 := by
  rw [freeCumulant_const_eq_coeff_freeCumulantSeries, hB, coeff_four_freeCumulantSeries]

/-- The third moment through the free cumulants `κₙ = coeff n (freeCumulantSeries φ a)`:
`φ (a ^ 3) = κ₃ + 3 κ₂ κ₁ + κ₁ ^ 3`. -/
theorem apply_pow_three_eq_coeff_freeCumulantSeries (a : A) :
    φ (a ^ 3) = coeff 3 (freeCumulantSeries φ a) +
      3 * coeff 2 (freeCumulantSeries φ a) * coeff 1 (freeCumulantSeries φ a) +
        coeff 1 (freeCumulantSeries φ a) ^ 3 := by
  rw [coeff_three_freeCumulantSeries, coeff_two_freeCumulantSeries,
    coeff_one_freeCumulantSeries]
  ring

/-- The fourth moment through the free cumulants `κₙ = coeff n (freeCumulantSeries φ a)`:
`φ (a ^ 4) = κ₄ + 4 κ₃ κ₁ + 2 κ₂ ^ 2 + 6 κ₂ κ₁ ^ 2 + κ₁ ^ 4`. -/
theorem apply_pow_four_eq_coeff_freeCumulantSeries (a : A) :
    φ (a ^ 4) = coeff 4 (freeCumulantSeries φ a) +
      4 * coeff 3 (freeCumulantSeries φ a) * coeff 1 (freeCumulantSeries φ a) +
        2 * coeff 2 (freeCumulantSeries φ a) ^ 2 +
          6 * coeff 2 (freeCumulantSeries φ a) * coeff 1 (freeCumulantSeries φ a) ^ 2 +
            coeff 1 (freeCumulantSeries φ a) ^ 4 := by
  rw [coeff_four_freeCumulantSeries, coeff_three_freeCumulantSeries,
    coeff_two_freeCumulantSeries, coeff_one_freeCumulantSeries]
  ring

end TauCeti
