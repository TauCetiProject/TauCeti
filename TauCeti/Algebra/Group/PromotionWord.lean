/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import TauCeti.Algebra.BigOperators.Group.List

/-!
# The promotion and evacuation words

For a sequence `τ 0, τ 1, …` of elements of a monoid this file defines the words

* `δ_j = τ_0 τ_1 ⋯ τ_(j-1)` (`TauCeti.deltaWord`),
* `γ_j = δ_j δ_(j-1) ⋯ δ_1` (`TauCeti.gammaWord`),
* `γ*_j = (τ_(j-1) ⋯ τ_0) (τ_(j-1) ⋯ τ_1) ⋯ (τ_(j-1))` (`TauCeti.gammaStarWord`),

and proves the identities between them that hold when `τ_0, …, τ_(j-1)` square to `1` and `τ_i`,
`τ_k` commute for `|i - k| > 1`. No relation between the neighbours `τ_i`, `τ_(i+1)` is assumed; in
particular they need not satisfy the braid relation.

The motivating example is a finite poset with `p` elements, where `τ_i` exchanges the elements in
positions `i` and `i + 1` of a linear extension when they are incomparable, and fixes the linear
extension otherwise. Let a word act by applying its letters from left to right. Then `δ_(p-1)`,
`γ_(p-1)` and `γ*_(p-1)` act as Schützenberger's promotion, evacuation and dual evacuation, and the
identities below become his theorem on these operators. The product of `Equiv.Perm` applies the
rightmost letter first, so there `δ_(p-1)` is the inverse of promotion, while `γ_(p-1)` and
`γ*_(p-1)`, being involutions, are still evacuation and dual evacuation.

## Main results

* `TauCeti.gammaWord_sq`, `TauCeti.gammaStarWord_sq`: `γ_j² = 1` and `(γ*_j)² = 1`.
* `TauCeti.deltaWord_pow_succ_eq_gammaWord_mul_gammaStarWord`: `δ_j ^ (j + 1) = γ_j γ*_j`.
* `TauCeti.deltaWord_mul_gammaWord_mul_deltaWord`,
  `TauCeti.deltaWord_mul_gammaStarWord_mul_deltaWord`: `δ_j γ_j δ_j = γ_j` and
  `δ_j γ*_j δ_j = γ*_j`.
* `TauCeti.deltaWord_mul_prod_map_reverse_range`,
  `TauCeti.prod_map_reverse_range_mul_deltaWord`: the reversed word `τ_(j-1) ⋯ τ_1 τ_0` is a
  two-sided inverse of `δ_j`.
* `TauCeti.prod_map_reverse_range_eq_deltaWord`: `τ_(j-1) ⋯ τ_1 τ_0` is the word `δ_j` in the
  reversed sequence `τ_(j-1), …, τ_0`.
* `TauCeti.gammaStarWord_eq_gammaWord`: `γ*_j` is the word `γ_j` in the reversed sequence
  `τ_(j-1), …, τ_0`.

## References

* R. P. Stanley, *Promotion and evacuation*, Electron. J. Combin. 16(2) (2009), #R9, Lemma 2.2.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., §3.20, Lemma 3.20.2.
* M.-P. Schützenberger, *Promotion des morphismes d'ensembles ordonnés*, Discrete Math. 2 (1972),
  73–94.
* The definitions and the statements for groups follow C. Defant's Lean formalization
  https://github.com/AxiomMath/EnumerativeCombinatorics (Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, `EnumerativeCombinatorics/Definitions.lean` and
  `EnumerativeCombinatorics/Poset/Promotion/PromotionEvacuation.lean`: in particular
  `EnumerativeCombinatorics.prod_gammaWord_succ`, `prod_gammaWord_sq`,
  `prod_gammaStarWord_eq_mirror`, `prod_gammaStarWord_sq`, `prod_deltaWord_mul_prod_gammaWord` and
  `prod_deltaWord_pow`.
-/

public section

namespace TauCeti

variable {M N : Type*} [Monoid M] [Monoid N] (τ : ℕ → M)

/-- The word `δ_j = τ_0 τ_1 ⋯ τ_(j-1)`. -/
def deltaWord (j : ℕ) : M := ((List.range j).map τ).prod

/-- The word `γ_j = δ_j δ_(j-1) ⋯ δ_1`. -/
def gammaWord (j : ℕ) : M := ((List.range j).reverse.map fun i => deltaWord τ (i + 1)).prod

/-- The word `γ*_j`, the product over `k = 0, …, j - 1` of the words `τ_(j-1) τ_(j-2) ⋯ τ_k`. -/
def gammaStarWord (j : ℕ) : M :=
  ((List.range j).map fun k => ((List.range' k (j - k)).reverse.map τ).prod).prod

/-- The defining formula of `δ_j`. -/
theorem deltaWord_def (j : ℕ) : deltaWord τ j = ((List.range j).map τ).prod := (rfl)

/-- The defining formula of `γ_j`. -/
theorem gammaWord_def (j : ℕ) :
    gammaWord τ j = ((List.range j).reverse.map fun i => deltaWord τ (i + 1)).prod := (rfl)

/-- The defining formula of `γ*_j`. -/
theorem gammaStarWord_def (j : ℕ) :
    gammaStarWord τ j =
      ((List.range j).map fun k => ((List.range' k (j - k)).reverse.map τ).prod).prod := (rfl)

@[simp]
theorem deltaWord_zero : deltaWord τ 0 = 1 := by simp [deltaWord]

/-- `δ_(j+1) = δ_j τ_j`. -/
theorem deltaWord_succ (j : ℕ) : deltaWord τ (j + 1) = deltaWord τ j * τ j :=
  List.prod_range_succ τ j

/-- The word `τ_(k+m-1) ⋯ τ_(k+1) τ_k` is the word `δ_m` in the reversed sequence
`τ_(k+m-1), τ_(k+m-2), …`. -/
theorem prod_map_reverse_range'_eq_deltaWord (k m : ℕ) :
    ((List.range' k m).reverse.map τ).prod = deltaWord (fun i => τ (k + m - 1 - i)) m := by
  simp [deltaWord, List.reverse_range', Function.comp_def]

/-- The reversed word `τ_(j-1) ⋯ τ_1 τ_0` is the word `δ_j` in the reversed sequence
`τ_(j-1), …, τ_0`. -/
theorem prod_map_reverse_range_eq_deltaWord (j : ℕ) :
    ((List.range j).reverse.map τ).prod = deltaWord (fun i => τ (j - 1 - i)) j := by
  simpa [List.range_eq_range'] using prod_map_reverse_range'_eq_deltaWord τ 0 j

@[simp]
theorem gammaWord_zero : gammaWord τ 0 = 1 := by simp [gammaWord]

/-- `γ_(j+1) = δ_(j+1) γ_j`. -/
theorem gammaWord_succ (j : ℕ) : gammaWord τ (j + 1) = deltaWord τ (j + 1) * gammaWord τ j := by
  simp [gammaWord, List.range_succ]

@[simp]
theorem gammaStarWord_zero : gammaStarWord τ 0 = 1 := by simp [gammaStarWord]

/-- `γ*_(j+1)` is `τ_j τ_(j-1) ⋯ τ_0` followed by the word `γ*_j` in the shifted sequence
`τ_1, τ_2, …`. -/
theorem gammaStarWord_succ (j : ℕ) :
    gammaStarWord τ (j + 1) =
      ((List.range (j + 1)).reverse.map τ).prod * gammaStarWord (fun i => τ (i + 1)) j := by
  rw [gammaStarWord, List.prod_range_succ', gammaStarWord, Nat.sub_zero, ← List.range_eq_range']
  have hshift (k n : ℕ) :
      (List.range' k n).map (fun i => τ (i + 1)) = (List.range' (k + 1) n).map τ := by
    simp [List.range'_succ_left, Function.comp_def]
  simp only [List.map_reverse, hshift, Nat.succ_eq_add_one, Nat.add_sub_add_right]

/-- `γ*_j` is the word `γ_j` in the reversed sequence `τ_(j-1), …, τ_0`. -/
theorem gammaStarWord_eq_gammaWord (j : ℕ) :
    gammaStarWord τ j = gammaWord (fun i => τ (j - 1 - i)) j := by
  rw [gammaStarWord, gammaWord, prod_map_reverse_range_eq_deltaWord, deltaWord]
  refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
  have hk := List.mem_range.mp hk
  rw [prod_map_reverse_range'_eq_deltaWord, Nat.add_sub_cancel' hk.le,
    show j - 1 - k + 1 = j - k by omega]

section Map

variable {F : Type*} [FunLike F M N] [MonoidHomClass F M N] (f : F)

/-- A monoid homomorphism `f` sends the word `δ_j` in `τ` to the word `δ_j` in `f ∘ τ`. -/
@[simp]
theorem map_deltaWord (j : ℕ) : f (deltaWord τ j) = deltaWord (fun i => f (τ i)) j := by
  simp [deltaWord, map_list_prod, Function.comp_def]

/-- A monoid homomorphism `f` sends the word `γ_j` in `τ` to the word `γ_j` in `f ∘ τ`. -/
@[simp]
theorem map_gammaWord (j : ℕ) : f (gammaWord τ j) = gammaWord (fun i => f (τ i)) j := by
  simp [gammaWord, map_list_prod, Function.comp_def]

/-- A monoid homomorphism `f` sends the word `γ*_j` in `τ` to the word `γ*_j` in `f ∘ τ`. -/
@[simp]
theorem map_gammaStarWord (j : ℕ) : f (gammaStarWord τ j) = gammaStarWord (fun i => f (τ i)) j := by
  simp only [gammaStarWord_eq_gammaWord, map_gammaWord]

end Map

variable {τ} {σ : ℕ → M} {j : ℕ}

/-- The word `δ_j` depends only on `τ_0, …, τ_(j-1)`. -/
theorem deltaWord_congr (h : ∀ i < j, τ i = σ i) : deltaWord τ j = deltaWord σ j :=
  congrArg List.prod (List.map_congr_left <| by simpa using h)

/-- The word `γ_j` depends only on `τ_0, …, τ_(j-1)`. -/
theorem gammaWord_congr (h : ∀ i < j, τ i = σ i) : gammaWord τ j = gammaWord σ j :=
  congrArg List.prod <| List.map_congr_left <| by
    simpa using fun i hi => deltaWord_congr fun k hk => h k (by omega)

/-- The word `γ*_j` depends only on `τ_0, …, τ_(j-1)`. -/
theorem gammaStarWord_congr (h : ∀ i < j, τ i = σ i) : gammaStarWord τ j = gammaStarWord σ j := by
  rw [gammaStarWord_eq_gammaWord, gammaStarWord_eq_gammaWord]
  exact gammaWord_congr fun i hi => h _ (by omega)

/-- An element commuting with `τ_0, …, τ_(j-1)` commutes with `δ_j`. -/
theorem commute_deltaWord {x : M} (h : ∀ i < j, Commute x (τ i)) : Commute x (deltaWord τ j) :=
  Commute.list_prod_right _ _ <| by simpa using h

/-- An element commuting with `τ_0, …, τ_(j-1)` commutes with `γ_j`. -/
theorem commute_gammaWord {x : M} (h : ∀ i < j, Commute x (τ i)) : Commute x (gammaWord τ j) :=
  Commute.list_prod_right _ _ <| by
    simpa using fun i hi => commute_deltaWord fun k hk => h k (by omega)

/-- An element commuting with `τ_0, …, τ_(j-1)` commutes with `γ*_j`. -/
theorem commute_gammaStarWord {x : M} (h : ∀ i < j, Commute x (τ i)) :
    Commute x (gammaStarWord τ j) := by
  rw [gammaStarWord_eq_gammaWord]
  exact commute_gammaWord fun i hi => h _ (by omega)

/-- If `τ_0, …, τ_(j-1)` square to `1`, then `δ_j (τ_(j-1) ⋯ τ_1 τ_0) = 1`. -/
theorem deltaWord_mul_prod_map_reverse_range (hsq : ∀ i < j, τ i * τ i = 1) :
    deltaWord τ j * ((List.range j).reverse.map τ).prod = 1 := by
  simpa [deltaWord] using
    List.prod_map_reverse_mul_prod_map (f := τ) (g := τ) (l := (List.range j).reverse)
      (by simpa using hsq)

/-- If `τ_0, …, τ_(j-1)` square to `1`, then `(τ_(j-1) ⋯ τ_1 τ_0) δ_j = 1`. -/
theorem prod_map_reverse_range_mul_deltaWord (hsq : ∀ i < j, τ i * τ i = 1) :
    ((List.range j).reverse.map τ).prod * deltaWord τ j = 1 :=
  List.prod_map_reverse_mul_prod_map <| by simpa using hsq

/-- If `τ_0, …, τ_j` square to `1` and `τ_i`, `τ_k` commute for `|i - k| > 1`, then
`γ_(j+1) δ_(j+1) = γ_j`, which in a group says `γ_(j+1) = γ_j δ_(j+1)⁻¹`. -/
theorem gammaWord_succ_mul_deltaWord_succ (hsq : ∀ i ≤ j, τ i * τ i = 1)
    (hcomm : ∀ i k, i + 1 < k → k ≤ j → Commute (τ i) (τ k)) :
    gammaWord τ (j + 1) * deltaWord τ (j + 1) = gammaWord τ j := by
  induction j with
  | zero => simp [gammaWord_succ, deltaWord_succ, hsq]
  | succ j ih =>
    have hc : Commute (τ (j + 1)) (gammaWord τ j) :=
      commute_gammaWord fun i hi => (hcomm i (j + 1) (by omega) (by omega)).symm
    calc gammaWord τ (j + 2) * deltaWord τ (j + 2)
        = deltaWord τ (j + 2) * (gammaWord τ (j + 1) * deltaWord τ (j + 1)) * τ (j + 1) := by
          simp only [gammaWord_succ τ (j + 1), deltaWord_succ τ (j + 1), mul_assoc]
      _ = deltaWord τ (j + 1) * (τ (j + 1) * gammaWord τ j) * τ (j + 1) := by
          rw [ih (fun i hi => hsq i (by omega)) fun i k hik hk => hcomm i k hik (by omega),
            deltaWord_succ τ (j + 1), mul_assoc (deltaWord τ (j + 1))]
      _ = gammaWord τ (j + 1) := by
          rw [hc.eq, gammaWord_succ, mul_assoc, mul_assoc, hsq (j + 1) (by omega), mul_one]

/-- If `τ_0, …, τ_(j-1)` square to `1` and `τ_i`, `τ_k` commute for `|i - k| > 1`, then
`δ_j γ_j δ_j = γ_j`, which in a group says `δ_j γ_j = γ_j δ_j⁻¹`. -/
theorem deltaWord_mul_gammaWord_mul_deltaWord (hsq : ∀ i < j, τ i * τ i = 1)
    (hcomm : ∀ i k, i + 1 < k → k < j → Commute (τ i) (τ k)) :
    deltaWord τ j * gammaWord τ j * deltaWord τ j = gammaWord τ j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [mul_assoc, gammaWord_succ_mul_deltaWord_succ (fun i hi => hsq i (by omega))
      fun i k hik hk => hcomm i k hik (by omega), gammaWord_succ]

/-- If `τ_0, …, τ_(j-1)` square to `1` and `τ_i`, `τ_k` commute for `|i - k| > 1`, then
`γ_j² = 1`. -/
theorem gammaWord_sq (hsq : ∀ i < j, τ i * τ i = 1)
    (hcomm : ∀ i k, i + 1 < k → k < j → Commute (τ i) (τ k)) : gammaWord τ j ^ 2 = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sq]
    nth_rw 2 [gammaWord_succ]
    rw [← mul_assoc, gammaWord_succ_mul_deltaWord_succ (fun i hi => hsq i (by omega))
      fun i k hik hk => hcomm i k hik (by omega), ← sq]
    exact ih (fun i hi => hsq i (by omega)) fun i k hik hk => hcomm i k hik (by omega)

/-- If `τ_0, …, τ_(j-1)` square to `1` and `τ_i`, `τ_k` commute for `|i - k| > 1`, then
`(γ*_j)² = 1`. -/
theorem gammaStarWord_sq (hsq : ∀ i < j, τ i * τ i = 1)
    (hcomm : ∀ i k, i + 1 < k → k < j → Commute (τ i) (τ k)) : gammaStarWord τ j ^ 2 = 1 := by
  rw [gammaStarWord_eq_gammaWord]
  exact gammaWord_sq (fun i hi => hsq _ (by omega))
    fun i k hik hk => (hcomm _ _ (by omega) (by omega)).symm

/-- If `τ_0, …, τ_(j-1)` square to `1` and `τ_i`, `τ_k` commute for `|i - k| > 1`, then
`δ_j ^ (j + 1) = γ_j γ*_j`. -/
theorem deltaWord_pow_succ_eq_gammaWord_mul_gammaStarWord (hsq : ∀ i < j, τ i * τ i = 1)
    (hcomm : ∀ i k, i + 1 < k → k < j → Commute (τ i) (τ k)) :
    deltaWord τ j ^ (j + 1) = gammaWord τ j * gammaStarWord τ j := by
  let w (k : ℕ) : M := ((List.range' k (j - k)).reverse.map τ).prod
  have hw (k : ℕ) (hk : k ≤ j) : deltaWord τ j * w k = deltaWord τ k := by
    have hsplit : deltaWord τ j = deltaWord τ k * ((List.range' k (j - k)).map τ).prod := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp [deltaWord, List.prod_range_add, List.range'_eq_map_range, Function.comp_def]
    have hinv : ((List.range' k (j - k)).map τ).prod * w k = 1 := by
      simpa [w] using List.prod_map_reverse_mul_prod_map (f := τ) (g := τ)
        (l := (List.range' k (j - k)).reverse) fun i hi =>
          hsq i (by have := List.mem_range'_1.mp (List.mem_reverse.mp hi); omega)
    rw [hsplit, mul_assoc, hinv, mul_one]
  -- Multiplying `δ_j ^ (n + 1)` by the first `n + 1` factors of `γ*_j` leaves `γ_n`.
  have key (n : ℕ) (hn : n ≤ j) :
      deltaWord τ j ^ (n + 1) * ((List.range (n + 1)).map w).prod = gammaWord τ n := by
    induction n with
    | zero => simpa using hw 0 hn
    | succ n ih =>
      have hc : Commute (gammaWord τ n) (w (n + 1)) := by
        refine Commute.list_prod_right _ _ fun x hx => ?_
        simp only [List.mem_map, List.mem_reverse, List.mem_range'_1] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        exact (commute_gammaWord fun i hi => (hcomm i k (by omega) (by omega)).symm).symm
      calc deltaWord τ j ^ (n + 2) * ((List.range (n + 2)).map w).prod
          = deltaWord τ j * (deltaWord τ j ^ (n + 1) * ((List.range (n + 1)).map w).prod) *
              w (n + 1) := by
            rw [List.prod_range_succ w (n + 1), pow_succ']
            simp only [mul_assoc]
        _ = deltaWord τ j * w (n + 1) * gammaWord τ n := by
            rw [ih (by omega), mul_assoc, hc.eq, mul_assoc]
        _ = gammaWord τ (n + 1) := by rw [hw _ hn, gammaWord_succ]
  have hj : deltaWord τ j ^ (j + 1) * gammaStarWord τ j = gammaWord τ j := by
    rw [← key j (by omega), List.prod_range_succ]
    simp [w, gammaStarWord]
  rw [← hj, mul_assoc, ← sq, gammaStarWord_sq hsq hcomm, mul_one]

/-- If `τ_0, …, τ_(j-1)` square to `1` and `τ_i`, `τ_k` commute for `|i - k| > 1`, then
`δ_j γ*_j δ_j = γ*_j`, which in a group says `δ_j γ*_j = γ*_j δ_j⁻¹`. -/
theorem deltaWord_mul_gammaStarWord_mul_deltaWord (hsq : ∀ i < j, τ i * τ i = 1)
    (hcomm : ∀ i k, i + 1 < k → k < j → Commute (τ i) (τ k)) :
    deltaWord τ j * gammaStarWord τ j * deltaWord τ j = gammaStarWord τ j := by
  have h : gammaStarWord τ j = gammaWord τ j * deltaWord τ j ^ (j + 1) := by
    rw [deltaWord_pow_succ_eq_gammaWord_mul_gammaStarWord hsq hcomm, ← mul_assoc, ← sq,
      gammaWord_sq hsq hcomm, one_mul]
  calc deltaWord τ j * gammaStarWord τ j * deltaWord τ j
      = deltaWord τ j * gammaWord τ j * deltaWord τ j * deltaWord τ j ^ (j + 1) := by
        simp only [h, mul_assoc, pow_mul_comm']
    _ = gammaStarWord τ j := by rw [deltaWord_mul_gammaWord_mul_deltaWord hsq hcomm, h]

end TauCeti
