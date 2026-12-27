/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import TauCeti.Algebra.Polynomial.Reverse.Truncation
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Data.Fin.PartialProd

/-!
# The lattice-path polynomials of a composition

A signed unit path of length `n` is a function `Γ : {0, …, n} → ℤ` with `Γ 0 = 0` and
`|Γ (i + 1) - Γ i| = 1` (`TauCeti.signedUnitPaths`). Write `N(Γ)` for the set of times
`0 < j < n` with `Γ j < 0` (`TauCeti.negativeTimes`) and `d⁺(Γ)` for the number of up steps
(`TauCeti.upStepCount`). For a composition `α = (α₁, …, α_l)` of `n` let
`T(α) = {α_l, α_l + α_(l-1), …, α_l + ⋯ + α₂}` (`Composition.properSuffixSums`). This file defines
the two polynomials

* `Ψ_α = (-1)ⁿ ∑_(N(Γ) ⊇ T(α)) (-q)^d⁺(Γ)` (`Composition.psiPolynomial`),
* `Υ_α = (-1)^(n - l) ∑_(N(Γ) = T(α)) (-q)^d⁺(Γ)` (`Composition.upsilonPolynomial`).

The sets `T(α)` run through all subsets of `{1, …, n - 1}`, and `α` refines `β` exactly when
`T(β) ⊆ T(α)`, which is stated here, as elsewhere, through `β.boundaries ⊆ α.boundaries`. So the
two families determine each other by inclusion–exclusion over refinements:
`Ψ_β = ∑_(α ≼ β) (-1)^ℓ(α) Υ_α` and `Υ_β = ∑_(α ≼ β) (-1)^ℓ(α) Ψ_α`
(`Composition.psiPolynomial_eq_sum_upsilonPolynomial`,
`Composition.upsilonPolynomial_eq_sum_psiPolynomial`).

The polynomials `Ψ` obey the truncation recursion `Ψ_(n) = (q - 1)ⁿ` and
`Ψ_(a, α') = (q - 1)^a L_(<|α'|/2)(Ψ_α')`, where `L_(<d/2)` keeps the coefficients of `q ^ i` with
`2 i < d` (`Composition.psiPolynomial_single`, `Composition.psiPolynomial_single_append`). The
truncation arises because a path of length `d` ends below `0` exactly when fewer than half of its
steps go up. The same truncation occurs in the nested products of R-polynomials along Bruhat chains
that compute the Kazhdan–Lusztig polynomials (`CoxeterSystem.rChainPolynomial`), which is how `Ψ`
and `Υ` enter Brenti's nonrecursive formula for the latter.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), §5.4.
* F. Brenti, *Lattice paths and Kazhdan–Lusztig polynomials*, J. Amer. Math. Soc. 11 (1998),
  229–259.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {n : ℕ}

/-! ### Signed unit paths -/

/-- The signed unit paths of length `n`: the functions `Γ : {0, …, n} → ℤ` with `Γ 0 = 0` all of
whose steps are `1` or `-1` (`TauCeti.mem_signedUnitPaths`), as the partial sums of the words of
signs. -/
def signedUnitPaths (n : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  univ.image fun s : Fin n → ℤˣ ↦ Fin.partialSum fun i ↦ (s i : ℤ)

/-- A function is a signed unit path exactly when it starts at `0` and all its steps have absolute
value `1`. -/
@[simp]
theorem mem_signedUnitPaths {Γ : Fin (n + 1) → ℤ} :
    Γ ∈ signedUnitPaths n ↔ Γ 0 = 0 ∧ ∀ i : Fin n, |Γ i.succ - Γ i.castSucc| = 1 := by
  simp only [signedUnitPaths, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    simp [← Int.isUnit_iff_abs_eq]
  · rintro ⟨h0, h⟩
    choose s hs using fun i ↦ Int.isUnit_iff_abs_eq.2 (h i)
    exact ⟨s, (Fin.eq_partialSum_iff.2 ⟨h0, fun i ↦ by rw [hs, add_sub_cancel]⟩).symm⟩

/-- A sum over the signed unit paths is a sum over the words of their steps. -/
theorem sum_signedUnitPaths {M : Type*} [AddCommMonoid M] (f : (Fin (n + 1) → ℤ) → M) :
    ∑ Γ ∈ signedUnitPaths n, f Γ =
      ∑ s : Fin n → ℤˣ, f (Fin.partialSum fun i ↦ (s i : ℤ)) := by
  refine sum_image fun s _ t _ h ↦ funext fun i ↦ Units.ext ?_
  simpa using congr($h i.succ - $h i.castSucc)

/-- The times strictly between `0` and `n` at which `Γ` is negative. The endpoint `n` is
excluded. -/
def negativeTimes (Γ : Fin (n + 1) → ℤ) : Finset (Fin (n + 1)) :=
  {j | j ≠ 0 ∧ j ≠ Fin.last n ∧ Γ j < 0}

@[simp]
theorem mem_negativeTimes {Γ : Fin (n + 1) → ℤ} {j : Fin (n + 1)} :
    j ∈ negativeTimes Γ ↔ j ≠ 0 ∧ j ≠ Fin.last n ∧ Γ j < 0 := by
  simp [negativeTimes]

/-- The number of steps of `Γ` equal to `1`. -/
def upStepCount (Γ : Fin (n + 1) → ℤ) : ℕ :=
  #{i : Fin n | Γ i.succ - Γ i.castSucc = 1}

theorem upStepCount_def (Γ : Fin (n + 1) → ℤ) :
    upStepCount Γ = #{i : Fin n | Γ i.succ - Γ i.castSucc = 1} := (rfl)

/-- The number of up steps of the path of a word of signs is the number of signs `1`. -/
@[simp]
theorem upStepCount_partialSum (s : Fin n → ℤˣ) :
    upStepCount (Fin.partialSum fun i ↦ (s i : ℤ)) = #{i | s i = 1} := by
  simp [upStepCount_def]

/-- The endpoint of the path of a word of signs is the number of up steps minus the number of down
steps. -/
private theorem partialSum_last_eq (s : Fin n → ℤˣ) :
    Fin.partialSum (fun i ↦ (s i : ℤ)) (Fin.last n) = 2 * #{i | s i = 1} - n := by
  have h (u : ℤˣ) : (u : ℤ) = 2 * (if u = 1 then 1 else 0) - 1 := by
    obtain rfl | rfl := Int.units_eq_one_or u <;> decide
  rw [Fin.partialSum_last, sum_congr rfl fun i _ ↦ h (s i), sum_sub_distrib, ← mul_sum]
  simp

/-- A signed unit path of length `n` ends at twice its number of up steps minus `n`. -/
theorem apply_last_eq_of_mem_signedUnitPaths {Γ : Fin (n + 1) → ℤ} (hΓ : Γ ∈ signedUnitPaths n) :
    Γ (Fin.last n) = 2 * upStepCount Γ - n := by
  obtain ⟨s, -, rfl⟩ := mem_image.1 hΓ
  rw [upStepCount_partialSum, partialSum_last_eq]

/-- The words of `n` signs, weighted by `x` to the number of signs `1`, sum to `(1 + x) ^ n`. -/
private theorem sum_pow_card_eq_one {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    ∑ s : Fin n → ℤˣ, x ^ #{i | s i = 1} = (1 + x) ^ n := by
  have h : ∑ u : ℤˣ, (if u = 1 then x else 1) = 1 + x := by
    rw [UnitsInt.univ, sum_pair (by decide)]
    simp [add_comm]
  rw [← h, Fintype.sum_pow]
  simp [prod_ite]

/-- **The generating function of the up steps**: the signed unit paths of length `n`, weighted by
`x` to the number of up steps, sum to `(1 + x) ^ n`. -/
theorem sum_signedUnitPaths_pow_upStepCount {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    ∑ Γ ∈ signedUnitPaths n, x ^ upStepCount Γ = (1 + x) ^ n := by
  simp only [sum_signedUnitPaths, upStepCount_partialSum, sum_pow_card_eq_one]

end TauCeti

namespace Composition

open TauCeti

variable {n : ℕ}

/-! ### Proper suffix sums -/

/-- The sums `α_l, α_l + α_(l-1), …, α_l + ⋯ + α₂` of the proper nonempty suffixes of a composition
`α = (α₁, …, α_l)`: the boundaries of the reversed composition other than `0` and `n`. -/
def properSuffixSums (α : Composition n) : Finset (Fin (n + 1)) :=
  (α.reverse.boundaries.erase 0).erase (Fin.last n)

/-- A proper suffix sum is an interior point whose reflection is a boundary. -/
theorem mem_properSuffixSums {α : Composition n} {j : Fin (n + 1)} :
    j ∈ α.properSuffixSums ↔ j ≠ 0 ∧ j ≠ Fin.last n ∧ j.rev ∈ α.boundaries := by
  rw [properSuffixSums, mem_erase, mem_erase, mem_boundaries_reverse]
  tauto

/-- The proper suffix sums are the sums of the blocks left after removing the first `k` blocks, for
`0 < k < ℓ(α)`. -/
theorem mem_properSuffixSums_iff_exists_sum_drop {α : Composition n} {j : Fin (n + 1)} :
    j ∈ α.properSuffixSums ↔ ∃ k, 0 < k ∧ k < α.length ∧ (α.blocks.drop k).sum = j := by
  have hdrop (k : ℕ) : (α.blocks.drop k).sum = n - α.sizeUpTo k := by
    rw [← drop_blocks, blocks_sum]
  simp only [mem_properSuffixSums, mem_boundaries_iff, hdrop, Fin.val_rev, ne_eq, Fin.ext_iff,
    Fin.val_zero, Fin.val_last]
  have hj := j.isLt
  constructor
  · rintro ⟨h0, hn, k, hk⟩
    refine ⟨k, Nat.pos_of_ne_zero ?_, lt_of_not_ge fun hl ↦ ?_, by omega⟩
    · rintro rfl
      rw [sizeUpTo_zero] at hk
      omega
    · rw [α.sizeUpTo_ofLength_le k hl] at hk
      omega
  · rintro ⟨k, hk0, hkl, hk⟩
    have h1 := α.le_sizeUpTo hkl.le
    have h2 := α.sizeUpTo_strict_mono hkl
    have h3 := α.sizeUpTo_le (k + 1)
    exact ⟨by omega, by omega, k, by omega⟩

/-- `α` refines `β` exactly when the proper suffix sums of `β` are among those of `α`. -/
@[simp]
theorem properSuffixSums_subset_iff {α β : Composition n} :
    β.properSuffixSums ⊆ α.properSuffixSums ↔ β.boundaries ⊆ α.boundaries := by
  rw [← boundaries_reverse_subset_boundaries_reverse_iff]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ erase_subset_erase _ (erase_subset_erase _ h)⟩
  by_cases h0 : j = 0
  · exact h0 ▸ zero_mem_boundaries _
  by_cases hn : j = Fin.last n
  · exact hn ▸ last_mem_boundaries _
  exact mem_of_mem_erase (mem_of_mem_erase (h (mem_erase.2 ⟨hn, mem_erase.2 ⟨h0, hj⟩⟩)))

/-- A composition is determined by its proper suffix sums. -/
theorem properSuffixSums_injective :
    Function.Injective (properSuffixSums : Composition n → Finset (Fin (n + 1))) := fun _ _ h ↦
  boundaries_injective <| (properSuffixSums_subset_iff.1 h.subset).antisymm
    (properSuffixSums_subset_iff.1 h.superset)

/-- Every set of interior points is the set of proper suffix sums of a composition. -/
theorem exists_properSuffixSums_eq {S : Finset (Fin (n + 1))} (h0 : 0 ∉ S)
    (hn : Fin.last n ∉ S) : ∃ α : Composition n, α.properSuffixSums = S := by
  let c : CompositionAsSet n := ⟨insert 0 (insert (Fin.last n) S), by simp, by simp⟩
  refine ⟨c.toComposition.reverse, ?_⟩
  rw [properSuffixSums, reverse_reverse, CompositionAsSet.toComposition_boundaries]
  ext j
  simp only [c, mem_erase, mem_insert]
  grind

/-- The composition `(n)` has no proper suffix sums. -/
@[simp]
theorem properSuffixSums_single (h : 0 < n) : (single n h).properSuffixSums = ∅ := by
  rw [properSuffixSums, reverse_single, boundaries_single]
  ext j
  simp only [mem_erase, mem_insert, mem_singleton, notMem_empty]
  tauto

/-! ### The polynomials `Ψ` and `Υ` -/

/-- The polynomial `Ψ_α = (-1)ⁿ ∑_Γ (-q)^d⁺(Γ)` of a composition `α` of `n`, the sum over the
signed unit paths `Γ` of length `n` that are negative at every proper suffix sum of `α`. -/
noncomputable def psiPolynomial (α : Composition n) : ℤ[X] :=
  (-1) ^ n * ∑ Γ ∈ signedUnitPaths n with α.properSuffixSums ⊆ negativeTimes Γ,
    (-X) ^ upStepCount Γ

/-- The polynomial `Υ_α = (-1)^(n - ℓ(α)) ∑_Γ (-q)^d⁺(Γ)` of a composition `α` of `n`, the sum over
the signed unit paths `Γ` of length `n` whose negative times strictly between `0` and `n` are
exactly the proper suffix sums of `α`. -/
noncomputable def upsilonPolynomial (α : Composition n) : ℤ[X] :=
  (-1) ^ (n - α.length) * ∑ Γ ∈ signedUnitPaths n with negativeTimes Γ = α.properSuffixSums,
    (-X) ^ upStepCount Γ

theorem psiPolynomial_def (α : Composition n) :
    α.psiPolynomial = (-1) ^ n *
      ∑ Γ ∈ signedUnitPaths n with α.properSuffixSums ⊆ negativeTimes Γ, (-X) ^ upStepCount Γ :=
  (rfl)

theorem upsilonPolynomial_def (α : Composition n) :
    α.upsilonPolynomial = (-1) ^ (n - α.length) *
      ∑ Γ ∈ signedUnitPaths n with negativeTimes Γ = α.properSuffixSums, (-X) ^ upStepCount Γ :=
  (rfl)

/-- **`Ψ` in terms of `Υ`**: `Ψ_β = ∑_α (-1)^ℓ(α) Υ_α`, the sum over the compositions `α` that
refine `β`. -/
theorem psiPolynomial_eq_sum_upsilonPolynomial (β : Composition n) :
    β.psiPolynomial = ∑ α : Composition n with β.boundaries ⊆ α.boundaries,
      (-1) ^ α.length * α.upsilonPolynomial := by
  have hsign (α : Composition n) : (-1 : ℤ[X]) ^ α.length * α.upsilonPolynomial =
      (-1) ^ n * ∑ Γ ∈ signedUnitPaths n with negativeTimes Γ = α.properSuffixSums,
        (-X) ^ upStepCount Γ := by
    rw [upsilonPolynomial_def, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' α.length_le]
  -- Every path contributes to exactly one `Υ_α`, and `α` refines `β` exactly when the path
  -- contributes to `Ψ_β`.
  simp_rw [hsign, psiPolynomial_def, ← mul_sum]
  congr 1
  simp_rw [sum_filter (fun _ : Fin (n + 1) → ℤ ↦ _)]
  rw [sum_comm]
  refine sum_congr rfl fun Γ _ ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_properSuffixSums_eq (S := negativeTimes Γ) (by simp) (by simp)
  simp_rw [← hγ, properSuffixSums_injective.eq_iff, sum_ite_eq, mem_filter, mem_univ, true_and,
    properSuffixSums_subset_iff]

/-- **`Υ` in terms of `Ψ`**: `Υ_β = ∑_α (-1)^ℓ(α) Ψ_α`, the sum over the compositions `α` that
refine `β`. -/
theorem upsilonPolynomial_eq_sum_psiPolynomial (β : Composition n) :
    β.upsilonPolynomial = ∑ α : Composition n with β.boundaries ⊆ α.boundaries,
      (-1) ^ α.length * α.psiPolynomial := by
  simp_rw [psiPolynomial_eq_sum_upsilonPolynomial, mul_sum]
  rw [sum_comm' (t' := {γ : Composition n | β.boundaries ⊆ γ.boundaries})
    (s' := fun γ ↦ {α : Composition n | β.boundaries ⊆ α.boundaries ∧ α.boundaries ⊆ γ.boundaries})
    fun α γ ↦ by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h, h.1.trans h.2⟩, fun h ↦ h.1⟩]
  -- The inner sum is the Möbius sum of the interval from `β` to `γ`, up to the sign of `γ`.
  have hinner (γ : Composition n) :
      ∑ α : Composition n with β.boundaries ⊆ α.boundaries ∧ α.boundaries ⊆ γ.boundaries,
        (-1 : ℤ[X]) ^ α.length * ((-1) ^ γ.length * γ.upsilonPolynomial) =
      if β = γ then γ.upsilonPolynomial else 0 := by
    rw [← one_mul (γ.upsilonPolynomial), ← ite_zero_mul, ← sum_neg_one_pow_length_sub_length_right,
      sum_mul]
    refine sum_congr rfl fun α hα ↦ ?_
    have hle := length_le_length_of_boundaries_subset (mem_filter.1 hα).2.2
    rw [one_mul, ← mul_assoc, ← pow_add,
      show α.length + γ.length = γ.length - α.length + 2 * α.length by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  simp [sum_congr rfl fun γ _ ↦ hinner γ]

/-- `Ψ_∅ = 1`. -/
@[simp]
theorem psiPolynomial_of_composition_zero (α : Composition 0) : α.psiPolynomial = 1 := by
  have h (Γ : Fin 1 → ℤ) : α.properSuffixSums ⊆ negativeTimes Γ := fun j hj ↦
    absurd (Fin.fin_one_eq_zero j) (mem_properSuffixSums.1 hj).1
  simp [psiPolynomial_def, h, sum_signedUnitPaths_pow_upStepCount, -mem_signedUnitPaths]

/-- **The base of the recursion**: `Ψ_(n) = (q - 1)ⁿ`. -/
@[simp]
theorem psiPolynomial_single (h : 0 < n) : (single n h).psiPolynomial = (X - 1) ^ n := by
  simp only [psiPolynomial_def, properSuffixSums_single, empty_subset, filter_true,
    sum_signedUnitPaths_pow_upStepCount, ← mul_pow]
  ring

/-- The polynomial `Ψ` does not change when the size of the composition is rewritten. -/
private theorem psiPolynomial_cast {m : ℕ} (α : Composition m) (h : m = n) :
    (α.cast h).psiPolynomial = α.psiPolynomial := by
  subst h
  rw [cast_rfl]

/-- The proper suffix sums of the composition `(a, β)` are those of `β` together with `n`. -/
private theorem mem_properSuffixSums_cast_single_append_iff {a : ℕ} (ha : 0 < a)
    (β : Composition n) (hn : n ≠ 0) {j : Fin (n + a + 1)} :
    j ∈ (((single a ha).append β).cast (add_comm a n)).properSuffixSums ↔
      ∃ i : Fin (n + 1), (i ∈ β.properSuffixSums ∨ i = Fin.last n) ∧
        Fin.castLE (by omega) i = j := by
  have hblocks : (((single a ha).append β).cast (add_comm a n)).blocks = a :: β.blocks := by simp
  have hl := β.length_pos_of_pos (Nat.pos_of_ne_zero hn)
  simp only [mem_properSuffixSums_iff_exists_sum_drop, ← blocks_length, hblocks, List.length_cons]
  constructor
  · rintro ⟨_ | _ | k, h0, hk, hj⟩
    · omega
    · exact ⟨Fin.last n, .inr rfl, Fin.ext (by simpa using hj)⟩
    · have hle : (β.blocks.drop (k + 1)).sum ≤ n := by
        rw [← drop_blocks, blocks_sum]
        exact Nat.sub_le _ _
      exact ⟨⟨_, Nat.lt_succ_of_le hle⟩, .inl ⟨k + 1, by omega, by omega, rfl⟩, Fin.ext hj⟩
  · rintro ⟨i, ⟨k, h0, hk, hi⟩ | rfl, rfl⟩
    · exact ⟨k + 1, by omega, by omega, hi⟩
    · exact ⟨1, by omega, by rw [blocks_length]; omega, by simp⟩

/-- The path of the concatenation of a word `s` of length `n` and a word `t` of length `a` is
negative at every proper suffix sum of `(a, β)` exactly when the path of `s` is negative at every
proper suffix sum of `β` and at its endpoint. -/
private theorem properSuffixSums_subset_negativeTimes_append_iff {a : ℕ} (ha : 0 < a)
    (β : Composition n) (hn : n ≠ 0) (s : Fin n → ℤˣ) (t : Fin a → ℤˣ) :
    (((single a ha).append β).cast (add_comm a n)).properSuffixSums ⊆
        negativeTimes (Fin.partialSum fun i ↦ ((Fin.append s t i : ℤˣ) : ℤ)) ↔
      β.properSuffixSums ⊆ negativeTimes (Fin.partialSum fun i ↦ (s i : ℤ)) ∧
        Fin.partialSum (fun i ↦ (s i : ℤ)) (Fin.last n) < 0 := by
  have happ : (fun i ↦ ((Fin.append s t i : ℤˣ) : ℤ)) =
      Fin.append (fun i ↦ (s i : ℤ)) fun i ↦ (t i : ℤ) := by
    ext i
    induction i using Fin.addCases <;> simp
  simp only [happ, subset_iff, mem_properSuffixSums_cast_single_append_iff ha β hn]
  constructor
  · refine fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩
    · have hneg := (mem_negativeTimes.1 (h ⟨i, .inl hi, rfl⟩)).2.2
      rw [Fin.partialSum_append_castLE] at hneg
      have hmem := mem_properSuffixSums.1 hi
      exact mem_negativeTimes.2 ⟨hmem.1, hmem.2.1, hneg⟩
    · have hneg := (mem_negativeTimes.1 (h ⟨Fin.last n, .inr rfl, rfl⟩)).2.2
      rwa [Fin.partialSum_append_castLE] at hneg
  · rintro ⟨h, hlast⟩ _ ⟨i, hi, rfl⟩
    have hi0 : (i : ℕ) ≠ 0 := by
      rcases hi with hi | rfl
      · exact Fin.val_ne_zero_iff.2 (mem_properSuffixSums.1 hi).1
      · exact hn
    refine mem_negativeTimes.2 ⟨Fin.ne_of_val_ne hi0, Fin.ne_of_val_ne ?_, ?_⟩
    · have := i.isLt
      simp only [Fin.val_castLE, Fin.val_last]
      omega
    · rw [Fin.partialSum_append_castLE]
      rcases hi with hi | rfl
      · exact (mem_negativeTimes.1 (h hi)).2.2
      · exact hlast

/-- The part of the generating function of the words of `n` signs coming from the words whose path
ends below `0` is its truncation below degree `n / 2`. -/
private theorem sum_filter_modByMonic (p : (Fin n → ℤˣ) → Prop) [DecidablePred p] :
    (∑ s with p s, (-X : ℤ[X]) ^ #{i | s i = 1}) %ₘ X ^ ((n + 1) / 2) =
      ∑ s with p s ∧ Fin.partialSum (fun i ↦ (s i : ℤ)) (Fin.last n) < 0,
        (-X) ^ #{i | s i = 1} := by
  rw [← modByMonicHom_apply, map_sum, ← filter_filter, sum_filter (fun s ↦ _ < 0)]
  refine sum_congr rfl fun s _ ↦ ?_
  ext k
  rw [modByMonicHom_apply, coeff_modByMonic_X_pow_half, partialSum_last_eq, neg_pow,
    ← C_1, ← C_neg, ← C_pow]
  split_ifs <;> simp only [coeff_C_mul_X_pow, coeff_zero] <;> grind

/-- **The truncation recursion**: `Ψ_(a, β) = (q - 1)^a L_(<n/2)(Ψ_β)` for a nonempty composition
`β` of `n`, where `L_(<n/2)`, the remainder modulo `X ^ ((n + 1) / 2)`, keeps the coefficients of
`q ^ i` with `2 i < n`. -/
theorem psiPolynomial_single_append {a : ℕ} (ha : 0 < a) (β : Composition n) (hn : n ≠ 0) :
    ((single a ha).append β).psiPolynomial =
      (X - 1) ^ a * (β.psiPolynomial %ₘ X ^ ((n + 1) / 2)) := by
  have hcard (s : Fin n → ℤˣ) (t : Fin a → ℤˣ) :
      #{i | Fin.append s t i = 1} = #{i | s i = 1} + #{i | t i = 1} := by
    simp only [card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hβ : β.psiPolynomial %ₘ X ^ ((n + 1) / 2) = (-1) ^ n *
      ∑ s : Fin n → ℤˣ with
        β.properSuffixSums ⊆ negativeTimes (Fin.partialSum fun i ↦ (s i : ℤ)) ∧
          Fin.partialSum (fun i ↦ (s i : ℤ)) (Fin.last n) < 0, (-X) ^ #{i | s i = 1} := by
    rw [← sum_filter_modByMonic fun s : Fin n → ℤˣ ↦
        β.properSuffixSums ⊆ negativeTimes (Fin.partialSum fun i ↦ (s i : ℤ)),
      psiPolynomial_def, sum_filter, sum_signedUnitPaths, sum_filter]
    simp only [upStepCount_partialSum, neg_one_pow_mul_eq_neg_one_pow_smul ℤ,
      ← modByMonicHom_apply, map_smul]
  -- Cut every path of length `n + a` after `n` steps: the last `a` steps are unconstrained.
  rw [hβ, ← psiPolynomial_cast _ (add_comm a n), psiPolynomial_def, sum_filter,
    sum_signedUnitPaths, ← (Fin.appendEquiv n a).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply, upStepCount_partialSum, hcard, pow_add,
    properSuffixSums_subset_negativeTimes_append_iff ha β hn]
  simp_rw [← ite_zero_mul, ← mul_sum, sum_pow_card_eq_one, ← sum_mul, ← sum_filter]
  rw [show (X - 1 : ℤ[X]) = -1 * (1 + -X) by ring, mul_pow]
  ring

/-! ### The smallest cases -/

/-- For the composition `(1, …, 1)`, which only it refines, `Υ` and `Ψ` agree up to sign. -/
theorem upsilonPolynomial_ones (n : ℕ) :
    (ones n).upsilonPolynomial = (-1) ^ n * (ones n).psiPolynomial := by
  simp [upsilonPolynomial_eq_sum_psiPolynomial, univ_subset_iff, boundaries_eq_univ_iff,
    filter_eq']

/-- `Υ_∅ = 1`. -/
@[simp]
theorem upsilonPolynomial_of_composition_zero (α : Composition 0) : α.upsilonPolynomial = 1 := by
  rw [Subsingleton.elim α (ones 0), upsilonPolynomial_ones]
  simp

/-- `Υ_(1) = 1 - q`. -/
theorem upsilonPolynomial_ones_one : (ones 1).upsilonPolynomial = 1 - X := by
  rw [upsilonPolynomial_ones, ← (eq_ones_iff_length.2 (single_length one_pos)),
    psiPolynomial_single]
  ring

/-- `Ψ_(1,1) = 1 - q`. -/
theorem psiPolynomial_ones_two : (ones 2).psiPolynomial = 1 - X := by
  have happ : (single 1 one_pos).append (single 1 one_pos) = ones 2 := Composition.ext rfl
  have hmod : (X - 1 : ℤ[X]) %ₘ X = -1 := by
    rw [← C_1, modByMonic_X]
    simp
  rw [← happ, psiPolynomial_single_append one_pos _ one_ne_zero, psiPolynomial_single]
  simp [hmod]

/-- `Υ_(1,1) = 1 - q`. -/
theorem upsilonPolynomial_ones_two : (ones 2).upsilonPolynomial = 1 - X := by
  rw [upsilonPolynomial_ones, psiPolynomial_ones_two]
  ring

/-- `Υ_(2) = q - q²`. -/
theorem upsilonPolynomial_single_two : (single 2 two_pos).upsilonPolynomial = X - X ^ 2 := by
  have huniv : (univ : Finset (Composition 2)) = {single 2 two_pos, ones 2} := by
    ext α
    have h1 := α.length_le
    have h2 := α.length_pos_of_pos two_pos
    rw [mem_insert, mem_singleton, eq_single_iff_length, eq_ones_iff_length]
    simp only [mem_univ, true_iff]
    omega
  have hne : single 2 two_pos ≠ ones 2 := by
    simp [eq_ones_iff_length]
  rw [upsilonPolynomial_eq_sum_psiPolynomial, filter_true_of_mem, huniv, sum_pair hne,
    psiPolynomial_single, psiPolynomial_ones_two, single_length, ones_length]
  · ring
  · intro α _
    rw [boundaries_single, insert_subset_iff, singleton_subset_iff]
    exact ⟨α.zero_mem_boundaries, α.last_mem_boundaries⟩

end Composition
