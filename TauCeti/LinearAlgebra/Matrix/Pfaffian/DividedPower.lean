/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.DividedPowers
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# The top divided power of a two-form is the Pfaffian

Let `ν 0, …, ν (2 n - 1)` be elements of an `R`-algebra `A` which anticommute and square to zero,
such as the generators of an exterior algebra or degree-one classes in the cohomology ring of a
torus, and let `M` be a square matrix over the commutative ring `R`. The quadratic element

`u = ∑_{i < j} M i j • (ν i * ν j)`

has divided powers `u^[k] = u ^ k / k!` without denominators (`TauCeti.pairDividedPower`). Its
top divided power is the Pfaffian of `M` times the ordered product of the generators:

`u^[n] = pfaffian M • (ν 0 * ν 1 * ⋯ * ν (2 n - 1))`

(`Matrix.pairDividedPower_eq_pfaffian_smul_prod_ofFn`). Each set of `n` pairwise disjoint pairs
covering the indices is a perfect matching, and reordering its product of generators into
increasing order gives the sign of the matching. For instance, when `n = 1` the top divided
power `u` is `M 0 1 • (ν 0 * ν 1)` (`Matrix.pairDividedPower_fin_two`), and when `n = 2` it is
`(M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) • (ν 0 * ν 1 * ν 2 * ν 3)`
(`Matrix.pairDividedPower_fin_four`).

In the exterior algebra `⋀ M` with no `ℤ`-torsion, the divided power `u ^ n / n!` of the two-form
`u = ∑_{i < j} B i j • (v i ∧ v j)` in `2 n` vectors is therefore
`pfaffian B • (v 0 ∧ ⋯ ∧ v (2 n - 1))`
(`TauCeti.ExteriorAlgebra.coe_evenDividedPowers_dpow_eq_pfaffian_smul_ιMulti`). On the integral
cohomology `⋀ H¹(T; ℤ)` of a torus `T` of dimension `2 n`, the pairing of `u ^ n / n!` with the
fundamental class is the Pfaffian of the coefficient matrix of `u` in a positively oriented
basis. This is the pairing that computes the jump of the Seiberg–Witten invariant without loop
insertions across the wall when `b₂⁺ = 1`, for the class `u = ½ ∑_{i < j} ⟨l ⌣ αᵢ ⌣ αⱼ, [X]⟩ νᵢ νⱼ`
on the Picard torus.

The proof expands along the generator `ν 0`. The pairs `(0, j)` contribute
`∑_j M 0 j • ν 0 * ν j * u'^[n - 1]`, where `u'` collects the pairs not containing `0`; the
pairs containing `j` are killed by `ν j`, the remaining pairs give the Pfaffian of the matrix
with rows and columns `0` and `j` removed by induction, and moving `ν j` into place costs the
sign `(-1) ^ (j - 1)`. This is the expansion of the Pfaffian along its first row
(`Matrix.pfaffian_succ_row`).

## Main results

* `Matrix.pairDividedPower_eq_pfaffian_smul_prod_ofFn`: `u^[n] = pfaffian M • ∏ᵢ ν i`.
* `Matrix.pairDividedPower_fin_two`, `Matrix.pairDividedPower_fin_four`: the cases `n = 1` and
  `n = 2`.
* `TauCeti.ExteriorAlgebra.coe_evenDividedPowers_dpow_eq_pfaffian_smul_ιMulti`:
  `u ^ n / n! = pfaffian B • (v 0 ∧ ⋯ ∧ v (2 n - 1))` in an exterior algebra.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*: the Pfaffian as the
  coefficient of the top exterior power of a two-form.
-/

public section

open Finset TauCeti

namespace Matrix

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The pairs `i < j` of indices in `Fin (m + 1)` are the pairs `(0, j + 1)` together with the
shifts of the pairs `i < j` in `Fin m`. -/
private theorem filter_lt_succ_eq_union (m : ℕ) :
    ({p | p.1 < p.2} : Finset (Fin (m + 1) × Fin (m + 1))) =
      ({p | p.1 < p.2} : Finset (Fin m × Fin m)).map ((Fin.succEmb m).prodMap (Fin.succEmb m)) ∪
        (univ : Finset (Fin m)).map ((Fin.succEmb m).trans (Function.Embedding.sectR 0 _)) := by
  ext ⟨a, b⟩
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- The pairs `i < j` of indices in `Fin (m + 1)` are the images under `j.succAbove` of the pairs
`i < j` in `Fin m`, together with the pairs having `j` as an endpoint. -/
private theorem filter_lt_eq_map_succAbove_union (m : ℕ) (j : Fin (m + 1)) :
    ({p | p.1 < p.2} : Finset (Fin (m + 1) × Fin (m + 1))) =
      ({p | p.1 < p.2} : Finset (Fin m × Fin m)).map (j.succAboveEmb.prodMap j.succAboveEmb) ∪
        ({p | p.1 < p.2 ∧ (j = p.1 ∨ j = p.2)} : Finset (Fin (m + 1) × Fin (m + 1))) := by
  ext ⟨a, b⟩
  simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, Prod.exists, Prod.mk.injEq,
    Function.Embedding.coe_prodMap, Prod.map, Fin.coe_succAboveEmb]
  constructor
  · intro hab
    by_cases h : j = a ∨ j = b
    · exact Or.inr ⟨hab, h⟩
    · rw [not_or] at h
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h.1)
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h.2)
      exact Or.inl ⟨a', b', Fin.succAbove_lt_succAbove_iff.1 hab, rfl, rfl⟩
  · rintro (⟨a', b', hab, rfl, rfl⟩ | ⟨hab, -⟩)
    exacts [Fin.succAbove_lt_succAbove_iff.2 hab, hab]

/-- The statement of `pairDividedPower_eq_pfaffian_smul_prod_ofFn`, for a number of generators
`m = 2 n`, by induction on `n`. -/
private theorem pairDividedPower_eq_pfaffian_smul_prod_ofFn_aux :
    ∀ (n m : ℕ), m = 2 * n → ∀ {ν : Fin m → A} (hν : ∀ i j, ν i * ν j + ν j * ν i = 0),
      (∀ i, ν i * ν i = 0) → ∀ (M : Matrix (Fin m) (Fin m) R),
        pairDividedPower hν (fun p ↦ M p.1 p.2) {p | p.1 < p.2} n =
          M.pfaffian • (List.ofFn ν).prod
  | 0, m, hm, ν, hν, _, M => by
    subst hm
    simp
  | n + 1, m, hm, ν, hν, hν₀, M => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 + 1 := ⟨2 * n, by omega⟩
    have hm : m = 2 * n := by omega
    -- Split off the pairs `(0, j + 1)`; the shifted pairs alone have no divided power of degree
    -- `n + 1`, since they involve only `2 n + 1` generators.
    rw [filter_lt_succ_eq_union, pairDividedPower_union_succ_of_forall_mem hν hν₀ _
        (disjoint_left.2 fun p hp hp' ↦ ?_) (i := 0) (by simp),
      pairDividedPower_eq_zero_of_card_lt_two_mul hν hν₀ _ (s := univ.map (Fin.succEmb _))
        (by simp) (by simp; omega),
      zero_add, sum_map, sum_mul, pfaffian_succ_row, Finset.sum_smul]
    · refine sum_congr rfl fun j _ ↦ ?_
      -- The generator `ν (j + 1)` kills the pairs through `j + 1`; the others give the Pfaffian
      -- of the minor by induction.
      have hmap := pairDividedPower_map hν (Fin.succEmb (m + 1)) (fun p ↦ M p.1 p.2)
        {p | p.1 < p.2} n
      have hrest := pairDividedPower_map (fun i j ↦ hν (Fin.succEmb _ i) (Fin.succEmb _ j))
        j.succAboveEmb (fun p ↦ M (Fin.succEmb _ p.1) (Fin.succEmb _ p.2)) {p | p.1 < p.2} n
      have hind := pairDividedPower_eq_pfaffian_smul_prod_ofFn_aux n m hm
        (fun a b ↦ hν (j.succAbove a).succ (j.succAbove b).succ) (fun i ↦ hν₀ _)
        (M.submatrix (fun i ↦ (j.succAbove i).succ) fun i ↦ (j.succAbove i).succ)
      simp only [Fin.coe_succEmb, Fin.coe_succAboveEmb, submatrix_apply] at hmap hrest hind
      have hsign := mul_prod_ofFn_succAbove_of_anticommute (w := fun i ↦ ν i.succ)
        (fun i j ↦ hν _ _) j
      simp only [Function.Embedding.trans_apply, Function.Embedding.sectR_apply, Fin.coe_succEmb]
      have hs : ((-1 : R) ^ (j : ℕ)) • (List.ofFn ν).prod =
          (-1 : A) ^ (j : ℕ) * (List.ofFn ν).prod := by
        simp [Algebra.smul_def]
      rw [smul_mul_assoc, mul_assoc, hmap, filter_lt_eq_map_succAbove_union m j,
        mul_pairDividedPower_union_of_mul_eq_zero _ _ _ fun p hp ↦ ?_, hrest, hind, mul_smul_comm,
        hsign, mul_smul_comm, ← mul_assoc (ν 0), ← ((Commute.neg_one_left (ν 0)).pow_left _).eq,
        mul_assoc, ← List.prod_cons, ← List.ofFn_succ, ← hs, smul_smul, smul_smul]
      · congr 1
        ring
      · rw [mul_smul_comm, mul_mul_eq_zero_of_anticommute (ν := fun i ↦ ν i.succ)
          (fun _ _ ↦ hν _ _) (fun _ ↦ hν₀ _) (mem_filter.1 hp).2.2, smul_zero]
    · simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_prodMap,
        Prod.map, Fin.coe_succEmb] at hp hp'
      obtain ⟨_, -, rfl⟩ := hp
      obtain ⟨_, h⟩ := hp'
      exact Fin.succ_ne_zero _ (congrArg Prod.fst h).symm

/-- **The top divided power of a two-form is its Pfaffian.** For anticommuting square-zero
elements `ν 0, …, ν (2 n - 1)` and a matrix `M`, the `n`-th divided power of
`u = ∑_{i < j} M i j • (ν i * ν j)` is `pfaffian M • (ν 0 * ⋯ * ν (2 n - 1))`. -/
theorem pairDividedPower_eq_pfaffian_smul_prod_ofFn {n : ℕ} {ν : Fin (2 * n) → A}
    (hν : ∀ i j, ν i * ν j + ν j * ν i = 0) (hν₀ : ∀ i, ν i * ν i = 0)
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    pairDividedPower hν (fun p ↦ M p.1 p.2) {p | p.1 < p.2} n =
      M.pfaffian • (List.ofFn ν).prod :=
  pairDividedPower_eq_pfaffian_smul_prod_ofFn_aux n _ rfl hν hν₀ M

/-- For two generators the divided power `u^[1] = u` is `M 0 1 • (ν 0 * ν 1)`, the Pfaffian of a
`2 × 2` matrix times the product of the generators. -/
theorem pairDividedPower_fin_two {ν : Fin 2 → A} (hν : ∀ i j, ν i * ν j + ν j * ν i = 0)
    (M : Matrix (Fin 2) (Fin 2) R) :
    pairDividedPower hν (fun p ↦ M p.1 p.2) {p | p.1 < p.2} 1 = M 0 1 • (ν 0 * ν 1) := by
  rw [pairDividedPower_one, sum_filter, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

/-- For four generators the divided power `u^[2] = u ^ 2 / 2` is
`(M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) • (ν 0 * ν 1 * ν 2 * ν 3)`, the Pfaffian of a
`4 × 4` matrix times the product of the generators. -/
theorem pairDividedPower_fin_four {ν : Fin 4 → A} (hν : ∀ i j, ν i * ν j + ν j * ν i = 0)
    (hν₀ : ∀ i, ν i * ν i = 0) (M : Matrix (Fin 4) (Fin 4) R) :
    pairDividedPower hν (fun p ↦ M p.1 p.2) {p | p.1 < p.2} 2 =
      (M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) • (ν 0 * ν 1 * ν 2 * ν 3) := by
  rw [pairDividedPower_eq_pfaffian_smul_prod_ofFn (n := 2) hν hν₀ M, pfaffian_fin_four]
  simp [List.ofFn_succ, mul_assoc]

end Matrix

namespace TauCeti.ExteriorAlgebra

open _root_.ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [HasUniqueDiv (_root_.ExteriorAlgebra R M)]

/-- **`u ^ n / n!` is the Pfaffian times the volume element.** In the exterior algebra, the
`n`-th divided power of the two-form `u = ∑_{i < j} B i j • (v i ∧ v j)` in `2 n` vectors is
`pfaffian B • (v 0 ∧ ⋯ ∧ v (2 n - 1))`. -/
theorem coe_evenDividedPowers_dpow_eq_pfaffian_smul_ιMulti {n : ℕ} (v : Fin (2 * n) → M)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) {u : CliffordAlgebra.even (0 : QuadraticForm R M)}
    (hu : (u : _root_.ExteriorAlgebra R M) =
      ∑ p ∈ ({p | p.1 < p.2} : Finset (Fin (2 * n) × Fin (2 * n))),
        B p.1 p.2 • (ι R (v p.1) * ι R (v p.2))) :
    ((evenDividedPowers R M).dpow n u : _root_.ExteriorAlgebra R M) =
      B.pfaffian • ιMulti R (2 * n) v := by
  rw [coe_evenDividedPowers_dpow_eq_pairDividedPower v (fun p ↦ B p.1 p.2) _ hu,
    Matrix.pairDividedPower_eq_pfaffian_smul_prod_ofFn _ (fun i ↦ ι_sq_zero (v i)) B, ιMulti_apply]

end TauCeti.ExteriorAlgebra
