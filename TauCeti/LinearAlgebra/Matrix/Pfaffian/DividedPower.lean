/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.DividedPowers
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Data.Fin.IncreasingPairs
import TauCeti.Data.Finset.Sort

/-!
# The divided powers of a two-form are Pfaffians

Let `ν 0, …, ν (2 n - 1)` be elements of an `R`-algebra `A` which anticommute and square to zero,
such as the generators of an exterior algebra or degree-one classes in the cohomology ring of a
torus, and let `M` be a square matrix over the commutative ring `R`. The quadratic element

`u = ∑_{i < j} M i j • (ν i * ν j)`

has divided powers `u^[k] = u ^ k / k!` without denominators (`TauCeti.pairDividedPower`). Its
top divided power is the Pfaffian of `M` times the ordered product of the generators:

`u^[n] = pfaffian M • (ν 0 * ν 1 * ⋯ * ν (2 n - 1))`

(`TauCeti.pairDividedPower_eq_pfaffian_smul_prod_ofFn`). Each set of `n` pairwise disjoint pairs
covering the indices is a perfect matching, and reordering its product of generators into
increasing order gives the sign of the matching. For instance, when `n = 1` the top divided
power `u` is `M 0 1 • (ν 0 * ν 1)` (`TauCeti.pairDividedPower_fin_two`), and when `n = 2` it is
`(M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2) • (ν 0 * ν 1 * ν 2 * ν 3)`
(`TauCeti.pairDividedPower_fin_four`).

In the exterior algebra `⋀ M` with no `ℤ`-torsion, the divided power `u ^ n / n!` of the two-form
`u = ∑_{i < j} B i j • (v i ∧ v j)` in `2 n` vectors is therefore
`pfaffian B • (v 0 ∧ ⋯ ∧ v (2 n - 1))`
(`TauCeti.ExteriorAlgebra.coe_evenDividedPowers_dpow_eq_pfaffian_smul_ιMulti`). On the integral
cohomology `⋀ H¹(T; ℤ)` of a torus `T` of dimension `2 n`, the pairing of `u ^ n / n!` with the
fundamental class is the Pfaffian of the coefficient matrix of `u` in a positively oriented
basis. This is the pairing that computes the jump of the Seiberg–Witten invariant without loop
insertions across the wall when `b₂⁺ = 1`, for the class `u = ½ ∑_{i < j} ⟨l ⌣ αᵢ ⌣ αⱼ, [X]⟩ νᵢ νⱼ`
on the Picard torus.

More generally, for generators indexed by any finite linear order, every monomial of every
divided power is a Pfaffian: `u^[k]` is the sum, over the sets `s` of `2 k` indices, of the
Pfaffian of the principal minor of `M` on `s` times the product of the `ν i`, `i ∈ s`, in
increasing order (`TauCeti.pairDividedPower_eq_sum_pfaffian_smul_prod_ofFn`). The coefficient of
each monomial is thus the signed sum over the decompositions of its index set into `k` disjoint
pairs, and is integral, with no division by `k!`. Multiplying `u^[k]` on the left by the product
of the generators outside a set `T` of `2 k` indices keeps only the monomial of `T`
(`TauCeti.prod_ofFn_mul_pairDividedPower_eq_pfaffian_smul`). On the Picard torus `𝕋`, when the
loops `γ₁, …, γ_r` are basis loops, so that `ν(γ₁ ∧ ⋯ ∧ γ_r)` is the product of the generators
outside `T`, this computes the pairing `⟨ν(γ₁ ∧ ⋯ ∧ γ_r) u^k / k!, [𝕋]⟩` of the
wall-crossing formula with `r` loop insertions: it is `± pfaffian M_T`, the Pfaffian of the minor
complementary to the insertions, with the sign of reordering `ν_{Tᶜ} * ν_T` into increasing order.

The top case is proved by expanding along the generator `ν 0`. The pairs `(0, j)` contribute
`∑_j M 0 j • ν 0 * ν j * u'^[n - 1]`, where `u'` collects the pairs not containing `0`; the
pairs containing `j` are killed by `ν j`, the remaining pairs give the Pfaffian of the matrix
with rows and columns `0` and `j` removed by induction, and moving `ν j` into place costs the
sign `(-1) ^ (j - 1)`. This is the expansion of the Pfaffian along its first row
(`Matrix.pfaffian_succ_row`). The general case groups the sets of `k` pairwise disjoint pairs by
the set `s` of their `2 k` endpoints; the pairs inside `s` are the increasing pairs of positions
in `s`, so each group is the top divided power of the restriction of `u` to `s`.

## Main results

* `TauCeti.pairDividedPower_eq_pfaffian_smul_prod_ofFn`: `u^[n] = pfaffian M • ∏ᵢ ν i`.
* `TauCeti.pairDividedPower_fin_two`, `TauCeti.pairDividedPower_fin_four`: the cases `n = 1` and
  `n = 2`.
* `TauCeti.ExteriorAlgebra.coe_evenDividedPowers_dpow_eq_pfaffian_smul_ιMulti`:
  `u ^ n / n! = pfaffian B • (v 0 ∧ ⋯ ∧ v (2 n - 1))` in an exterior algebra.
* `TauCeti.pairDividedPower_eq_sum_pfaffian_smul_prod_ofFn`:
  `u^[k] = ∑_{#s = 2 k} pfaffian M_s • ν_s`, with `M_s` the principal minor on `s` and `ν_s` the
  ordered product of the generators in `s`.
* `TauCeti.prod_ofFn_mul_pairDividedPower_eq_pfaffian_smul`:
  `ν_{Tᶜ} * u^[k] = pfaffian M_T • (ν_{Tᶜ} * ν_T)` for a set `T` of `2 k` indices.
* `TauCeti.ExteriorAlgebra.coe_evenDividedPowers_dpow_eq_sum_pfaffian_smul_ιMulti`: the expansion
  of `u ^ k / k!` in an exterior algebra.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with `b₊ = 1` and the
  universal wall crossing formula*, Internat. J. Math. 7 (1996), 811–832.
* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*: the Pfaffian as the
  coefficient of the top exterior power of a two-form.
-/

public section

open Finset Matrix

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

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
    rw [Fin.filter_lt_eq_map_succEmb_union,
      pairDividedPower_union_succ_of_forall_mem hν hν₀ _ (disjoint_left.2 fun p hp hp' ↦ ?_)
        (i := 0) (by simp),
      pairDividedPower_eq_zero_of_card_lt_two_mul hν hν₀ _ (s := univ.map (Fin.succEmb _))
        (by simp) (by rw [card_map, card_univ, Fintype.card_fin]; omega),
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
      have hsign := List.mul_prod_ofFn_comp_succAbove (x := fun i ↦ ν i.succ)
        (fun _ _ _ ↦ eq_neg_of_add_eq_zero_left (hν _ _)) j
      simp only [Function.comp_def] at hsign
      simp only [Function.Embedding.trans_apply, Function.Embedding.sectR_apply, Fin.coe_succEmb]
      rw [smul_mul_assoc, mul_assoc, hmap, Fin.filter_lt_eq_map_succAboveEmb_union j,
        mul_pairDividedPower_union_of_mul_eq_zero _ _ _ fun p hp ↦ ?_, hrest, hind, mul_smul_comm,
        hsign, List.ofFn_succ (f := ν), List.prod_cons]
      · -- What remains is moving the scalars out past `ν 0`.
        simp only [mul_smul_comm]
        module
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

/-! ### Every monomial of a divided power -/

section Minors

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {ν : ι → A}

omit [Fintype ι] in
/-- The top divided power of the part of `u` supported on a finset `s` of `2 k` indices is the
Pfaffian of the principal minor of `M` on `s` times the ordered product of the generators indexed
by `s`. -/
private theorem pairDividedPower_map_orderEmbOfFin (hν : ∀ i j, ν i * ν j + ν j * ν i = 0)
    (hν₀ : ∀ i, ν i * ν i = 0) (M : Matrix ι ι R) {k : ℕ} {s : Finset ι} (hs : s.card = 2 * k) :
    pairDividedPower hν (fun p ↦ M p.1 p.2)
        (({q | q.1 < q.2} : Finset (Fin s.card × Fin s.card)).map
          ((s.orderEmbOfFin rfl).toEmbedding.prodMap (s.orderEmbOfFin rfl).toEmbedding)) k =
      (M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).pfaffian •
        (List.ofFn (ν ∘ s.orderEmbOfFin rfl)).prod := by
  -- The top divided power, for a number of generators only propositionally equal to `2 * k`.
  have top : ∀ m : ℕ, m = 2 * k → ∀ {ν' : Fin m → A} (hν' : ∀ i j, ν' i * ν' j + ν' j * ν' i = 0),
      (∀ i, ν' i * ν' i = 0) → ∀ M' : Matrix (Fin m) (Fin m) R,
        pairDividedPower hν' (fun p ↦ M' p.1 p.2) {p | p.1 < p.2} k =
          M'.pfaffian • (List.ofFn ν').prod := by
    rintro m rfl ν' hν' hν₀' M'
    exact pairDividedPower_eq_pfaffian_smul_prod_ofFn hν' hν₀' M'
  rw [pairDividedPower_map]
  convert top _ hs (ν' := ν ∘ s.orderEmbOfFin rfl) (fun i j ↦ hν _ _) (fun i ↦ hν₀ _)
    (M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) using 2 <;> ext <;> simp

/-- **Every monomial of a divided power of a two-form is a Pfaffian.** For anticommuting
square-zero elements `ν i`, indexed by a finite linear order, and a matrix `M`, the `k`-th divided
power of `u = ∑_{i < j} M i j • (ν i * ν j)` is the sum, over the sets `s` of `2 k` indices, of the
Pfaffian of the principal minor of `M` on `s` times the product of the `ν i`, `i ∈ s`, in increasing
order. So the coefficient of each monomial is the signed sum over the decompositions of its index
set into `k` disjoint pairs. -/
theorem pairDividedPower_eq_sum_pfaffian_smul_prod_ofFn (hν : ∀ i j, ν i * ν j + ν j * ν i = 0)
    (hν₀ : ∀ i, ν i * ν i = 0) (M : Matrix ι ι R) (k : ℕ) :
    pairDividedPower hν (fun p ↦ M p.1 p.2) {p | p.1 < p.2} k =
      ∑ s ∈ univ.powersetCard (2 * k),
        (M.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).pfaffian •
          (List.ofFn (ν ∘ s.orderEmbOfFin rfl)).prod := by
  -- Group the sets of `k` disjoint pairs by the set of their `2 k` endpoints.
  set e : Finset (ι × ι) → Finset ι := fun t ↦ (t.val.bind fun p ↦ {p.1, p.2}).toFinset with he
  have mem_e {t : Finset (ι × ι)} {x : ι} : x ∈ e t ↔ ∃ p ∈ t, x = p.1 ∨ x = p.2 := by
    simp only [he, Multiset.mem_toFinset, Multiset.mem_bind, mem_val, Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton]
  have card_e {t : Finset (ι × ι)} (ht : (t.val.bind fun p ↦ {p.1, p.2}).Nodup) :
      (e t).card = 2 * t.card := by
    rw [he, Multiset.toFinset_card_of_nodup ht]
    simp [two_mul]
  rw [pairDividedPower_eq_sum_filter_nodup hν hν₀,
    ← sum_fiberwise_of_maps_to (g := e) (t := univ.powersetCard (2 * k)) fun t ht ↦ ?_]
  · refine sum_congr rfl fun s hs ↦ ?_
    rw [← pairDividedPower_map_orderEmbOfFin hν hν₀ M (mem_powersetCard.1 hs).2,
      pairDividedPower_eq_sum_filter_nodup hν hν₀, filter_filter]
    refine sum_congr (ext fun t ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter, mem_powersetCard]
    have hP {p : ι × ι} := mem_map_prodMap_orderEmbOfFin_iff s rfl (p := p)
    constructor
    · rintro ⟨⟨htP, htk⟩, hnd, rfl⟩
      refine ⟨⟨fun p hp ↦ hP.2 ⟨?_, mem_e.2 ⟨p, hp, .inl rfl⟩, mem_e.2 ⟨p, hp, .inr rfl⟩⟩, htk⟩,
        hnd⟩
      simpa using htP hp
    · rintro ⟨⟨htP, htk⟩, hnd⟩
      refine ⟨⟨fun p hp ↦ by simpa using (hP.1 (htP hp)).1, htk⟩, hnd,
        eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
      · obtain ⟨p, hp, rfl | rfl⟩ := mem_e.1 hx
        exacts [(hP.1 (htP hp)).2.1, (hP.1 (htP hp)).2.2]
      · rw [card_e hnd, htk, (mem_powersetCard.1 hs).2]
  · obtain ⟨ht, hnd⟩ := mem_filter.1 ht
    exact mem_powersetCard.2 ⟨subset_univ _, by rw [card_e hnd, (mem_powersetCard.1 ht).2]⟩

/-- **Pairing with the complementary monomial.** Multiplying the `k`-th divided power of
`u = ∑_{i < j} M i j • (ν i * ν j)` on the left by the ordered product of the generators outside a
set `T` of `2 k` indices keeps only the monomial of `T`, with the Pfaffian of the principal minor of
`M` on `T` as coefficient: every other monomial shares a generator with the left factor. -/
theorem prod_ofFn_mul_pairDividedPower_eq_pfaffian_smul (hν : ∀ i j, ν i * ν j + ν j * ν i = 0)
    (hν₀ : ∀ i, ν i * ν i = 0) (M : Matrix ι ι R) {T : Finset ι} {k : ℕ} (hT : T.card = 2 * k) :
    (List.ofFn (ν ∘ Tᶜ.orderEmbOfFin rfl)).prod *
        pairDividedPower hν (fun p ↦ M p.1 p.2) {p | p.1 < p.2} k =
      (M.submatrix (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)).pfaffian •
        ((List.ofFn (ν ∘ Tᶜ.orderEmbOfFin rfl)).prod *
          (List.ofFn (ν ∘ T.orderEmbOfFin rfl)).prod) := by
  rw [pairDividedPower_eq_sum_pfaffian_smul_prod_ofFn hν hν₀, mul_sum,
    sum_eq_single_of_mem T (mem_powersetCard.2 ⟨subset_univ _, hT⟩) fun s hs hsT ↦ ?_,
    mul_smul_comm]
  -- A set `s` of `2 k` indices other than `T` has an index `i` outside `T`, and the generator
  -- `ν i` occurs in both products.
  obtain ⟨i, his, hiT⟩ : ∃ i ∈ s, i ∉ T := by
    by_contra! h
    exact hsT (eq_of_subset_of_card_le h (by rw [hT, (mem_powersetCard.1 hs).2]))
  have hmem {u : Finset ι} (hiu : i ∈ u) : ν i ∈ List.ofFn (ν ∘ u.orderEmbOfFin rfl) := by
    obtain ⟨j, hj⟩ : i ∈ Set.range (u.orderEmbOfFin rfl) := by simpa using hiu
    exact List.mem_ofFn.2 ⟨j, by simp [hj]⟩
  have hanti (a : A) (ha : a ∈ List.ofFn (ν ∘ Tᶜ.orderEmbOfFin rfl) ++
      List.ofFn (ν ∘ s.orderEmbOfFin rfl)) : a * ν i = -(ν i * a) := by
    obtain ⟨j, rfl⟩ : ∃ j, ν j = a := by
      rcases List.mem_append.1 ha with ha | ha <;>
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
        exact ⟨_, rfl⟩
    exact eq_neg_of_add_eq_zero_left (hν j i)
  rw [mul_smul_comm, List.prod_mul_prod_eq_zero_of_mem (hν₀ i) hanti (hmem (mem_compl.2 hiT))
    (hmem his), smul_zero]

end Minors

end TauCeti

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
    pairDividedPower_eq_pfaffian_smul_prod_ofFn _ (fun i ↦ ι_sq_zero (v i)) B, ιMulti_apply]

/-- **Every monomial of `u ^ k / k!` is a Pfaffian.** In the exterior algebra, the `k`-th divided
power of the two-form `u = ∑_{i < j} B i j • (v i ∧ v j)` in vectors indexed by a finite linear
order is the sum, over the sets `s` of `2 k` indices, of the Pfaffian of the principal minor of `B`
on `s` times the wedge product of the `v i`, `i ∈ s`, in increasing order. -/
theorem coe_evenDividedPowers_dpow_eq_sum_pfaffian_smul_ιMulti {κ : Type*} [LinearOrder κ]
    [Fintype κ] (v : κ → M) (B : Matrix κ κ R) {u : CliffordAlgebra.even (0 : QuadraticForm R M)}
    (hu : (u : _root_.ExteriorAlgebra R M) =
      ∑ p ∈ ({p | p.1 < p.2} : Finset (κ × κ)), B p.1 p.2 • (ι R (v p.1) * ι R (v p.2)))
    (k : ℕ) :
    ((evenDividedPowers R M).dpow k u : _root_.ExteriorAlgebra R M) =
      ∑ s ∈ Finset.univ.powersetCard (2 * k),
        (B.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).pfaffian •
          ιMulti R s.card (v ∘ s.orderEmbOfFin rfl) := by
  rw [coe_evenDividedPowers_dpow_eq_pairDividedPower v (fun p ↦ B p.1 p.2) _ hu,
    pairDividedPower_eq_sum_pfaffian_smul_prod_ofFn _ (fun i ↦ ι_sq_zero (v i)) B]
  simp only [ιMulti_apply, Function.comp_def]

end TauCeti.ExteriorAlgebra
