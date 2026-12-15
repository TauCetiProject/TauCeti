/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.PoincarePolynomial
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Polynomial.XPow.ProdOneSub
import TauCeti.Algebra.Polynomial.XPow.Regular

/-!
# Heights of roots and factorizations of the Poincaré polynomial

Let `P` be a finite reduced crystallographic root system over a linearly ordered ring in which `2`
is invertible, with a base, Weyl group `W` and length function `ℓ`. For a family `d₁, …, dₙ` of
positive integers, this file proves that the Poincaré polynomial factors as

`∑_{w ∈ W} t^{ℓ(w)} = ∏ᵢ (1 + t + ⋯ + t^{dᵢ - 1})`

if and only if, for every `j ≥ 1`, the number of roots of height `j` is the number of `i` with
`dᵢ > j` (`RootPairing.poincarePolynomial_weylCoxeterSystem_eq_prod_iff`).

When the `dᵢ` are the degrees of a system of basic invariants of `W`, the factorization is a
theorem of Chevalley and Solomon, not proved here. Given it, the forward direction
(`RootPairing.card_height_eq_card_of_poincarePolynomial_weylCoxeterSystem_eq_prod`) is Kostant's
theorem that the partition of the positive roots by height is dual to the partition formed by the
exponents `dᵢ - 1`: there are `#{i : dᵢ - 1 ≥ j}` positive roots of height `j`. In the other
direction, the heights of the roots determine the factorization.

## The argument

It is Macdonald's. His product formula
(`RootPairing.poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod`) reads
`∑_w t^{ℓ(w)} = ∏_{α > 0} (1 - t^{ht(α) + 1}) / (1 - t^{ht(α)})`, and
`∏ᵢ (1 + ⋯ + t^{dᵢ - 1}) = ∏ᵢ (1 - t^{dᵢ}) / (1 - t)`. Clearing denominators, the two agree
exactly when the multisets `{dᵢ} + {ht(α)}` and `{1, …, 1} + {ht(α) + 1}` (with `n` ones) are
equal, since a product of the polynomials `1 - t^k`, `k ≥ 1`, determines the multiset of the `k`
(`Polynomial.prod_map_one_sub_X_pow_inj`). Comparing multiplicities, this says that the number of
roots of height `j` minus the number of height `j + 1` is the number of `dᵢ` equal to `j + 1`,
for every `j ≥ 1`, and that the number of roots of height `1` is the number of `dᵢ > 1`; this
telescopes to the count above.

## Main results

* `RootPairing.poincarePolynomial_weylCoxeterSystem_eq_prod_iff`: for positive integers `dᵢ`,
  `∑_w t^{ℓ(w)} = ∏ᵢ (1 + ⋯ + t^{dᵢ - 1})` if and only if every `j ≥ 1` is the height of exactly
  `#{i : j < dᵢ}` roots.
* `RootPairing.card_height_eq_card_of_poincarePolynomial_weylCoxeterSystem_eq_prod`: the forward
  direction, where positivity of the `dᵢ` is automatic.

## References

* I. G. Macdonald, *The Poincaré series of a Coxeter group*, Math. Ann. **199** (1972), 161–174,
  Corollary (2.7) and the remark following it, p. 164.
* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032.
-/

public section

namespace RootPairing

open Polynomial TauCeti

/-- The counting step: for multisets `D` and `H` of positive integers, `D + H` is
`H` shifted up by one together with `card D` copies of `1` exactly when every `j ≥ 1` occurs in
`H` as often as there are members of `D` above `j`. -/
private lemma add_eq_replicate_add_map_iff {D H : Multiset ℕ} (hD : 0 ∉ D) (hH : 0 ∉ H) :
    D + H = Multiset.replicate (Multiset.card D) 1 + H.map (· + 1) ↔
      ∀ j, 1 ≤ j → H.count j = D.countP (j < ·) := by
  have hshift (j : ℕ) : (H.map (· + 1)).count (j + 1) = H.count j :=
    Multiset.count_map_eq_count' _ _ (add_left_injective 1) j
  have hsucc (j : ℕ) : D.countP (j < ·) = D.count (j + 1) + D.countP (j + 1 < ·) := by
    induction D using Multiset.induction_on with
    | empty => simp
    | cons a D ih =>
      simp only [Multiset.countP_cons, Multiset.count_cons, ih fun h ↦ hD (by simp [h])]
      split_ifs <;> omega
  have hcard : D.countP (0 < ·) = Multiset.card D :=
    Multiset.countP_eq_card.mpr fun a ha ↦ Nat.pos_of_ne_zero fun h ↦ hD (h ▸ ha)
  have hH0 : H.count 0 = 0 := Multiset.count_eq_zero.mpr hH
  have hD0 : D.count 0 = 0 := Multiset.count_eq_zero.mpr hD
  rw [Multiset.ext]
  simp only [Multiset.count_add, Multiset.count_replicate]
  constructor
  · intro h
    -- Both sides of the claim satisfy the recursion `f j = #{d ∈ D : d = j + 1} + f (j + 1)` and
    -- vanish above every member of `D + H`.
    have hrec (j : ℕ) (hj : 1 ≤ j) : H.count j = D.count (j + 1) + H.count (j + 1) := by
      have := h (j + 1)
      rw [hshift] at this
      split_ifs at this <;> omega
    set N := (D + H).sup
    have hbig (j : ℕ) (hj : N < j) : H.count j = 0 ∧ D.countP (j < ·) = 0 := by
      refine ⟨Multiset.count_eq_zero.mpr fun hjH ↦ ?_, Multiset.countP_eq_zero.mpr fun a ha ↦ ?_⟩
      · exact (Multiset.le_sup (Multiset.mem_add.mpr (.inr hjH))).not_gt hj
      · exact ((Multiset.le_sup (Multiset.mem_add.mpr (.inl ha))).trans hj.le).not_gt
    have key (k : ℕ) : ∀ j, 1 ≤ j → N < j + k → H.count j = D.countP (j < ·) := by
      induction k with
      | zero => exact fun j _ hj ↦ by rw [(hbig j hj).1, (hbig j hj).2]
      | succ k ih =>
        intro j hj hjk
        rw [hrec j hj, ih (j + 1) (by omega) (by omega), hsucc j]
    exact fun j hj ↦ key (N + 1) j hj (by omega)
  · intro h v
    rcases v with _ | _ | j
    · simp [hH0, hD0]
    · have h1 := h 1 le_rfl
      have h0 := hsucc 0
      have hs := hshift 0
      simp only [zero_add] at h0 hs ⊢
      simp only [↓reduceIte]
      omega
    · have h1 := h (j + 1) (by omega)
      have h2 := h (j + 1 + 1) (by omega)
      have hs := hsucc (j + 1)
      rw [hshift]
      split_ifs <;> omega

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι]
  (b : P.Base)

/-- The multiset of the heights of the positive roots. -/
private noncomputable def posRootHeights : Multiset ℕ :=
  (posRootsFinset P b).val.map fun i ↦ (b.height i).toNat

/-- Positive roots have positive height. -/
private lemma zero_notMem_posRootHeights : 0 ∉ posRootHeights P b := by
  simp only [posRootHeights, Multiset.mem_map, Finset.mem_val, mem_posRootsFinset, mem_posRoots,
    b.isPos_iff, not_exists, not_and]
  intro i hi
  omega

/-- The number of roots of height `j ≥ 1` is the multiplicity of `j` among the heights of the
positive roots. -/
private lemma natCard_height_eq_count {j : ℕ} (hj : 1 ≤ j) :
    Nat.card {i : ι // b.height i = j} = (posRootHeights P b).count j := by
  classical
  have := Fintype.ofFinite ι
  rw [posRootHeights, Nat.card_eq_fintype_card, Fintype.card_subtype, Multiset.count_map,
    ← Finset.filter_val, Finset.card_val]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_posRootsFinset, mem_posRoots,
    b.isPos_iff]
  omega

variable [Invertible (2 : R)] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]

/-- Macdonald's product formula, written with the multiset of the heights of the positive roots. -/
private lemma poincarePolynomial_mul_prod_posRootHeights :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) *
        ((posRootHeights P b).map fun a ↦ (1 - X ^ a : ℤ[X])).prod =
      (((posRootHeights P b).map (· + 1)).map fun a ↦ (1 - X ^ a : ℤ[X])).prod := by
  have := poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod P b
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod] at this
  simpa only [posRootHeights, Multiset.map_map, Function.comp_def] using this

/-- **Heights of roots and factorizations of the Poincaré polynomial.** For positive integers
`dₖ`, the Poincaré polynomial `∑_{w ∈ W} t^{ℓ(w)}` of the Weyl group is
`∏ₖ (1 + t + ⋯ + t^{dₖ - 1})` if and only if, for every `j ≥ 1`, exactly `#{k : j < dₖ}` roots
have height `j`, that is, as many as there are `k` with `dₖ - 1 ≥ j`. -/
theorem poincarePolynomial_weylCoxeterSystem_eq_prod_iff {κ : Type*} [Fintype κ] (d : κ → ℕ)
    (hd : ∀ k, 0 < d k) :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) = ∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i ↔
      ∀ j : ℕ, 1 ≤ j →
        Nat.card {i : ι // b.height i = j} = (Finset.univ.filter fun k ↦ j < d k).card := by
  classical
  have := P.finite_weylGroup_of_base b
  -- The multisets of the heights of the positive roots and of the `dₖ`, and the products
  -- `Q s = ∏_{a ∈ s} (1 - X ^ a)`.
  set H := posRootHeights P b
  set D : Multiset ℕ := Finset.univ.val.map d with hDdef
  set n := Fintype.card κ with hn
  let Q : Multiset ℕ → ℤ[X] := fun s ↦ (s.map fun a ↦ (1 - X ^ a : ℤ[X])).prod
  have hQadd (s t : Multiset ℕ) : Q (s + t) = Q s * Q t := by
    simp [Q, Multiset.map_add, Multiset.prod_add]
  have hH : 0 ∉ H := zero_notMem_posRootHeights P b
  have hD : 0 ∉ D := by
    simp only [hDdef, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, not_exists]
    exact fun k ↦ (hd k).ne'
  have hQH : Q H ≠ 0 := Multiset.prod_ne_zero fun h ↦ by
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp h
    exact (isRegular_one_sub_X_pow (R := ℤ) (ne_of_mem_of_not_mem ha hH)).ne_zero h0
  have hX : (1 - X : ℤ[X]) ^ n ≠ 0 :=
    pow_ne_zero _ (by simpa using (isRegular_one_sub_X_pow (R := ℤ) one_ne_zero).ne_zero)
  -- Macdonald's formula, and the product of the `q`-integers with denominators cleared.
  have hmac : poincarePolynomial (weylCoxeterSystem P b) * Q H = Q (H.map (· + 1)) :=
    poincarePolynomial_mul_prod_posRootHeights P b
  have hgeom : (∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i) * (1 - X) ^ n = Q D := by
    rw [hn, ← Finset.card_univ, Finset.prod_mul_pow_card]
    simp only [geom_sum_mul_neg]
    rw [Finset.prod_eq_multiset_prod]
    simp only [Q, hDdef, Multiset.map_map, Function.comp_def]
  have hrep : Q (Multiset.replicate n 1) = (1 - X) ^ n := by simp [Q]
  have hcardD : Multiset.card D = n := by simp [hDdef, n]
  have hD' : 0 ∉ D + H := by simpa using ⟨hD, hH⟩
  have hH' : 0 ∉ H.map (· + 1) + Multiset.replicate n 1 := by simp [Multiset.mem_replicate]
  rw [← mul_left_inj' (mul_ne_zero hQH hX),
    show poincarePolynomial (weylCoxeterSystem P b) * (Q H * (1 - X) ^ n) =
      Q (H.map (· + 1) + Multiset.replicate n 1) by
        rw [hQadd, hrep, ← hmac]; ring,
    show (∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i) * (Q H * (1 - X) ^ n) = Q (D + H) by
      rw [hQadd, ← hgeom]; ring,
    prod_map_one_sub_X_pow_inj hH' hD', eq_comm, add_comm (H.map _), ← hcardD,
    add_eq_replicate_add_map_iff hD hH]
  refine forall₂_congr fun j hj ↦ ?_
  rw [← natCard_height_eq_count P b hj, hDdef, Multiset.countP_map, ← Finset.filter_val,
    Finset.card_val]

/-- **Kostant's height partition, from the Poincaré polynomial.** If the Poincaré polynomial of
the Weyl group is `∏ₖ (1 + t + ⋯ + t^{dₖ - 1})` for some natural numbers `dₖ`, then for every
`j ≥ 1` the number of roots of height `j` is the number of `k` with `dₖ - 1 ≥ j`. For the degrees
`dₖ` of a system of basic invariants of the Weyl group this is Kostant's theorem. -/
theorem card_height_eq_card_of_poincarePolynomial_weylCoxeterSystem_eq_prod {κ : Type*}
    [Fintype κ] (d : κ → ℕ)
    (h : letI := P.finite_weylGroup_of_base b
      poincarePolynomial (weylCoxeterSystem P b) = ∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i)
    (j : ℕ) (hj : 1 ≤ j) :
    Nat.card {i : ι // b.height i = j} = (Finset.univ.filter fun k ↦ j < d k).card := by
  have := P.finite_weylGroup_of_base b
  have hd (k : κ) : 0 < d k := Nat.pos_of_ne_zero fun hk ↦ poincarePolynomial_ne_zero
    (weylCoxeterSystem P b) (h.trans (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])))
  exact (poincarePolynomial_weylCoxeterSystem_eq_prod_iff P b d hd).mp h j hj

end RootPairing
