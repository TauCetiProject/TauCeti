/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.MinimalVectors
import TauCeti.Algebra.Ring.Int.Units

/-!
# `Co₀` on pairs of minimal vectors of the Leech lattice

The minimal vectors of the Leech lattice `Λ` are its `196560` vectors of norm `4`. Two of them
have inner product `0`, `±1`, `±2` or `±4`, and the inner product `4` occurs only for equal
vectors. This file proves that the inner product is the only invariant of an ordered pair of
minimal vectors under `Co₀ = Aut(Λ)`: two pairs `(x, y)` and `(x', y')` of minimal vectors are
carried to each other by an isometry of `Λ` exactly when `⟨x, y⟩ = ⟨x', y'⟩`.

In Conway's terminology a pair of minimal vectors `x`, `y` with inner product `2`, `1` or `0`
spans a triangle `0, x, y` of type `222`, `322` or `422`, the third side `x - y` having norm `4`,
`6` or `8`. So `Co₀` is transitive on the triangles of each of these three types based at the
origin. Classically, for a fixed minimal vector `x` the numbers of minimal vectors `y` with inner
product `2`, `1` and `0` are `4600`, `47104` and `93150`, and the pointwise stabilizers of the
three triangles are `U₆(2)`, the McLaughlin group and `2¹⁰ : M₂₂`. Neither the counts nor these
identifications are proved here.

## Proof

Since `Co₀` is transitive on the minimal vectors
(`TauCeti.Sporadic.Co0.exists_apply_eq_of_mem_vectorsOfNorm_four`), it suffices to show that the
stabilizer of `x = 2e₀ + 2e₁`, the vector `(4, 4, 0, …, 0)` in the congruence coordinates
`x = b / 2`, is transitive on the minimal vectors `y = b / 2` with a given value of
`⟨x, y⟩ = (b₀ + b₁) / 2`. Negating both vectors, the inner product may be taken nonnegative. The
stabilizer contains

* the elements of the monomial subgroup `2¹² : M₂₄` fixing `x`, among them, by the
  5-transitivity of the automorphism group of the Golay code, elements moving any two coordinates
  other than `0` and `1` to `2` and `3` with prescribed signs, and an element exchanging `0` and
  `1`;
* the conjugate of Conway's isometry `ξ` of the standard sextet by the coordinate permutation
  exchanging `0, 1` with `2, 3`. On its negated tetrad `{0, 1, 2, 3}` the isometry `ξ` replaces
  the coordinate `vᵢ` by `(v₀ + v₁ + v₂ + v₃) / 2 - vᵢ`.

Each minimal vector with a given inner product is brought by a chain of such isometries to one
canonical vector: `2e₀ + 2e₂` for the inner product `2`, the vector `(3, -1, …, -1) / 2` for the
inner product `1`, and `2e₀ - 2e₁` for the inner product `0`. The chain is found from the
coordinates `(b₀, b₁)` and the shape of the vector, `(±4², 0²²)`, `(±2⁸, 0¹⁶)` or `(∓3, ±1²³)`.
For example a vector with `(b₀, b₁) = (2, 2)` has the second shape; with two further points of
its octad moved to `2`, `3` with the signs making the coordinates `(2, 2, 2, -2)`, the conjugate
of `ξ` gives the coordinates `(0, 4)` at `0`, `1`, so the image is `2e₁ ± 2eⱼ`, which the
monomial subgroup carries to `2e₀ + 2e₂`.

## Main declarations

* `TauCeti.Sporadic.Co0.exists_apply_eq_and_apply_eq_of_integralForm_eq`: `Co₀` is transitive on
  the ordered pairs of minimal vectors with a given inner product.
* `TauCeti.Sporadic.Co0.exists_apply_eq_and_apply_eq_iff_integralForm_eq`: the orbits of `Co₀` on
  the ordered pairs of minimal vectors are the level sets of the inner product.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, third edition,
  Springer, 1999, Chapter 10, §3.3.
* R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics 251, Springer, 2009,
  §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice BinaryGolay

namespace Co0

/-! ### Isometries fixing `2e₀ + 2e₁` -/

/-- An isometry of the Leech lattice fixes `2e₀ + 2e₁` as soon as the image has the coordinates
`2` at `0` and `1`. -/
private theorem apply_leechPairVector_div_two_eq_self (g : Co0)
    (h0 : g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) 0 = 2)
    (h1 : g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) 1 = 2) :
    g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) := by
  refine eq_leechPairVector_div_two ?_ (by decide) (by rw [h0]; simp) (by rw [h1]; simp)
  rw [Isometry.norm_apply, leechLattice_norm_intCast_div_two,
    (leechPairVector_mem (by decide) 1 1).2]
  norm_num

/-- `MovesTo y c` says that some isometry of the Leech lattice fixing the minimal vector
`2e₀ + 2e₁` carries `y` to `c`. -/
private def MovesTo (y c : Fin 24 → ℚ) : Prop :=
  ∃ g : Co0, g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) ∧ g y = c

/-- To carry a minimal vector `b / 2` to `c` it suffices to carry its image under an isometry
`g` fixing `2e₀ + 2e₁`, again a minimal vector `b' / 2`, to `c`. The coordinates of `b'` are read
off from those of the image: a coordinate `n / 2` of the image gives the coordinate `n` of `b'`. -/
private theorem MovesTo.of_apply {b : Fin 24 → ℤ} {c : Fin 24 → ℚ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) (g : Co0)
    (hgx : g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2))
    (h : ∀ b' ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors,
      (∀ (l : Fin 24) (n : ℤ), g (fun k ↦ (b k : ℚ) / 2) l = (n : ℚ) / 2 → b' l = n) →
        MovesTo (fun k ↦ (b' k : ℚ) / 2) c) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) c := by
  obtain ⟨b', hb', hgb', hb'k⟩ := exists_apply_intCast_div_two_eq g hb
  obtain ⟨g', hg'x, hg'y⟩ := h b' hb' hb'k
  exact ⟨g' * g, by rw [Isometry.mul_apply, hgx, hg'x], by rw [Isometry.mul_apply, hgb', hg'y]⟩

/-- Two vectors carried to the same vector by isometries fixing `2e₀ + 2e₁` are carried to
each other by such an isometry. -/
private theorem MovesTo.exists_apply_eq {y y' c : Fin 24 → ℚ} (h : MovesTo y c)
    (h' : MovesTo y' c) :
    ∃ g : Co0, g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) ∧ g y = y' := by
  obtain ⟨g, hgx, hgy⟩ := h
  obtain ⟨g', hg'x, hg'y⟩ := h'
  refine ⟨g'⁻¹ * g, ?_, ?_⟩
  · rw [Isometry.mul_apply, hgx, Isometry.inv_apply]
    exact (congrArg g'.symm hg'x).symm.trans (g'.symm_apply_apply _)
  · rw [Isometry.mul_apply, hgy, ← hg'y, Isometry.inv_apply, Isometry.symm_apply_apply]

/-- An element of the monomial subgroup fixing `2e₀ + 2e₁` and the coordinate `0`, and moving
the coordinate `j` to the coordinate `2` with the sign `t`. -/
private theorem exists_apply_zero_eq_and_apply_two_eq {j : Fin 24} (hj0 : j ≠ 0) (hj1 : j ≠ 1)
    (t : ℤˣ) :
    ∃ g : Co0, g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) ∧
      ∀ v : Fin 24 → ℚ, g v 0 = v 0 ∧ g v 2 = ((t : ℤ) : ℚ) * v j := by
  have hinj : Function.Injective ![0, 1, j] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨g, -, hg⟩ := exists_mem_monomialSubgroup_forall_apply_eq (n := 3) (by norm_num)
    ⟨![0, 1, j], hinj⟩ ⟨![0, 1, 2], by decide⟩ ![1, 1, t]
  have h0 (v : Fin 24 → ℚ) : g v 0 = v 0 := by simpa using hg v 0
  have h1 (v : Fin 24 → ℚ) : g v 1 = v 1 := by simpa using hg v 1
  have h2 (v : Fin 24 → ℚ) : g v 2 = ((t : ℤ) : ℚ) * v j := by simpa using hg v 2
  refine ⟨g, apply_leechPairVector_div_two_eq_self g ?_ ?_, fun v ↦ ⟨h0 v, h2 v⟩⟩
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- An element of the monomial subgroup fixing `2e₀ + 2e₁` and exchanging the coordinates `0`
and `1`. -/
private theorem exists_apply_zero_eq_apply_one :
    ∃ g : Co0, g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) ∧
      ∀ v : Fin 24 → ℚ, g v 0 = v 1 ∧ g v 1 = v 0 := by
  obtain ⟨g, -, hg⟩ := exists_mem_monomialSubgroup_forall_apply_eq (n := 2) (by norm_num)
    ⟨![1, 0], by decide⟩ ⟨![0, 1], by decide⟩ ![1, 1]
  have h0 (v : Fin 24 → ℚ) : g v 0 = v 1 := by simpa using hg v 0
  have h1 (v : Fin 24 → ℚ) : g v 1 = v 0 := by simpa using hg v 1
  refine ⟨g, apply_leechPairVector_div_two_eq_self g ?_ ?_, fun v ↦ ⟨h0 v, h1 v⟩⟩
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- **Conway's isometry between two monomial elements.** For coordinates `p ≠ q` other than `0`
and `1` and signs `s`, `t`, move the coordinates `0, 1, p, q` onto the tetrad `{0, 1, 2, 3}` with
the signs `1, 1, s, t`, apply Conway's isometry of the standard sextet, and exchange the
coordinates `0, 1` with `2, 3`. The composite fixes `2e₀ + 2e₁`, and its coordinates at
`0, 1, 2, 3` are those of Conway's isometry on its negated tetrad. -/
private theorem exists_apply_eq_sextetIsometry {p q : Fin 24} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hpq : p ≠ q) (s t : ℤˣ) :
    ∃ g : Co0, g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) ∧
      ∀ v : Fin 24 → ℚ,
        g v 0 = (v 0 + v 1 - ((s : ℤ) : ℚ) * v p + ((t : ℤ) : ℚ) * v q) / 2 ∧
        g v 1 = (v 0 + v 1 + ((s : ℤ) : ℚ) * v p - ((t : ℤ) : ℚ) * v q) / 2 ∧
        g v 2 = (-v 0 + v 1 + ((s : ℤ) : ℚ) * v p + ((t : ℤ) : ℚ) * v q) / 2 ∧
        g v 3 = (v 0 - v 1 + ((s : ℤ) : ℚ) * v p + ((t : ℤ) : ℚ) * v q) / 2 := by
  have hinj : Function.Injective ![0, 1, p, q] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨g₁, -, hg₁⟩ := exists_mem_monomialSubgroup_forall_apply_eq (n := 4) (by norm_num)
    ⟨![0, 1, p, q], hinj⟩ ⟨![0, 1, 2, 3], by decide⟩ ![1, 1, s, t]
  obtain ⟨g₂, -, hg₂⟩ := exists_mem_monomialSubgroup_forall_apply_eq (n := 4) (by norm_num)
    ⟨![2, 3, 0, 1], by decide⟩ ⟨![0, 1, 2, 3], by decide⟩ ![1, 1, 1, 1]
  have h10 (v : Fin 24 → ℚ) : g₁ v 0 = v 0 := by simpa using hg₁ v 0
  have h11 (v : Fin 24 → ℚ) : g₁ v 1 = v 1 := by simpa using hg₁ v 1
  have h12 (v : Fin 24 → ℚ) : g₁ v 2 = ((s : ℤ) : ℚ) * v p := by simpa using hg₁ v 2
  have h13 (v : Fin 24 → ℚ) : g₁ v 3 = ((t : ℤ) : ℚ) * v q := by simpa using hg₁ v 3
  have h20 (v : Fin 24 → ℚ) : g₂ v 0 = v 2 := by simpa using hg₂ v 0
  have h21 (v : Fin 24 → ℚ) : g₂ v 1 = v 3 := by simpa using hg₂ v 1
  have h22 (v : Fin 24 → ℚ) : g₂ v 2 = v 0 := by simpa using hg₂ v 2
  have h23 (v : Fin 24 → ℚ) : g₂ v 3 = v 1 := by simpa using hg₂ v 3
  have ht : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 24)), standardSextet i = 0 := by
    rw [standardSextet_def]
    decide
  have key (v : Fin 24 → ℚ) :
      (g₂ * sextetIsometry isSextet_standardSextet 0 * g₁) v 0 =
          (v 0 + v 1 - ((s : ℤ) : ℚ) * v p + ((t : ℤ) : ℚ) * v q) / 2 ∧
        (g₂ * sextetIsometry isSextet_standardSextet 0 * g₁) v 1 =
          (v 0 + v 1 + ((s : ℤ) : ℚ) * v p - ((t : ℤ) : ℚ) * v q) / 2 ∧
        (g₂ * sextetIsometry isSextet_standardSextet 0 * g₁) v 2 =
          (-v 0 + v 1 + ((s : ℤ) : ℚ) * v p + ((t : ℤ) : ℚ) * v q) / 2 ∧
        (g₂ * sextetIsometry isSextet_standardSextet 0 * g₁) v 3 =
          (v 0 - v 1 + ((s : ℤ) : ℚ) * v p + ((t : ℤ) : ℚ) * v q) / 2 := by
    rw [Isometry.mul_apply, Isometry.mul_apply, h20, h21, h22, h23,
      sextetIsometry_standardSextet_apply_of_eq_zero (ht 0 (by decide)),
      sextetIsometry_standardSextet_apply_of_eq_zero (ht 1 (by decide)),
      sextetIsometry_standardSextet_apply_of_eq_zero (ht 2 (by decide)),
      sextetIsometry_standardSextet_apply_of_eq_zero (ht 3 (by decide)), h10, h11, h12, h13]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  refine ⟨_, apply_leechPairVector_div_two_eq_self _ ?_ ?_, key⟩
  · rw [(key _).1]
    norm_num [hp0, hp1, hq0, hq1]
  · rw [(key _).2.1]
    norm_num [hp0, hp1, hq0, hq1]

/-! ### Coordinates and points relative to `0` and `1` -/

/-- The coordinates at `0` and `1` of a vector of the third shape: one of them is `±3` when it
is the distinguished coordinate, and the others are `±1`. -/
private theorem leechOddVector_zero_one (c : Fin 24 → ZMod 2) (j : Fin 24) :
    (j = 0 ∧ (leechOddVector c j 0 = 3 ∨ leechOddVector c j 0 = -3) ∧
        (leechOddVector c j 1 = 1 ∨ leechOddVector c j 1 = -1)) ∨
      (j = 1 ∧ (leechOddVector c j 0 = 1 ∨ leechOddVector c j 0 = -1) ∧
        (leechOddVector c j 1 = 3 ∨ leechOddVector c j 1 = -3)) ∨
      (j ≠ 0 ∧ j ≠ 1 ∧ (leechOddVector c j 0 = 1 ∨ leechOddVector c j 0 = -1) ∧
        (leechOddVector c j 1 = 1 ∨ leechOddVector c j 1 = -1)) := by
  obtain ⟨ε, hε⟩ := exists_units_leechOddVector_self_eq c j
  have hε' := Int.units_natAbs ε
  by_cases hj0 : j = 0
  · subst hj0
    obtain ⟨δ, hδ⟩ := exists_units_leechOddVector_eq c (j := 0) (k := 1) (by decide)
    have hδ' := Int.units_natAbs δ
    exact Or.inl ⟨rfl, by omega, by omega⟩
  by_cases hj1 : j = 1
  · subst hj1
    obtain ⟨δ, hδ⟩ := exists_units_leechOddVector_eq c (j := 1) (k := 0) (by decide)
    have hδ' := Int.units_natAbs δ
    exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
  · obtain ⟨δ₀, hδ₀⟩ := exists_units_leechOddVector_eq c (Ne.symm hj0)
    obtain ⟨δ₁, hδ₁⟩ := exists_units_leechOddVector_eq c (Ne.symm hj1)
    have hδ₀' := Int.units_natAbs δ₀
    have hδ₁' := Int.units_natAbs δ₁
    exact Or.inr (Or.inr ⟨hj0, hj1, by omega, by omega⟩)

/-- A set of more than three coordinates has two distinct elements other than `0` and `1`. -/
private theorem exists_mem_ne_zero_ne_one {S : Finset (Fin 24)} (hS : 3 < S.card) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ p ≠ q := by
  have hcard : 1 < ((S.erase 0).erase 1).card := by
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := 0)
    have h2 := Finset.pred_card_le_card_erase (s := S.erase 0) (a := 1)
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_erase] at hp hq
  exact ⟨p, hp.2.2, q, hq.2.2, hp.2.1, hp.1, hq.2.1, hq.1, hpq⟩

/-- An octad has two distinct points other than `0` and `1`. -/
private theorem exists_ne_zero_of_hammingNorm_eq_eight {c : Fin 24 → ZMod 2}
    (hc8 : hammingNorm c = 8) :
    ∃ p q : Fin 24, p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ p ≠ q ∧ c p ≠ 0 ∧ c q ≠ 0 := by
  rw [hammingNorm] at hc8
  obtain ⟨p, hp, q, hq, h⟩ := exists_mem_ne_zero_ne_one
    (S := Finset.univ.filter fun i ↦ c i ≠ 0) (by omega)
  exact ⟨p, q, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, (Finset.mem_filter.mp hp).2,
    (Finset.mem_filter.mp hq).2⟩

/-- The complement of an octad has two distinct points other than `0` and `1`. -/
private theorem exists_eq_zero_of_hammingNorm_eq_eight {c : Fin 24 → ZMod 2}
    (hc8 : hammingNorm c = 8) :
    ∃ p q : Fin 24, p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ p ≠ q ∧ c p = 0 ∧ c q = 0 := by
  rw [hammingNorm] at hc8
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 24)))
    fun i ↦ c i ≠ 0
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  obtain ⟨p, hp, q, hq, h⟩ := exists_mem_ne_zero_ne_one
    (S := Finset.univ.filter fun i ↦ ¬c i ≠ 0) (by omega)
  exact ⟨p, q, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    not_not.mp (Finset.mem_filter.mp hp).2, not_not.mp (Finset.mem_filter.mp hq).2⟩

/-- There is a coordinate other than `0`, `1` and a given one. -/
private theorem exists_ne_zero_ne_one_ne (j : Fin 24) : ∃ r : Fin 24, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ j := by
  by_cases h : j = 2
  · exact ⟨3, by decide, by decide, by rw [h]; decide⟩
  · exact ⟨2, by decide, by decide, Ne.symm h⟩

/-! ### Inner product `2` -/

/-- The minimal vectors `2e₀ ± 2eⱼ` are carried to `2e₀ + 2e₂` by an element of the monomial
subgroup fixing `2e₀ + 2e₁`. -/
private theorem movesTo_of_apply_zero_eq_four {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = 4) (h1 : b 1 = 0) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 2 1 1 k : ℚ) / 2 := by
  have hnorm := leechLattice_norm_intCast_div_two_eq_four hb
  obtain ⟨i, j, hij, s, t, rfl⟩ :=
    mem_leechPairVectors.mp
      (mem_leechPairVectors_of_four_dvd_of_ne_zero hb (k := 0) (by omega) (by omega))
  -- The vector is `2e₀ + 2t eⱼ` with `j` other than `0` and `1`.
  have hi : i = 0 := by
    by_contra hi
    have hj : j ≠ 0 := fun h ↦ by simp [h] at hij
    simp [Ne.symm hi, Ne.symm hj] at h0
  subst hi
  have hj1 : j ≠ 1 := fun hj ↦ by simp [hj] at h1
  have htt := Int.cast_units_mul_self (R := ℚ) t
  obtain ⟨g, hgx, hg⟩ := exists_apply_zero_eq_and_apply_two_eq hij.ne' hj1 t
  refine ⟨g, hgx, eq_leechPairVector_div_two ?_ (by decide) ?_ ?_⟩
  · rw [Isometry.norm_apply, hnorm]
  · rw [(hg _).1, h0]
    norm_num
  · rw [(hg _).2]
    simp only [leechPairVector_apply, hij.ne', ↓reduceIte]
    push_cast
    linear_combination 2 * htt

/-- The minimal vectors `2e₁ ± 2eⱼ` are carried to `2e₀ + 2e₂` by an element of the monomial
subgroup fixing `2e₀ + 2e₁`: exchange the coordinates `0` and `1`. -/
private theorem movesTo_of_apply_one_eq_four {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = 0) (h1 : b 1 = 4) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 2 1 1 k : ℚ) / 2 := by
  obtain ⟨g, hgx, hg⟩ := exists_apply_zero_eq_apply_one
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦ movesTo_of_apply_zero_eq_four hb'
    (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h1]
  · rw [(hg _).2, h0]

/-- A minimal vector with the coordinates `(2, 2)` at `0` and `1`, in congruence coordinates,
is carried to `2e₀ + 2e₂` by an isometry fixing `2e₀ + 2e₁`. It has the second shape. With two
further points `p`, `q` of its octad moved to `2`, `3` with the signs making the coordinates
`(2, 2, 2, -2)`, Conway's isometry gives the coordinates `(0, 0, 0, 4)`. -/
private theorem movesTo_of_apply_zero_eq_two_of_apply_one_eq_two {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = 2) (h1 : b 1 = 2) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 2 1 1 k : ℚ) / 2 := by
  obtain ⟨c, -, hc8, d, -, -, rfl⟩ := mem_leechOctadVectors.mp
    (mem_leechOctadVectors_of_even_of_not_four_dvd hb (k := 0) (by rw [h0]; decide)
      (by rw [h0]; decide))
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpq, hcp, hcq⟩ :=
    exists_ne_zero_of_hammingNorm_eq_eight hc8
  obtain ⟨s, hs⟩ := exists_units_leechOctadVector_eq d hcp
  obtain ⟨t, ht⟩ := exists_units_leechOctadVector_eq d hcq
  have hss := Int.cast_units_mul_self (R := ℚ) s
  have htt := Int.cast_units_mul_self (R := ℚ) t
  obtain ⟨g, hgx, hg⟩ := exists_apply_eq_sextetIsometry hp0 hp1 hq0 hq1 hpq s (-t)
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦ movesTo_of_apply_one_eq_four hb'
    (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h0, h1, hs, ht]
    push_cast
    linear_combination -hss / 2 - htt / 2
  · rw [(hg _).2.1, h0, h1, hs, ht]
    push_cast
    linear_combination hss / 2 + htt / 2

/-- A minimal vector whose coordinates at `0` and `1` add up to `4` and whose coordinates at `2`
and `3` are `±1`, in congruence coordinates, is carried to `2e₀ + 2e₂` by an isometry fixing
`2e₀ + 2e₁`. With the signs making the coordinates at `2` and `3` equal to `1`, Conway's isometry
gives the coordinates `(2, 2)` at `2` and `3`. -/
private theorem movesTo_of_apply_two_eq_units {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) (h01 : b 0 + b 1 = 4)
    (s t : ℤˣ) (h2 : b 2 = (s : ℤ)) (h3 : b 3 = (t : ℤ)) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 2 1 1 k : ℚ) / 2 := by
  have hss := Int.cast_units_mul_self (R := ℚ) s
  have htt := Int.cast_units_mul_self (R := ℚ) t
  have h01' : (b 0 : ℚ) + b 1 = 4 := by exact_mod_cast h01
  obtain ⟨g, hgx, hg⟩ := exists_apply_eq_sextetIsometry (p := 2) (q := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) s t
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦
    movesTo_of_apply_zero_eq_two_of_apply_one_eq_two hb' (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h2, h3]
    push_cast
    linear_combination h01' / 4 - hss / 4 + htt / 4
  · rw [(hg _).2.1, h2, h3]
    push_cast
    linear_combination h01' / 4 + hss / 4 - htt / 4

/-- **The minimal vectors pairing to `2` with `2e₀ + 2e₁`** are carried to `2e₀ + 2e₂` by
isometries fixing `2e₀ + 2e₁`. In congruence coordinates `b` the pair `(b₀, b₁)` is `(4, 0)` or
`(0, 4)` for the first shape, `(2, 2)` for the second, and `(3, 1)` or `(1, 3)` for the third. -/
private theorem movesTo_of_add_eq_four {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) (h01 : b 0 + b 1 = 4) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 2 1 1 k : ℚ) / 2 := by
  have hshape := hb
  rcases hshape with (hp | ho) | hd
  · obtain ⟨i, j, -, s, t, rfl⟩ := mem_leechPairVectors.mp hp
    have h0 := leechPairVector_eq_zero_or i j s t 0
    have h1 := leechPairVector_eq_zero_or i j s t 1
    have h : leechPairVector i j s t 0 = 4 ∧ leechPairVector i j s t 1 = 0 ∨
        leechPairVector i j s t 0 = 0 ∧ leechPairVector i j s t 1 = 4 := by omega
    rcases h with h | h
    · exact movesTo_of_apply_zero_eq_four hb h.1 h.2
    · exact movesTo_of_apply_one_eq_four hb h.1 h.2
  · obtain ⟨c, -, -, d, -, -, rfl⟩ := mem_leechOctadVectors.mp ho
    have h0 := leechOctadVector_eq_zero_or c d 0
    have h1 := leechOctadVector_eq_zero_or c d 1
    exact movesTo_of_apply_zero_eq_two_of_apply_one_eq_two hb (by omega) (by omega)
  · -- The distinguished coordinate is `0` or `1`, so the coordinates at `2` and `3` are `±1`.
    obtain ⟨c, -, j, rfl⟩ := mem_leechOddVectors.mp hd
    have hj : j = 0 ∨ j = 1 := by
      rcases leechOddVector_zero_one c j with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨-, -, h0, h1⟩
      exacts [Or.inl rfl, Or.inr rfl, by omega]
    obtain ⟨s, hs⟩ := exists_units_leechOddVector_eq c (j := j) (k := 2)
      (by rcases hj with rfl | rfl <;> decide)
    obtain ⟨t, ht⟩ := exists_units_leechOddVector_eq c (j := j) (k := 3)
      (by rcases hj with rfl | rfl <;> decide)
    exact movesTo_of_apply_two_eq_units hb h01 s t hs ht

/-! ### Inner product `1` -/

/-- A minimal vector with the coordinates `(3, -1)` at `0` and `1`, in congruence coordinates,
is carried to `(3, -1, …, -1) / 2` by a sign change fixing `2e₀ + 2e₁`: it is the vector of the
third shape of a Golay codeword `c` containing `0` and `1`, and the sign change is the one by the
complement of `c`. -/
private theorem movesTo_of_apply_zero_eq_three {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = 3) (h1 : b 1 = -1) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechOddVector 1 0 k : ℚ) / 2 := by
  obtain ⟨c, hc, j, rfl⟩ := mem_leechOddVectors.mp
    (mem_leechOddVectors_of_odd hb (k := 0) (by rw [h0]; decide))
  have hj : j = 0 := by
    rcases leechOddVector_zero_one c j with ⟨rfl, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩
    exacts [rfl, by omega, by omega]
  subst hj
  have hc0 : c 0 = 1 := by
    revert h0
    simp only [leechOddVector_apply, ↓reduceIte]
    generalize c 0 = c₀
    revert c₀
    decide
  have hc1 : c 1 = 1 := by
    revert h1
    simp only [leechOddVector_apply, (by decide : (1 : Fin 24) ≠ 0), ↓reduceIte]
    generalize c 1 = c₁
    revert c₁
    decide
  have hd : c + 1 ∈ BinaryGolay.code :=
    add_mem hc (BinaryCode.one_mem_of_isSelfDual isSelfDual_code)
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨signChangeHom (Multiplicative.ofAdd ⟨c + 1, hd⟩),
    apply_leechPairVector_div_two_eq_self _ ?_ ?_, funext fun k ↦ ?_⟩
  · norm_num [hc0, h2]
  · norm_num [hc1, h2]
  · rw [signChangeHom_apply]
    simp only [toAdd_ofAdd, Pi.add_apply, Pi.one_apply, leechOddVector_apply]
    rcases (c k).eq_zero_or_eq_one with h | h
    · have hk : k ≠ 0 := by
        rintro rfl
        rw [hc0] at h
        exact one_ne_zero h
      norm_num [h, hk, ZMod.val_one]
    · simp [h, h2, ZMod.val_one]

/-- A minimal vector with the coordinates `(-1, 3)` at `0` and `1`, in congruence coordinates,
is carried to `(3, -1, …, -1) / 2` by an isometry fixing `2e₀ + 2e₁`: exchange the coordinates
`0` and `1`. -/
private theorem movesTo_of_apply_one_eq_three {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = -1) (h1 : b 1 = 3) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechOddVector 1 0 k : ℚ) / 2 := by
  obtain ⟨g, hgx, hg⟩ := exists_apply_zero_eq_apply_one
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦ movesTo_of_apply_zero_eq_three hb'
    (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h1]
  · rw [(hg _).2, h0]

/-- A minimal vector with the coordinates `(1, 1)` at `0` and `1`, in congruence coordinates,
is carried to `(3, -1, …, -1) / 2` by an isometry fixing `2e₀ + 2e₁`. It has the third shape,
with distinguished coordinate `j`. With `j` and a further point moved to `2`, `3` with the signs
making the coordinates `(1, 1, -3, 1)`, Conway's isometry gives the coordinates
`(-1, -1, 3, -1)`. -/
private theorem movesTo_of_apply_zero_eq_one_of_apply_one_eq_one {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = 1) (h1 : b 1 = 1) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechOddVector 1 0 k : ℚ) / 2 := by
  obtain ⟨c, -, j, rfl⟩ := mem_leechOddVectors.mp
    (mem_leechOddVectors_of_odd hb (k := 0) (by rw [h0]; decide))
  obtain ⟨hj0, hj1⟩ : j ≠ 0 ∧ j ≠ 1 := by
    rcases leechOddVector_zero_one c j with ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨hj0, hj1, -, -⟩
    exacts [by omega, by omega, ⟨hj0, hj1⟩]
  obtain ⟨r, hr0, hr1, hrj⟩ := exists_ne_zero_ne_one_ne j
  obtain ⟨s, hs⟩ := exists_units_leechOddVector_self_eq c j
  obtain ⟨t, ht⟩ := exists_units_leechOddVector_eq c hrj
  have hss := Int.cast_units_mul_self (R := ℚ) s
  have htt := Int.cast_units_mul_self (R := ℚ) t
  obtain ⟨g, hgx, hg⟩ := exists_apply_eq_sextetIsometry hj0 hj1 hr0 hr1 (Ne.symm hrj) (-s) t
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦ movesTo_of_apply_zero_eq_three hb'
    (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h0, h1, hs, ht]
    push_cast
    linear_combination 3 / 4 * hss + 1 / 4 * htt
  · rw [(hg _).2.1, h0, h1, hs, ht]
    push_cast
    linear_combination -3 / 4 * hss - 1 / 4 * htt

/-- A minimal vector of the second shape pairing to `1` with `2e₀ + 2e₁` is carried to
`(3, -1, …, -1) / 2` by an isometry fixing `2e₀ + 2e₁`. With two points off its octad moved to
`2`, `3`, Conway's isometry gives the coordinates `(1, 1)` at `2` and `3`. -/
private theorem movesTo_of_leechOctadVector_of_add_eq_two {c d : Fin 24 → ZMod 2}
    (hb : leechOctadVector c d ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (hc8 : hammingNorm c = 8) (h01 : leechOctadVector c d 0 + leechOctadVector c d 1 = 2) :
    MovesTo (fun k ↦ (leechOctadVector c d k : ℚ) / 2) fun k ↦ (leechOddVector 1 0 k : ℚ) / 2 := by
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpq, hcp, hcq⟩ :=
    exists_eq_zero_of_hammingNorm_eq_eight hc8
  have hbp : leechOctadVector c d p = 0 := by simp [hcp]
  have hbq : leechOctadVector c d q = 0 := by simp [hcq]
  have h01' : (leechOctadVector c d 0 : ℚ) + leechOctadVector c d 1 = 2 := by
    exact_mod_cast h01
  obtain ⟨g, hgx, hg⟩ := exists_apply_eq_sextetIsometry hp0 hp1 hq0 hq1 hpq 1 1
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦
    movesTo_of_apply_zero_eq_one_of_apply_one_eq_one hb' (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, hbp, hbq]
    push_cast
    linear_combination h01' / 4
  · rw [(hg _).2.1, hbp, hbq]
    push_cast
    linear_combination h01' / 4

/-- **The minimal vectors pairing to `1` with `2e₀ + 2e₁`** are carried to
`(3, -1, …, -1) / 2` by isometries fixing `2e₀ + 2e₁`. In congruence coordinates `b` the pair
`(b₀, b₁)` is `(2, 0)` or `(0, 2)` for the second shape and `(3, -1)`, `(-1, 3)` or `(1, 1)` for
the third; the first shape does not occur. -/
private theorem movesTo_of_add_eq_two {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) (h01 : b 0 + b 1 = 2) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechOddVector 1 0 k : ℚ) / 2 := by
  have hshape := hb
  rcases hshape with (hp | ho) | hd
  · obtain ⟨i, j, -, s, t, rfl⟩ := mem_leechPairVectors.mp hp
    have h0 := leechPairVector_eq_zero_or i j s t 0
    have h1 := leechPairVector_eq_zero_or i j s t 1
    omega
  · obtain ⟨c, -, hc8, d, -, -, rfl⟩ := mem_leechOctadVectors.mp ho
    exact movesTo_of_leechOctadVector_of_add_eq_two hb hc8 h01
  · obtain ⟨c, -, j, rfl⟩ := mem_leechOddVectors.mp hd
    rcases leechOddVector_zero_one c j with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ | ⟨-, -, h0, h1⟩
    · exact movesTo_of_apply_zero_eq_three hb (by omega) (by omega)
    · exact movesTo_of_apply_one_eq_three hb (by omega) (by omega)
    · exact movesTo_of_apply_zero_eq_one_of_apply_one_eq_one hb (by omega) (by omega)

/-! ### Inner product `0` -/

/-- A minimal vector with the coordinates `(4, -4)` at `0` and `1`, in congruence coordinates,
is `2e₀ - 2e₁`. -/
private theorem movesTo_of_apply_zero_eq_four_of_apply_one_eq_neg_four {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = 4) (h1 : b 1 = -4) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 1 1 (-1) k : ℚ) / 2 :=
  ⟨1, Isometry.one_apply _, by
    rw [Isometry.one_apply]
    exact eq_leechPairVector_div_two (leechLattice_norm_intCast_div_two_eq_four hb) (by decide)
      (by norm_num [h0]) (by norm_num [h1])⟩

/-- A minimal vector with the coordinates `(-4, 4)` at `0` and `1`, in congruence coordinates,
is carried to `2e₀ - 2e₁` by an isometry fixing `2e₀ + 2e₁`: exchange the coordinates `0` and
`1`. -/
private theorem movesTo_of_apply_zero_eq_neg_four_of_apply_one_eq_four {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = -4) (h1 : b 1 = 4) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 1 1 (-1) k : ℚ) / 2 := by
  obtain ⟨g, hgx, hg⟩ := exists_apply_zero_eq_apply_one
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦
    movesTo_of_apply_zero_eq_four_of_apply_one_eq_neg_four hb' (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h1]
  · rw [(hg _).2, h0]

/-- A minimal vector of the first shape vanishing at `0` and `1` is carried to `2e₀ - 2e₁` by an
isometry fixing `2e₀ + 2e₁`. It is `2s eᵢ + 2t eⱼ` with `i`, `j` other than `0` and `1`. With
`i`, `j` moved to `2`, `3` with the signs making the coordinates `(0, 0, -4, 4)`, Conway's
isometry gives the coordinates `(0, 0, 4, -4)`. -/
private theorem movesTo_of_mem_leechPairVectors_of_apply_zero_eq_zero {b : Fin 24 → ℤ}
    (hp : b ∈ leechPairVectors) (h0 : b 0 = 0) (h1 : b 1 = 0) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 1 1 (-1) k : ℚ) / 2 := by
  have hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors := Or.inl (Or.inl hp)
  obtain ⟨i, j, hij, s, t, rfl⟩ := mem_leechPairVectors.mp hp
  have hi := (leechPairVector_ne_zero_iff i j s t i).mpr (Or.inl rfl)
  have hj := (leechPairVector_ne_zero_iff i j s t j).mpr (Or.inr rfl)
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hi h0
  have hi1 : i ≠ 1 := by
    rintro rfl
    exact hi h1
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hj h0
  have hj1 : j ≠ 1 := by
    rintro rfl
    exact hj h1
  have hss := Int.cast_units_mul_self (R := ℚ) s
  have htt := Int.cast_units_mul_self (R := ℚ) t
  obtain ⟨g, hgx, hg⟩ := exists_apply_eq_sextetIsometry hi0 hi1 hj0 hj1 hij.ne (-s) t
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦
    movesTo_of_apply_zero_eq_four_of_apply_one_eq_neg_four hb' (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h0, h1]
    simp only [leechPairVector_apply, hij.ne', ↓reduceIte]
    push_cast
    linear_combination hss + htt
  · rw [(hg _).2.1, h0, h1]
    simp only [leechPairVector_apply, hij.ne', ↓reduceIte]
    push_cast
    linear_combination -hss - htt

/-- A minimal vector with the coordinates `(2, -2)` at `0` and `1`, in congruence coordinates,
is carried to `2e₀ - 2e₁` by an isometry fixing `2e₀ + 2e₁`. It has the second shape. With two
further points of its octad moved to `2`, `3` with the signs making the coordinates
`(2, -2, 2, 2)`, Conway's isometry gives the coordinates `(0, 4, 0, 0)`, so the image has the
first shape. -/
private theorem movesTo_of_apply_zero_eq_two_of_apply_one_eq_neg_two {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = 2) (h1 : b 1 = -2) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 1 1 (-1) k : ℚ) / 2 := by
  obtain ⟨c, -, hc8, d, -, -, rfl⟩ := mem_leechOctadVectors.mp
    (mem_leechOctadVectors_of_even_of_not_four_dvd hb (k := 0) (by rw [h0]; decide)
      (by rw [h0]; decide))
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpq, hcp, hcq⟩ :=
    exists_ne_zero_of_hammingNorm_eq_eight hc8
  obtain ⟨s, hs⟩ := exists_units_leechOctadVector_eq d hcp
  obtain ⟨t, ht⟩ := exists_units_leechOctadVector_eq d hcq
  have hss := Int.cast_units_mul_self (R := ℚ) s
  have htt := Int.cast_units_mul_self (R := ℚ) t
  obtain ⟨g, hgx, hg⟩ := exists_apply_eq_sextetIsometry hp0 hp1 hq0 hq1 hpq s t
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦ ?_
  have h3 : b' 3 = 4 := by
    apply hb'k
    rw [(hg _).2.2.2, h0, h1, hs, ht]
    push_cast
    linear_combination hss / 2 + htt / 2
  refine movesTo_of_mem_leechPairVectors_of_apply_zero_eq_zero
    (mem_leechPairVectors_of_four_dvd_of_ne_zero hb' (k := 3) (by omega) (by omega))
    (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h0, h1, hs, ht]
    push_cast
    linear_combination -hss / 2 + htt / 2
  · rw [(hg _).2.1, h0, h1, hs, ht]
    push_cast
    linear_combination hss / 2 - htt / 2

/-- A minimal vector with the coordinates `(-2, 2)` at `0` and `1`, in congruence coordinates,
is carried to `2e₀ - 2e₁` by an isometry fixing `2e₀ + 2e₁`: exchange the coordinates `0` and
`1`. -/
private theorem movesTo_of_apply_zero_eq_neg_two_of_apply_one_eq_two {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h0 : b 0 = -2) (h1 : b 1 = 2) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 1 1 (-1) k : ℚ) / 2 := by
  obtain ⟨g, hgx, hg⟩ := exists_apply_zero_eq_apply_one
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦
    movesTo_of_apply_zero_eq_two_of_apply_one_eq_neg_two hb' (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h1]
  · rw [(hg _).2, h0]

/-- A minimal vector of the second shape vanishing at `0` and `1` is carried to `2e₀ - 2e₁` by
an isometry fixing `2e₀ + 2e₁`. With two points of its octad moved to `2`, `3` with the signs
making the coordinates `(0, 0, -2, 2)`, Conway's isometry gives the coordinates
`(0, 0, 2, -2)`. -/
private theorem movesTo_of_leechOctadVector_of_apply_zero_eq_zero {c d : Fin 24 → ZMod 2}
    (hb : leechOctadVector c d ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (hc8 : hammingNorm c = 8) (h0 : leechOctadVector c d 0 = 0)
    (h1 : leechOctadVector c d 1 = 0) :
    MovesTo (fun k ↦ (leechOctadVector c d k : ℚ) / 2)
      fun k ↦ (leechPairVector 0 1 1 (-1) k : ℚ) / 2 := by
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpq, hcp, hcq⟩ :=
    exists_ne_zero_of_hammingNorm_eq_eight hc8
  obtain ⟨s, hs⟩ := exists_units_leechOctadVector_eq d hcp
  obtain ⟨t, ht⟩ := exists_units_leechOctadVector_eq d hcq
  have hss := Int.cast_units_mul_self (R := ℚ) s
  have htt := Int.cast_units_mul_self (R := ℚ) t
  obtain ⟨g, hgx, hg⟩ := exists_apply_eq_sextetIsometry hp0 hp1 hq0 hq1 hpq (-s) t
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦
    movesTo_of_apply_zero_eq_two_of_apply_one_eq_neg_two hb' (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, h0, h1, hs, ht]
    push_cast
    linear_combination hss / 2 + htt / 2
  · rw [(hg _).2.1, h0, h1, hs, ht]
    push_cast
    linear_combination -hss / 2 - htt / 2

/-- A minimal vector of the third shape pairing to `0` with `2e₀ + 2e₁` is carried to
`2e₀ - 2e₁` by an isometry fixing `2e₀ + 2e₁`. With its distinguished coordinate `j` and a
further point moved to `2`, `3` with the signs making the coordinates `(-3, 1)` there, Conway's
isometry gives the coordinates `(2, -2)` at `2`, `3`. -/
private theorem movesTo_of_leechOddVector_of_add_eq_zero {c : Fin 24 → ZMod 2} {j : Fin 24}
    (hb : leechOddVector c j ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) (h01 : leechOddVector c j 0 + leechOddVector c j 1 = 0) :
    MovesTo (fun k ↦ (leechOddVector c j k : ℚ) / 2)
      fun k ↦ (leechPairVector 0 1 1 (-1) k : ℚ) / 2 := by
  obtain ⟨r, hr0, hr1, hrj⟩ := exists_ne_zero_ne_one_ne j
  obtain ⟨s, hs⟩ := exists_units_leechOddVector_self_eq c j
  obtain ⟨t, ht⟩ := exists_units_leechOddVector_eq c hrj
  have hss := Int.cast_units_mul_self (R := ℚ) s
  have htt := Int.cast_units_mul_self (R := ℚ) t
  have h01' : (leechOddVector c j 0 : ℚ) + leechOddVector c j 1 = 0 := by exact_mod_cast h01
  obtain ⟨g, hgx, hg⟩ := exists_apply_eq_sextetIsometry hj0 hj1 hr0 hr1 (Ne.symm hrj) (-s) t
  refine MovesTo.of_apply hb g hgx fun b' hb' hb'k ↦
    movesTo_of_apply_zero_eq_two_of_apply_one_eq_neg_two hb' (hb'k _ _ ?_) (hb'k _ _ ?_)
  · rw [(hg _).1, hs, ht]
    push_cast
    linear_combination h01' / 4 + 3 / 4 * hss + 1 / 4 * htt
  · rw [(hg _).2.1, hs, ht]
    push_cast
    linear_combination h01' / 4 - 3 / 4 * hss - 1 / 4 * htt

/-- **The minimal vectors orthogonal to `2e₀ + 2e₁`** are carried to `2e₀ - 2e₁` by isometries
fixing `2e₀ + 2e₁`. In congruence coordinates `b` the pair `(b₀, b₁)` is `(4, -4)`, `(-4, 4)` or
`(0, 0)` for the first shape, `(2, -2)`, `(-2, 2)` or `(0, 0)` for the second, and `(1, -1)` or
`(-1, 1)` for the third. -/
private theorem movesTo_of_add_eq_zero {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) (h01 : b 0 + b 1 = 0) :
    MovesTo (fun k ↦ (b k : ℚ) / 2) fun k ↦ (leechPairVector 0 1 1 (-1) k : ℚ) / 2 := by
  have hshape := hb
  rcases hshape with (hp | ho) | hd
  · have h0 := mem_leechPairVectors.mp hp
    obtain ⟨i, j, -, s, t, rfl⟩ := h0
    have h1 := leechPairVector_eq_zero_or i j s t 1
    have h : leechPairVector i j s t 0 = 4 ∧ leechPairVector i j s t 1 = -4 ∨
        leechPairVector i j s t 0 = -4 ∧ leechPairVector i j s t 1 = 4 ∨
        leechPairVector i j s t 0 = 0 ∧ leechPairVector i j s t 1 = 0 := by omega
    rcases h with h | h | h
    · exact movesTo_of_apply_zero_eq_four_of_apply_one_eq_neg_four hb h.1 h.2
    · exact movesTo_of_apply_zero_eq_neg_four_of_apply_one_eq_four hb h.1 h.2
    · exact movesTo_of_mem_leechPairVectors_of_apply_zero_eq_zero hp h.1 h.2
  · obtain ⟨c, -, hc8, d, -, -, rfl⟩ := mem_leechOctadVectors.mp ho
    have h1 := leechOctadVector_eq_zero_or c d 1
    have h : leechOctadVector c d 0 = 2 ∧ leechOctadVector c d 1 = -2 ∨
        leechOctadVector c d 0 = -2 ∧ leechOctadVector c d 1 = 2 ∨
        leechOctadVector c d 0 = 0 ∧ leechOctadVector c d 1 = 0 := by omega
    rcases h with h | h | h
    · exact movesTo_of_apply_zero_eq_two_of_apply_one_eq_neg_two hb h.1 h.2
    · exact movesTo_of_apply_zero_eq_neg_two_of_apply_one_eq_two hb h.1 h.2
    · exact movesTo_of_leechOctadVector_of_apply_zero_eq_zero hb hc8 h.1 h.2
  · obtain ⟨c, -, j, rfl⟩ := mem_leechOddVectors.mp hd
    rcases leechOddVector_zero_one c j with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩ | ⟨hj0, hj1, -, -⟩
    · omega
    · omega
    · exact movesTo_of_leechOddVector_of_add_eq_zero hb hj0 hj1 h01

/-! ### The stabilizer of `2e₀ + 2e₁` on the minimal vectors -/

/-- **The inner products of the minimal vectors with `2e₀ + 2e₁`**: in congruence coordinates
`b`, the sum `b₀ + b₁`, twice the pairing with `2e₀ + 2e₁`, is `0`, `±2`, `±4` or `±8`, and the
value `8` occurs only for `(b₀, b₁) = (4, 4)`. -/
private theorem apply_zero_add_apply_one_eq {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) :
    b 0 + b 1 = 0 ∨ b 0 + b 1 = 2 ∨ b 0 + b 1 = 4 ∨ (b 0 = 4 ∧ b 1 = 4) ∨
      b 0 + b 1 = -2 ∨ b 0 + b 1 = -4 ∨ b 0 + b 1 = -8 := by
  rcases hb with (hb | hb) | hb
  · obtain ⟨i, j, -, s, t, rfl⟩ := mem_leechPairVectors.mp hb
    have h0 := leechPairVector_eq_zero_or i j s t 0
    have h1 := leechPairVector_eq_zero_or i j s t 1
    omega
  · obtain ⟨c, -, -, d, -, -, rfl⟩ := mem_leechOctadVectors.mp hb
    have h0 := leechOctadVector_eq_zero_or c d 0
    have h1 := leechOctadVector_eq_zero_or c d 1
    omega
  · obtain ⟨c, -, j, rfl⟩ := mem_leechOddVectors.mp hb
    rcases leechOddVector_zero_one c j with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩ | ⟨-, -, h0, h1⟩ <;>
      omega

/-- A minimal vector `b / 2` pairing to `4` with `2e₀ + 2e₁` is `2e₀ + 2e₁`. -/
private theorem intCast_div_two_eq_of_add_eq_eight {b : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) (h : b 0 + b 1 = 8) :
    (fun k ↦ (b k : ℚ) / 2) = fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2 := by
  have h4 : b 0 = 4 ∧ b 1 = 4 := by
    have h' := apply_zero_add_apply_one_eq hb
    omega
  exact eq_leechPairVector_div_two (leechLattice_norm_intCast_div_two_eq_four hb) (by decide)
    (by norm_num [h4.1]) (by norm_num [h4.2])

/-- The stabilizer of `2e₀ + 2e₁` is transitive on the minimal vectors with a given nonnegative
inner product with it, in congruence coordinates. -/
private theorem exists_apply_intCast_div_two_eq_of_add_eq {b b' : Fin 24 → ℤ}
    (hb : b ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (hb' : b' ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors)
    (h : b 0 + b 1 = b' 0 + b' 1) (hn : 0 ≤ b 0 + b 1) :
    ∃ g : Co0, g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) ∧
      g (fun k ↦ (b k : ℚ) / 2) = fun k ↦ (b' k : ℚ) / 2 := by
  rcases apply_zero_add_apply_one_eq hb with hk | hk | hk | hk | hk | hk | hk
  · exact (movesTo_of_add_eq_zero hb hk).exists_apply_eq
      (movesTo_of_add_eq_zero hb' (h.symm.trans hk))
  · exact (movesTo_of_add_eq_two hb hk).exists_apply_eq
      (movesTo_of_add_eq_two hb' (h.symm.trans hk))
  · exact (movesTo_of_add_eq_four hb hk).exists_apply_eq
      (movesTo_of_add_eq_four hb' (h.symm.trans hk))
  · have hk8 : b 0 + b 1 = 8 := by omega
    exact ⟨1, Isometry.one_apply _, by
      rw [Isometry.one_apply, intCast_div_two_eq_of_add_eq_eight hb hk8,
        intCast_div_two_eq_of_add_eq_eight hb' (h.symm.trans hk8)]⟩
  all_goals omega

/-- The stabilizer of `2e₀ + 2e₁` is transitive on the minimal vectors with a given nonnegative
inner product with it. -/
private theorem exists_apply_eq_of_add_eq_of_nonneg {y y' : leechLattice}
    (hy : y ∈ leechLattice.vectorsOfNorm 4) (hy' : y' ∈ leechLattice.vectorsOfNorm 4)
    (h : (y : Fin 24 → ℚ) 0 + (y : Fin 24 → ℚ) 1 =
      (y' : Fin 24 → ℚ) 0 + (y' : Fin 24 → ℚ) 1)
    (hn : 0 ≤ (y : Fin 24 → ℚ) 0 + (y : Fin 24 → ℚ) 1) :
    ∃ g : Co0, g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) ∧
      g (y : Fin 24 → ℚ) = y' := by
  obtain ⟨b, hb, hyb⟩ := (mem_vectorsOfNorm_four_leechLattice_iff y).mp hy
  obtain ⟨b', hb', hyb'⟩ := (mem_vectorsOfNorm_four_leechLattice_iff y').mp hy'
  have hyk (k : Fin 24) : (y : Fin 24 → ℚ) k = (b k : ℚ) / 2 := congrFun hyb k
  have hyk' (k : Fin 24) : (y' : Fin 24 → ℚ) k = (b' k : ℚ) / 2 := congrFun hyb' k
  rw [hyk, hyk, hyk', hyk'] at h
  rw [hyk, hyk] at hn
  rw [hyb, hyb']
  exact exists_apply_intCast_div_two_eq_of_add_eq hb hb'
    (by exact_mod_cast (by linarith : (b 0 : ℚ) + b 1 = b' 0 + b' 1))
    (by exact_mod_cast (by linarith : (0 : ℚ) ≤ (b 0 : ℚ) + b 1))

/-- **The stabilizer of `2e₀ + 2e₁` is transitive on the minimal vectors with a given inner
product with it.** A negative inner product is reduced to a positive one by negating both
vectors. -/
private theorem exists_apply_eq_of_add_eq {y y' : leechLattice}
    (hy : y ∈ leechLattice.vectorsOfNorm 4) (hy' : y' ∈ leechLattice.vectorsOfNorm 4)
    (h : (y : Fin 24 → ℚ) 0 + (y : Fin 24 → ℚ) 1 =
      (y' : Fin 24 → ℚ) 0 + (y' : Fin 24 → ℚ) 1) :
    ∃ g : Co0, g (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) =
        (fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) ∧
      g (y : Fin 24 → ℚ) = y' := by
  rcases le_total 0 ((y : Fin 24 → ℚ) 0 + (y : Fin 24 → ℚ) 1) with hn | hn
  · exact exists_apply_eq_of_add_eq_of_nonneg hy hy' h hn
  · obtain ⟨g, hgx, hgy⟩ := exists_apply_eq_of_add_eq_of_nonneg
      ((neg_mem_vectorsOfNorm_iff y).mpr hy) ((neg_mem_vectorsOfNorm_iff y').mpr hy')
      (by
        rw [NegMemClass.coe_neg, NegMemClass.coe_neg]
        simp only [Pi.neg_apply]
        linarith)
      (by
        rw [NegMemClass.coe_neg]
        simp only [Pi.neg_apply]
        linarith)
    rw [NegMemClass.coe_neg, NegMemClass.coe_neg, map_neg, neg_inj] at hgy
    exact ⟨g, hgx, hgy⟩

/-! ### Transitivity on the pairs with a given inner product -/

/-- An isometry carrying the minimal vector `x` to `2e₀ + 2e₁` turns the inner product of `x`
and `y` into the sum of the coordinates of the image of `y` at `0` and `1`. -/
private theorem apply_zero_add_apply_one_eq_integralForm {x y : leechLattice} (f : Co0)
    (hf : f (x : Fin 24 → ℚ) = fun k ↦ (leechPairVector 0 1 1 1 k : ℚ) / 2) :
    f (y : Fin 24 → ℚ) 0 + f (y : Fin 24 → ℚ) 1 = (leechLattice.integralForm x y : ℚ) := by
  rw [integralForm_cast, ← f.map_app, hf, leechLattice_form_leechPairVector_div_two (by decide)]
  simp

/-- **`Co₀` is transitive on the ordered pairs of minimal vectors of the Leech lattice with a
given inner product**: if `x`, `y` and `x'`, `y'` are vectors of norm `4` with
`⟨x, y⟩ = ⟨x', y'⟩`, then some isometry of the lattice carries `x` to `x'` and `y` to `y'`. -/
theorem exists_apply_eq_and_apply_eq_of_integralForm_eq {x y x' y' : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 4) (hy : y ∈ leechLattice.vectorsOfNorm 4)
    (hx' : x' ∈ leechLattice.vectorsOfNorm 4) (hy' : y' ∈ leechLattice.vectorsOfNorm 4)
    (h : leechLattice.integralForm x y = leechLattice.integralForm x' y') :
    ∃ g : Co0, g (x : Fin 24 → ℚ) = x' ∧ g (y : Fin 24 → ℚ) = y' := by
  obtain ⟨x₀, hx₀, hx₀v⟩ :=
    leechPairVector_mem_image_vectorsOfNorm (i := 0) (j := 1) (by decide) 1 1
  obtain ⟨f, hf⟩ := exists_apply_eq_of_mem_vectorsOfNorm_four hx hx₀
  obtain ⟨f', hf'⟩ := exists_apply_eq_of_mem_vectorsOfNorm_four hx' hx₀
  rw [hx₀v] at hf hf'
  obtain ⟨g, hgx, hgy⟩ := exists_apply_eq_of_add_eq (y := f.carrierEquiv y)
    (y' := f'.carrierEquiv y') ((f.carrierEquiv_mem_vectorsOfNorm_iff y 4).mpr hy)
    ((f'.carrierEquiv_mem_vectorsOfNorm_iff y' 4).mpr hy')
    (by rw [f.coe_carrierEquiv_apply, f'.coe_carrierEquiv_apply,
      apply_zero_add_apply_one_eq_integralForm f hf,
      apply_zero_add_apply_one_eq_integralForm f' hf', h])
  refine ⟨f'⁻¹ * g * f, ?_, ?_⟩
  · rw [Isometry.mul_apply, Isometry.mul_apply, hf, hgx, ← hf', Isometry.inv_apply,
      Isometry.symm_apply_apply]
  · rw [Isometry.mul_apply, Isometry.mul_apply, ← f.coe_carrierEquiv_apply, hgy,
      f'.coe_carrierEquiv_apply, Isometry.inv_apply, Isometry.symm_apply_apply]

/-- **The orbits of `Co₀` on the ordered pairs of minimal vectors of the Leech lattice are the
level sets of the inner product**: for vectors `x`, `y`, `x'`, `y'` of norm `4`, some isometry of
the lattice carries `x` to `x'` and `y` to `y'` exactly when `⟨x, y⟩ = ⟨x', y'⟩`. -/
theorem exists_apply_eq_and_apply_eq_iff_integralForm_eq {x y x' y' : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 4) (hy : y ∈ leechLattice.vectorsOfNorm 4)
    (hx' : x' ∈ leechLattice.vectorsOfNorm 4) (hy' : y' ∈ leechLattice.vectorsOfNorm 4) :
    (∃ g : Co0, g (x : Fin 24 → ℚ) = x' ∧ g (y : Fin 24 → ℚ) = y') ↔
      leechLattice.integralForm x y = leechLattice.integralForm x' y' := by
  refine ⟨?_, exists_apply_eq_and_apply_eq_of_integralForm_eq hx hy hx' hy'⟩
  rintro ⟨g, hgx, hgy⟩
  apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, integralForm_cast, ← hgx, ← hgy, g.map_app]

end Co0

end TauCeti.Sporadic
