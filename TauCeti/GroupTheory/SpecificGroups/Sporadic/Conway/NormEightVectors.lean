/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Frame
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Sextet
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.NormEightVectors

/-!
# `Co₀` is transitive on the vectors of norm eight, and Conway's generators

The Leech lattice `Λ` has vectors of norm `8` of eight shapes in the congruence coordinates
`x = a / 2` (`TauCeti.mem_vectorsOfNorm_eight_leechLattice_iff`), and the monomial subgroup
`2¹² : M₂₄` of `Co₀ = Aut(Λ)` preserves each shape. This file proves that the monomial subgroup
together with Conway's isometry `ξ` of the sextet `BinaryGolay.standardSextet` fuses the eight
shapes: any subgroup `K` of `Co₀` containing them acts transitively on the vectors of norm `8`.

Two consequences follow, because the monomial subgroup is the stabilizer of the frame class of
`Λ / 2Λ`, the class of the vectors `±4 eᵢ` of norm `8`:

* such a subgroup `K` is all of `Co₀`, so *the monomial subgroup and `ξ` generate the isometry
  group of the Leech lattice*;
* the orbit of the frame class under `Co₁ = Co₀ / {±1}` consists of all the classes represented by
  vectors of norm `8`, so the index of the monomial subgroup in `Co₀` is the number of these
  classes (`TauCeti.Sporadic.Co0.index_monomialSubgroup`). That number is not computed here.

## The fusion

For four distinct coordinates `q, p₁, p₂, p₃`, a coordinate permutation in `M₂₄`, which is
5-transitive, moves them to `0, 1, 2, 3`, the negated tetrad of `ξ`. A sign change by a Golay
codeword, which can be prescribed on the twelve information coordinates, then makes the
coordinate at `0` nonpositive and those at `1, 2, 3` nonnegative, and

```text
(ξ y)₀ = (-y₀ + y₁ + y₂ + y₃) / 2
```

becomes half the sum of the four absolute values. So a vector `a` of norm `8` with `|a q| = v`
and with `|a p| = w` at three further coordinates is carried by `K` to a vector of norm `8` whose
coordinate at `0` is `(v + 3 w) / 2`, and that coordinate determines the new shape:

```text
(∓3⁵, ±1¹⁹)       1 + 3 · 3 = 10    ↦  ±5 : (±5, ∓3², ±1²¹)
(±2⁸, ±4², 0¹⁴)   4 + 3 · 2 = 10    ↦  ±5 : (±5, ∓3², ±1²¹)
(±2¹², ±4, 0¹¹)   4 + 3 · 2 = 10    ↦  ±5 : (±5, ∓3², ±1²¹)
(±6, ±2⁷, 0¹⁶)    0 + 3 · 2 = 6     ↦  ±3 : (∓3⁵, ±1¹⁹) or (±5, ∓3², ±1²¹)
(±2¹⁶, 0⁸)        0 + 3 · 2 = 6     ↦  ±3 : (∓3⁵, ±1¹⁹) or (±5, ∓3², ±1²¹)
(±4⁴, 0²⁰)        0 + 3 · 4 = 12    ↦  ±6 : (±6, ±2⁷, 0¹⁶)
(±8, 0²³)         8 + 3 · 0 = 8     ↦  ±4 : (±4⁴, 0²⁰), (±2⁸, ±4², 0¹⁴) or (±2¹², ±4, 0¹¹)
```

Every shape is thus fused into the shape `(±5, ∓3², ±1²¹)`, which is a single orbit of the
monomial subgroup, since `M₂₄` is 3-transitive.

## Main declarations

* `TauCeti.Sporadic.Co0.eq_top_of_monomialSubgroup_le_of_sextetIsometry_mem` and
  `TauCeti.Sporadic.Co0.monomialSubgroup_sup_zpowers_sextetIsometry`: the monomial subgroup and
  Conway's isometry generate `Co₀`.
* `TauCeti.Sporadic.Co0.exists_apply_eq_of_mem_vectorsOfNorm_eight`: `Co₀` is transitive on the
  vectors of norm `8`.
* `TauCeti.Sporadic.Co1.orbit_leechFrameClass`: the orbit of the frame class under `Co₁` is the
  set of classes of `Λ / 2Λ` represented by vectors of norm `8`.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.3,
  Theorems 26 and 27.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

open Finset

namespace TauCeti.Sporadic

open IntegralLattice BinaryGolay MulAction Matrix

namespace Co0

variable {K : Subgroup Co0}

/-! ### Conway's isometry after a signed coordinate permutation -/

/-- For four distinct coordinates `q, p₁, p₂, p₃`, a subgroup of `Co₀` containing the monomial
subgroup and Conway's isometry of the standard sextet has an element carrying `x` to a vector
whose coordinate at `0` is half the sum of the absolute values of the four coordinates of `x`: a
coordinate permutation moves them onto the tetrad `{0, 1, 2, 3}`, and a sign change by a Golay
codeword gives them the signs for which Conway's isometry adds them up. -/
private theorem exists_mem_apply_zero_eq (hN : monomialSubgroup ≤ K)
    (hξ : sextetIsometry isSextet_standardSextet 0 ∈ K) (x : Fin 24 → ℚ) {q p₁ p₂ p₃ : Fin 24}
    (hp : [q, p₁, p₂, p₃].Nodup) :
    ∃ g ∈ K, g x 0 = (|x q| + |x p₁| + |x p₂| + |x p₃|) / 2 := by
  -- A Golay automorphism `σ` with `σ 0 = q` and `σ i = pᵢ` for `i = 1, 2, 3`.
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 4) (by norm_num)
    ⟨![0, 1, 2, 3], by decide⟩ ⟨![q, p₁, p₂, p₃], List.nodup_ofFn.mp (by simpa using hp)⟩
  have h0 : (σ : Equiv.Perm (Fin 24)) 0 = q := hσ 0
  have h1 : (σ : Equiv.Perm (Fin 24)) 1 = p₁ := hσ 1
  have h2 : (σ : Equiv.Perm (Fin 24)) 2 = p₂ := hσ 2
  have h3 : (σ : Equiv.Perm (Fin 24)) 3 = p₃ := hσ 3
  -- A Golay codeword `c` that is `1` at `0` exactly when `x q` is positive, and at `i = 1, 2, 3`
  -- exactly when `x pᵢ` is negative: it is the systematic encoding of the message `m`.
  let m : Fin 12 → ZMod 2 := ![if 0 < x q then 1 else 0, if x p₁ < 0 then 1 else 0,
    if x p₂ < 0 then 1 else 0, if x p₃ < 0 then 1 else 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hc : Fin.append m (m ᵥ* block) ∈ BinaryGolay.code := mem_code_iff.mpr ⟨m, rfl⟩
  have hc0 : Fin.append m (m ᵥ* block) 0 = if 0 < x q then 1 else 0 :=
    Fin.append_left m _ 0
  have hc1 : Fin.append m (m ᵥ* block) 1 = if x p₁ < 0 then 1 else 0 :=
    Fin.append_left m _ 1
  have hc2 : Fin.append m (m ᵥ* block) 2 = if x p₂ < 0 then 1 else 0 :=
    Fin.append_left m _ 2
  have hc3 : Fin.append m (m ᵥ* block) 3 = if x p₃ < 0 then 1 else 0 :=
    Fin.append_left m _ 3
  -- The two sign rules.
  have hneg (y : ℚ) : -(if (if 0 < y then (1 : ZMod 2) else 0) = 0 then y else -y) = |y| := by
    by_cases hy : 0 < y
    · simp [hy, abs_of_pos hy]
    · simp [hy, abs_of_nonpos (not_lt.mp hy)]
  have hpos (y : ℚ) : (if (if y < 0 then (1 : ZMod 2) else 0) = 0 then y else -y) = |y| := by
    by_cases hy : y < 0
    · simp [hy, abs_of_neg hy]
    · simp [hy, abs_of_nonneg (not_lt.mp hy)]
  refine ⟨sextetIsometry isSextet_standardSextet 0 *
      (signChangeHom (Multiplicative.ofAdd ⟨_, hc⟩) * coordPermHom σ⁻¹),
    K.mul_mem hξ (hN (mul_mem (signChangeHom_mem_monomialSubgroup _)
      (coordPermHom_mem_monomialSubgroup σ⁻¹))), ?_⟩
  rw [Isometry.mul_apply, sextetIsometry_standardSextet_apply_zero]
  simp only [Isometry.mul_apply, signChangeHom_apply, coordPermHom_apply, toAdd_ofAdd,
    InvMemClass.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm, h0, h1, h2, h3, hc0, hc1, hc2, hc3]
  rw [hneg, hpos, hpos, hpos]

/-! ### The fusion step -/

/-- Isometries of the Leech lattice permute the vectors of norm `8`, in congruence
coordinates. -/
private theorem exists_apply_intCast_div_two_eq (g : Co0) {a : Fin 24 → ℤ}
    (ha : a ∈ leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪
      leechTripledOctadVectors ∪ leechDodecadVectors ∪ leechHexadecadVectors ∪
      leechOddPentadVectors ∪ leechOddTriadVectors) :
    ∃ a' ∈ leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪
      leechTripledOctadVectors ∪ leechDodecadVectors ∪ leechHexadecadVectors ∪
      leechOddPentadVectors ∪ leechOddTriadVectors,
      g (fun i ↦ (a i : ℚ) / 2) = fun i ↦ (a' i : ℚ) / 2 := by
  have hx := ((intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_sixtyFour_iff a).mpr ha).1
  have hnorm : g.carrierEquiv ⟨_, hx⟩ ∈ leechLattice.vectorsOfNorm 8 :=
    (g.carrierEquiv_mem_vectorsOfNorm_iff _ 8).mpr
      ((mem_vectorsOfNorm_eight_leechLattice_iff _).mpr ⟨a, ha, rfl⟩)
  simpa only [Isometry.coe_carrierEquiv_apply] using
    (mem_vectorsOfNorm_eight_leechLattice_iff _).mp hnorm

/-- **The fusion step.** Let `a` be a vector of norm `8` in congruence coordinates, `q` a
coordinate with `|a q| = v`, and `S` a set of at least three other coordinates on which the
coordinates of `a` have absolute value `w`. Then a subgroup of `Co₀` containing the monomial
subgroup and Conway's isometry carries `a` to a vector of norm `8` whose coordinate at `0` is
`(v + 3 w) / 2`. -/
private theorem exists_two_mul_apply_zero_eq (hN : monomialSubgroup ≤ K)
    (hξ : sextetIsometry isSextet_standardSextet 0 ∈ K) {a : Fin 24 → ℤ}
    (ha : a ∈ leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪
      leechTripledOctadVectors ∪ leechDodecadVectors ∪ leechHexadecadVectors ∪
      leechOddPentadVectors ∪ leechOddTriadVectors)
    {S : Finset (Fin 24)} (hS : 2 < #S) {q : Fin 24} (hq : q ∉ S) {v w : ℤ} (hv : |a q| = v)
    (hw : ∀ p ∈ S, |a p| = w) :
    ∃ g ∈ K, ∃ a' ∈ leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪
      leechTripledOctadVectors ∪ leechDodecadVectors ∪ leechHexadecadVectors ∪
      leechOddPentadVectors ∪ leechOddTriadVectors,
      g (fun i ↦ (a i : ℚ) / 2) = (fun i ↦ (a' i : ℚ) / 2) ∧ 2 * a' 0 = v + 3 * w := by
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h₁₂, h₁₃, h₂₃⟩ := two_lt_card.mp hS
  have hnodup : [q, p₁, p₂, p₃].Nodup := by
    simp [h₁₂, h₁₃, h₂₃, (ne_of_mem_of_not_mem hp₁ hq).symm, (ne_of_mem_of_not_mem hp₂ hq).symm,
      (ne_of_mem_of_not_mem hp₃ hq).symm]
  obtain ⟨g, hg, hg0⟩ := exists_mem_apply_zero_eq hN hξ (fun i ↦ (a i : ℚ) / 2) hnodup
  obtain ⟨a', ha', hga'⟩ := exists_apply_intCast_div_two_eq g ha
  refine ⟨g, hg, a', ha', hga', ?_⟩
  rw [hga'] at hg0
  simp only [abs_div, abs_two, ← Int.cast_abs, hv, hw p₁ hp₁, hw p₂ hp₂, hw p₃ hp₃] at hg0
  have h : ((2 * a' 0 : ℤ) : ℚ) = ((v + 3 * w : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h

/-! ### The base vector and the shape `(±5, ∓3², ±1²¹)` -/

/-- The vector `(5, -3, -3, 1, …, 1) / 2` of norm `8` of the Leech lattice, the base point into
whose orbit the fusion carries every vector of norm `8`. -/
private def baseVector : Fin 24 → ℚ :=
  fun i ↦ ((if i = 0 then 5 else if i = 1 ∨ i = 2 then -3 else 1 : ℤ) : ℚ) / 2

/-- **The vectors of shape `(±5, ∓3², ±1²¹)` form one orbit of the monomial subgroup**: a sign
change by a Golay codeword followed by a coordinate permutation carries any of them to
`(5, -3, -3, 1, …, 1) / 2`. -/
private theorem exists_mem_monomialSubgroup_apply_eq_baseVector {a : Fin 24 → ℤ}
    (ha : a ∈ leechOddTriadVectors) :
    ∃ g ∈ monomialSubgroup, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨c, hc, j, T, hT, hj, rfl⟩ := mem_leechOddTriadVectors.mp ha
  obtain ⟨t₁, t₂, ht, rfl⟩ := card_eq_two.mp hT
  rw [mem_insert, mem_singleton, not_or] at hj
  -- A Golay automorphism `σ` with `σ j = 0`, `σ t₁ = 1` and `σ t₂ = 2`.
  obtain ⟨σ, hσ⟩ := exists_permutationAut_apply_eq (n := 3) (by norm_num)
    ⟨![j, t₁, t₂], List.nodup_ofFn.mp (by simpa using ⟨hj, ht⟩)⟩ ⟨![0, 1, 2], by decide⟩
  have h0 : (σ : Equiv.Perm (Fin 24)) j = 0 := hσ 0
  have h1 : (σ : Equiv.Perm (Fin 24)) t₁ = 1 := hσ 1
  have h2 : (σ : Equiv.Perm (Fin 24)) t₂ = 2 := hσ 2
  refine ⟨coordPermHom σ * signChangeHom (Multiplicative.ofAdd ⟨c, hc⟩),
    mul_mem (coordPermHom_mem_monomialSubgroup σ) (signChangeHom_mem_monomialSubgroup _),
    funext fun i ↦ ?_⟩
  have hi0 : (σ : Equiv.Perm (Fin 24)).symm i = j ↔ i = 0 := by
    rw [Equiv.symm_apply_eq, h0]
  have hi1 : (σ : Equiv.Perm (Fin 24)).symm i = t₁ ↔ i = 1 := by
    rw [Equiv.symm_apply_eq, h1]
  have hi2 : (σ : Equiv.Perm (Fin 24)).symm i = t₂ ↔ i = 2 := by
    rw [Equiv.symm_apply_eq, h2]
  rw [Isometry.mul_apply, coordPermHom_apply, signChangeHom_apply, baseVector]
  simp only [toAdd_ofAdd, mem_insert, mem_singleton, hi0, hi1, hi2]
  rcases (c ((σ : Equiv.Perm (Fin 24)).symm i)).eq_zero_or_eq_one with h | h
  · simp only [h, ZMod.val_zero, ↓reduceIte]
    push_cast
    ring
  · simp only [h, ZMod.val_one, one_ne_zero, ↓reduceIte]
    push_cast
    ring

/-- A vector of norm `8` lies in the orbit of the base vector as soon as some element of the
subgroup carries it to a vector of that orbit. -/
private theorem exists_mem_apply_eq_baseVector_of_apply_eq {a a' : Fin 24 → ℤ} {g : Co0}
    (hg : g ∈ K) (hga' : g (fun i ↦ (a i : ℚ) / 2) = fun i ↦ (a' i : ℚ) / 2)
    (ha' : ∃ g' ∈ K, g' (fun i ↦ (a' i : ℚ) / 2) = baseVector) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨g', hg', h⟩ := ha'
  exact ⟨g' * g, K.mul_mem hg' hg, by rw [Isometry.mul_apply, hga', h]⟩

/-- A vector of shape `(±5, ∓3², ±1²¹)` lies in the orbit of the base vector. -/
private theorem exists_mem_apply_eq_baseVector_of_mem_leechOddTriadVectors
    (hN : monomialSubgroup ≤ K) {a : Fin 24 → ℤ} (ha : a ∈ leechOddTriadVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨g, hg, h⟩ := exists_mem_monomialSubgroup_apply_eq_baseVector ha
  exact ⟨g, hN hg, h⟩

/-! ### The seven other shapes -/

variable (hN : monomialSubgroup ≤ K) (hξ : sextetIsometry isSextet_standardSextet 0 ∈ K)
include hN hξ

/-- A vector of norm `8` with a coordinate of absolute value `v` and three further coordinates of
absolute value `w`, where `v + 3 w = 10`, lies in the orbit of the base vector: the fusion step
carries it to a vector with the coordinate `5`, which has the shape `(±5, ∓3², ±1²¹)`. -/
private theorem exists_mem_apply_eq_baseVector_of_add_eq_ten {a : Fin 24 → ℤ}
    (ha : a ∈ leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪
      leechTripledOctadVectors ∪ leechDodecadVectors ∪ leechHexadecadVectors ∪
      leechOddPentadVectors ∪ leechOddTriadVectors)
    {S : Finset (Fin 24)} (hS : 2 < #S) {q : Fin 24} (hq : q ∉ S) {v w : ℤ} (hv : |a q| = v)
    (hw : ∀ p ∈ S, |a p| = w) (h : v + 3 * w = 10) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨g, hg, a', ha', hga', ha'0⟩ := exists_two_mul_apply_zero_eq hN hξ ha hS hq hv hw
  have h5 : |a' 0| = 5 := by rw [show a' 0 = 5 by omega]; rfl
  exact exists_mem_apply_eq_baseVector_of_apply_eq hg hga'
    (exists_mem_apply_eq_baseVector_of_mem_leechOddTriadVectors hN
      (mem_leechOddTriadVectors_of_abs_apply_eq_five ha' h5))

/-- A vector of shape `(∓3⁵, ±1¹⁹)` lies in the orbit of the base vector. -/
private theorem exists_mem_apply_eq_baseVector_of_mem_leechOddPentadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechOddPentadVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨c, -, T, hT, rfl⟩ := mem_leechOddPentadVectors.mp ha
  obtain ⟨q, -, hq⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [hT, card_univ, Fintype.card_fin]; norm_num : #T < #(univ : Finset (Fin 24)))
  refine exists_mem_apply_eq_baseVector_of_add_eq_ten hN hξ
    (Or.inl (Or.inr ha)) (S := T) (by omega) hq
    (v := 1) (w := 3) ?_ (fun p hp ↦ ?_) (by norm_num)
  · rcases (c q).eq_zero_or_eq_one with h | h <;> simp [hq, h, ZMod.val_one]
  · rcases (c p).eq_zero_or_eq_one with h | h <;> simp [hp, h, ZMod.val_one]

/-- A vector of shape `(±2⁸, ±4², 0¹⁴)` lies in the orbit of the base vector. -/
private theorem exists_mem_apply_eq_baseVector_of_mem_leechOctadPairVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechOctadPairVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨c, -, hc8, d, -, -, i, j, hij, hi, hj, s, t, rfl⟩ := mem_leechOctadPairVectors.mp ha
  rw [hammingNorm] at hc8
  refine exists_mem_apply_eq_baseVector_of_add_eq_ten hN hξ
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha)))))) (S := univ.filter fun k ↦ c k ≠ 0)
    (by omega) (q := i) (by simp [hi]) (v := 4) (w := 2) ?_ (fun p hp ↦ ?_) (by norm_num)
  · have h0 : leechOctadVector c d i = 0 := by
      rw [← abs_eq_zero, abs_leechOctadVector, hi, ZMod.val_zero, Nat.cast_zero, mul_zero]
    rw [Pi.add_apply, h0, zero_add, leechPairVector_apply]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  · have hp1 : c p = 1 := (c p).eq_zero_or_eq_one.resolve_left (mem_filter.mp hp).2
    have hpi : p ≠ i := fun h ↦ by simp [h, hi] at hp1
    have hpj : p ≠ j := fun h ↦ by simp [h, hj] at hp1
    rw [Pi.add_apply, leechPairVector_apply]
    simp only [hpi, hpj, ↓reduceIte, add_zero]
    rw [abs_leechOctadVector, hp1, ZMod.val_one]
    norm_num

/-- A vector of shape `(±2¹², ±4, 0¹¹)` lies in the orbit of the base vector. -/
private theorem exists_mem_apply_eq_baseVector_of_mem_leechDodecadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechDodecadVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨c, -, hc12, d, -, -, j, hj, s, rfl⟩ := mem_leechDodecadVectors.mp ha
  rw [hammingNorm] at hc12
  refine exists_mem_apply_eq_baseVector_of_add_eq_ten hN hξ
    (Or.inl (Or.inl (Or.inl (Or.inr ha)))) (S := univ.filter fun k ↦ c k ≠ 0)
    (by omega) (q := j) (by simp [hj]) (v := 4) (w := 2) ?_ (fun p hp ↦ ?_) (by norm_num)
  · have h0 : leechOctadVector c d j = 0 := by
      rw [← abs_eq_zero, abs_leechOctadVector, hj, ZMod.val_zero, Nat.cast_zero, mul_zero]
    rw [Pi.add_apply, h0, zero_add, Pi.single_eq_same]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  · have hp1 : c p = 1 := (c p).eq_zero_or_eq_one.resolve_left (mem_filter.mp hp).2
    have hpj : p ≠ j := fun h ↦ by simp [h, hj] at hp1
    rw [Pi.add_apply, Pi.single_eq_of_ne hpj, add_zero, abs_leechOctadVector, hp1, ZMod.val_one]
    norm_num

/-- A vector of norm `8` with a vanishing coordinate and three further coordinates `±2` lies in
the orbit of the base vector: the fusion step carries it to a vector with the coordinate `3`,
which has one of the two odd shapes. -/
private theorem exists_mem_apply_eq_baseVector_of_abs_eq_two {a : Fin 24 → ℤ}
    (ha : a ∈ leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪
      leechTripledOctadVectors ∪ leechDodecadVectors ∪ leechHexadecadVectors ∪
      leechOddPentadVectors ∪ leechOddTriadVectors)
    {S : Finset (Fin 24)} (hS : 2 < #S) {q : Fin 24} (hq : q ∉ S) (hv : |a q| = 0)
    (hw : ∀ p ∈ S, |a p| = 2) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨g, hg, a', ha', hga', ha'0⟩ := exists_two_mul_apply_zero_eq hN hξ ha hS hq hv hw
  have h3 : |a' 0| = 3 := by rw [show a' 0 = 3 by omega]; rfl
  refine exists_mem_apply_eq_baseVector_of_apply_eq hg hga' ?_
  rcases mem_leechOddPentadVectors_union_leechOddTriadVectors_of_abs_apply_eq_three ha' h3
    with h | h
  · exact exists_mem_apply_eq_baseVector_of_mem_leechOddPentadVectors hN hξ h
  · exact exists_mem_apply_eq_baseVector_of_mem_leechOddTriadVectors hN h

/-- A vector of shape `(±6, ±2⁷, 0¹⁶)` lies in the orbit of the base vector. -/
private theorem exists_mem_apply_eq_baseVector_of_mem_leechTripledOctadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechTripledOctadVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨c, -, hc8, d, -, -, j, hj, rfl⟩ := mem_leechTripledOctadVectors.mp ha
  rw [hammingNorm] at hc8
  obtain ⟨q, -, hq⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [hc8, card_univ, Fintype.card_fin]; norm_num :
      #(univ.filter fun k ↦ c k ≠ 0) < #(univ : Finset (Fin 24)))
  rw [mem_filter, not_and, not_not] at hq
  have hq0 := hq (mem_univ q)
  -- The seven coordinates `±2` of the octad, and a coordinate `0` off it.
  refine exists_mem_apply_eq_baseVector_of_abs_eq_two hN hξ
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha)))))
    (S := (univ.filter fun k ↦ c k ≠ 0).erase j)
    (by rw [card_erase_of_mem (by simpa using hj), hc8]; norm_num) (q := q)
    (fun h ↦ (mem_filter.mp (mem_of_mem_erase h)).2 hq0) ?_ fun p hp ↦ ?_
  · rw [abs_mul, abs_leechOctadVector, hq0, ZMod.val_zero, Nat.cast_zero, mul_zero, mul_zero]
  · have hp1 : c p = 1 :=
      (c p).eq_zero_or_eq_one.resolve_left (mem_filter.mp (mem_of_mem_erase hp)).2
    rw [abs_mul, abs_leechOctadVector, hp1, ZMod.val_one]
    simp [ne_of_mem_erase hp]

/-- A vector of shape `(±2¹⁶, 0⁸)` lies in the orbit of the base vector. -/
private theorem exists_mem_apply_eq_baseVector_of_mem_leechHexadecadVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechHexadecadVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨c, -, hc16, d, -, -, rfl⟩ := mem_leechHexadecadVectors.mp ha
  rw [hammingNorm] at hc16
  obtain ⟨q, -, hq⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [hc16, card_univ, Fintype.card_fin]; norm_num :
      #(univ.filter fun k ↦ c k ≠ 0) < #(univ : Finset (Fin 24)))
  refine exists_mem_apply_eq_baseVector_of_abs_eq_two hN hξ
    (Or.inl (Or.inl (Or.inr ha))) (S := univ.filter fun k ↦ c k ≠ 0)
    (by omega) hq ?_ fun p hp ↦ ?_
  · rw [mem_filter, not_and, not_not] at hq
    rw [abs_leechOctadVector, hq (mem_univ q), ZMod.val_zero, Nat.cast_zero, mul_zero]
  · rw [abs_leechOctadVector, (c p).eq_zero_or_eq_one.resolve_left (mem_filter.mp hp).2,
      ZMod.val_one]
    norm_num

/-- A vector of shape `(±4⁴, 0²⁰)` lies in the orbit of the base vector: the fusion step carries
it to a vector with the coordinate `6`, which has the shape `(±6, ±2⁷, 0¹⁶)`. -/
private theorem exists_mem_apply_eq_baseVector_of_mem_leechTetradVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechTetradVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨c, d, hc4, -, rfl⟩ := mem_leechTetradVectors.mp ha
  rw [hammingNorm] at hc4
  obtain ⟨q, -, hq⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [hc4, card_univ, Fintype.card_fin]; norm_num :
      #(univ.filter fun k ↦ c k ≠ 0) < #(univ : Finset (Fin 24)))
  obtain ⟨g, hg, a', ha', hga', ha'0⟩ := exists_two_mul_apply_zero_eq hN hξ
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha)))))))
    (S := univ.filter fun k ↦ c k ≠ 0)
    (by omega) hq (v := 0) (w := 4)
    (by
      rw [mem_filter, not_and, not_not] at hq
      rw [abs_mul, abs_leechOctadVector, hq (mem_univ q), ZMod.val_zero, Nat.cast_zero, mul_zero,
        mul_zero])
    fun p hp ↦ by
      rw [abs_mul, abs_leechOctadVector,
        (c p).eq_zero_or_eq_one.resolve_left (mem_filter.mp hp).2, ZMod.val_one]
      norm_num
  have h6 : |a' 0| = 6 := by rw [show a' 0 = 6 by omega]; rfl
  exact exists_mem_apply_eq_baseVector_of_apply_eq hg hga'
    (exists_mem_apply_eq_baseVector_of_mem_leechTripledOctadVectors hN hξ
      (mem_leechTripledOctadVectors_of_abs_apply_eq_six ha' h6))

/-- A vector of shape `(±8, 0²³)` lies in the orbit of the base vector: the fusion step carries
it to a vector with the coordinate `4`, which has one of the three shapes with such a
coordinate. -/
private theorem exists_mem_apply_eq_baseVector_of_mem_leechAxisVectors {a : Fin 24 → ℤ}
    (ha : a ∈ leechAxisVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  obtain ⟨i, s, rfl⟩ := mem_leechAxisVectors.mp ha
  obtain ⟨g, hg, a', ha', hga', ha'0⟩ := exists_two_mul_apply_zero_eq hN hξ
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))))) (S := univ.erase i)
    (by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; norm_num)
    (notMem_erase i univ) (v := 8) (w := 0)
    (by rcases Int.units_eq_one_or s with rfl | rfl <;> simp)
    fun p hp ↦ by rw [Pi.single_eq_of_ne (ne_of_mem_erase hp), abs_zero]
  have h4 : |a' 0| = 4 := by rw [show a' 0 = 4 by omega]; rfl
  refine exists_mem_apply_eq_baseVector_of_apply_eq hg hga' ?_
  rcases mem_leechTetradVectors_union_of_abs_apply_eq_four ha' h4 with (h | h) | h
  · exact exists_mem_apply_eq_baseVector_of_mem_leechTetradVectors hN hξ h
  · exact exists_mem_apply_eq_baseVector_of_mem_leechOctadPairVectors hN hξ h
  · exact exists_mem_apply_eq_baseVector_of_mem_leechDodecadVectors hN hξ h

/-! ### Transitivity on the vectors of norm eight -/

/-- Every vector of norm `8` of the Leech lattice, in congruence coordinates, lies in the orbit
of `(5, -3, -3, 1, …, 1) / 2` under any subgroup of `Co₀` containing the monomial subgroup and
Conway's isometry of the standard sextet. -/
private theorem exists_mem_apply_eq_baseVector {a : Fin 24 → ℤ}
    (ha : a ∈ leechAxisVectors ∪ leechTetradVectors ∪ leechOctadPairVectors ∪
      leechTripledOctadVectors ∪ leechDodecadVectors ∪ leechHexadecadVectors ∪
      leechOddPentadVectors ∪ leechOddTriadVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = baseVector := by
  rcases ha with ((((((h | h) | h) | h) | h) | h) | h) | h
  exacts [exists_mem_apply_eq_baseVector_of_mem_leechAxisVectors hN hξ h,
    exists_mem_apply_eq_baseVector_of_mem_leechTetradVectors hN hξ h,
    exists_mem_apply_eq_baseVector_of_mem_leechOctadPairVectors hN hξ h,
    exists_mem_apply_eq_baseVector_of_mem_leechTripledOctadVectors hN hξ h,
    exists_mem_apply_eq_baseVector_of_mem_leechDodecadVectors hN hξ h,
    exists_mem_apply_eq_baseVector_of_mem_leechHexadecadVectors hN hξ h,
    exists_mem_apply_eq_baseVector_of_mem_leechOddPentadVectors hN hξ h,
    exists_mem_apply_eq_baseVector_of_mem_leechOddTriadVectors hN h]

/-- **The monomial subgroup and Conway's isometry act transitively on the vectors of norm eight
of the Leech lattice**: any subgroup `K` of `Co₀` containing the monomial subgroup `2¹² : M₂₄` and
Conway's isometry of the standard sextet carries any vector of norm `8` to any other. Such a
subgroup is all of `Co₀`, by `eq_top_of_monomialSubgroup_le_of_sextetIsometry_mem` below, which
this theorem serves to prove. -/
private theorem exists_mem_apply_eq_of_mem_vectorsOfNorm_eight {x y : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 8) (hy : y ∈ leechLattice.vectorsOfNorm 8) :
    ∃ g ∈ K, g (x : Fin 24 → ℚ) = y := by
  obtain ⟨a, ha, hxa⟩ := (mem_vectorsOfNorm_eight_leechLattice_iff x).mp hx
  obtain ⟨a', ha', hya⟩ := (mem_vectorsOfNorm_eight_leechLattice_iff y).mp hy
  obtain ⟨g, hg, hgv⟩ := exists_mem_apply_eq_baseVector hN hξ ha
  obtain ⟨g', hg', hgv'⟩ := exists_mem_apply_eq_baseVector hN hξ ha'
  refine ⟨g'⁻¹ * g, K.mul_mem (K.inv_mem hg') hg, ?_⟩
  rw [Isometry.mul_apply, hxa, hgv, ← hgv', ← hya, Isometry.inv_apply, Isometry.symm_apply_apply]

/-! ### Conway's generators -/

/-- **The monomial subgroup and Conway's isometry generate `Co₀`**: a subgroup of the isometry
group of the Leech lattice containing the monomial subgroup `2¹² : M₂₄` and Conway's isometry of
the standard sextet is the whole group. Such a subgroup is transitive on the vectors of norm `8`,
so it moves the frame class of `Λ / 2Λ` to every class of its orbit, and it contains the
stabilizer of the frame class. -/
theorem eq_top_of_monomialSubgroup_le_of_sextetIsometry_mem : K = ⊤ := by
  refine eq_top_of_monomialSubgroup_le hN fun g ↦ ?_
  have h0 : leechFrameVector 0 ∈ leechLattice.vectorsOfNorm 8 :=
    mem_vectorsOfNorm.mpr (norm_leechFrameVector 0)
  obtain ⟨k, hk, hkg⟩ := exists_mem_apply_eq_of_mem_vectorsOfNorm_eight hN hξ h0
    ((g.carrierEquiv_mem_vectorsOfNorm_iff _ 8).mpr h0)
  refine ⟨k, hk, ?_⟩
  rw [leechFrameClass_def, Isometry.reductionHom_apply_mk, Isometry.reductionHom_apply_mk]
  exact congrArg _ (Subtype.ext ((k.coe_carrierEquiv_apply _).trans hkg))

omit hN hξ

/-- **Conway's generators of `Co₀`**: the isometry group of the Leech lattice is generated by the
monomial subgroup `2¹² : M₂₄` and Conway's isometry `ξ` of the standard sextet. -/
theorem monomialSubgroup_sup_zpowers_sextetIsometry :
    monomialSubgroup ⊔ Subgroup.zpowers (sextetIsometry isSextet_standardSextet 0) = ⊤ :=
  eq_top_of_monomialSubgroup_le_of_sextetIsometry_mem le_sup_left
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))

/-- **`Co₀` is transitive on the vectors of norm eight of the Leech lattice**: any vector of norm
`8` is carried to any other by an isometry of the lattice. -/
theorem exists_apply_eq_of_mem_vectorsOfNorm_eight {x y : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 8) (hy : y ∈ leechLattice.vectorsOfNorm 8) :
    ∃ g : Co0, g (x : Fin 24 → ℚ) = y := by
  obtain ⟨g, -, hg⟩ := exists_mem_apply_eq_of_mem_vectorsOfNorm_eight (K := ⊤) le_top
    (Subgroup.mem_top _) hx hy
  exact ⟨g, hg⟩

end Co0

/-- **The orbit of the frame class under `Co₁`** consists of all the classes of `Λ / 2Λ`
represented by vectors of norm `8` of the Leech lattice. -/
theorem Co1.orbit_leechFrameClass :
    orbit Co1 leechFrameClass = leechLattice.normClassesModTwo 8 := by
  refine Co1.orbit_leechFrameClass_subset_normClassesModTwo.antisymm fun c hc ↦ ?_
  obtain ⟨x, hx, rfl⟩ := leechLattice.mem_normClassesModTwo.mp hc
  obtain ⟨g, hg⟩ := Co0.exists_apply_eq_of_mem_vectorsOfNorm_eight
    (mem_vectorsOfNorm.mpr (norm_leechFrameVector 0)) hx
  refine mem_orbit_iff.mpr ⟨(g : Co1), ?_⟩
  rw [Co1.mk_smul_modTwo, leechFrameClass_def, Isometry.reductionHom_apply_mk]
  exact congrArg _ (Subtype.ext ((g.coe_carrierEquiv_apply _).trans hg))

end TauCeti.Sporadic
