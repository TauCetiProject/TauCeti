/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.FieldTheory.ConstructibleField.Basic
public import TauCeti.FieldTheory.IntermediateField.SquareRootTower.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.IntermediateField.SquareRootTower.Galois

/-!
# Constructible numbers and towers of square roots

A complex number lies in `TauCeti.constructibleField`, the smallest subfield of `ℂ` that contains a
square root of each of its elements, exactly when it lies in a tower of square roots over `ℚ`: a
field `ℚ(β₀, …, β_{r-1})` in which each `βᵢ²` lies in `ℚ(β₀, …, β_{i-1})`. This file transfers
the results on such towers, the radical towers `IntermediateField.IsRadicalTower` of exponent `2`,
to `constructibleField`.

Consequently a constructible number is algebraic over `ℚ` of degree a power of two, a Galois
extension of `ℚ` inside `ℂ` of degree a power of two consists of constructible numbers, and a
primitive `n`-th root of unity in `ℂ` is constructible exactly when `φ(n)` is a power of two. With
`TauCeti.isRulerCompassConstructible_iff` these are statements about constructions with ruler and
compass: the cube cannot be duplicated, and the vertex `e^{2πi/n}` of the regular `n`-gon can be
constructed exactly when `φ(n)` is a power of two.

## Main results

* `TauCeti.mem_constructibleField_iff_exists_isRadicalTower_two`,
  `TauCeti.mem_constructibleField_iff_exists_tower`: the constructible numbers are the elements of
  the towers of square roots over `ℚ`;
* `TauCeti.exists_natDegree_minpoly_eq_two_pow`: a constructible number is integral over `ℚ`, and
  its minimal polynomial has degree a power of two;
* `TauCeti.le_constructibleField_of_finrank_eq_two_pow`: a Galois extension of `ℚ` in `ℂ` of degree
  `2 ^ k` lies in `constructibleField`;
* `IsPrimitiveRoot.mem_constructibleField_iff`, `TauCeti.exp_mem_constructibleField_iff_totient`:
  a primitive `n`-th root of unity is constructible exactly when `φ(n)` is a power of two.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015: Theorem 7.11, p. 97, Theorem 7.12, p. 98,
  Proposition 20.4, p. 231, and Theorem 20.13, p. 234.
* J. S. Milne, *Fields and Galois Theory*, version 5.10, 2022: Theorem 1.37 and Corollary 1.38,
  pp. 22–23, Theorem 3.24, p. 44, and Theorem 5.12, pp. 66–67.
-/

public section

open Module IntermediateField Polynomial

namespace TauCeti

variable {z : ℂ}

/-- **Constructible numbers are the elements of towers of square roots**: a complex number lies in
`constructibleField` exactly when it lies in an intermediate field of `ℂ / ℚ` obtained from `ℚ` by
successively adjoining square roots. -/
theorem mem_constructibleField_iff_exists_isRadicalTower_two :
    z ∈ constructibleField ↔ ∃ F : IntermediateField ℚ ℂ, F.IsRadicalTower 2 ∧ z ∈ F := by
  rw [mem_constructibleField_iff, Subfield.exists_isRadicalTower_two_mem_iff]

/-- **Constructible numbers are the elements of towers of quadratic extensions** (Stewart,
Theorem 7.11): `z ∈ constructibleField` exactly when there are `β₀, …, β_{r-1}` with
`βᵢ² ∈ ℚ(β₀, …, β_{i-1})` for all `i` and `z ∈ ℚ(β₀, …, β_{r-1})`. -/
theorem mem_constructibleField_iff_exists_tower :
    z ∈ constructibleField ↔ ∃ (r : ℕ) (β : Fin r → ℂ),
      (∀ i, β i ^ 2 ∈ adjoin ℚ (β '' {j | j < i})) ∧ z ∈ adjoin ℚ (Set.range β) := by
  simp only [mem_constructibleField_iff_exists_isRadicalTower_two,
    isRadicalTower_two_iff_exists_fin]
  constructor
  · rintro ⟨-, ⟨r, β, hβ, rfl⟩, hz⟩
    exact ⟨r, β, hβ, hz⟩
  · rintro ⟨r, β, hβ, hz⟩
    exact ⟨_, ⟨r, β, hβ, rfl⟩, hz⟩

/-- A tower of square roots over `ℚ` in `ℂ` consists of constructible numbers. -/
theorem _root_.IntermediateField.IsRadicalTower.toSubfield_le_constructibleField
    {F : IntermediateField ℚ ℂ} (hF : F.IsRadicalTower 2) : F.toSubfield ≤ constructibleField :=
  fun _ hz ↦ mem_constructibleField_iff_exists_isRadicalTower_two.2 ⟨F, hF, hz⟩

/-- **Constructible numbers have degree a power of two** (Stewart, Theorem 7.12): a constructible
number is integral over `ℚ`, and its minimal polynomial over `ℚ` has degree `2 ^ k` for some `k`. -/
theorem exists_natDegree_minpoly_eq_two_pow (hz : z ∈ constructibleField) :
    IsIntegral ℚ z ∧ ∃ k : ℕ, (minpoly ℚ z).natDegree = 2 ^ k := by
  obtain ⟨F, hF, hzF⟩ := mem_constructibleField_iff_exists_isRadicalTower_two.1 hz
  exact ⟨hF.isIntegral hzF, hF.exists_natDegree_minpoly_eq_two_pow hzF⟩

/-- **A Galois extension of `ℚ` of degree `2 ^ k` consists of constructible numbers** (Stewart,
Proposition 20.4): if `L ⊆ ℂ` is normal over `ℚ`, hence Galois, of degree `2 ^ k`, then
`L ⊆ constructibleField`. -/
theorem le_constructibleField_of_finrank_eq_two_pow (L : IntermediateField ℚ ℂ) [Normal ℚ L]
    {k : ℕ} (hk : finrank ℚ L = 2 ^ k) : L.toSubfield ≤ constructibleField :=
  have : IsGalois ℚ L := {}
  (isRadicalTower_two_iff_exists_finrank_eq_two_pow.2 ⟨k, hk⟩).toSubfield_le_constructibleField

/-- **Constructible roots of unity**: for `n ≠ 0`, a primitive `n`-th root of unity in `ℂ` is
constructible exactly when `φ(n)` is a power of two. -/
theorem _root_.IsPrimitiveRoot.mem_constructibleField_iff {ζ : ℂ} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) :
    ζ ∈ constructibleField ↔ ∃ k : ℕ, n.totient = 2 ^ k := by
  rw [mem_constructibleField_iff_exists_isRadicalTower_two]
  exact hζ.exists_isRadicalTower_two_mem_iff (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn))

/-- **The theorem of Gauss and Wantzel, algebraic form**: for `n ≠ 0`, the vertex `e^{2πi/n}` of
the regular `n`-gon with centre `0` and vertex `1` is constructible exactly when `φ(n)` is a power
of two. -/
theorem exp_mem_constructibleField_iff_totient {n : ℕ} (hn : n ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I / n) ∈ constructibleField ↔
      ∃ k : ℕ, n.totient = 2 ^ k :=
  (Complex.isPrimitiveRoot_exp n hn).mem_constructibleField_iff hn

end TauCeti
