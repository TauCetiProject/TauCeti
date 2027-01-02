/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.GaloisGroups.Label
public import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Classification
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The Galois group of a cubic

An irreducible separable cubic has transitive Galois image in `Equiv.Perm (Fin 3)`, and the only
transitive subgroups of the symmetric group on three points are the alternating group `A₃`, the
reference subgroup of the label `3T1`, and the whole group `S₃`, that of `3T2`. So such a cubic
carries exactly one label, and which one is decided by parity: away from characteristic `2` the
Galois image lies in the alternating group exactly when the discriminant is a square. The
discriminant therefore determines the Galois group of an irreducible separable cubic on its
own: the label is `3T1` when `f.discr` is a square and `3T2` when it is not.

The classical examples over `ℚ` are computed in full. The cubics `X³ - 3X - 1` and `X³ - 3X + 1`
have discriminant `81 = 9²`, so their Galois groups are cyclic of order three; the cubic `X³ - 2`
has discriminant `-108`, which is not a square in `ℚ` since it is negative, so its Galois group is
`S₃`, of order six. Irreducibility over `ℚ` is checked by the integral root theorem and a
reduction modulo a small prime. In a field of characteristic zero, the cube roots of `2` are then
the products of one of them with the cube roots of unity, and `X³ - 2` is the minimal polynomial
over `ℚ` of each.

## Main results

* `TauCeti.existsUnique_hasGaloisLabel_three`: an irreducible separable cubic carries exactly one
  label.
* `TauCeti.hasGaloisLabel_three_zero_iff`, `TauCeti.hasGaloisLabel_three_one_iff`: **the
  discriminant decides the label of a cubic**, `3T1` for a square discriminant and `3T2`
  otherwise.
* `TauCeti.range_galActionHom_X_pow_three_sub_three_mul_X_sub_one_le_alternatingGroup`,
  `TauCeti.not_range_galActionHom_X_pow_three_sub_two_le_alternatingGroup`: the discriminant test
  on the two examples, before any classification: the Galois image of `X³ - 3X - 1` is even and
  that of `X³ - 2` is not.
* `TauCeti.hasGaloisLabel_X_pow_three_sub_three_mul_X_sub_one`: `X³ - 3X - 1` over `ℚ` has label
  `3T1`, and `TauCeti.natCard_gal_X_pow_three_sub_three_mul_X_sub_one`: its Galois group has
  order `3`.
* `TauCeti.hasGaloisLabel_X_pow_three_sub_three_mul_X_add_one`: `X³ - 3X + 1` over `ℚ` has label
  `3T1`, and `TauCeti.natCard_gal_X_pow_three_sub_three_mul_X_add_one`: its Galois group has
  order `3`.
* `TauCeti.hasGaloisLabel_X_pow_three_sub_two`: `X³ - 2` over `ℚ` has label `3T2`, and
  `TauCeti.natCard_gal_X_pow_three_sub_two`: its Galois group has order `6`.
* `TauCeti.mem_rootSet_X_pow_three_sub_two`: the roots of `X³ - 2` in a domain are its cube
  roots of `2`.
* `TauCeti.exists_eq_pow_mul_of_pow_three_eq_two`, `TauCeti.minpoly_eq_X_pow_three_sub_two`:
  the cube roots of `2` differ by cube roots of unity, and each has minimal polynomial `X³ - 2`.

## References

* K. Conrad, *Galois groups of cubics and quartics (not in characteristic 2)*, Theorem 2.3 and
  Examples 2.4–2.5.
* LMFDB, number fields `3.3.81.1` and `3.1.108.1`.
-/

public section

open Polynomial Equiv Equiv.Perm MulAction

namespace TauCeti

section General

variable {F : Type*} [Field F] {f : F[X]}

/-- A polynomial carries at most one label in degree three. -/
theorem HasGaloisLabel.eq_of_three {j k : TransitiveGroupIndex 3} (hj : HasGaloisLabel f j)
    (hk : HasGaloisLabel f k) : j = k :=
  hj.eq_of (fun h h' => h.eq_of_three h') hk

/-- **An irreducible separable cubic carries exactly one label**, `3T1` or `3T2`. -/
theorem existsUnique_hasGaloisLabel_three (hsep : f.Separable) (hirr : Irreducible f)
    (hdeg : f.natDegree = 3) : ∃! j : TransitiveGroupIndex 3, HasGaloisLabel f j :=
  existsUnique_hasGaloisLabel hsep hirr hdeg (fun G _ => exists_transitiveGroupLabel_three G)
    fun h h' => h.eq_of_three h'

private theorem HasGaloisLabel.isSquare_discr_iff_three {j : TransitiveGroupIndex 3}
    (h : HasGaloisLabel f j) (hchar : ringChar F ≠ 2) :
    IsSquare f.discr ↔ referenceSubgroup 3 j ≤ alternatingGroup (Fin 3) := by
  have : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field h.separable
  let _ : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  obtain ⟨e⟩ := nonempty_rootSet_equiv_fin h.separable (SplittingField.splits f)
  exact (isSquare_discr_iff_mem_range e.symm).trans <|
    (discrSqrt_mem_range_iff hchar e.symm).trans h.range_le_alternatingGroup_iff

variable (hchar : ringChar F ≠ 2)
include hchar

/-- **A cubic with square discriminant has label `3T1`.** Away from characteristic `2`, a
polynomial has label `3T1`, that is Galois group cyclic of order three acting on its roots,
exactly when it is a separable irreducible cubic whose discriminant is a square. -/
theorem hasGaloisLabel_three_zero_iff :
    HasGaloisLabel f (⟨0, by simp⟩ : TransitiveGroupIndex 3) ↔
      f.Separable ∧ Irreducible f ∧ f.natDegree = 3 ∧ IsSquare f.discr := by
  refine ⟨fun h => ⟨h.separable, h.irreducible, h.natDegree_eq,
    (h.isSquare_discr_iff_three hchar).mpr referenceSubgroup_three_zero_le_alternatingGroup⟩,
    fun ⟨hsep, hirr, hdeg, hsq⟩ => ?_⟩
  obtain ⟨j, hj, -⟩ := existsUnique_hasGaloisLabel_three hsep hirr hdeg
  obtain ⟨_ | _ | _, hlt⟩ := j
  · exact hj
  · exact (not_referenceSubgroup_three_one_le_alternatingGroup
      ((hj.isSquare_discr_iff_three hchar).mp hsq)).elim
  · simp at hlt

/-- **A cubic with non-square discriminant has label `3T2`.** Away from characteristic `2`, a
polynomial has label `3T2`, that is Galois group the full symmetric group on its three
roots, exactly when it is an irreducible cubic whose discriminant is not a square. -/
theorem hasGaloisLabel_three_one_iff :
    HasGaloisLabel f (⟨1, by simp⟩ : TransitiveGroupIndex 3) ↔
      Irreducible f ∧ f.natDegree = 3 ∧ ¬ IsSquare f.discr := by
  refine ⟨fun h => ⟨h.irreducible, h.natDegree_eq,
    fun hsq => not_referenceSubgroup_three_one_le_alternatingGroup
      ((h.isSquare_discr_iff_three hchar).mp hsq)⟩, fun ⟨hirr, hdeg, hsq⟩ => ?_⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg
  have hsep : f.Separable := (discr_ne_zero_iff hf0).mp fun hzero => hsq ⟨0, by simp [hzero]⟩
  obtain ⟨j, hj, -⟩ := existsUnique_hasGaloisLabel_three hsep hirr hdeg
  obtain ⟨_ | _ | _, hlt⟩ := j
  · exact (hsq ((hj.isSquare_discr_iff_three hchar).mpr
      referenceSubgroup_three_zero_le_alternatingGroup)).elim
  · exact hj
  · simp at hlt

end General

/-! ### Three cubics over `ℚ` -/

/-- The discriminant of `X³ - 3X - 1` is `81`. -/
theorem discr_X_pow_three_sub_three_mul_X_sub_one :
    (X ^ 3 - 3 * X - 1 : ℚ[X]).discr = 81 := by
  rw [discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num

/-- The discriminant of `X³ - 2` is `-108`. -/
theorem discr_X_pow_three_sub_two : (X ^ 3 - 2 : ℚ[X]).discr = -108 := by
  rw [discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_sub, coeff_X_pow, coeff_ofNat_zero, coeff_ofNat_succ]
  norm_num

/-- `X³ - 3X - 1` is irreducible over `ℚ`: it has no root modulo `2`, so no integral root. -/
theorem irreducible_X_pow_three_sub_three_mul_X_sub_one :
    Irreducible (X ^ 3 - 3 * X - 1 : ℚ[X]) := by
  have := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := (X ^ 3 - 3 * X - 1 : ℤ[X]))
    (by monicity!) (by compute_degree!) fun m hm => by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_sub, eval_pow, eval_X, eval_mul, eval_one, eval_ofNat] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa using this

/-- The discriminant of `X³ - 3X + 1` is `81`. -/
theorem discr_X_pow_three_sub_three_mul_X_add_one :
    (X ^ 3 - 3 * X + 1 : ℚ[X]).discr = 81 := by
  rw [discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  norm_num

/-- `X³ - 3X + 1` is irreducible over `ℚ`: it has no root modulo `2`, so no integral root. -/
theorem irreducible_X_pow_three_sub_three_mul_X_add_one :
    Irreducible (X ^ 3 - 3 * X + 1 : ℚ[X]) := by
  have := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := (X ^ 3 - 3 * X + 1 : ℤ[X]))
    (by monicity!) (by compute_degree!) fun m hm => by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_one, eval_ofNat] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa using this

/-- `X³ - 2` is irreducible over `ℚ`: it has no root modulo `7`, so no integral root. -/
theorem irreducible_X_pow_three_sub_two : Irreducible (X ^ 3 - 2 : ℚ[X]) := by
  have := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := (X ^ 3 - 2 : ℤ[X]))
    (by monicity!) (by compute_degree!) fun m hm => by
      have h7 := congrArg (Int.cast : ℤ → ZMod 7) hm
      push_cast [eval_sub, eval_pow, eval_X, eval_ofNat] at h7
      generalize (m : ZMod 7) = y at h7
      revert y
      decide
  simpa using this

/-! ### Cube roots of `2` -/

section CubeRootsOfTwo

/-- The roots of `X³ - 2` in a domain that is a `ℚ`-algebra are its cube roots of `2`. -/
@[simp]
theorem mem_rootSet_X_pow_three_sub_two {L : Type*} [CommRing L] [IsDomain L] [Algebra ℚ L]
    {x : L} : x ∈ (X ^ 3 - 2 : ℚ[X]).rootSet L ↔ x ^ 3 = 2 := by
  simpa only [map_ofNat] using mem_rootSet_X_pow_sub_C (F := ℚ) (a := 2) (x := x) three_ne_zero

/-- A cube root of `2` in a semiring of characteristic zero is nonzero. -/
theorem ne_zero_of_pow_three_eq_two {K : Type*} [Semiring K] [CharZero K] {β : K}
    (hβ : β ^ 3 = 2) : β ≠ 0 := by
  rintro rfl
  norm_num at hβ

/-- Multiplying a cube root of `2` by a power of a cube root of unity gives a cube root of `2`. -/
theorem pow_mul_pow_three_eq_two {K : Type*} [CommSemiring K] {ζ β : K} (hζ : ζ ^ 3 = 1)
    (hβ : β ^ 3 = 2) (i : ℕ) : (ζ ^ i * β) ^ 3 = 2 := by
  rw [mul_pow, pow_right_comm, hζ, one_pow, one_mul, hβ]

/-- Multiplying a cube root of `2` by a cube root of unity gives a cube root of `2`. -/
theorem mul_pow_three_eq_two {K : Type*} [CommSemiring K] {ζ β : K} (hζ : ζ ^ 3 = 1)
    (hβ : β ^ 3 = 2) : (ζ * β) ^ 3 = 2 := by
  rw [mul_pow, hζ, one_mul, hβ]

/-- In a field of characteristic zero, every cube root of `2` is `ζ ^ i * β₀` for a fixed cube
root `β₀`, a primitive cube root of unity `ζ` and some `i < 3`. -/
theorem exists_eq_pow_mul_of_pow_three_eq_two {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 3) {β β₀ : K} (hβ : β ^ 3 = 2) (hβ₀ : β₀ ^ 3 = 2) :
    ∃ i < 3, β = ζ ^ i * β₀ := by
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := β / β₀)
    (by rw [div_pow, hβ, hβ₀, div_self two_ne_zero])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ (ne_zero_of_pow_three_eq_two hβ₀)]⟩

/-- `X³ - 2` is the minimal polynomial over `ℚ` of each of its roots. -/
theorem minpoly_eq_X_pow_three_sub_two {K : Type*} [Ring K] [Nontrivial K] [Algebra ℚ K] {β : K}
    (hβ : β ^ 3 = 2) : minpoly ℚ β = X ^ 3 - 2 :=
  (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_three_sub_two
    (by rw [map_sub, map_pow, aeval_X, hβ, map_ofNat, sub_self]) (by monicity!)).symm

end CubeRootsOfTwo

/-! The two discriminants agree with `Cubic.discr`, computed from its closed formula
`b²c² - 4ac³ - 4b³d - 27a²d² + 18abcd`, as `Cubic.toPoly_discr` predicts. -/

example : (⟨1, 0, -3, -1⟩ : Cubic ℚ).discr = (X ^ 3 - 3 * X - 1 : ℚ[X]).discr := by
  rw [discr_X_pow_three_sub_three_mul_X_sub_one, Cubic.discr]
  norm_num

example : (⟨1, 0, 0, -2⟩ : Cubic ℚ).discr = (X ^ 3 - 2 : ℚ[X]).discr := by
  rw [discr_X_pow_three_sub_two, Cubic.discr]
  norm_num

section Parity

variable (E : Type*) [Field E] [Algebra ℚ E]

open scoped Classical in
/-- **The Galois image of `X³ - 3X - 1` consists of even permutations**, in any extension in which
the cubic splits: its discriminant `81 = 9²` is a square. -/
theorem range_galActionHom_X_pow_three_sub_three_mul_X_sub_one_le_alternatingGroup
    [Fact (((X ^ 3 - 3 * X - 1 : ℚ[X]).map (algebraMap ℚ E)).Splits)] :
    (Gal.galActionHom (X ^ 3 - 3 * X - 1 : ℚ[X]) E).range ≤
      alternatingGroup ((X ^ 3 - 3 * X - 1 : ℚ[X]).rootSet E) := by
  rw [← Gal.sign_eq_one_iff_range_le_alternatingGroup, ← Separable.isSquare_discr_iff_sign_eq_one
    irreducible_X_pow_three_sub_three_mul_X_sub_one.separable (by simp),
    discr_X_pow_three_sub_three_mul_X_sub_one]
  exact ⟨9, by norm_num⟩

open scoped Classical in
/-- **The Galois image of `X³ - 2` contains an odd permutation**, in any extension in which the
cubic splits: its discriminant `-108` is negative, hence not a square in `ℚ`. -/
theorem not_range_galActionHom_X_pow_three_sub_two_le_alternatingGroup
    [Fact (((X ^ 3 - 2 : ℚ[X]).map (algebraMap ℚ E)).Splits)] :
    ¬ (Gal.galActionHom (X ^ 3 - 2 : ℚ[X]) E).range ≤
      alternatingGroup ((X ^ 3 - 2 : ℚ[X]).rootSet E) := by
  rw [← Gal.sign_eq_one_iff_range_le_alternatingGroup, ← Separable.isSquare_discr_iff_sign_eq_one
    irreducible_X_pow_three_sub_two.separable (by simp), discr_X_pow_three_sub_two]
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

end Parity

/-- **`X³ - 3X - 1` has label `3T1`**: its Galois group over `ℚ` is cyclic of order three. -/
theorem hasGaloisLabel_X_pow_three_sub_three_mul_X_sub_one :
    HasGaloisLabel (X ^ 3 - 3 * X - 1 : ℚ[X]) (⟨0, by simp⟩ : TransitiveGroupIndex 3) :=
  (hasGaloisLabel_three_zero_iff (by simp)).mpr
    ⟨irreducible_X_pow_three_sub_three_mul_X_sub_one.separable,
      irreducible_X_pow_three_sub_three_mul_X_sub_one, by compute_degree!,
      discr_X_pow_three_sub_three_mul_X_sub_one ▸ ⟨9, by norm_num⟩⟩

/-- **`X³ - 3X + 1` has label `3T1`**: its Galois group over `ℚ` is cyclic of order three. -/
theorem hasGaloisLabel_X_pow_three_sub_three_mul_X_add_one :
    HasGaloisLabel (X ^ 3 - 3 * X + 1 : ℚ[X]) (⟨0, by simp⟩ : TransitiveGroupIndex 3) :=
  (hasGaloisLabel_three_zero_iff (by simp)).mpr
    ⟨irreducible_X_pow_three_sub_three_mul_X_add_one.separable,
      irreducible_X_pow_three_sub_three_mul_X_add_one, by compute_degree!,
      discr_X_pow_three_sub_three_mul_X_add_one ▸ ⟨9, by norm_num⟩⟩

/-- **`X³ - 2` has label `3T2`**: its Galois group over `ℚ` is the symmetric group on its three
roots. The discriminant `-108` is negative, hence not a square. -/
theorem hasGaloisLabel_X_pow_three_sub_two :
    HasGaloisLabel (X ^ 3 - 2 : ℚ[X]) (⟨1, by simp⟩ : TransitiveGroupIndex 3) :=
  (hasGaloisLabel_three_one_iff (by simp)).mpr
    ⟨irreducible_X_pow_three_sub_two, by compute_degree!, by
        rw [discr_X_pow_three_sub_two]
        rintro ⟨r, hr⟩
        nlinarith [mul_self_nonneg r]⟩

/-- The Galois group of `X³ - 3X - 1` over `ℚ` has order `3`. -/
theorem natCard_gal_X_pow_three_sub_three_mul_X_sub_one :
    Nat.card (X ^ 3 - 3 * X - 1 : ℚ[X]).Gal = 3 := by
  rw [hasGaloisLabel_X_pow_three_sub_three_mul_X_sub_one.natCard_gal,
    natCard_referenceSubgroup_three_zero]

/-- The Galois group of `X³ - 3X + 1` over `ℚ` has order `3`. -/
theorem natCard_gal_X_pow_three_sub_three_mul_X_add_one :
    Nat.card (X ^ 3 - 3 * X + 1 : ℚ[X]).Gal = 3 := by
  rw [hasGaloisLabel_X_pow_three_sub_three_mul_X_add_one.natCard_gal,
    natCard_referenceSubgroup_three_zero]

/-- The Galois group of `X³ - 2` over `ℚ` has order `6`. -/
theorem natCard_gal_X_pow_three_sub_two : Nat.card (X ^ 3 - 2 : ℚ[X]).Gal = 6 := by
  rw [hasGaloisLabel_X_pow_three_sub_two.natCard_gal, natCard_referenceSubgroup_three_one]

end TauCeti
