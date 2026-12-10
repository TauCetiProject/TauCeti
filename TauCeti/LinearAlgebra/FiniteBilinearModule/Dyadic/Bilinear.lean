/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Classification
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Refinement

/-!
# Cyclic symmetric pairings on finite two-groups

Every nondegenerate symmetric pairing on a cyclic group of order `2^k`, with `k ≥ 1`,
is the pairing `θxy / 2^k` for an odd coefficient `θ`. We use the bilinear module of
`FiniteQuadraticModule.dyadicCyclic k θ`, rather than introducing a second carrier.

Two coefficients give isometric pairings exactly when they differ by a unit square
modulo `2^k`. For odd coefficients this means congruence modulo `2`, `4`, or `8`,
according as `k = 1`, `k = 2`, or `k ≥ 3`. Thus there are respectively one, two, or
four classes, represented by the odd integers below that modulus. These classify the
cyclic constituents in decompositions of finite two-group pairings; orthogonal sums
of constituents can satisfy further relations.

The distinction from quadratic forms is essential: the pairing reads coefficients
modulo `2^k`, whereas its quadratic refinement reads them modulo `2^{k+1}`.

## References

* A. Kawauchi and S. Kojima, *Algebraic classification of linking pairings on
  3-manifolds*, Math. Ann. 253 (1980), 29–42, for the cyclic pairings `A^k(θ)`.
* C. T. C. Wall, *Quadratic forms on finite groups, and related topics*,
  Topology 2 (1963), 281–298.
-/

public section

namespace TauCeti.FiniteBilinearModule

universe u

open FiniteQuadraticModule (dyadicCyclic dyadicCyclic_pairing)

/-- Every pairing on a cyclic group of order `2^k`, for `k ≥ 1`, has a cyclic dyadic
presentation. Degenerate pairings are included. -/
theorem exists_dyadicCyclic_isometry_of_card_eq_two_pow (A : FiniteBilinearModule.{u})
    [IsAddCyclic A] {k : ℕ} [NeZero k] (hcard : Nat.card A = 2 ^ k) :
    ∃ θ : ℤ, Nonempty (Isometry (dyadicCyclic k θ).toFiniteBilinearModule A) := by
  obtain ⟨Q, rfl⟩ := FiniteQuadraticModule.toFiniteBilinearModule_surjective A
  -- The quadratic presentation theorem is in universe zero; shrink before applying it.
  let S : FiniteQuadraticModule.{0} := Q.shrink
  let e : FiniteQuadraticModule.Isometry S Q := Q.shrinkIsometry
  have : IsAddCyclic S := isAddCyclic_of_surjective e.toAddEquiv.symm
    e.toAddEquiv.symm.surjective
  obtain ⟨θ, ⟨f⟩⟩ := S.exists_dyadicCyclic_isometry_of_card_eq_two_pow
    ((Nat.card_congr e.toAddEquiv.toEquiv).trans hcard)
  exact ⟨θ, ⟨FiniteQuadraticModule.Isometry.toFiniteBilinearModule (f.trans e)⟩⟩

/-- A nondegenerate pairing on a cyclic group of order `2^k`, for `k ≥ 1`, has an odd
cyclic coefficient. -/
theorem exists_dyadicCyclic_isometry (A : FiniteBilinearModule.{u}) [IsAddCyclic A]
    {k : ℕ} [NeZero k] (hcard : Nat.card A = 2 ^ k) (hA : A.IsNondegenerate) :
    ∃ θ : ℤ, Odd θ ∧ Nonempty (Isometry (dyadicCyclic k θ).toFiniteBilinearModule A) := by
  obtain ⟨θ, ⟨f⟩⟩ := exists_dyadicCyclic_isometry_of_card_eq_two_pow A hcard
  exact ⟨θ, (FiniteQuadraticModule.isNondegenerate_dyadicCyclic_iff k θ).mp
    (f.isNondegenerate_iff.mpr hA), ⟨f⟩⟩

/-- Cyclic dyadic pairings are isometric exactly when their coefficients differ by a
unit square modulo their order. This also includes even coefficients. -/
@[simp]
theorem nonempty_isometry_dyadicCyclic_iff {k : ℕ} [NeZero k] (θ η : ℤ) :
    Nonempty (Isometry (dyadicCyclic k θ).toFiniteBilinearModule
      (dyadicCyclic k η).toFiniteBilinearModule) ↔
      ∃ u : (ZMod (2 ^ k))ˣ, (θ : ZMod (2 ^ k)) = η * (u : ZMod (2 ^ k)) ^ 2 := by
  constructor
  · rintro ⟨f⟩
    let e : ZMod (2 ^ k) ≃+ ZMod (2 ^ k) := f.toAddEquiv
    let u : (ZMod (2 ^ k))ˣ := ((ZMod.AddAutEquivUnits (2 ^ k)) e).toMul
    have hu : (u : ZMod (2 ^ k)) = e 1 := by
      simp [u, ZMod.AddAutEquivUnits_apply]
    have h : (dyadicCyclic k η).toFiniteBilinearModule.pairing (e 1) (e 1) =
        (dyadicCyclic k θ).toFiniteBilinearModule.pairing
          (1 : ZMod (2 ^ k)) (1 : ZMod (2 ^ k)) := f.map_pairing _ _
    rw [dyadicCyclic_pairing, dyadicCyclic_pairing] at h
    exact ⟨u, by simpa [hu, pow_two, mul_assoc] using
      (ZMod.toRatAddCircle_injective (2 ^ k) h).symm⟩
  · rintro ⟨u, hu⟩
    let e : ZMod (2 ^ k) ≃+ ZMod (2 ^ k) := AddAut.mulRight u
    have hpair (x y : ZMod (2 ^ k)) :
        (dyadicCyclic k η).toFiniteBilinearModule.pairing (e x) (e y) =
          (dyadicCyclic k θ).toFiniteBilinearModule.pairing x y := by
      simp only [e, AddAut.mulRight_apply, dyadicCyclic_pairing]
      congr 1
      rw [hu]
      ring
    exact ⟨{ toAddEquiv := e, map_pairing' := hpair }⟩

/-- For odd coefficients the complete invariant of a cyclic dyadic pairing is its
coefficient modulo `2^min(k,3)`: modulo two at order two, modulo four at order four,
and modulo eight at every larger order. Only the source coefficient is assumed odd. -/
theorem nonempty_isometry_dyadicCyclic_iff_modEq {k : ℕ} [NeZero k] {θ η : ℤ}
    (hθ : Odd θ) :
    Nonempty (Isometry (dyadicCyclic k θ).toFiniteBilinearModule
      (dyadicCyclic k η).toFiniteBilinearModule) ↔
      θ ≡ η [ZMOD (2 ^ min k 3 : ℕ)] := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (nonempty_isometry_dyadicCyclic_iff θ η).mp h
    have hodd : Odd (u.val.val : ℤ) := by
      have hc := ZMod.val_coe_unit_coprime u
      have ho := Nat.coprime_two_right.mp
        ((Nat.coprime_pow_right_iff (NeZero.pos k) _ _).mp hc)
      exact_mod_cast ho
    have hs : (u.val.val : ℤ) ^ 2 ≡ 1 [ZMOD 8] :=
      Int.modEq_iff_dvd.mpr (by
        simpa only [neg_sub] using dvd_neg.mpr (Int.eight_dvd_sq_sub_one_of_odd hodd))
    have hm : θ ≡ η * (u.val.val : ℤ) ^ 2 [ZMOD (2 ^ k : ℕ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      simpa using hu
    have hd : (2 ^ min k 3 : ℕ) ∣ 2 ^ k := pow_dvd_pow 2 (min_le_left k 3)
    have he : ((2 ^ min k 3 : ℕ) : ℤ) ∣ 8 := by
      exact_mod_cast (pow_dvd_pow 2 (min_le_right k 3) : 2 ^ min k 3 ∣ 2 ^ 3)
    simpa using (hm.of_dvd (by exact_mod_cast hd)).trans ((hs.of_dvd he).mul_left η)
  · intro h
    by_cases hk : k ≤ 3
    · exact ⟨FiniteQuadraticModule.dyadicCyclicBilinearIsometryOfModEq
        (by simpa [min_eq_left hk] using h)⟩
    · have h8 : θ ≡ η [ZMOD 8] := by simpa [min_eq_right (by omega : 3 ≤ k)] using h
      let f := FiniteQuadraticModule.dyadicCyclicIsometryOfModEqEight k hθ h8
      exact ⟨f.toFiniteBilinearModule⟩

/-- Every nondegenerate cyclic two-group pairing has exactly one of the coefficients
`1` at order two, `1, 3` at order four, or `1, 3, 5, 7` at larger orders.
The unique index selects the coefficient `2i + 1`. -/
theorem existsUnique_dyadicCyclic_isometry (A : FiniteBilinearModule.{u}) [IsAddCyclic A]
    {k : ℕ} [NeZero k] (hcard : Nat.card A = 2 ^ k) (hA : A.IsNondegenerate) :
    ∃! i : Fin (2 ^ (min k 3 - 1)),
      Nonempty (Isometry (dyadicCyclic k (2 * (i : ℤ) + 1)).toFiniteBilinearModule A) := by
  obtain ⟨θ, hθ, ⟨e⟩⟩ := exists_dyadicCyclic_isometry A hcard hA
  let n := 2 ^ (min k 3 - 1)
  have hn : n = 1 ∨ n = 2 ∨ n = 4 := by
    have hm : min k 3 = 1 ∨ min k 3 = 2 ∨ min k 3 = 3 := by
      have := NeZero.pos k
      omega
    rcases hm with hm | hm | hm <;> simp [n, hm]
  have hmod : 2 ^ min k 3 = 2 * n := by
    dsimp [n]
    rw [← pow_succ', Nat.sub_add_cancel (by have := NeZero.pos k; omega)]
  have hres : ∃ i : Fin n, 2 * (i : ℤ) + 1 = θ % (2 * n) := by
    have hθ2 := Int.odd_iff.mp hθ
    have hbound := Int.emod_lt_of_pos θ (by positivity : (0 : ℤ) < 2 * n)
    have hnonneg := Int.emod_nonneg θ (by positivity : (2 * (n : ℤ)) ≠ 0)
    have hr2 : θ % (2 * n) % 2 = 1 := by
      rcases hn with hn | hn | hn <;> simp only [hn, Nat.cast_ofNat] <;> omega
    refine ⟨⟨((θ % (2 * n) - 1) / 2).toNat, by omega⟩, ?_⟩
    dsimp only
    omega
  obtain ⟨i, hi⟩ := hres
  have hodd : Odd (2 * (i : ℤ) + 1) := ⟨i, by ring⟩
  have hcong : 2 * (i : ℤ) + 1 ≡ θ [ZMOD (2 ^ min k 3 : ℕ)] := by
    rw [hmod]
    simp [Int.ModEq, hi]
  obtain ⟨f⟩ := (nonempty_isometry_dyadicCyclic_iff_modEq hodd).mpr hcong
  refine ⟨i, ⟨f.trans e⟩, ?_⟩
  rintro j ⟨g⟩
  have hjodd : Odd (2 * (j : ℤ) + 1) := ⟨j, by ring⟩
  have hij := (nonempty_isometry_dyadicCyclic_iff_modEq hjodd).mp
    ⟨g.trans (f.trans e).symm⟩
  have hi0 : (i : ℤ) < n := by exact_mod_cast i.isLt
  have hj0 : (j : ℤ) < n := by exact_mod_cast j.isLt
  rw [hmod] at hij
  simp only [Int.ModEq, Nat.cast_mul, Nat.cast_ofNat] at hij
  rw [Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hij
  apply Fin.ext
  omega

end TauCeti.FiniteBilinearModule
