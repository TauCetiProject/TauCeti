/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Cyclotomic
public import TauCeti.NumberTheory.NumberField.CMField.RadicalExtension
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealOrCMSubfield
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield

/-!
# The cyclotomic extension for discriminant descent

For a CM field `K`, a unit `a` and `n ∣ m`, adjoin a primitive `m`-th root of unity and an
`n`-th root of `a / conj a`. This is the least CM extension in the ambient field containing
the specified roots of unity in which the power class of `a` has a totally real representative.

For the elliptic modularity criterion of Allen, Khare and Thorne (arXiv:1910.12986v2,
Corollary 9.4 and Proposition 9.12), take `a` to be the discriminant, `m = 12` and `n = 6`.
The minimality criterion uses
`NumberField.IsCMField.exists_mem_maximalRealSubfield_div_eq_pow_iff`.
-/

public section

open Polynomial IntermediateField NumberField

namespace NumberField.IsCMField

variable {K E : Type*} [Field K] [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]
  [Field E] [Algebra K E] {m n : ℕ} [NeZero m] {ζ β : E}

/-- Adjoining the roots of unity and the discriminant radical preserves the CM property. -/
theorem adjoin_pair_of_pow_eq_div_complexConj (a : Kˣ) (hζ : IsPrimitiveRoot ζ m) (hd : n ∣ m)
    (hβ : β ^ n = algebraMap K E ((a : K) / complexConj K a)) :
    IsCMField (adjoin K {ζ, β}) := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  rw [adjoin_pair_eq_sup_adjoin_rootSet hζ hd hβ]
  let u := (a : K) / complexConj K a
  let L := adjoin K ((X ^ m - C (1 : K)).rootSet E)
  let M := adjoin K ((X ^ n - C u).rootSet E)
  have := isSplittingField_adjoin_rootSet_X_pow_sub_C hζ (dvd_refl m)
    (a := (1 : K)) (hζ.pow_eq_one.trans (map_one (algebraMap K E)).symm)
  have := isSplittingField_adjoin_rootSet_X_pow_sub_C hζ hd hβ
  have : IsCMField L := of_isSplittingField_X_pow_sub_C (K := K) (n := m) (u := 1) (by simp)
  have : IsCMField M := of_isSplittingField_X_pow_sub_C (n := n)
    (div_complexConj_mul_complexConj_div_complexConj_eq_one a)
  -- Restriction to ℚ keeps the underlying field and lets us use the CM compositum theorem.
  have : IsCMField (L.restrictScalars ℚ) := ‹IsCMField L›
  have : IsCMField (M.restrictScalars ℚ) := ‹IsCMField M›
  have h := TauCeti.NumberField.isCMField_sup (L.restrictScalars ℚ) (M.restrictScalars ℚ)
  rw [restrictScalars_sup] at h
  exact h

/-- Among CM intermediate fields containing the roots of unity, containment of the radical
extension is equivalent to descent of the power class to the maximal real subfield. -/
theorem _root_.IntermediateField.adjoin_pair_le_iff_exists_mem_maximalRealSubfield
    (L : IntermediateField K E)
    [CharZero L] [IsCMField L]
    (a : Kˣ) (hζ : IsPrimitiveRoot ζ m) (hd : n ∣ m)
    (hβ : β ^ n = algebraMap K E ((a : K) / complexConj K a)) :
    adjoin K {ζ, β} ≤ L ↔ ζ ∈ L ∧
      ∃ z : Lˣ, (z : L) ∈ maximalRealSubfield L ∧
        ∃ b : Lˣ, algebraMap K L a / z = b ^ n := by
  have := IsCMField.isIntegral_rat L
  have h := exists_mem_maximalRealSubfield_div_eq_pow_iff
    (x := Units.map (algebraMap K L).toMonoidHom a) (n := n)
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    complexConj_algebraMap, ← map_div₀] at h
  rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff, h]
  refine and_congr_right fun hz ↦ ⟨fun hb ↦ ⟨⟨β, hb⟩, ?_⟩, ?_⟩
  · apply Subtype.ext
    rw [IntermediateField.coe_pow, coe_algebraMap_apply]
    exact hβ
  · rintro ⟨x, hx⟩
    have he := congrArg L.val hx
    rw [map_pow, AlgHom.commutes] at he
    exact L.mem_of_pow_eq_pow_of_isPrimitiveRoot hζ hd hz x.property (hβ.trans he.symm)

end NumberField.IsCMField
