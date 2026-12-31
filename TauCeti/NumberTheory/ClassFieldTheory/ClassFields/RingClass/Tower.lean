/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Global.Orders.Overorder
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Conjugation
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
import TauCeti.NumberTheory.NumberField.Embeddings

/-!
# Restriction in the tower of ring class fields

Let `O ⊆ O'` be orders of a number field `K`. The ring class field of the larger order lies in
that of the smaller one (`ringClassField_le_ringClassField`), so there is a restriction map
`Gal(ringClassField O / K) →* Gal(ringClassField O' / K)`, which is surjective because both
extensions are Galois over `K` (`AlgEquiv.restrictNormalHom_surjective`). On the other side,
extending invertible ideals from `O` to `O'` gives the surjection
`(Hom.ofLE h).mapPic : Pic O →* Pic O'` (`NumberFieldOrder.mapPic_ofLE_surjective`).

This file shows that ring-class reciprocity `ringClassArtinEquiv` intertwines the two maps, and
reads the relative Galois theory of `ringClassField O / ringClassField O'` off this square:

* Restricting `ringClassArtinEquiv O x` to `ringClassField O'` gives
  `ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x)` (`restrictNormalHom_ringClassArtinEquiv`, and
  `restrictNormalHom_inclusion_ringClassArtinEquiv` along the inclusion of intermediate fields).
  Since both reciprocity maps send the Picard class of a prime `𝔭` prime to the conductor to its
  Frobenius (`isArithFrobAt_ringClassArtinEquiv_picClass`), and extension sends the class of
  `𝔭 ∩ O` to that of `𝔭 ∩ O'` (`NumberFieldOrder.mapPic_ofLE_picClass`), restriction is
  compatible with Frobenius elements away from the conductor of `O`.
* Hence the Artin map of `ringClassField O` identifies the kernel of `Pic O → Pic O'` with the
  relative Galois group: `kerMapPicArtinEquiv h : (Hom.ofLE h).mapPic.ker ≃*
  Gal(ringClassField O / ringClassField O')`.
* Consequently `[ringClassField O : ringClassField O'] = #ker (Pic O → Pic O')`
  (`finrank_ringClassField_ringClassField`).
* The square is transitive: for `O ⊆ O' ⊆ O''`, restriction along inclusions is transitive
  (`IntermediateField.restrictNormalHom_inclusion_restrictNormalHom_inclusion`) and so is extension
  of Picard classes (`NumberFieldOrder.mapPic_ofLE_mapPic_ofLE`).
* Over `ℚ`, restriction is compatible with conjugation by an element `τ` of
  `Gal(ringClassField O / ℚ)` that does not fix `K`, for instance a complex conjugation when `K`
  is imaginary quadratic. By the dihedral relation, conjugating by `τ` inverts
  `ringClassArtinEquiv O x`, so its restriction to `ringClassField O'` is `ringClassArtinEquiv O'`
  of the extension of `x⁻¹` (`restrictNormalHom_mul_restrictScalars_ringClassArtinEquiv_mul_inv`
  and `restrictNormalHom_mul_restrictScalars_ringClassArtinEquiv_mul_inv_of_isConj`). The
  restriction of a complex conjugation is the complex conjugation of the restricted embedding
  (`NumberField.ComplexEmbedding.IsConj.restrictNormalHom`), which inverts the Artin symbols of
  `ringClassField O'` in the same way, so restriction commutes with the two involutions.

For the orders `O_c = ℤ + c 𝓞 K` of an imaginary quadratic field these are the layers
`K[c] ⊆ K[c ℓ]` of the tower of ring class fields, whose degrees are computed in
`TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.ConductorChange`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §9, Theorem 9.18 and Exercise 9.20.
* B. H. Gross, *Kolyvagin's work on modular elliptic curves*, §3.
* B. H. Gross, *Heegner points on X₀(N)*, Modular forms (Durham, 1983), §I.4, (4.1)–(4.2).
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {O O' : NumberFieldOrder K}

/-! ### Restriction between ring class fields -/

/-- **Restriction between ring class fields is extension of Picard classes**: for orders
`O ⊆ O'`, restricting `ringClassArtinEquiv O x` to `ringClassField O'` gives
`ringClassArtinEquiv O'` of the extension of `x` to `O'`. -/
theorem restrictNormalHom_ringClassArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] (x : Pic O) :
    AlgEquiv.restrictNormalHom (ringClassField O') (ringClassArtinEquiv O x) =
      ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x) := by
  -- Both sides factor through the ray class group of the conductor of `O`.
  obtain ⟨r, rfl⟩ := O.rayClassToPic_surjective x
  rw [ringClassArtinEquiv_rayClassToPic,
    restrictNormalHom_rayClassArtinMap (ringClassField O')
      (conductorModulus_dvd_conductorModulus h) (isAdmissibleModulus_ringClassField O'),
    ← ringClassArtinEquiv_rayClassToPic, ← MonoidHom.comp_apply,
    ← mapPic_ofLE_comp_rayClassToPic h, MonoidHom.comp_apply]

/-- **Restriction between ring class fields along their inclusion is extension of Picard
classes**: for orders `O ⊆ O'`, restricting `ringClassArtinEquiv O x` along the inclusion
`ringClassField O' ≤ ringClassField O` gives `ringClassArtinEquiv O'` of the extension of `x`
to `O'`. This is `restrictNormalHom_ringClassArtinEquiv` without a chosen scalar tower. -/
@[simp]
theorem restrictNormalHom_inclusion_ringClassArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    (x : Pic O) :
    (IntermediateField.inclusion (ringClassField_le_ringClassField h)).restrictNormalHom
        (ringClassArtinEquiv O x) =
      ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x) := by
  -- Make the inclusion the algebra map of a scalar tower, whose `IsScalarTower.toAlgHom` is the
  -- inclusion itself.
  let := (IntermediateField.inclusion (ringClassField_le_ringClassField h)).toAlgebra
  have : IsScalarTower K (ringClassField O') (ringClassField O) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [← restrictNormalHom_ringClassArtinEquiv h, ← AlgHom.restrictNormalHom_toAlgHom]
  rfl

/-! ### The relative Galois group -/

/-- **Relative reciprocity in the tower of ring class fields**: for orders `O ⊆ O'`, the Artin map
of `ringClassField O` identifies the kernel of extension `Pic O → Pic O'` with the relative Galois
group `Gal(ringClassField O / ringClassField O')`. This is `MonoidHom.kerEquivOfRestrictNormalHom`
for the restriction square `restrictNormalHom_ringClassArtinEquiv`. -/
def kerMapPicArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] :
    (Hom.ofLE h).mapPic.ker ≃* Gal(ringClassField O/ringClassField O') :=
  (Hom.ofLE h).mapPic.kerEquivOfRestrictNormalHom (ringClassArtinEquiv O) (ringClassArtinEquiv O')
    (ringClassArtinEquiv O').injective (restrictNormalHom_ringClassArtinEquiv h)

/-- Restricting scalars of `kerMapPicArtinEquiv h x` to `K` recovers `ringClassArtinEquiv O x`. -/
@[simp]
theorem restrictScalars_kerMapPicArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] (x : (Hom.ofLE h).mapPic.ker) :
    (kerMapPicArtinEquiv h x).restrictScalars K = ringClassArtinEquiv O x :=
  MonoidHom.restrictScalars_kerEquivOfRestrictNormalHom _ _ _ _ _ x

/-- Pointwise evaluation of `kerMapPicArtinEquiv` agrees with `ringClassArtinEquiv O`. -/
@[simp]
theorem kerMapPicArtinEquiv_apply (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] (x : (Hom.ofLE h).mapPic.ker)
    (y : ringClassField O) : kerMapPicArtinEquiv h x y = ringClassArtinEquiv O x y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerMapPicArtinEquiv]

/-- **The relative degree in the tower of ring class fields**: for orders `O ⊆ O'`,
`[ringClassField O : ringClassField O']` is the order of the kernel of extension
`Pic O → Pic O'`.
The formula holds for every module structure, in particular for every embedding of the lower
field into the upper field. -/
theorem finrank_ringClassField_ringClassField (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Module (ringClassField O') (ringClassField O)] :
    Module.finrank (ringClassField O') (ringClassField O) =
      Nat.card (Hom.ofLE h).mapPic.ker := by
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := ringClassField O'))
  rw [Module.finrank_mul_finrank_of_numberField, finrank_ringClassField, finrank_ringClassField,
    card_pic_eq_card_ker_mapPic_ofLE_mul h, mul_comm]

/-! ### Restriction over `ℚ` and complex conjugation -/

section Conjugation

variable [Normal ℚ (ringClassField O')]

/-- **Restriction between ring class fields over `ℚ`**: for orders `O ⊆ O'`, restricting
`ringClassArtinEquiv O x`, as an element of `Gal(ringClassField O / ℚ)`, along the inclusion
`ringClassField O' ≤ ringClassField O` gives `ringClassArtinEquiv O'` of the extension of `x` to
`O'`, as an element of `Gal(ringClassField O' / ℚ)`. This is
`restrictNormalHom_inclusion_ringClassArtinEquiv` after restricting scalars from `K` to `ℚ`. -/
@[simp]
theorem restrictNormalHom_restrictScalars_ringClassArtinEquiv
    (h : O.toSubalgebra ≤ O'.toSubalgebra) (x : Pic O) :
    ((IntermediateField.inclusion (ringClassField_le_ringClassField h)).restrictScalars
        ℚ).restrictNormalHom ((ringClassArtinEquiv O x).restrictScalars ℚ) =
      (ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x)).restrictScalars ℚ := by
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro y
  rw [← restrictNormalHom_inclusion_ringClassArtinEquiv h x]
  exact (AlgHom.restrictNormalHom_commutes
    (IntermediateField.inclusion (ringClassField_le_ringClassField h)) _ y).symm

/-- **Restriction in the tower of ring class fields and the dihedral relation.** Let `O ⊆ O'` be
orders of a quadratic field `K`, and let `τ ∈ Gal(ringClassField O / ℚ)` not fix `K` pointwise.
Restricting the conjugate `τ ∘ ringClassArtinEquiv O x ∘ τ⁻¹` to `ringClassField O'` gives
`ringClassArtinEquiv O'` of the extension of `x⁻¹` to `O'`. -/
theorem restrictNormalHom_mul_restrictScalars_ringClassArtinEquiv_mul_inv
    (hK : Module.finrank ℚ K = 2) (h : O.toSubalgebra ≤ O'.toSubalgebra)
    {τ : Gal(ringClassField O/ℚ)}
    (hτ : ∃ x : K, τ (algebraMap K (ringClassField O) x) ≠ algebraMap K (ringClassField O) x)
    (x : Pic O) :
    ((IntermediateField.inclusion (ringClassField_le_ringClassField h)).restrictScalars
        ℚ).restrictNormalHom (τ * (ringClassArtinEquiv O x).restrictScalars ℚ * τ⁻¹) =
      (ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x⁻¹)).restrictScalars ℚ := by
  rw [mul_restrictScalars_mul_inv_eq_of_ringClassField hK hτ, ← map_inv (ringClassArtinEquiv O) x,
    restrictNormalHom_restrictScalars_ringClassArtinEquiv h]

/-- **Restriction in the tower of ring class fields and complex conjugation.** Let `O ⊆ O'` be
orders of an imaginary quadratic field `K`, and let `τ ∈ Gal(ringClassField O / ℚ)` be the complex
conjugation of a complex embedding `φ` of `ringClassField O`. Restricting the conjugate
`τ ∘ ringClassArtinEquiv O x ∘ τ⁻¹` to `ringClassField O'` gives `ringClassArtinEquiv O'` of the
extension of `x⁻¹` to `O'`.

The restriction `τ'` of `τ` is the complex conjugation of the restricted embedding
(`NumberField.ComplexEmbedding.IsConj.restrictNormalHom`), so conjugation by `τ'` inverts
`Gal(ringClassField O' / K)` (`mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj`). Hence
restriction intertwines conjugation by `τ` with conjugation by `τ'`. -/
theorem restrictNormalHom_mul_restrictScalars_ringClassArtinEquiv_mul_inv_of_isConj
    (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (h : O.toSubalgebra ≤ O'.toSubalgebra)
    {φ : ringClassField O →+* ℂ} {τ : Gal(ringClassField O/ℚ)} (hτ : ComplexEmbedding.IsConj φ τ)
    (x : Pic O) :
    ((IntermediateField.inclusion (ringClassField_le_ringClassField h)).restrictScalars
        ℚ).restrictNormalHom (τ * (ringClassArtinEquiv O x).restrictScalars ℚ * τ⁻¹) =
      (ringClassArtinEquiv O' ((Hom.ofLE h).mapPic x⁻¹)).restrictScalars ℚ := by
  rw [mul_restrictScalars_mul_inv_eq_of_ringClassField_of_isConj hK hτ,
    ← map_inv (ringClassArtinEquiv O) x, restrictNormalHom_restrictScalars_ringClassArtinEquiv h]

end Conjugation

end TauCeti.ClassFieldTheory
