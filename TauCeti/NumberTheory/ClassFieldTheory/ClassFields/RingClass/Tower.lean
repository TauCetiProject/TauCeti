/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
public import TauCeti.NumberTheory.NumberField.Global.Orders.Overorder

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

For the orders `O_c = ℤ + c 𝓞 K` of an imaginary quadratic field these are the layers
`K[c] ⊆ K[c ℓ]` of the tower of ring class fields, whose degrees are computed in
`TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.ConductorChange`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §9, Theorem 9.18 and Exercise 9.20.
* B. H. Gross, *Kolyvagin's work on modular elliptic curves*, §3.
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

/-- Under `ringClassArtinEquiv O`, the kernel of extension `Pic O → Pic O'` maps onto the range of
scalar restriction `Gal(ringClassField O / ringClassField O') →* Gal(ringClassField O / K)`. -/
private theorem map_ker_mapPic_ringClassArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] :
    (Hom.ofLE h).mapPic.ker.map
        (ringClassArtinEquiv O : Pic O →* Gal(ringClassField O/K)) =
      (AlgEquiv.restrictScalarsHom (S := ringClassField O') (A := ringClassField O) K).range := by
  rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K (ringClassField O')
    (ringClassField O)]
  ext σ
  obtain ⟨x, rfl⟩ := (ringClassArtinEquiv O).surjective σ
  rw [Subgroup.mem_map, MonoidHom.mem_ker, restrictNormalHom_ringClassArtinEquiv h]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, ?_, rfl⟩⟩
  · obtain rfl := (ringClassArtinEquiv O).injective hyx
    simp [MonoidHom.mem_ker.mp hy]
  · exact MonoidHom.mem_ker.mpr ((ringClassArtinEquiv O').injective (by simpa using hx))

/-- **Relative reciprocity in the tower of ring class fields**: for orders `O ⊆ O'`, the Artin map
of `ringClassField O` identifies the kernel of extension `Pic O → Pic O'` with the relative Galois
group `Gal(ringClassField O / ringClassField O')`. -/
def kerMapPicArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] :
    (Hom.ofLE h).mapPic.ker ≃* Gal(ringClassField O/ringClassField O') :=
  (((ringClassArtinEquiv O).subgroupMap (Hom.ofLE h).mapPic.ker).trans
    (MulEquiv.subgroupCongr (map_ker_mapPic_ringClassArtinEquiv h))).trans
    (MonoidHom.ofInjective
      (AlgEquiv.restrictScalarsHom_injective
        (S := ringClassField O') (A := ringClassField O) K)).symm

/-- Restricting scalars of `kerMapPicArtinEquiv h x` to `K` recovers `ringClassArtinEquiv O x`. -/
@[simp]
theorem restrictScalars_kerMapPicArtinEquiv (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] (x : (Hom.ofLE h).mapPic.ker) :
    (kerMapPicArtinEquiv h x).restrictScalars K = ringClassArtinEquiv O x := by
  rw [← AlgEquiv.restrictScalarsHom_apply K]; simp [kerMapPicArtinEquiv]

/-- Pointwise evaluation of `kerMapPicArtinEquiv` agrees with `ringClassArtinEquiv O`. -/
@[simp]
theorem kerMapPicArtinEquiv_apply (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] (x : (Hom.ofLE h).mapPic.ker)
    (y : ringClassField O) : kerMapPicArtinEquiv h x y = ringClassArtinEquiv O x y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerMapPicArtinEquiv]

/-- **The relative degree in the tower of ring class fields**: for orders `O ⊆ O'`,
`[ringClassField O : ringClassField O']` is the order of the kernel of extension
`Pic O → Pic O'`. -/
theorem finrank_ringClassField_ringClassField (h : O.toSubalgebra ≤ O'.toSubalgebra)
    [Algebra (ringClassField O') (ringClassField O)]
    [IsScalarTower K (ringClassField O') (ringClassField O)] :
    Module.finrank (ringClassField O') (ringClassField O) =
      Nat.card (Hom.ofLE h).mapPic.ker := by
  have := IsGalois.tower_top_of_isGalois K (ringClassField O') (ringClassField O)
  have := FiniteDimensional.right K (ringClassField O') (ringClassField O)
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (kerMapPicArtinEquiv h).symm.toEquiv]

end TauCeti.ClassFieldTheory
