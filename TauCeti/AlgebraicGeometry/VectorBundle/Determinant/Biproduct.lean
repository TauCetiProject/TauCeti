/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.LocallyConstantRank
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Sum

/-!
# The determinant of a finite direct sum of vector bundles

The determinant of a finite direct sum of finite locally free sheaves is the tensor product of
their determinants: in the Picard group, `[det (E₁ ⊕ ⋯ ⊕ Eₙ)] = [det E₁] ⋯ [det Eₙ]`. The class
of the determinant is invariant under isomorphism, trivial on the zero sheaf and multiplicative
on binary direct sums, by the split short exact sequence `0 → E → E ⊕ F → F → 0` and the
multiplicativity of the determinant on extensions
(`TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_of_shortExact`), so it is multiplicative on
finite direct sums (`TauCeti.apply_biproduct_eq_sum`).

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_congr`: isomorphic sheaves have the same
  determinant class;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_eq_one_of_isZero`: the zero sheaf has trivial
  determinant;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_biproduct`: for a finite family `F` of finite
  locally free sheaves, `[det (⨁ F)] = ∏ j, [det (F j)]`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_of_iso_biproduct`: the same for a finite
  locally free sheaf whose underlying sheaf of modules is the direct sum of the `(F j).obj`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_free`: a finite free sheaf has trivial
  determinant.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16(d)
* [The Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

/-- The class of the determinant of a finite locally free sheaf depends only on the isomorphism
class of the underlying sheaf of modules. -/
theorem mk_det_congr {E F : FiniteLocallyFreeSheaf X} (e : E.obj ≅ F.obj) :
    mk (det E) = mk (det F) :=
  mk_eq_mk_iff.2 ⟨(SheafOfModules.isInvertible X).ι.mapIso
    (detCongr (ObjectProperty.isoMk _ e))⟩

/-- **The zero sheaf has trivial determinant.** If the underlying sheaf of modules of a finite
locally free sheaf `E` is zero, then `det E` is the trivial line-bundle class. -/
theorem mk_det_eq_one_of_isZero {E : FiniteLocallyFreeSheaf X} (hE : IsZero E.obj) :
    mk (det E) = 1 := by
  have h : (ShortComplex.mk (𝟙 E.obj) (𝟙 E.obj) (hE.eq_of_src _ _)).ShortExact :=
    ⟨ShortComplex.exact_of_isZero_X₂ _ hE⟩
  simpa using mk_det_of_shortExact h

/-- **The determinant of a finite direct sum of vector bundles.** For a finite family `F` of
finite locally free sheaves, `[det (⨁ F)] = ∏ i, [det (F i)]` in the Picard group. -/
@[simp]
theorem mk_det_biproduct {J : Type*} [Fintype J] (F : J → FiniteLocallyFreeSheaf X) :
    mk (det (⨁ F)) = ∏ j, mk (det (F j)) := by
  let ι := (Scheme.Modules.isFiniteLocallyFree X).ι
  have h := apply_biproduct_eq_sum (fun E ↦ Additive.ofMul (mk (det E)))
    (fun _ _ e ↦ congrArg Additive.ofMul (mk_det_congr (ι.mapIso e)))
    (fun _ hE ↦ (congrArg Additive.ofMul (mk_det_eq_one_of_isZero (ι.map_isZero hE))).trans
      ofMul_one)
    (fun E F _ ↦ (congrArg Additive.ofMul (mk_det_of_shortExact
      ((ShortComplex.Splitting.ofHasBinaryBiproduct E F).map ι).shortExact)).trans
        (ofMul_mul _ _))
    F
  rw [← ofMul_prod] at h
  exact Additive.ofMul.injective h

/-- **The determinant of a direct sum is the product of the determinants.** If the underlying
sheaf of modules of a finite locally free sheaf `E` is the direct sum of a finite family `F` of
finite locally free sheaves, then `[det E] = ∏ j, [det (F j)]` in the Picard group. -/
theorem mk_det_of_iso_biproduct {J : Type*} [Fintype J] (F : J → FiniteLocallyFreeSheaf X)
    {E : FiniteLocallyFreeSheaf X} (e : E.obj ≅ ⨁ fun j ↦ (F j).obj) :
    mk (det E) = ∏ j, mk (det (F j)) := by
  rw [← mk_det_biproduct]
  exact mk_det_congr (e ≪≫ ((Scheme.Modules.isFiniteLocallyFree X).ι.mapBiproduct F).symm)

/-- **A finite free sheaf has trivial determinant.** -/
@[simp]
theorem mk_det_free (I : Type u) [Finite I] : mk (det (free X I)) = 1 := by
  have := Fintype.ofFinite I
  rw [mk_det_of_iso_biproduct (fun _ : I ↦ (InvertibleSheaf.toFiniteLocallyFree X).obj
    (InvertibleSheaf.trivial X)) (biproduct.uniqueUpToIso _ (isBilimitFreeBicone X I) ≪≫
      biproduct.mapIso fun _ ↦ (InvertibleSheaf.trivialObjIsoUnit X).symm)]
  simp only [mk_det_toFiniteLocallyFree, mk_trivial, Finset.prod_const_one]

end TauCeti.AlgebraicGeometry.LineBundleClass
