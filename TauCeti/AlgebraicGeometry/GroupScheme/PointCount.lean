/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.RationalPoint.Frobenius
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Basic
import TauCeti.AlgebraicGeometry.Scheme.OverPoints
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Separated
import TauCeti.FieldTheory.Finite.Polynomial

/-!
# Point counts of group schemes

For a separated group scheme `G` over a commutative ring `R` and an injective homomorphism `L → M`
of commutative `R`-algebras, `G(L)` is a subgroup of `G(M)`, so the order of `G(L)` divides the
order of `G(M)` by Lagrange's theorem. Over a finite field `K` this compares the point counts
`G.hom.pointCount r` over the extensions of `K` of degree `r`: the count for `d` divides the count
for `r ≠ 0` when `d ∣ r`. The counts of a monoid scheme of finite type are positive, because of the
unit point.

A group scheme over a field is automatically separated
(`TauCeti.AlgebraicGeometry.isSeparated_of_grpObj`).

## Main results

* `TauCeti.GroupScheme.natCard_points_dvd_natCard_points`: the order of `G(L)` divides the order of
  `G(M)`.
* `TauCeti.GroupScheme.pointCount_dvd_pointCount`: the number of points over the extension of degree
  `d` divides the number of points over the extension of degree `r`, if `d ∣ r` and `r ≠ 0`.
* `TauCeti.GroupScheme.pointCount_pos`: the point counts are positive.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- The number of points of a separated group scheme over an `R`-algebra `L` divides the number of
its points over any larger `R`-algebra. With the convention of `Nat.card`, an infinite group of
points has order `0`. -/
theorem natCard_points_dvd_natCard_points {R : Type u} [CommRing R] (G : Over (Spec (.of R)))
    [GrpObj G] [IsSeparated G.hom] {L M : Type u} [CommRing L] [Algebra R L] [CommRing M]
    [Algebra R M] (f : L →ₐ[R] M) (hf : Function.Injective f) :
    Nat.card (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R L))) ⟶ G) ∣
      Nat.card (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R M))) ⟶ G) :=
  -- By definition `yonedaGrpObj G` maps a morphism to precomposition with it.
  Subgroup.card_dvd_of_injective
    ((yonedaGrpObj G).map (TauCeti.AlgebraicGeometry.specOverMap f).op).hom
    (G.specOverMap_comp_injective f hf)

variable {K : Type u} [Field K]

/-- If `d` divides `r ≠ 0`, the number of points of a group scheme `G` over the extension of degree
`d` of the finite ground field divides the number of points over the extension of degree `r`. Over
an infinite ground field both counts are the number of `K`-points. -/
theorem pointCount_dvd_pointCount (G : Over (Spec (.of K))) [GrpObj G] {d r : ℕ} (hdr : d ∣ r)
    (hr : r ≠ 0) : G.hom.pointCount d ∣ G.hom.pointCount r := by
  rcases finite_or_infinite K with _ | _
  · simp only [Scheme.Hom.pointCount_def, Scheme.Hom.numberOfRationalPoints_def,
      ← Nat.card_congr (SchemePointTopology.overHomEquiv _ G)]
    -- The extension of degree `d` embeds in the extension of degree `r`.
    obtain ⟨j⟩ := _root_.FiniteField.nonempty_algHom_of_finrank_dvd (F := K)
      (K := (X ^ Nat.card K ^ d - X : K[X]).SplittingField)
      (L := (X ^ Nat.card K ^ r - X : K[X]).SplittingField) <| by
        rwa [finrank_splittingField_X_pow_card_pow_sub_X hr,
          finrank_splittingField_X_pow_card_pow_sub_X (ne_zero_of_dvd_ne_zero hr hdr)]
    exact natCard_points_dvd_natCard_points G j j.injective
  · have h : Nat.card K ^ d = Nat.card K ^ r := by
      rw [Nat.card_eq_zero_of_infinite, zero_pow (ne_zero_of_dvd_ne_zero hr hdr), zero_pow hr]
    rw [Scheme.Hom.pointCount_def, Scheme.Hom.pointCount_def, h]

/-- The point counts of a monoid scheme of finite type over a finite field are positive. -/
theorem pointCount_pos [Finite K] (G : Over (Spec (.of K))) [MonObj G] [QuasiCompact G.hom]
    [LocallyOfFiniteType G.hom] (r : ℕ) : 0 < G.hom.pointCount r := by
  rw [Scheme.Hom.pointCount_def, Scheme.Hom.numberOfRationalPoints_pos_iff]
  exact ⟨_, Over.w (1 : Over.mk (Spec.algebraMap K _) ⟶ G)⟩

end TauCeti.GroupScheme
