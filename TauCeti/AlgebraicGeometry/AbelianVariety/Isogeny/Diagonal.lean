/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample

/-!
# The diagonal and the antidiagonal of an abelian variety

Let `A` be an abelian variety over a field. The diagonal `x ↦ (x, x)` and the antidiagonal
`y ↦ (y, -y)` embed `A` in `A × A` as two abelian subvarieties which are complementary up to
isogeny: their addition map `A × A ⟶ A × A`, given by `(x, y) ↦ (x + y, x - y)`, is an isogeny
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_diagonal_mul_antidiagonal`). It is not an
isomorphism in positive dimension, since the two subvarieties meet in the `2`-torsion of `A`. The
degree of the addition map is that of multiplication by `2` on `A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_diagonal_mul_antidiagonal`), so that it is `4` if `A`
has dimension one, in every characteristic
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_diagonal_mul_antidiagonal_of_dim_eq_one`).

The group structure on homomorphisms is written multiplicatively, so the diagonal is
`prod.lift (𝟙 A) (𝟙 A)`, the antidiagonal is `prod.lift (𝟙 A) (𝟙 A)⁻¹`, and their addition map is
the product of their composites with the two projections.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

variable {K : Type u} [Field K]

/-- The addition map `(x, y) ↦ (x + y, x - y)` of the diagonal and the antidiagonal of an abelian
variety `A` has the degree of multiplication by `2` on `A`. -/
theorem deg_diagonal_mul_antidiagonal (A : AbelianVariety K) :
    deg ((prod.fst A A ≫ prod.lift (𝟙 A) (𝟙 A)) * (prod.snd A A ≫ prod.lift (𝟙 A) (𝟙 A)⁻¹)) =
      deg (mulBy A 2) := by
  -- The map is `(x, y) ↦ (x, x + y) ↦ (x + y, x) ↦ (x + y, 2 x)`, followed by
  -- `(u, v) ↦ (u, v - u)`.
  let σ : prod A A ⟶ prod A A := (β_ A A).hom
  let d : prod A A ⟶ prod A A := 𝟙 A ⊗ₘ mulBy A 2
  have hσ : σ = prod.lift (prod.snd A A) (prod.fst A A) :=
    prod.hom_ext ((CartesianMonoidalCategory.braiding_hom_fst A A).trans (prod.lift_fst _ _).symm)
      ((CartesianMonoidalCategory.braiding_hom_snd A A).trans (prod.lift_snd _ _).symm)
  have hd : d = prod.lift (prod.fst A A) (prod.snd A A * prod.snd A A) := by
    rw [← Category.comp_id (prod.fst A A), ← zpow_two, ← Category.comp_id (prod.snd A A),
      ← Hom.comp_zpow, ← mulBy_eq_zpow]
    exact cartesianMonoidalCategory_tensorHom _ _
  have h : (prod.fst A A ≫ prod.lift (𝟙 A) (𝟙 A)) * (prod.snd A A ≫ prod.lift (𝟙 A) (𝟙 A)⁻¹) =
      (prod.shearMulRight A).hom ≫ σ ≫ d ≫ (prod.shearMulRight A).inv := by
    rw [hσ, hd]
    apply prod.hom_ext <;> simp [← div_eq_mul_inv]
  have hσdeg : deg σ = 1 := deg_eq_one_of_isIso (β_ A A).hom
  have hddeg : deg d = deg (mulBy A 2) :=
    (deg_tensorHom _ _).trans (by rw [deg_eq_one_of_isIso (𝟙 A), one_mul])
  rw [h, deg_comp _ _ le_rfl, deg_comp _ _ le_rfl, deg_comp _ _ le_rfl, hσdeg, hddeg,
    deg_eq_one_of_isIso (prod.shearMulRight A).hom, deg_eq_one_of_isIso (prod.shearMulRight A).inv,
    one_mul, one_mul, mul_one]

/-- **The antidiagonal is a complement of the diagonal.** The addition map
`(x, y) ↦ (x + y, x - y)` of the diagonal and the antidiagonal of an abelian variety is an
isogeny, in every characteristic. -/
theorem isIsogeny_diagonal_mul_antidiagonal (A : AbelianVariety K) :
    IsIsogeny ((prod.fst A A ≫ prod.lift (𝟙 A) (𝟙 A)) *
      (prod.snd A A ≫ prod.lift (𝟙 A) (𝟙 A)⁻¹)) := by
  rw [← not_not (a := IsIsogeny _), ← deg_eq_zero_iff, deg_diagonal_mul_antidiagonal]
  exact (deg_pos (isIsogeny_mulBy A two_ne_zero)).ne'

/-- For an abelian variety of dimension one the addition map of the diagonal and the antidiagonal
has degree `4`. By `TauCeti.AlgebraicGeometry.AbelianVariety.deg_eq_finrank_kernel` this is the rank
of its scheme-theoretic kernel. -/
theorem deg_diagonal_mul_antidiagonal_of_dim_eq_one (A : AbelianVariety K) (hA : A.dim = 1) :
    deg ((prod.fst A A ≫ prod.lift (𝟙 A) (𝟙 A)) * (prod.snd A A ≫ prod.lift (𝟙 A) (𝟙 A)⁻¹)) =
      4 := by
  rw [deg_diagonal_mul_antidiagonal, deg_mulBy_of_dim_eq_one A hA]
  rfl

end TauCeti.AlgebraicGeometry.AbelianVariety
