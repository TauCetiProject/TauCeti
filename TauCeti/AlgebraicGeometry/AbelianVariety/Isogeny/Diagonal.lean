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
  -- The map is `(x, y) ↦ (x + y, y)`, followed by `𝟙 × [2]` and by `(u, v) ↦ (u, u - v)`.
  let e₁ : prod A A ⟶ prod A A := prod.lift (prod.fst A A * prod.snd A A) (prod.snd A A)
  let e₂ : prod A A ⟶ prod A A := prod.lift (prod.fst A A) (prod.fst A A / prod.snd A A)
  have : IsIso e₁ := by
    refine ⟨prod.lift (prod.fst A A / prod.snd A A) (prod.snd A A), ?_, ?_⟩ <;>
      apply prod.hom_ext <;> simp [e₁]
  have : IsIso e₂ := by
    refine ⟨e₂, ?_, ?_⟩ <;> apply prod.hom_ext <;> simp [e₂]
  have hsnd : prod.snd A A ≫ mulBy A 2 = prod.snd A A * prod.snd A A := by
    rw [mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id, zpow_two]
  have h : (prod.fst A A ≫ prod.lift (𝟙 A) (𝟙 A)) * (prod.snd A A ≫ prod.lift (𝟙 A) (𝟙 A)⁻¹) =
      e₁ ≫ prod.lift (prod.fst A A) (prod.snd A A ≫ mulBy A 2) ≫ e₂ := by
    rw [hsnd]
    apply prod.hom_ext <;> simp [e₁, e₂, div_eq_mul_inv]
  have hdeg : deg (prod.lift (prod.fst A A) (prod.snd A A ≫ mulBy A 2)) = deg (mulBy A 2) := by
    have h := deg_tensorHom (𝟙 A) (mulBy A 2)
    rw [cartesianMonoidalCategory_tensorHom, Category.comp_id, deg_eq_one_of_isIso, one_mul] at h
    exact h
  rw [h, deg_comp _ _ le_rfl, deg_comp _ _ le_rfl, hdeg, deg_eq_one_of_isIso e₁,
    deg_eq_one_of_isIso e₂, one_mul, mul_one]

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
