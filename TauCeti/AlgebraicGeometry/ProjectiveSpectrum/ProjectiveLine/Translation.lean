/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Translations of the projective line

Over a commutative ring `R`, the transvection `(m₀, m₁) ↦ (m₀, m₁ + c m₀)` of `R²` defines an
automorphism `[x₀ : x₁] ↦ [x₀ : x₁ + c x₀]` of the projective line `ℙ¹_R = Proj (Sym R²)` (in the
coordinates `x₀ = coord R 0`, `x₁ = coord R 1`). In the affine coordinate `t` of the second
polynomial chart, where the point `polynomialPoint R f 1 a` has `t = a`, it is the translation
`t ↦ t + c`.

When `c^p = 0` in a ring of characteristic `p`, the translation by `c` commutes with the coordinate
power of exponent `p`: in the affine coordinate, `(t + c)^p = t^p + c^p = t^p`. Over the dual
numbers `R[ε]` of a ring of prime characteristic `p` and for `c = ε`, this is the first-order
flow of the vector field `∂/∂t`, an infinitesimal automorphism of `ℙ¹_R` that commutes with the
relative Frobenius.

## Main declarations

* `projectiveLine.transvection`: the transvection `(m₀, m₁) ↦ (m₀, m₁ + c m₀)` of `R²`.
* `projectiveLine.translationBy`: the automorphism `[x₀ : x₁] ↦ [x₀ : x₁ + c x₀]` of `ℙ¹_R`.
* `projectiveLine.polynomialPoint_comp_translationBy`: in the affine coordinate of the second
  chart it is `t ↦ t + c`.
* `projectiveLine.translationBy_hom_ne_id`: it is not the identity for `c ≠ 0`.
* `projectiveLine.comp_translationBy_eq_self`: a translation by an element with residue `0` under
  a retraction `S → R` fixes the special fibre `ℙ¹_R ⟶ ℙ¹_S`.
* `projectiveLine.translationBy_hom_comp_coordinatePower`: in characteristic `p`, the translation
  by an element with `c^p = 0` commutes with the coordinate power of exponent `p`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry Polynomial

universe u

section Transvection

variable (R : Type u) [CommRing R]

/-- The transvection `(m₀, m₁) ↦ (m₀, m₁ + c m₀)` of `R²`. -/
noncomputable def transvection (c : R) : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) where
  toFun m := ![m 0, m 1 + c * m 0]
  map_add' m m' := by ext i; fin_cases i <;> simp; ring
  map_smul' r m := by ext i; fin_cases i <;> simp; ring
  invFun m := ![m 0, m 1 - c * m 0]
  left_inv m := by ext i; fin_cases i <;> simp
  right_inv m := by ext i; fin_cases i <;> simp

/-- The transvection fixes the first coordinate. -/
@[simp]
lemma transvection_apply_zero (c : R) (m : Fin 2 → R) : transvection R c m 0 = m 0 :=
  (rfl)

/-- The transvection by `c` adds `c` times the first coordinate to the second. -/
@[simp]
lemma transvection_apply_one (c : R) (m : Fin 2 → R) :
    transvection R c m 1 = m 1 + c * m 0 :=
  (rfl)

end Transvection

variable (R : Type u) [CommRing R]

local notation "𝒜" => homogeneousSubmodule R (Fin 2 → R)

/-- The translation `[x₀ : x₁] ↦ [x₀ : x₁ + c x₀]` of the projective line; in the affine coordinate
of the second polynomial chart it is `t ↦ t + c`
(`TauCeti.AlgebraicGeometry.projectiveLine.polynomialPoint_comp_translationBy`). -/
noncomputable def translationBy (c : R) : projectiveLine R ≅ projectiveLine R :=
  Proj.symmetricAlgebraMapIso R (transvection R c)

/-- A translation preserves the structure morphism to the coefficient scheme. -/
@[reassoc]
lemma translationBy_hom_over (c : R) :
    (translationBy R c).hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine R ↘ Spec (.of R)) := by
  simpa only [translationBy, SymmetricAlgebra.over_eq_projToSpec] using
    Proj.symmetricAlgebraMapIso_hom_projToSpec R (transvection R c)

instance (c : R) : (translationBy R c).hom.IsOver (Spec (.of R)) :=
  ⟨translationBy_hom_over R c⟩

variable {A : Type u} [CommRing A]

/-- The transvection by `c` moves the normalized coordinates of the point `[a : 1]` of the second
chart to those of `[a + f c : 1]`. -/
lemma pointCoordinates_comp_transvection (f : R →+* A) (a : A) (c : R) :
    (pointCoordinates R f 1 a).comp
        (_root_.SymmetricAlgebra.gradedMap R (transvection R c).toLinearMap).toRingHom =
      pointCoordinates R f 1 (a + f c) := by
  have hcoord (b : A) : pointCoordinates R f 1 b (coord R 0) = b := by
    simpa using pointCoordinates_coord_rev R f 1 b
  ext r
  · simp
  · simp only [RingHom.comp_apply, _root_.SymmetricAlgebra.gradedMap_toRingHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.SymmetricAlgebra.map_apply_ι]
    rw [ι_eq_smul_coord_add_smul_coord R 1, ι_eq_smul_coord_add_smul_coord R 1]
    suffices f (r 1 + c * r 0) + f (r 0) * a = f (r 1) + f (r 0) * (a + f c) by
      simpa [Algebra.smul_def, hcoord] using this
    simp only [map_add, map_mul]
    ring

/-- **A translation moves the affine coordinate of the second chart**: `t ↦ t + c`. -/
@[reassoc]
lemma polynomialPoint_comp_translationBy (f : R →+* A) (a : A) (c : R) :
    polynomialPoint R f 1 a ≫ (translationBy R c).hom = polynomialPoint R f 1 (a + f c) := by
  rw [translationBy, Proj.symmetricAlgebraMapIso_hom, polynomialPoint_eq_fromGlobalSections,
    Proj.fromOfGlobalSections_map]
  simp only [RingHom.comp_assoc, pointCoordinates_comp_transvection]
  exact (polynomialPoint_eq_fromGlobalSections R _ 1 _).symm

/-- The translation by `c` on the second polynomial chart, `t ↦ t + c`. -/
@[reassoc]
lemma polynomialChartι_comp_translationBy (c : R) :
    polynomialChartι R 1 ≫ (translationBy R c).hom =
      polynomialPoint R Polynomial.C 1 (Polynomial.X + Polynomial.C c) := by
  rw [← polynomialPoint_X, polynomialPoint_comp_translationBy]

/-- A translation by a nonzero element is not the identity: it moves the point `[0 : 1]`. -/
lemma translationBy_hom_ne_id {c : R} (hc : c ≠ 0) : (translationBy R c).hom ≠ 𝟙 _ := by
  intro h
  have h' := polynomialPoint_comp_translationBy R (RingHom.id R) 0 c
  rw [h, Category.comp_id, zero_add] at h'
  exact hc (polynomialPoint_injective R _ 1 h').symm

/-- **A translation by an element with residue zero is trivial on the special fibre.** Let
`ρ : S → R` be a retraction of `R → S` and `c` an element of `S` with `ρ c = 0`. A morphism
`j : ℙ¹_R ⟶ ℙ¹_S` over `Spec ρ` that is a section of the projection `ℙ¹_S ⟶ ℙ¹_R`, the inclusion of
the fibre over `Spec ρ`, is fixed by the translation by `c`. -/
lemma comp_translationBy_eq_self {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (ρ : S →+* R) (hρ : ρ.comp (algebraMap R S) = RingHom.id R)
    (c : S) (hc : ρ c = 0) (j : projectiveLine R ⟶ projectiveLine S)
    (hj : j ≫ baseChangeProjection R S = 𝟙 _)
    (hj' : j ≫ (projectiveLine S ↘ Spec (.of S)) =
      (projectiveLine R ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom ρ)) :
    j ≫ (translationBy S c).hom = j := by
  have key : polynomialChartι R 1 ≫ j = polynomialPoint S (Polynomial.C.comp ρ) 1 Polynomial.X := by
    apply (isPullback_baseChangeProjection R S).hom_ext
    · rw [Category.assoc, hj, Category.comp_id, polynomialPoint_comp_baseChangeProjection,
        RingHom.comp_assoc, hρ, RingHom.comp_id, polynomialPoint_X]
    · rw [Category.assoc, hj', polynomialPoint_over, polynomialChartι_over_assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, Polynomial.algebraMap_eq]
  apply ext_of_isSchemeTheoreticallyDominant (polynomialChartι R 1)
    (projectiveLine S ↘ Spec (.of S))
  · simp
  · rw [reassoc_of% key, polynomialPoint_comp_translationBy, RingHom.comp_apply, hc, map_zero,
      add_zero, key]

/-- **In characteristic `p`, a translation by an element with `c^p = 0` commutes with the
coordinate power of exponent `p`**: in the affine coordinate, `(t + c)^p = t^p + c^p = t^p`. Over
the dual numbers `R[ε]` and for `c = ε`, the first-order flow of `∂/∂t` commutes with the relative
Frobenius. -/
@[reassoc]
theorem translationBy_hom_comp_coordinatePower (p : ℕ) [ExpChar R p] {c : R} (hc : c ^ p = 0) :
    (translationBy R c).hom ≫ coordinatePower R p = coordinatePower R p := by
  apply ext_of_isSchemeTheoreticallyDominant (polynomialChartι R 1)
    (projectiveLine R ↘ Spec (.of R))
  · simp [comp_over]
  · rw [polynomialChartι_comp_translationBy_assoc, polynomialPoint_comp_coordinatePower,
      ← polynomialPoint_X, polynomialPoint_comp_coordinatePower, add_pow_expChar, ← map_pow, hc,
      map_zero, add_zero]

end TauCeti.AlgebraicGeometry.projectiveLine
