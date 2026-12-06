/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.IteratedComparison

/-!
# Integral models over valuation subrings of fixed fields and base-change comparison

Given a ring homomorphism `φ : R →+* L` into a field `L` equipped with a monoid action
`MulSemiringAction H L` and a valuation subring `O_L : ValuationSubring L`, if `φ` lands in `O_L`
and every `g : H` fixes the image of `φ` pointwise, then `φ` factors uniquely through the
valuation subring `O_F := O_L.comap (FixedPoints.subfield H L).subtype` of the fixed field
`F := FixedPoints.subfield H L`.

Specializing `CategoryTheory.Limits.iteratedPullbackComparisonIso` to a proper smooth `R`-scheme
`f : Y ⟶ Spec R` with compatible ring maps `R → O_F → C` and `R → Ω → C` shows that the
base-change model `𝔛 := Y ×_{Spec R} Spec O_F` is proper and smooth over `Spec O_F` and that its
base change `𝔛 ×_{Spec O_F} Spec C` is canonically isomorphic over `Spec C` to
`(Y ×_{Spec R} Spec Ω) ×_{Spec Ω} Spec C`, equivariantly for endomorphisms of `Ω` and `C`
intertwined by `Ω → C`.

## Main definitions

* `TauCeti.RingHom.liftToFixedValuationSubring`: the unique factorization `R →+* O_F` of a ring
  homomorphism `R →+* L` landing in `O_L` and fixed pointwise by `H`.
* `TauCeti.AlgebraicGeometry.fixedFieldModelBaseChangeIso`: the canonical isomorphism over
  `Spec C` between `(Y ×_{Spec R} Spec O_F) ×_{Spec O_F} Spec C` and
  `(Y ×_{Spec R} Spec Ω) ×_{Spec Ω} Spec C`.

## Main results

* `TauCeti.RingHom.liftToFixedValuationSubring_apply_val`,
  `TauCeti.RingHom.comp_liftToFixedValuationSubring`,
  `TauCeti.RingHom.eq_liftToFixedValuationSubring`: evaluation, composition, and uniqueness of the
  factorization into `O_F`.
* `TauCeti.AlgebraicGeometry.isProper_fixedFieldModel`,
  `TauCeti.AlgebraicGeometry.smooth_fixedFieldModel`: properness and smoothness of the base-change
  model over `Spec O_F`.
* `TauCeti.AlgebraicGeometry.fixedFieldModelBaseChangeIso_hom_snd`,
  `TauCeti.AlgebraicGeometry.fixedFieldModelBaseChangeIso_hom_fst_fst`,
  `TauCeti.AlgebraicGeometry.fixedFieldModelBaseChangeIso_inv_snd`,
  `TauCeti.AlgebraicGeometry.fixedFieldModelBaseChangeIso_inv_fst_fst`,
  `TauCeti.AlgebraicGeometry.fixedFieldModelBaseChangeIso_equivariant`: projection
  compatibilities and Galois equivariance of `fixedFieldModelBaseChangeIso`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti

/-! ### Factorization into the valuation subring of a fixed field -/

namespace RingHom

variable {R L H : Type*} [Semiring R] [Field L] [Monoid H] [MulSemiringAction H L]

/-- Given a valuation subring `O_L` of `L` and a ring homomorphism `φ : R →+* L` whose image lies
in `O_L` and is fixed pointwise by `H`, the unique ring homomorphism from `R` into the valuation
subring `O_L.comap (FixedPoints.subfield H L).subtype` of the fixed field
`FixedPoints.subfield H L` lifting `φ`. -/
def liftToFixedValuationSubring (O_L : ValuationSubring L) (φ : R →+* L)
    (hmem : ∀ x, φ x ∈ O_L) (hfix : ∀ (g : H) (x : R), g • φ x = φ x) :
    R →+* O_L.comap (FixedPoints.subfield H L).subtype where
  toFun x := ⟨⟨φ x, fun g ↦ hfix g x⟩, hmem x⟩
  map_one' := by ext; exact map_one φ
  map_mul' x y := by ext; exact map_mul φ x y
  map_zero' := by ext; exact map_zero φ
  map_add' x y := by ext; exact map_add φ x y

@[simp]
theorem liftToFixedValuationSubring_apply_val (O_L : ValuationSubring L) (φ : R →+* L)
    (hmem : ∀ x, φ x ∈ O_L) (hfix : ∀ (g : H) (x : R), g • φ x = φ x) (x : R) :
    (((liftToFixedValuationSubring O_L φ hmem hfix x :
      FixedPoints.subfield H L) : L)) = φ x := by
  rfl

/-- Composing `liftToFixedValuationSubring` with the canonical inclusion `O_F →+* F →+* L`
recovers `φ`. -/
@[simp]
theorem comp_liftToFixedValuationSubring (O_L : ValuationSubring L) (φ : R →+* L)
    (hmem : ∀ x, φ x ∈ O_L) (hfix : ∀ (g : H) (x : R), g • φ x = φ x) :
    ((FixedPoints.subfield H L).subtype.comp
      (O_L.comap (FixedPoints.subfield H L).subtype).subtype).comp
      (liftToFixedValuationSubring O_L φ hmem hfix) = φ :=
  RingHom.ext fun _ ↦ rfl

/-- Uniqueness of the factorization into `O_L.comap (FixedPoints.subfield H L).subtype`: any ring
homomorphism `ψ : R →+* O_F` whose composition with `O_F →+* F →+* L` equals `φ` is equal to
`liftToFixedValuationSubring O_L φ hmem hfix`. -/
theorem eq_liftToFixedValuationSubring (O_L : ValuationSubring L) (φ : R →+* L)
    (hmem : ∀ x, φ x ∈ O_L) (hfix : ∀ (g : H) (x : R), g • φ x = φ x)
    (ψ : R →+* O_L.comap (FixedPoints.subfield H L).subtype)
    (hψ : ((FixedPoints.subfield H L).subtype.comp
      (O_L.comap (FixedPoints.subfield H L).subtype).subtype).comp ψ = φ) :
    ψ = liftToFixedValuationSubring O_L φ hmem hfix := by
  ext x
  exact RingHom.congr_fun hψ x

end RingHom

/-! ### Proper smooth models over valuation subrings of fixed fields -/

namespace AlgebraicGeometry

variable {R Ω L C H : Type u} [CommRing R] [CommRing Ω] [Field L] [CommRing C]
  [Monoid H] [MulSemiringAction H L]

/-- The integral base-change model `Y ×_{Spec R} Spec O_F` of a proper `R`-scheme `f : Y ⟶ Spec R`
over the valuation subring `O_F = O_L.comap (FixedPoints.subfield H L).subtype` is proper over
`Spec O_F`. -/
theorem isProper_fixedFieldModel {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (O_L : ValuationSubring L) (φ : R →+* L)
    (hmem : ∀ x, φ x ∈ O_L) (hfix : ∀ (g : H) (x : R), g • φ x = φ x) :
    IsProper (pullback.snd f
      (Spec.map (CommRingCat.ofHom
        (TauCeti.RingHom.liftToFixedValuationSubring O_L φ hmem hfix)))) :=
  inferInstance

/-- The integral base-change model `Y ×_{Spec R} Spec O_F` of a smooth `R`-scheme `f : Y ⟶ Spec R`
over the valuation subring `O_F = O_L.comap (FixedPoints.subfield H L).subtype` is smooth over
`Spec O_F`. -/
theorem smooth_fixedFieldModel {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (O_L : ValuationSubring L) (φ : R →+* L)
    (hmem : ∀ x, φ x ∈ O_L) (hfix : ∀ (g : H) (x : R), g • φ x = φ x) :
    Smooth (pullback.snd f
      (Spec.map (CommRingCat.ofHom
        (TauCeti.RingHom.liftToFixedValuationSubring O_L φ hmem hfix)))) :=
  inferInstance

/-- Given `rΩ : R →+* Ω`, `e : Ω →+* L`, `iC : L →+* C`, a valuation subring `O_L` of `L`
containing `e(rΩ(R))` with `H` fixing `e(rΩ(R))` pointwise, and a scheme `f : Y ⟶ Spec R`, the
base change to `Spec C` of the integral model `𝔛 := Y ×_{Spec R} Spec O_F` is canonically
isomorphic over `Spec C` to the base change `(Y ×_{Spec R} Spec Ω) ×_{Spec Ω} Spec C`. -/
noncomputable def fixedFieldModelBaseChangeIso {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (O_L : ValuationSubring L) (rΩ : R →+* Ω) (e : Ω →+* L) (iC : L →+* C)
    (hmem : ∀ x, e (rΩ x) ∈ O_L) (hfix : ∀ (g : H) (x : R), g • e (rΩ x) = e (rΩ x)) :
    pullback
      (pullback.snd f (Spec.map (CommRingCat.ofHom
        (TauCeti.RingHom.liftToFixedValuationSubring O_L (e.comp rΩ) hmem hfix))))
      (Spec.map (CommRingCat.ofHom (iC.comp
        ((FixedPoints.subfield H L).subtype.comp
          (O_L.comap (FixedPoints.subfield H L).subtype).subtype)))) ≅
    pullback
      (pullback.snd f (Spec.map (CommRingCat.ofHom rΩ)))
      (Spec.map (CommRingCat.ofHom (iC.comp e))) :=
  iteratedPullbackComparisonIso f
    (Spec.map (CommRingCat.ofHom
      (TauCeti.RingHom.liftToFixedValuationSubring O_L (e.comp rΩ) hmem hfix)))
    (Spec.map (CommRingCat.ofHom (iC.comp
      ((FixedPoints.subfield H L).subtype.comp
        (O_L.comap (FixedPoints.subfield H L).subtype).subtype))))
    (Spec.map (CommRingCat.ofHom rΩ))
    (Spec.map (CommRingCat.ofHom (iC.comp e)))
    (by
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl)

/-- `fixedFieldModelBaseChangeIso` commutes with the projections to `Spec C`. (Not tagged `@[simp]`
because `CommRingCat.ofHom_comp` rewrites `CommRingCat.ofHom (iC.comp e)` on the left-hand side.) -/
theorem fixedFieldModelBaseChangeIso_hom_snd {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (O_L : ValuationSubring L) (rΩ : R →+* Ω) (e : Ω →+* L) (iC : L →+* C)
    (hmem : ∀ x, e (rΩ x) ∈ O_L) (hfix : ∀ (g : H) (x : R), g • e (rΩ x) = e (rΩ x)) :
    (fixedFieldModelBaseChangeIso f O_L rΩ e iC hmem hfix).hom ≫
      pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom rΩ)))
        (Spec.map (CommRingCat.ofHom (iC.comp e))) =
      pullback.snd
        (pullback.snd f (Spec.map (CommRingCat.ofHom
          (TauCeti.RingHom.liftToFixedValuationSubring O_L (e.comp rΩ) hmem hfix))))
        (Spec.map (CommRingCat.ofHom (iC.comp
          ((FixedPoints.subfield H L).subtype.comp
            (O_L.comap (FixedPoints.subfield H L).subtype).subtype)))) :=
  iteratedPullbackComparisonIso_hom_snd ..

/-- `fixedFieldModelBaseChangeIso` commutes with the projections to `Y`. (Not tagged `@[simp]`
because `CommRingCat.ofHom_comp` rewrites `CommRingCat.ofHom (iC.comp e)` on the left-hand side.) -/
theorem fixedFieldModelBaseChangeIso_hom_fst_fst {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of R))
    (O_L : ValuationSubring L) (rΩ : R →+* Ω) (e : Ω →+* L) (iC : L →+* C)
    (hmem : ∀ x, e (rΩ x) ∈ O_L) (hfix : ∀ (g : H) (x : R), g • e (rΩ x) = e (rΩ x)) :
    (fixedFieldModelBaseChangeIso f O_L rΩ e iC hmem hfix).hom ≫
      pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom rΩ)))
        (Spec.map (CommRingCat.ofHom (iC.comp e))) ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom rΩ)) =
      pullback.fst
        (pullback.snd f (Spec.map (CommRingCat.ofHom
          (TauCeti.RingHom.liftToFixedValuationSubring O_L (e.comp rΩ) hmem hfix))))
        (Spec.map (CommRingCat.ofHom (iC.comp
          ((FixedPoints.subfield H L).subtype.comp
            (O_L.comap (FixedPoints.subfield H L).subtype).subtype)))) ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom
        (TauCeti.RingHom.liftToFixedValuationSubring O_L (e.comp rΩ) hmem hfix))) :=
  iteratedPullbackComparisonIso_hom_fst_fst ..

/-- The inverse of `fixedFieldModelBaseChangeIso` commutes with the projections to `Spec C`. -/
theorem fixedFieldModelBaseChangeIso_inv_snd {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (O_L : ValuationSubring L) (rΩ : R →+* Ω) (e : Ω →+* L) (iC : L →+* C)
    (hmem : ∀ x, e (rΩ x) ∈ O_L) (hfix : ∀ (g : H) (x : R), g • e (rΩ x) = e (rΩ x)) :
    (fixedFieldModelBaseChangeIso f O_L rΩ e iC hmem hfix).inv ≫
      pullback.snd
        (pullback.snd f (Spec.map (CommRingCat.ofHom
          (TauCeti.RingHom.liftToFixedValuationSubring O_L (e.comp rΩ) hmem hfix))))
        (Spec.map (CommRingCat.ofHom (iC.comp
          ((FixedPoints.subfield H L).subtype.comp
            (O_L.comap (FixedPoints.subfield H L).subtype).subtype)))) =
      pullback.snd (pullback.snd f (Spec.map (CommRingCat.ofHom rΩ)))
        (Spec.map (CommRingCat.ofHom (iC.comp e))) :=
  iteratedPullbackComparisonIso_inv_snd ..

/-- The inverse of `fixedFieldModelBaseChangeIso` commutes with the projections to `Y`. -/
theorem fixedFieldModelBaseChangeIso_inv_fst_fst {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of R))
    (O_L : ValuationSubring L) (rΩ : R →+* Ω) (e : Ω →+* L) (iC : L →+* C)
    (hmem : ∀ x, e (rΩ x) ∈ O_L) (hfix : ∀ (g : H) (x : R), g • e (rΩ x) = e (rΩ x)) :
    (fixedFieldModelBaseChangeIso f O_L rΩ e iC hmem hfix).inv ≫
      pullback.fst
        (pullback.snd f (Spec.map (CommRingCat.ofHom
          (TauCeti.RingHom.liftToFixedValuationSubring O_L (e.comp rΩ) hmem hfix))))
        (Spec.map (CommRingCat.ofHom (iC.comp
          ((FixedPoints.subfield H L).subtype.comp
            (O_L.comap (FixedPoints.subfield H L).subtype).subtype)))) ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom
        (TauCeti.RingHom.liftToFixedValuationSubring O_L (e.comp rΩ) hmem hfix))) =
      pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom rΩ)))
        (Spec.map (CommRingCat.ofHom (iC.comp e))) ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom rΩ)) :=
  iteratedPullbackComparisonIso_inv_fst_fst ..

/-- Equivariance of `fixedFieldModelBaseChangeIso`: if a ring endomorphism `σ : C →+* C` fixes
`iC(O_F)` pointwise and `τ : Ω →+* Ω` fixes `rΩ(R)` pointwise with `σ ∘ iC ∘ e = iC ∘ e ∘ τ`
(as for `g ∈ D_A` acting on `Ω` and `j(g) ∈ G_F` acting on `ℂ_p`), then
`fixedFieldModelBaseChangeIso` intertwines the induced endomorphisms of
`𝔛 ×_{Spec O_F} Spec C` and `(Y ×_{Spec R} Spec Ω) ×_{Spec Ω} Spec C`. -/
theorem fixedFieldModelBaseChangeIso_equivariant {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of R))
    (O_L : ValuationSubring L) (rΩ : R →+* Ω) (e : Ω →+* L) (iC : L →+* C)
    (hmem : ∀ x, e (rΩ x) ∈ O_L) (hfix : ∀ (g : H) (x : R), g • e (rΩ x) = e (rΩ x))
    (σ : C →+* C) (τ : Ω →+* Ω)
    (hσ : ∀ x : O_L.comap (FixedPoints.subfield H L).subtype,
      σ (iC ((x : FixedPoints.subfield H L) : L)) = iC ((x : FixedPoints.subfield H L) : L))
    (hτ : ∀ x : R, τ (rΩ x) = rΩ x)
    (hcomm : ∀ x : Ω, σ (iC (e x)) = iC (e (τ x))) :
    pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom σ)) (𝟙 _)
        (by simp)
        (by
          rw [Category.comp_id, ← Spec.map_comp]
          congr 1
          ext x
          exact (hσ x).symm) ≫
      (fixedFieldModelBaseChangeIso f O_L rΩ e iC hmem hfix).hom =
    (fixedFieldModelBaseChangeIso f O_L rΩ e iC hmem hfix).hom ≫
      pullback.map _ _ _ _
        (pullback.map f _ f _ (𝟙 Y) (Spec.map (CommRingCat.ofHom τ)) (𝟙 _)
          (by simp)
          (by
            rw [Category.comp_id, ← Spec.map_comp]
            congr 1
            ext x
            exact (hτ x).symm))
        (Spec.map (CommRingCat.ofHom σ))
        (Spec.map (CommRingCat.ofHom τ))
        (by simp)
        (by
          rw [← Spec.map_comp, ← Spec.map_comp]
          congr 1
          ext x
          exact (hcomm x).symm) :=
  iteratedPullbackComparisonIso_hom_naturality f _ _ _ _ _
    (Spec.map (CommRingCat.ofHom σ)) (Spec.map (CommRingCat.ofHom τ))
    (by
      rw [← Spec.map_comp]
      congr 1
      ext x
      exact hσ x)
    (by
      rw [← Spec.map_comp]
      congr 1
      ext x
      exact hτ x)
    (by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      exact hcomm x)

end AlgebraicGeometry

end TauCeti
