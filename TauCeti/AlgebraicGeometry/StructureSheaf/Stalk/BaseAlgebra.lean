/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Group.Affine
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The map from a `k`-algebra to the stalks of its spectrum

For a `k`-algebra `R`, the scheme `Spec R` lies over `Spec k` (Mathlib's
`AlgebraicGeometry.specOverSpec`), so each of its stalks is a `k`-algebra
(`Scheme.stalkBaseAlgebra`). This file shows that the localization map
`StructureSheaf.toStalk R x` is a `k`-algebra map for that structure, and that at the closed
point of a local ring it is bijective. At the generic point of a domain, the function field, the
`k`-algebra structure factors through `R`. For a local `R`, local homomorphisms of `k`-algebras
`𝒪_{X,x} → R` come from morphisms `Spec R ⟶ X` over `Spec k`.

This lives apart from `TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra` because importing
`specOverSpec` there makes it a second `Over` instance on `Spec k` over itself, which breaks
instance search for `Scheme.Hom.IsOver` in importers of that file.

## Main declarations

* `TauCeti.AlgebraicGeometry.StructureSheaf.toStalkAlgHom`: the map from `R` to the stalk of
  `Spec R` at `x`, as a `k`-algebra map.
* `TauCeti.AlgebraicGeometry.StructureSheaf.isLocalization_atPrime_stalk_Spec`: the stalk of
  `Spec R` at `x` is the localization of `R` at the prime ideal of `x`.
* `TauCeti.AlgebraicGeometry.StructureSheaf.toStalkAlgHom_closedPoint_bijective`: for a local
  `k`-algebra `R`, the map to the stalk at the closed point is bijective.
* `TauCeti.AlgebraicGeometry.StructureSheaf.closedPointStalkAlgEquiv`: for a local `k`-algebra `R`,
  the stalk of `Spec R` at the closed point is `R`, as a `k`-algebra.
* `TauCeti.AlgebraicGeometry.StructureSheaf.closedPointStalkAlgEquiv_stalkMap`: under this
  identification, the stalk map of `f : Spec R ⟶ X` is Mathlib's `Scheme.stalkClosedPointTo f`.
* `TauCeti.AlgebraicGeometry.Scheme.exists_stalkAlgHom_eq`: local homomorphisms of `k`-algebras
  from a stalk of `X` to `R` come from morphisms `Spec R ⟶ X` over `Spec k`.
* `TauCeti.AlgebraicGeometry.StructureSheaf.isScalarTower_functionField_Spec`: for a `k`-algebra
  `A` that is a domain, the `k`-algebra structure of the function field of `Spec A` factors
  through `A`.
* `AlgebraicGeometry.Scheme.Spec.algebraMap_residueField_apply`: for a `k`-algebra `A`, the image
  of a scalar in the residue field of `Spec A` at `x` is the value at `x` of its image in `A`.

## References

The scalar tower follows the computation of base scalars in
`QPainleve/AlgebraicGeometry/OrderOfVanishing/Base.lean` from QPainleve
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

/-- The closed point of the spectrum of a local ring, as a point of the scheme `Spec R`. Mathlib's
`IsLocalRing.closedPoint R` has type `PrimeSpectrum R`, and for a point of that type the
`k`-algebra structure `Scheme.stalkBaseAlgebra` of the stalk is not found. -/
abbrev specClosedPoint (R : CommRingCat.{u}) [IsLocalRing R] : Spec R :=
  IsLocalRing.closedPoint R

namespace StructureSheaf

variable (k : Type u) [CommRing k] (R : CommRingCat.{u}) [Algebra k R]

/-- For a `k`-algebra `R`, the map `StructureSheaf.toStalk R x` from `R` to the stalk of `Spec R`
at `x`, as a `k`-algebra map for the base-ring algebra structure `Scheme.stalkBaseAlgebra` of the
stalk of `Spec R` over `Spec k`. -/
def toStalkAlgHom (x : Spec R) : R →ₐ[k] (Spec R).presheaf.stalk x where
  __ := (StructureSheaf.toStalk R x).hom
  commutes' c := by
    -- `Scheme.fromSpecStalk_comp_over` identifies the stalk's algebra map `k → 𝒪_{Spec R, x}`
    -- with the ring map underlying `Spec 𝒪_{Spec R, x} ⟶ Spec R ⟶ Spec k`, which by
    -- `Spec.fromSpecStalk_eq'` and `specOverSpec_over` is `toStalk R x` composed with
    -- `algebraMap k R`.
    have h := Scheme.fromSpecStalk_comp_over k (Spec R) x
    rw [Spec.fromSpecStalk_eq', specOverSpec_over] at h
    exact congr($(Spec.map_injective ((Spec.map_comp _ _).trans h)) c)

/-- The `k`-algebra map `toStalkAlgHom k R x` is `StructureSheaf.toStalk R x`. -/
@[simp]
lemma coe_toStalkAlgHom (x : Spec R) :
    ⇑(toStalkAlgHom k R x) = StructureSheaf.toStalk R x :=
  (rfl)

/-- The stalk of `Spec R` at `x` as an `R`-algebra, through `Spec R` lying over itself, has algebra
map `StructureSheaf.toStalk R x`. -/
lemma algebraMap_stalk_Spec_apply (x : Spec R) (r : R) :
    algebraMap R ((Spec R).presheaf.stalk x) r = StructureSheaf.toStalk R x r := by
  rw [← coe_toStalkAlgHom R R x, ← (toStalkAlgHom R R x).commutes, Algebra.algebraMap_self_apply]

/-- The `k`-algebra structure of the stalk of `Spec A` at `x` factors through `A`. -/
instance isScalarTower_stalk_Spec (A : Type u) [CommRing A] [Algebra k A] (x : Spec (.of A)) :
    IsScalarTower k A ((Spec (.of A)).presheaf.stalk x) :=
  .of_algebraMap_eq fun c ↦ by
    rw [← (toStalkAlgHom k (.of A) x).commutes, coe_toStalkAlgHom]
    exact (algebraMap_stalk_Spec_apply (.of A) x _).symm

/-- The stalk of `Spec R` at `x` is the localization of `R` at the prime ideal of `x`, for the
`R`-algebra structure `Scheme.stalkBaseAlgebra` coming from `Spec R` lying over itself. -/
instance isLocalization_atPrime_stalk_Spec (x : Spec R) :
    haveI := x.isPrime
    IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal := by
  have h : Scheme.stalkBaseAlgebra R (Spec R) x = StructureSheaf.stalkAlgebra R x :=
    Algebra.algebra_ext _ _ (algebraMap_stalk_Spec_apply R x)
  rw [h]
  -- `(Spec R).presheaf` is the structure presheaf for which `stalkAlgebra` and `to_stalk` are
  -- stated, by definition; no lemma rewrites the stalks of one into those of the other.
  exact StructureSheaf.IsLocalization.to_stalk R x

/-- For a local `k`-algebra `R`, the map from `R` to the stalk of `Spec R` at its closed point is
bijective. -/
lemma toStalkAlgHom_closedPoint_bijective [IsLocalRing R] :
    Function.Bijective (toStalkAlgHom k R (IsLocalRing.closedPoint R)) := by
  have h := ConcreteCategory.bijective_of_isIso (stalkClosedPointIso R).inv
  rw [stalkClosedPointIso_inv] at h
  exact coe_toStalkAlgHom k R _ ▸ h

/-- For a local `k`-algebra `R`, the stalk of `Spec R` at its closed point is `R`, as a
`k`-algebra. This is Mathlib's `stalkClosedPointIso`, with its linearity over `k`. -/
def closedPointStalkAlgEquiv [IsLocalRing R] :
    (Spec R).presheaf.stalk (specClosedPoint R) ≃ₐ[k] R :=
  (AlgEquiv.ofBijective (toStalkAlgHom k R (specClosedPoint R))
    (toStalkAlgHom_closedPoint_bijective k R)).symm

/-- `closedPointStalkAlgEquiv` is inverse to taking the germ of an element of `R` at the closed
point. -/
@[simp]
lemma closedPointStalkAlgEquiv_symm_apply [IsLocalRing R] (r : R) :
    (closedPointStalkAlgEquiv k R).symm r =
      StructureSheaf.toStalk R (specClosedPoint R) r := by
  rw [closedPointStalkAlgEquiv, AlgEquiv.symm_symm, AlgEquiv.ofBijective_apply, coe_toStalkAlgHom]

/-- The ring homomorphism underlying `closedPointStalkAlgEquiv` is Mathlib's
`stalkClosedPointIso`. Not a simp lemma, because `closedPointStalkAlgEquiv_toStalk` evaluates
`closedPointStalkAlgEquiv` on germs. -/
lemma closedPointStalkAlgEquiv_apply [IsLocalRing R]
    (a : (Spec R).presheaf.stalk (specClosedPoint R)) :
    closedPointStalkAlgEquiv k R a = (stalkClosedPointIso R).hom a := by
  apply (closedPointStalkAlgEquiv k R).symm.injective
  rw [AlgEquiv.symm_apply_apply, closedPointStalkAlgEquiv_symm_apply, ← stalkClosedPointIso_inv]
  exact ((stalkClosedPointIso R).hom_inv_id_apply a).symm

/-- Pulling a germ back along a morphism `f : Spec R ⟶ X` and identifying the stalk at the closed
point with `R` is Mathlib's `Scheme.stalkClosedPointTo`. -/
@[simp]
lemma closedPointStalkAlgEquiv_stalkMap [IsLocalRing R] {X : Scheme.{u}} (f : Spec R ⟶ X)
    (a : X.presheaf.stalk (f (specClosedPoint R))) :
    closedPointStalkAlgEquiv k R (f.stalkMap (specClosedPoint R) a) =
      Scheme.stalkClosedPointTo f a := by
  rw [closedPointStalkAlgEquiv_apply, Scheme.stalkClosedPointTo, CommRingCat.comp_apply]

/-- `closedPointStalkAlgEquiv` takes the germ of an element of `R` at the closed point to the
element. -/
@[simp]
lemma closedPointStalkAlgEquiv_toStalk [IsLocalRing R] (r : R) :
    closedPointStalkAlgEquiv k R
      (StructureSheaf.toStalk R (specClosedPoint R) r) = r := by
  rw [← closedPointStalkAlgEquiv_symm_apply k R r, AlgEquiv.apply_symm_apply]

/-- For a domain `A` that is a `k`-algebra, the function field of `Spec A`, the stalk at the
generic point, is a `k`-algebra through `A`: the base-ring map is `k → A → K(Spec A)`. -/
instance isScalarTower_functionField_Spec (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] :
    IsScalarTower k A (Spec (.of A)).functionField := by
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_Spec_apply]
  exact StructureSheaf.algebraMap_germ_apply ⊤ (genericPoint (Spec (.of A))) trivial
    (algebraMap k A c)

end StructureSheaf

/-- For a `k`-algebra `A`, the image of `c : k` in the residue field of `Spec A` at `x` is the value
at `x` of the image of `c` in `A`. -/
theorem _root_.AlgebraicGeometry.Scheme.Spec.algebraMap_residueField_apply (k : Type u)
    [CommRing k] (A : CommRingCat.{u}) [Algebra k A] (x : Spec A) (c : k) :
    algebraMap k ((Spec A).residueField x) c =
      (Spec A).Γevaluation x ((Scheme.ΓSpecIso A).inv (algebraMap k A c)) := by
  rw [Scheme.algebraMap_residueField_apply, Scheme.Modules.baseRingToGlobalSections_Spec_apply]
  exact Scheme.Spec.evaluation_algebraMap ⊤ x trivial _

namespace Scheme

open IsLocalRing

variable {k R : Type u} [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] {x : X}

/-- Let `X` be a scheme over `Spec k` and `R` a local `k`-algebra. Every local homomorphism of
`k`-algebras `𝒪_{X,x} → R` is the pullback of germs along a morphism `Spec R ⟶ X` over `Spec k`
taking the closed point to `x`. This is the `k`-linear form of Mathlib's
`SpecToEquivOfLocalRing`. -/
theorem exists_stalkAlgHom_eq (φ : X.presheaf.stalk x →ₐ[k] R) [IsLocalHom φ] :
    ∃ (γ : Spec (.of R) ⟶ X) (_ : γ.IsOver (Spec (.of k))) (h : γ (specClosedPoint (.of R)) = x),
      (StructureSheaf.closedPointStalkAlgEquiv k (.of R)).toAlgHom.comp (γ.stalkAlgHom k h) =
        φ := by
  let f : X.presheaf.stalk x ⟶ .of R := CommRingCat.ofHom φ.toRingHom
  have hf : IsLocalHom f.hom := by
    rw [show f.hom = φ.toRingHom from CommRingCat.hom_ofHom _]
    exact ⟨fun a ha ↦ isUnit_of_map_unit φ a ha⟩
  let e := SpecToEquivOfLocalRing X (.of R)
  let γ : Spec (.of R) ⟶ X := e.symm ⟨x, f, hf⟩
  -- Pulling germs back along `γ` recovers `x` and `f`, by the inverse law of the correspondence.
  obtain ⟨hx, hγf⟩ := SpecToEquivOfLocalRing_eq_iff.mp (e.apply_symm_apply ⟨x, f, hf⟩)
  have hγ : γ.IsOver (Spec (.of k)) := ⟨by
    rw [show γ = Spec.map f ≫ X.fromSpecStalk x from SpecToEquivOfLocalRing_symm_apply ..,
      Category.assoc, Scheme.fromSpecStalk_comp_over, ← Spec.map_comp, specOverSpec_over]
    -- The composite of `CommRingCat.ofHom (algebraMap k _)` with `f` is, by definition, `ofHom` of
    -- the composite ring homomorphism. `CommRingCat.ofHom_comp` does not rewrite here, because the
    -- stalk is the carrier of a colimit in `CommRingCat` and not syntactically of the form `.of _`.
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) φ.comp_algebraMap⟩
  rw [SpecToEquivOfLocalRing_apply_fst] at hx
  rw [SpecToEquivOfLocalRing_apply_snd_coe] at hγf
  refine ⟨γ, hγ, hx, AlgHom.ext fun a ↦ ?_⟩
  have hf' : X.presheaf.stalkSpecializes (specializes_of_eq hx) ≫ Scheme.stalkClosedPointTo γ =
      f := by
    rw [← TopCat.Presheaf.stalkCongr_inv X.presheaf (.of_eq hx)]
    exact (Iso.inv_comp_eq _).mpr hγf
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, γ.stalkAlgHom_apply k hx,
    StructureSheaf.closedPointStalkAlgEquiv_stalkMap, ← CommRingCat.comp_apply, hf']
  -- `f` abbreviates `CommRingCat.ofHom φ`.
  exact congr($(CommRingCat.hom_ofHom φ.toRingHom) a)

end Scheme

end TauCeti.AlgebraicGeometry

end
