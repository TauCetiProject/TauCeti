/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.InvariantDifferential.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Power.Sections
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell.ChangeOfBase

/-!
# Pullback of invariant differentials along arrows of `Ell/R`

Let `X = (E/S)` be an object of the category `Ell/B` of elliptic curves over `B`-schemes, with line
bundle of invariant differentials `ω_{E/S}` on `S`. An arrow `f : (E'/S') ⟶ (E/S)` of `Ell/B` is a
cartesian square, so it identifies `f^* ω_{E/S}` with `ω_{E'/S'}`
(`EllObj.Hom.pullbackDifferentialLineIso`). Therefore global sections of the tensor powers pull back
along `f`:
`Γ(S, ω_{E/S}^{⊗k}) ⟶ Γ(S', ω_{E'/S'}^{⊗k})` (`EllObj.Hom.pullbackDifferentialPower`).

For `B = Spec R` these spaces of sections are `R`-modules and pullback is `R`-linear. It is
functorial in `f`, semilinear over the pullback of functions on the bases, and carries the power
`η^k` of an invariant differential `η` to the power of its pullback. An elliptic curve over an
`R'`-scheme has the same differentials when the base is regarded as an `R`-scheme along `R ⟶ R'`
(`EllObj.mapDifferentialPowerSections`).

These are the maps in the definition of a modular form of weight `k` as a rule assigning to an
elliptic curve with level structure a section of `ω^{⊗k}`, compatible with base change.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllObj.differentialPower X k`: the line bundle `ω_{E/S}^{⊗k}`, as a
  sheaf of modules on `S`.
* `TauCeti.AlgebraicGeometry.EllObj.Hom.pullbackDifferentialLineIso f`: the isomorphism
  `f^* ω_{E/S} ≅ ω_{E'/S'}` of line bundles.
* `TauCeti.AlgebraicGeometry.EllObj.Hom.pullbackDifferential f` and
  `TauCeti.AlgebraicGeometry.EllObj.Hom.pullbackDifferentialPower f k`: pullback of global sections
  of `ω` and of `ω^{⊗k}`.
* `TauCeti.AlgebraicGeometry.EllObj.mapDifferentialPowerSections φ X k`: the sections of `ω^{⊗k}`
  under restriction of scalars along `φ : R →+* R'`.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.Hom.pullbackDifferentialPower_id` and
  `TauCeti.AlgebraicGeometry.EllObj.Hom.pullbackDifferentialPower_comp`: functoriality.
* `TauCeti.AlgebraicGeometry.EllObj.Hom.pullbackDifferentialPower_tensorPowSection`: the pullback of
  `η^k` is the `k`-th power of the pullback of `η`.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, Modular Functions of One
  Variable III, Lecture Notes in Mathematics 350, 1973, §1.1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2 and Chapter 4.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllObj

noncomputable section

section Base

variable {B : Scheme.{u}}

/-- The `k`-th tensor power `ω_{E/S}^{⊗k}` of the line bundle of invariant differentials of an
object `(E/S)` of `Ell/B`, as a sheaf of modules on `S`. -/
abbrev differentialPower (X : EllObj B) (k : ℕ) : X.base.Modules :=
  TauCeti.tensorPow X.curve.invariantDifferentialLine.obj k

namespace Hom

variable {X Y Z : EllObj B}

/-- An arrow `f : (E'/S') ⟶ (E/S)` of `Ell/B` identifies the pullback of the line bundle of
invariant differentials of `E/S` with that of `E'/S'`. On underlying modules this is the base change
isomorphism `EllipticCurveGeom.invariantDifferentialLineBaseChangeIso` of its cartesian square. -/
def pullbackDifferentialLineIso (f : X ⟶ Y) :
    (InvertibleSheaf.pullback f.base).obj Y.curve.invariantDifferentialLine ≅
      X.curve.invariantDifferentialLine :=
  ObjectProperty.isoMk _
    (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso f.isPullback f.zero_total)

/-- The morphism of modules underlying `pullbackDifferentialLineIso` is the base change
isomorphism. -/
@[simp]
theorem pullbackDifferentialLineIso_hom_hom (f : X ⟶ Y) :
    (pullbackDifferentialLineIso f).hom.hom =
      (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso f.isPullback f.zero_total).hom :=
  (rfl)

/-- The identity arrow gives the canonical isomorphism `(𝟙 S)^* ω_{E/S} ≅ ω_{E/S}`. -/
@[simp]
theorem pullbackDifferentialLineIso_id (X : EllObj B) :
    pullbackDifferentialLineIso (𝟙 X) =
      (InvertibleSheaf.pullbackId X.base).app X.curve.invariantDifferentialLine := by
  ext1
  apply ObjectProperty.hom_ext
  -- the morphisms of bases and of total spaces of `𝟙 X` are identities by definition
  refine (congrArg Iso.hom
    (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso_id X.curve)).trans ?_
  -- the transport in `InvertibleSheaf.pullbackId` is along an equality that holds by definition
  exact ((InvertibleSheaf.pullbackId_hom_app_hom _ _).trans (Category.id_comp _)).symm

/-- A composite arrow gives the composite
`(f ≫ g)^* ω_{E/S} ≅ f^* g^* ω_{E/S} ≅ f^* ω_{E'/S'} ≅ ω_{E''/S''}`. -/
theorem pullbackDifferentialLineIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackDifferentialLineIso (f ≫ g) =
      ((InvertibleSheaf.pullbackComp f.base g.base).app Z.curve.invariantDifferentialLine).symm ≪≫
        (InvertibleSheaf.pullback f.base).mapIso (pullbackDifferentialLineIso g) ≪≫
          pullbackDifferentialLineIso f := by
  ext1
  apply ObjectProperty.hom_ext
  -- the morphisms of bases and of total spaces of `f ≫ g` are the composites by definition
  refine (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso_comp g.isPullback f.isPullback
    g.zero_total f.zero_total).symm.trans ?_
  -- composites and pullbacks of isomorphisms of line bundles are by definition those of the
  -- underlying morphisms of modules, so only the first factor has to be compared
  exact congrArg (· ≫ _) (InvertibleSheaf.pullbackComp_inv_app_hom _ _ _).symm

end Hom

end Base

namespace Hom

variable {R : Type u} [CommRing R] {X Y Z : EllObj (Spec (.of R))}

/-! ### Pullback of invariant differentials -/

/-- **Pullback of invariant differentials** along an arrow `f : (E'/S') ⟶ (E/S)` of `Ell/R`: the
`R`-linear map `Γ(S, ω_{E/S}) ⟶ Γ(S', ω_{E'/S'})`. -/
def pullbackDifferential (f : X ⟶ Y) :
    Γ(Y.curve.invariantDifferentialLine.obj, ⊤) →ₗ[R]
      Γ(X.curve.invariantDifferentialLine.obj, ⊤) :=
  (f.base.isSectionLift_of_iso (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso
    f.isPullback f.zero_total)).linearMap R

/-- The pullback of an invariant differential along `f` is its pullback as a section, transported by
the base change isomorphism `f^* ω_{E/S} ≅ ω_{E'/S'}`. -/
theorem pullbackDifferential_apply (f : X ⟶ Y)
    (η : Γ(Y.curve.invariantDifferentialLine.obj, ⊤)) :
    pullbackDifferential f η =
      (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso f.isPullback f.zero_total).hom.app ⊤
        (f.base.pullbackSectionsLE _ ⊤ ⊤ f.base.preimage_top.ge η) :=
  congrFun (Scheme.Hom.IsSectionLift.coe_linearMap _) η

/-- Pullback along the identity arrow is the identity. -/
@[simp]
theorem pullbackDifferential_id (X : EllObj (Spec (.of R))) :
    pullbackDifferential (𝟙 X) = LinearMap.id := by
  -- the morphism of bases of `𝟙 X` is `𝟙 X.base` by definition
  exact (congrArg (fun e ↦ (Scheme.Hom.isSectionLift_of_iso (𝟙 X.base) e).linearMap R)
    (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso_id X.curve)).trans
      (Scheme.Hom.linearMap_isSectionLift_of_iso_pullbackId R _)

/-- Pullback along a composite arrow is the composite of the pullbacks. -/
@[simp]
theorem pullbackDifferential_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackDifferential (f ≫ g) = pullbackDifferential f ∘ₗ pullbackDifferential g := by
  -- the morphism of bases of `f ≫ g` is `f.base ≫ g.base` by definition
  exact (congrArg (fun e ↦ (Scheme.Hom.isSectionLift_of_iso (f.base ≫ g.base) e).linearMap R)
    (Iso.ext (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso_comp
      g.isPullback f.isPullback g.zero_total f.zero_total).symm)).trans
      (Scheme.Hom.linearMap_isSectionLift_of_iso_comp R f.base g.base _ _)

/-- Pullback of invariant differentials is semilinear over the pullback of functions on the
bases. -/
@[simp]
theorem pullbackDifferential_smul (f : X ⟶ Y) (r : Γ(Y.base, ⊤))
    (η : Γ(Y.curve.invariantDifferentialLine.obj, ⊤)) :
    pullbackDifferential f (r • η) = f.base.appTop r • pullbackDifferential f η := by
  rw [pullbackDifferential, Scheme.Hom.IsSectionLift.coe_linearMap,
    (f.base.isSectionLift_of_iso (EllipticCurveGeom.invariantDifferentialLineBaseChangeIso
      f.isPullback f.zero_total)).map_smul]

/-- The nonvanishing locus of the pullback of an invariant differential is the preimage of its
nonvanishing locus. In particular a differential vanishing nowhere pulls back to one vanishing
nowhere. -/
@[simp]
theorem nonvanishingLocus_pullbackDifferential (f : X ⟶ Y)
    (η : Γ(Y.curve.invariantDifferentialLine.obj, ⊤)) :
    X.curve.invariantDifferentialLine.obj.nonvanishingLocus (pullbackDifferential f η) =
      f.base ⁻¹ᵁ Y.curve.invariantDifferentialLine.obj.nonvanishingLocus η := by
  rw [pullbackDifferential_apply]
  exact (f.base.isSectionLift_of_iso _).nonvanishingLocus_apply η

/-! ### Pullback of sections of the powers -/

/-- **Pullback of sections of `ω^{⊗k}`** along an arrow `f : (E'/S') ⟶ (E/S)` of `Ell/R`: the
`R`-linear map `Γ(S, ω_{E/S}^{⊗k}) ⟶ Γ(S', ω_{E'/S'}^{⊗k})`. -/
def pullbackDifferentialPower (f : X ⟶ Y) (k : ℕ) :
    Γ(Y.differentialPower k, ⊤) →ₗ[R] Γ(X.differentialPower k, ⊤) :=
  pullbackTensorPowSectionsOfIso R f.base (pullbackDifferentialLineIso f) k

/-- The pullback of a section of `ω_{E/S}^{⊗k}` along `f` is its pullback as a section, transported
by the `k`-th tensor power of `f^* ω_{E/S} ≅ ω_{E'/S'}`. -/
theorem pullbackDifferentialPower_apply (f : X ⟶ Y) {k : ℕ} (s : Γ(Y.differentialPower k, ⊤)) :
    pullbackDifferentialPower f k s =
      (pullbackTensorPowIsoOfIso f.base (pullbackDifferentialLineIso f) k).hom.app ⊤
        (f.base.pullbackSectionsLE _ ⊤ ⊤ f.base.preimage_top.ge s) :=
  pullbackTensorPowSectionsOfIso_apply R f.base _ s

/-- Pullback along the identity arrow is the identity. -/
@[simp]
theorem pullbackDifferentialPower_id (X : EllObj (Spec (.of R))) (k : ℕ) :
    pullbackDifferentialPower (𝟙 X) k = LinearMap.id := by
  rw [pullbackDifferentialPower, pullbackDifferentialLineIso_id]
  -- the morphism of bases of `𝟙 X` is `𝟙 X.base` by definition
  exact pullbackTensorPowSectionsOfIso_pullbackId R _ k

/-- Pullback along a composite arrow is the composite of the pullbacks. -/
@[simp]
theorem pullbackDifferentialPower_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) :
    pullbackDifferentialPower (f ≫ g) k =
      pullbackDifferentialPower f k ∘ₗ pullbackDifferentialPower g k := by
  rw [pullbackDifferentialPower, pullbackDifferentialLineIso_comp]
  -- the morphism of bases of `f ≫ g` is `f.base ≫ g.base` by definition
  exact pullbackTensorPowSectionsOfIso_comp R f.base g.base _ _ k

/-- The pullback of a section along a composite arrow is its iterated pullback. -/
theorem pullbackDifferentialPower_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) {k : ℕ}
    (s : Γ(Z.differentialPower k, ⊤)) :
    pullbackDifferentialPower (f ≫ g) k s =
      pullbackDifferentialPower f k (pullbackDifferentialPower g k s) := by
  rw [pullbackDifferentialPower_comp, LinearMap.comp_apply]

/-- Pullback of sections of `ω^{⊗k}` is semilinear over the pullback of functions on the bases. -/
@[simp]
theorem pullbackDifferentialPower_smul (f : X ⟶ Y) {k : ℕ} (r : Γ(Y.base, ⊤))
    (s : Γ(Y.differentialPower k, ⊤)) :
    pullbackDifferentialPower f k (r • s) = f.base.appTop r • pullbackDifferentialPower f k s :=
  pullbackTensorPowSectionsOfIso_smul R f.base _ r s

/-- **Pullback commutes with powers**: the pullback of `η^k` is the `k`-th power of the pullback of
the invariant differential `η`. -/
@[simp]
theorem pullbackDifferentialPower_tensorPowSection (f : X ⟶ Y)
    (η : Γ(Y.curve.invariantDifferentialLine.obj, ⊤)) (k : ℕ) :
    pullbackDifferentialPower f k (Scheme.Modules.tensorPowSection η k) =
      Scheme.Modules.tensorPowSection (pullbackDifferential f η) k := by
  rw [pullbackDifferential_apply, ← pullbackDifferentialLineIso_hom_hom]
  -- `pullbackDifferentialPower` is `pullbackTensorPowSectionsOfIso` for this isomorphism, by
  -- definition
  exact pullbackTensorPowSectionsOfIso_tensorPowSection R f.base (pullbackDifferentialLineIso f) η k

end Hom

/-! ### Restriction of scalars -/

section RestrictScalars

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')

/-- Let `φ : R →+* R'`, and let `X = (E/S)` be an elliptic curve over an `R'`-scheme `S`. Regarding
`S` as an `R`-scheme does not change the sections of `ω_{E/S}^{⊗k}`, and the action of `R` on them
is that of `R'` through `φ`. This is the identity map of these sections, as a map semilinear over
`φ`. -/
def mapDifferentialPowerSections (X : EllObj (Spec (.of R'))) (k : ℕ) :
    Γ(((map (Spec.map (CommRingCat.ofHom φ))).obj X).differentialPower k, ⊤) →ₛₗ[φ]
      Γ(X.differentialPower k, ⊤) where
  toFun s := s
  map_add' _ _ := rfl
  map_smul' r s :=
    -- the structure morphism of the base of the object on the left is by definition the one of `X`
    -- followed by `Spec φ`
    (Scheme.Hom.isSectionLift_id (X.differentialPower k)).map_base_smul_of_comp_eq
      (X := ((map (Spec.map (CommRingCat.ofHom φ))).obj X).base) (φ := φ) (Category.id_comp _) r s

/-- The map `mapDifferentialPowerSections φ X k` is the identity on sections. -/
theorem mapDifferentialPowerSections_apply (X : EllObj (Spec (.of R'))) {k : ℕ}
    (s : Γ(((map (Spec.map (CommRingCat.ofHom φ))).obj X).differentialPower k, ⊤)) :
    mapDifferentialPowerSections φ X k s = s :=
  (rfl)

/-- The map `mapDifferentialPowerSections φ X k` is bijective. -/
theorem bijective_mapDifferentialPowerSections (X : EllObj (Spec (.of R'))) (k : ℕ) :
    Function.Bijective (mapDifferentialPowerSections φ X k) :=
  -- the underlying function is the identity by definition
  Function.bijective_id

/-- Pullback of invariant differentials along an arrow of `Ell/R'` does not change when the arrow is
regarded as an arrow of `Ell/R`. -/
@[simp]
theorem pullbackDifferential_map_map {X Y : EllObj (Spec (.of R'))} (f : X ⟶ Y)
    (η : Γ(Y.curve.invariantDifferentialLine.obj, ⊤)) :
    ((map (Spec.map (CommRingCat.ofHom φ))).map f).pullbackDifferential η =
      f.pullbackDifferential η :=
  -- `EllObj.map` leaves the curves, the morphism of bases and the cartesian square of `f`
  -- unchanged by definition, so both sides are given by the same formula
  (Hom.pullbackDifferential_apply _ _).trans (Hom.pullbackDifferential_apply f _).symm

/-- Pullback of sections of `ω^{⊗k}` along an arrow of `Ell/R'` does not change when the arrow is
regarded as an arrow of `Ell/R`. -/
theorem mapDifferentialPowerSections_pullbackDifferentialPower {X Y : EllObj (Spec (.of R'))}
    (f : X ⟶ Y) {k : ℕ}
    (s : Γ(((map (Spec.map (CommRingCat.ofHom φ))).obj Y).differentialPower k, ⊤)) :
    mapDifferentialPowerSections φ X k
        (((map (Spec.map (CommRingCat.ofHom φ))).map f).pullbackDifferentialPower k s) =
      f.pullbackDifferentialPower k (mapDifferentialPowerSections φ Y k s) :=
  -- `EllObj.map` leaves the curves, the morphism of bases and the cartesian square of `f`
  -- unchanged by definition, and `mapDifferentialPowerSections` is the identity on sections, so
  -- both sides are given by the same formula
  (Hom.pullbackDifferentialPower_apply _ _).trans (Hom.pullbackDifferentialPower_apply f _).symm

end RestrictScalars

end

end TauCeti.AlgebraicGeometry.EllObj
