/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.OverPoints
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# Points of an affine scheme over an affine base

Let `f : X ⟶ Spec R` be a morphism from an affine scheme to the spectrum of a commutative ring. For
an `R`-algebra `C`, the morphisms `Spec C ⟶ X` over `Spec R` are the `R`-algebra homomorphisms
`Γ(X, ⊤) →ₐ[R] C`. This is Mathlib's `AlgebraicGeometry.Spec.homEquivAlgHom`, read through the
isomorphism `X ≅ Spec Γ(X, ⊤)` over `Spec R` (`Scheme.Hom.isoSpec_hom_comp_specAlgebraMap`). The
case `C = R` gives the points of `X` with values in `Spec R`, that is the
sections of `f`, as the characters `Γ(X, ⊤) →ₐ[R] R` of its coordinate ring.

Points over `Spec R` are written as morphisms `𝟙_ (Over (Spec R)) ⟶ Over.mk f` of the cartesian
monoidal category `Over (Spec R)`, as for the points of group schemes over `Spec R`; the tensor
unit is `Spec R` over itself (`AlgebraicGeometry.Scheme.Spec_asOver_self_eq_tensorUnit`).

For the object `Spec A` of `Over (Spec R)` that Mathlib's functor `algSpec` gives, the point of a
homomorphism `q : A →ₐ[R] R` is `AlgHom.toSection q`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.specPointsEquivAlgHom`: for affine `X` and an `R`-algebra `C`,
  the morphisms `Spec C ⟶ X` over `Spec R` are the `R`-algebra homomorphisms
  `Γ(X, ⊤) →ₐ[R] C`.
* `AlgebraicGeometry.Scheme.Hom.pointsEquivAlgHom`: for affine `X`, the points of `X` over
  `Spec R` are the characters of `Γ(X, ⊤)`.
* `AlgHom.toSection`: the section of `Spec A` over `Spec R` of an algebra homomorphism `A → R`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.specPointsEquivAlgHom_apply` and
  `AlgebraicGeometry.Scheme.Hom.pointsEquivAlgHom_apply`: the algebra homomorphism attached to a
  point pulls back functions along it.
* `AlgebraicGeometry.Scheme.Hom.specPointsEquivAlgHom_symm_apply_left` and
  `AlgebraicGeometry.Scheme.Hom.pointsEquivAlgHom_symm_apply_left`: the point attached to an
  algebra homomorphism `φ` is `Spec φ`.
* `AlgebraicGeometry.Scheme.Hom.specPointsEquivAlgHom_symm_comp_left`: naturality in `C`, the
  point attached to `g ∘ φ` is `Spec g` followed by the point attached to `φ`.
* `AlgHom.toSection_bijective`: each section of `Spec A` over `Spec R` comes from exactly one
  homomorphism `A → R`.
* `AlgHom.specMap_apply_inj`: a homomorphism from a `k`-algebra to the field `k` is determined by
  the point of the spectrum under it.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- **The points of an affine scheme over `Spec R` with values in an `R`-algebra.** Let
`f : X ⟶ Spec R` be a morphism from an affine scheme, and give `Γ(X, ⊤)` the `R`-algebra
structure of the map of global sections of `f` (the hypothesis `hf`). For an `R`-algebra `C`, the
morphisms `Spec C ⟶ X` over `Spec R` are the `R`-algebra homomorphisms `Γ(X, ⊤) →ₐ[R] C`. This is
`AlgebraicGeometry.Spec.homEquivAlgHom`, read through `X ≅ Spec Γ(X, ⊤)` and the points of
`Spec Γ(X, ⊤)` over `Spec R` (`TauCeti.SchemePointTopology.overHomEquiv`). -/
noncomputable def Scheme.Hom.specPointsEquivAlgHom (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (C : Type u) [CommRing C] [Algebra R C] :
    (Over.mk (Spec.algebraMap R C) ⟶ Over.mk f) ≃ (Γ(X, ⊤) →ₐ[R] C) :=
  -- `X ≅ Spec Γ(X, ⊤)` over `Spec R`, and a morphism into `Spec Γ(X, ⊤)` over `Spec R` is a
  -- morphism of schemes commuting with the structure morphisms
  (Over.isoMk (g := Over.mk (Spec.algebraMap R Γ(X, ⊤))) X.isoSpec
    (f.isoSpec_hom_comp_specAlgebraMap hf)).homToEquiv.trans <|
    (TauCeti.SchemePointTopology.overHomEquiv C (Over.mk (Spec.algebraMap R Γ(X, ⊤)))).trans
      Spec.homEquivAlgHom

/-- The point attached to an `R`-algebra homomorphism `φ : Γ(X, ⊤) →ₐ[R] C` is `Spec φ`, read
through `X ≅ Spec Γ(X, ⊤)`. -/
@[simp]
theorem Scheme.Hom.specPointsEquivAlgHom_symm_apply_left (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (C : Type u) [CommRing C] [Algebra R C] (φ : Γ(X, ⊤) →ₐ[R] C) :
    ((f.specPointsEquivAlgHom hf C).symm φ).left =
      Spec.map (CommRingCat.ofHom (φ : Γ(X, ⊤) →+* C)) ≫ X.isoSpec.inv := by
  rw [Scheme.Hom.specPointsEquivAlgHom, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Iso.homToEquiv_symm_apply, Over.comp_left,
    TauCeti.SchemePointTopology.overHomEquiv_symm_apply_left]
  -- the inverse of `Spec.homEquivAlgHom` is `Spec`, and `Over.isoMk` has underlying `X.isoSpec`
  rfl

/-- The algebra homomorphism attached to a point `x : Spec C ⟶ X` over `Spec R` pulls back
functions along `x`. -/
@[simp]
theorem Scheme.Hom.specPointsEquivAlgHom_apply (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (C : Type u) [CommRing C] [Algebra R C] (x : Over.mk (Spec.algebraMap R C) ⟶ Over.mk f)
    (c : Γ(X, ⊤)) :
    f.specPointsEquivAlgHom hf C x c = (Scheme.ΓSpecIso (.of C)).hom (x.left.appTop c) := by
  obtain ⟨φ, rfl⟩ := (f.specPointsEquivAlgHom hf C).symm.surjective x
  rw [Equiv.apply_symm_apply, specPointsEquivAlgHom_symm_apply_left, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, X.isoSpec_inv_appTop, ← CommRingCat.comp_apply,
    Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
  -- `CommRingCat.of Γ(X, ⊤)` is `Γ(X, ⊤)`, so the two isomorphisms cancel
  exact congrArg φ (Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(X, ⊤)) c).symm

/-- **Naturality in the test algebra.** For `g : C →ₐ[R] D`, the point attached to `g ∘ φ` is
`Spec g` followed by the point attached to `φ`. -/
theorem Scheme.Hom.specPointsEquivAlgHom_symm_comp_left (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    {C D : Type u} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (g : C →ₐ[R] D)
    (φ : Γ(X, ⊤) →ₐ[R] C) :
    ((f.specPointsEquivAlgHom hf D).symm (g.comp φ)).left =
      Spec.map (CommRingCat.ofHom (g : C →+* D)) ≫
        ((f.specPointsEquivAlgHom hf C).symm φ).left := by
  rw [specPointsEquivAlgHom_symm_apply_left, specPointsEquivAlgHom_symm_apply_left,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_toRingHom]

/-- **The points of an affine scheme over `Spec R` are the characters of its coordinate ring.**
Let `f : X ⟶ Spec R` be a morphism from an affine scheme, and give `Γ(X, ⊤)` the `R`-algebra
structure of the map of global sections of `f` (the hypothesis `hf`). A point `x` of `X` over
`Spec R`, that is a section of `f`, corresponds to the character of `Γ(X, ⊤)` given by pulling back
functions along `x`. This is the case `C = R` of `Scheme.Hom.specPointsEquivAlgHom`. -/
noncomputable def Scheme.Hom.pointsEquivAlgHom (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom) :
    (𝟙_ (Over (Spec (.of R))) ⟶ Over.mk f) ≃ (Γ(X, ⊤) →ₐ[R] R) :=
  -- `Scheme.Spec_asOver_self_eq_tensorUnit`, where `Spec R ↘ Spec R` is `Spec.algebraMap R R` by
  -- definition
  (Iso.homCongr (eqToIso ((Scheme.Spec_asOver_self_eq_tensorUnit R).symm.trans
    (rfl : _ = Over.mk (Spec.algebraMap R R)))) (Iso.refl _)).trans
      (f.specPointsEquivAlgHom hf R)

/-- The character attached to a point `x` of `X` over `Spec R` pulls back functions along `x`. -/
@[simp]
theorem Scheme.Hom.pointsEquivAlgHom_apply (f : X ⟶ Spec (.of R)) [IsAffine X] [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk f) (c : Γ(X, ⊤)) :
    f.pointsEquivAlgHom hf x c = (Scheme.ΓSpecIso (.of R)).hom (x.left.appTop c) := by
  rw [Scheme.Hom.pointsEquivAlgHom, Equiv.trans_apply, specPointsEquivAlgHom_apply,
    Iso.homCongr_apply, eqToIso.inv, Iso.refl_hom, Category.comp_id, Over.comp_left,
    Over.eqToHom_left, eqToHom_refl, Category.id_comp]

/-- The point attached to a character `φ` of `Γ(X, ⊤)` is `Spec φ`, read through
`X ≅ Spec Γ(X, ⊤)`. -/
@[simp]
theorem Scheme.Hom.pointsEquivAlgHom_symm_apply_left (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (φ : Γ(X, ⊤) →ₐ[R] R) :
    ((f.pointsEquivAlgHom hf).symm φ).left =
      Spec.map (CommRingCat.ofHom (φ : Γ(X, ⊤) →+* R)) ≫ X.isoSpec.inv := by
  rw [Scheme.Hom.pointsEquivAlgHom, Equiv.symm_trans_apply, Iso.homCongr_symm, Iso.homCongr_apply,
    Iso.symm_inv, eqToIso.hom, Iso.refl_symm, Iso.refl_hom, Category.comp_id, Over.comp_left,
    Over.eqToHom_left, eqToHom_refl, Category.id_comp, specPointsEquivAlgHom_symm_apply_left]

/-- The spectrum of `R` as an `R`-algebra is the unit of the schemes over `Spec R`. -/
instance isIso_toUnit_algSpec_self :
    IsIso (toUnit ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R)))) := by
  have : IsIso ((Over.forget _).map
      (toUnit ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))))) := by
    rw [Over.forget_map, Over.toUnit_left]
    exact Spec.isIso_map_algebraMap_self R
  exact isIso_of_reflects_iso _ (Over.forget _)

end AlgebraicGeometry

namespace AlgHom

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

section Section

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The section of `Spec A` over `Spec R` that a homomorphism `A → R` of algebras gives. -/
noncomputable def toSection (q : A →ₐ[R] R) :
    𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) :=
  inv (toUnit ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R)))) ≫
    (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op

/-- The section of `q` is the spectrum of `q`, up to the isomorphism of `Spec R` with the unit. -/
@[reassoc (attr := simp)]
theorem toUnit_comp_toSection (q : A →ₐ[R] R) :
    toUnit ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ q.toSection =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op := by
  rw [toSection, IsIso.hom_inv_id_assoc]

/-- The morphism of schemes under the section of `q` is the spectrum of `q`. -/
@[simp]
theorem toSection_left (q : A →ₐ[R] R) :
    q.toSection.left = Spec.map (CommRingCat.ofHom (q : A →+* R)) := by
  have h := congrArg Over.Hom.left q.toUnit_comp_toSection
  rw [Over.comp_left, algSpec_map_left_ofAlgHom, Over.toUnit_left] at h
  -- The structure morphism of `Spec R` over itself is `Spec.map` of `algebraMap R R`, which is the
  -- identity by definition.
  have h₁ : ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))).hom = 𝟙 _ :=
    Spec.map_id (CommRingCat.of R)
  rw [h₁] at h
  exact (Category.id_comp _).symm.trans h

/-- Each section of `Spec A` over `Spec R` is the section of exactly one homomorphism `A → R`. -/
theorem toSection_bijective :
    Function.Bijective (toSection : (A →ₐ[R] R) → (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)))) := by
  refine ⟨fun q r h ↦ ?_, fun x ↦ ?_⟩
  · apply (algSpecHomEquivAlgHom (R := CommRingCat.of R) (CommAlgCat.of R A)
      (CommAlgCat.of R R)).symm.injective
    rw [algSpecHomEquivAlgHom_symm_apply, algSpecHomEquivAlgHom_symm_apply]
    exact q.toUnit_comp_toSection.symm.trans ((congrArg _ h).trans r.toUnit_comp_toSection)
  · exact ⟨_, (cancel_epi (toUnit _)).1 <| (toUnit_comp_toSection _).trans <|
      algSpec_map_algSpecHomEquivAlgHom (R := CommRingCat.of R) (A := CommAlgCat.of R A)
        (B := CommAlgCat.of R R) (toUnit _ ≫ x)⟩

/-- The section of a composite `A → B → R` is the image of the section of `B → R`. -/
theorem toSection_comp (q : B →ₐ[R] R) (f : A →ₐ[R] B) :
    (q.comp f).toSection =
      q.toSection ≫ (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op := by
  rw [toSection, toSection, Category.assoc, ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]

end Section

/-- Two homomorphisms from a `k`-algebra `B` to the field `k` are equal exactly when the points of
`Spec B` under them are equal. -/
@[simp]
theorem specMap_apply_inj {k B : Type u} [Field k] [CommRing B] [Algebra k B] {f g : B →ₐ[k] k}
    (a : Spec (CommRingCat.of k)) :
    Spec.map (CommRingCat.ofHom (f : B →+* k)) a = Spec.map (CommRingCat.ofHom (g : B →+* k)) a ↔
      f = g := by
  have key (f : B →ₐ[k] k) : (Spec.map (CommRingCat.ofHom (f : B →+* k)) a).asIdeal =
      RingHom.ker (f : B →+* k) := by
    have : a.asIdeal.IsPrime := PrimeSpectrum.isPrime a
    have ha : a.asIdeal = ⊥ := Ideal.eq_bot_of_prime (K := k) a.asIdeal
    -- The points of `Spec` are the points of the prime spectrum, and `Spec.map` is
    -- `PrimeSpectrum.comap` by definition (`Spec.map_apply`).
    exact (PrimeSpectrum.comap_asIdeal (f : B →+* k) a).trans
      ((congrArg (Ideal.comap (f : B →+* k)) ha).trans (RingHom.ker_eq_comap_bot _).symm)
  refine ⟨fun h ↦ ker_injective_of_surjective Function.surjective_id ?_, fun h ↦ by rw [h]⟩
  exact (key f).symm.trans ((congrArg PrimeSpectrum.asIdeal h).trans (key g))

end AlgHom
