/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Points of an affine scheme over an affine base

Let `f : X ⟶ Spec R` be a morphism from an affine scheme to the spectrum of a commutative ring. For
an `R`-algebra `C`, the morphisms `Spec C ⟶ X` over `Spec R` are the `R`-algebra homomorphisms
`Γ(X, ⊤) →ₐ[R] C`. This is `TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom` (the
`OverClass` form of Mathlib's `AlgebraicGeometry.Spec.homEquivAlgHom`), read through
`X ≅ Spec Γ(X, ⊤)`. The case `C = R` gives the points of `X` with values in `Spec R`, that is the
sections of `f`, as the characters `Γ(X, ⊤) →ₐ[R] R` of its coordinate ring.

Points over `Spec R` are written as morphisms `𝟙_ (Over (Spec R)) ⟶ Over.mk f` of the cartesian
monoidal category `Over (Spec R)`, as for the points of group schemes over `Spec R`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.specPointsEquivAlgHom`: for affine `X` and an `R`-algebra `C`,
  the morphisms `Spec C ⟶ X` over `Spec R` are the `R`-algebra homomorphisms
  `Γ(X, ⊤) →ₐ[R] C`.
* `AlgebraicGeometry.Scheme.Hom.pointsEquivAlgHom`: for affine `X`, the points of `X` over
  `Spec R` are the characters of `Γ(X, ⊤)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.specPointsEquivAlgHom_apply` and
  `AlgebraicGeometry.Scheme.Hom.pointsEquivAlgHom_apply`: the algebra homomorphism attached to a
  point pulls back functions along it.
* `AlgebraicGeometry.Scheme.Hom.specPointsEquivAlgHom_symm_apply_left` and
  `AlgebraicGeometry.Scheme.Hom.pointsEquivAlgHom_symm_apply_left`: the point attached to an
  algebra homomorphism `φ` is `Spec φ`.
* `AlgebraicGeometry.Scheme.Hom.specPointsEquivAlgHom_symm_comp_left`: naturality in `C`, the
  point attached to `g ∘ φ` is `Spec g` followed by the point attached to `φ`.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- A morphism `f : X ⟶ Spec R` from an affine scheme is the spectrum of its map of global
sections, read through `X ≅ Spec Γ(X, ⊤)`, for the `R`-algebra structure of that map. -/
theorem Scheme.Hom.isoSpec_hom_comp_specAlgebraMap (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom) :
    X.isoSpec.hom ≫ Spec.algebraMap R Γ(X, ⊤) = f := by
  rw [Spec.algebraMap, hf, CommRingCat.ofHom_hom, Spec.map_comp, Scheme.isoSpec_hom,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- **The points of an affine scheme over `Spec R` with values in an `R`-algebra.** Let
`f : X ⟶ Spec R` be a morphism from an affine scheme, and give `Γ(X, ⊤)` the `R`-algebra
structure of the map of global sections of `f` (the hypothesis `hf`). For an `R`-algebra `C`, the
morphisms `Spec C ⟶ X` over `Spec R` are the `R`-algebra homomorphisms `Γ(X, ⊤) →ₐ[R] C`. This is
`TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom`, read through `X ≅ Spec Γ(X, ⊤)`. -/
noncomputable def Scheme.Hom.specPointsEquivAlgHom (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (C : Type u) [CommRing C] [Algebra R C] :
    (Over.mk (Spec.algebraMap R C) ⟶ Over.mk f) ≃ (Γ(X, ⊤) →ₐ[R] C) :=
  -- a morphism over `Spec R` is turned by `X ≅ Spec Γ(X, ⊤)` into a morphism
  -- `Spec C ⟶ Spec Γ(X, ⊤)` over `Spec R`, since `f` is `X.isoSpec.hom ≫ Spec.algebraMap R Γ(X, ⊤)`
  ({ toFun x := ⟨x.left ≫ X.isoSpec.hom, by
       rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over, Category.assoc]
       exact (congrArg (x.left ≫ ·) (f.isoSpec_hom_comp_specAlgebraMap hf)).trans (Over.w x)⟩
     invFun g := Over.homMk (g.val ≫ X.isoSpec.inv) (by
       have := g.property
       rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over] at this
       simpa [← f.isoSpec_hom_comp_specAlgebraMap hf] using this)
     left_inv x := by ext1; simp
     right_inv g := by ext1; simp } :
    (Over.mk (Spec.algebraMap R C) ⟶ Over.mk f) ≃ {g : Spec (.of C) ⟶ Spec Γ(X, ⊤) //
      g.IsOver (Spec (.of R))}).trans TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom

/-- The algebra homomorphism attached to a point `x : Spec C ⟶ X` over `Spec R` pulls back
functions along `x`. -/
@[simp]
theorem Scheme.Hom.specPointsEquivAlgHom_apply (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (C : Type u) [CommRing C] [Algebra R C] (x : Over.mk (Spec.algebraMap R C) ⟶ Over.mk f)
    (c : Γ(X, ⊤)) :
    f.specPointsEquivAlgHom hf C x c = (Scheme.ΓSpecIso (.of C)).hom (x.left.appTop c) := by
  -- the homomorphism is the ring map `φ` with `Spec φ = x.left ≫ X.isoSpec.hom`
  have h : x.left = Spec.map (Spec.preimage (x.left ≫ X.isoSpec.hom)) ≫ X.isoSpec.inv := by simp
  have h2 : x.left.appTop ≫ (Scheme.ΓSpecIso (.of C)).hom =
      Spec.preimage (x.left ≫ X.isoSpec.hom) := by
    conv_lhs => rw [h]
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, X.isoSpec_inv_appTop]
    exact Iso.inv_hom_id_assoc _ _
  have h3 : CommRingCat.ofHom (f.specPointsEquivAlgHom hf C x : Γ(X, ⊤) →+* C) =
      Spec.preimage (x.left ≫ X.isoSpec.hom) := by
    rw [← Spec.preimage_map (CommRingCat.ofHom _), Scheme.Hom.specPointsEquivAlgHom,
      Equiv.trans_apply, TauCeti.AlgebraicGeometry.spec_map_specOverHomEquivAlgHom,
      Equiv.coe_fn_mk]
  rw [← h2] at h3
  exact congr(CommRingCat.Hom.hom $h3 c)

/-- The point attached to an `R`-algebra homomorphism `φ : Γ(X, ⊤) →ₐ[R] C` is `Spec φ`, read
through `X ≅ Spec Γ(X, ⊤)`. -/
@[simp]
theorem Scheme.Hom.specPointsEquivAlgHom_symm_apply_left (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (C : Type u) [CommRing C] [Algebra R C] (φ : Γ(X, ⊤) →ₐ[R] C) :
    ((f.specPointsEquivAlgHom hf C).symm φ).left =
      Spec.map (CommRingCat.ofHom (φ : Γ(X, ⊤) →+* C)) ≫ X.isoSpec.inv := by
  rw [Scheme.Hom.specPointsEquivAlgHom, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
  -- `(Over.homMk g _).left` is `g` by definition (`Over.homMk_left`, which `rw` does not match
  -- here because the target `Over.mk f` is not syntactically `Over.mk (Over.mk f).hom`)
  exact congr($(TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply φ) ≫
    X.isoSpec.inv)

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

/-- The points over `Spec R` are the morphisms from `Spec R` with the identity structure
morphism, since `Spec.algebraMap R R` is the identity. -/
noncomputable def unitIsoOverMkSpecAlgebraMap :
    𝟙_ (Over (Spec (.of R))) ≅ Over.mk (Spec.algebraMap R R) :=
  Over.isoMk (Iso.refl _) (by simp [Spec.algebraMap])

/-- **The points of an affine scheme over `Spec R` are the characters of its coordinate ring.**
Let `f : X ⟶ Spec R` be a morphism from an affine scheme, and give `Γ(X, ⊤)` the `R`-algebra
structure of the map of global sections of `f` (the hypothesis `hf`). A point `x` of `X` over
`Spec R`, that is a section of `f`, corresponds to the character of `Γ(X, ⊤)` given by pulling back
functions along `x`. This is the case `C = R` of `Scheme.Hom.specPointsEquivAlgHom`. -/
noncomputable def Scheme.Hom.pointsEquivAlgHom (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom) :
    (𝟙_ (Over (Spec (.of R))) ⟶ Over.mk f) ≃ (Γ(X, ⊤) →ₐ[R] R) :=
  (Iso.homCongr unitIsoOverMkSpecAlgebraMap (Iso.refl _)).trans (f.specPointsEquivAlgHom hf R)

/-- The character attached to a point `x` of `X` over `Spec R` pulls back functions along `x`. -/
@[simp]
theorem Scheme.Hom.pointsEquivAlgHom_apply (f : X ⟶ Spec (.of R)) [IsAffine X] [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (x : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk f) (c : Γ(X, ⊤)) :
    f.pointsEquivAlgHom hf x c = (Scheme.ΓSpecIso (.of R)).hom (x.left.appTop c) := by
  rw [Scheme.Hom.pointsEquivAlgHom, Equiv.trans_apply, specPointsEquivAlgHom_apply]
  simp [unitIsoOverMkSpecAlgebraMap]

/-- The point attached to a character `φ` of `Γ(X, ⊤)` is `Spec φ`, read through
`X ≅ Spec Γ(X, ⊤)`. -/
@[simp]
theorem Scheme.Hom.pointsEquivAlgHom_symm_apply_left (f : X ⟶ Spec (.of R)) [IsAffine X]
    [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom)
    (φ : Γ(X, ⊤) →ₐ[R] R) :
    ((f.pointsEquivAlgHom hf).symm φ).left =
      Spec.map (CommRingCat.ofHom (φ : Γ(X, ⊤) →+* R)) ≫ X.isoSpec.inv := by
  rw [Scheme.Hom.pointsEquivAlgHom, Equiv.symm_trans_apply, Iso.homCongr_symm, Iso.homCongr_apply]
  simp [unitIsoOverMkSpecAlgebraMap]

end AlgebraicGeometry
