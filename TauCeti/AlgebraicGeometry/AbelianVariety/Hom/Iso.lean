/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic

/-!
# Isomorphisms of abelian varieties

This file supplies the scheme-level interface to isomorphisms in the category of abelian
varieties. An isomorphism `e : A ≅ B` forgets first to an isomorphism of schemes over `Spec K`,
then to an isomorphism of the underlying schemes.

As a first geometric consequence, isomorphic abelian varieties have the same dimension. This is
the interface needed to compare constructions characterized by the Jacobian's universal property
and to state its base-change compatibility as an isomorphism of abelian varieties.

No external mathematics is vendored. The implementation reuses Mathlib's `Functor.mapIso`,
`Over.forget.mapIso`, and invariance of topological Krull dimension under homeomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

noncomputable section

/-- The isomorphism of schemes over `Spec K` underlying an isomorphism of abelian varieties. -/
def isoToOver {A B : AbelianVariety K} (e : A ≅ B) : A.toOver ≅ B.toOver :=
  Hom.toOverFunctor.mapIso e

/-- Lifting a group isomorphism over the base preserves its forward map over the base. -/
lemma toOverHom_isoMk_hom {A B : AbelianVariety K} (e : A.toOver ≅ B.toOver) [IsMonHom e.hom] :
    Hom.toOverHom (InducedCategory.isoMk (CommGrp.mkIso' e) : A ≅ B).hom = e.hom := by
  -- `InducedCategory.isoMk` takes the underlying group homomorphism, and `Hom.toOverFunctor`
  -- forgets the group structure. These projections reduce to the map of `CommGrp.mkIso'`.
  rfl

/-- The isomorphism of schemes underlying an isomorphism of abelian varieties. -/
def isoToScheme {A B : AbelianVariety K} (e : A ≅ B) : A.toScheme ≅ B.toScheme :=
  (Over.forget (Spec (.of K))).mapIso (isoToOver e)

/-- The forward map of the underlying `Over` isomorphism is the underlying homomorphism. -/
@[simp]
lemma isoToOver_hom {A B : AbelianVariety K} (e : A ≅ B) :
    (isoToOver e).hom = Hom.toOverHom e.hom := by
  simp [isoToOver]
  -- the residual goal is `Hom.toOverFunctor.map e.hom = Hom.toOverHom e.hom`: `toOverHom` is an
  -- `abbrev` for the functor's action ascribed to the `toOver` hom-type, and the two hom-types
  -- agree only by unfolding `toOverFunctor`.
  rfl

/-- The inverse map of the underlying `Over` isomorphism is the underlying homomorphism. -/
@[simp]
lemma isoToOver_inv {A B : AbelianVariety K} (e : A ≅ B) :
    (isoToOver e).inv = Hom.toOverHom e.inv := by
  simp [isoToOver]
  -- as in `isoToOver_hom`, closing the `toOverFunctor`/`toOverHom` hom-type gap.
  rfl

/-- The forward map of the underlying scheme isomorphism is the underlying scheme morphism. -/
@[simp]
lemma isoToScheme_hom {A B : AbelianVariety K} (e : A ≅ B) :
    (isoToScheme e).hom = Hom.toSchemeHom e.hom := by
  simp [isoToScheme]

/-- The inverse map of the underlying scheme isomorphism is the underlying scheme morphism. -/
@[simp]
lemma isoToScheme_inv {A B : AbelianVariety K} (e : A ≅ B) :
    (isoToScheme e).inv = Hom.toSchemeHom e.inv := by
  simp [isoToScheme]

/-- The underlying `Over` isomorphism of the identity isomorphism is the identity. -/
@[simp]
lemma isoToOver_refl (A : AbelianVariety K) :
    isoToOver (Iso.refl A) = Iso.refl A.toOver :=
  Hom.toOverFunctor.mapIso_refl A

/-- Forgetting an inverse isomorphism over the base commutes with taking inverses. -/
@[simp]
lemma isoToOver_symm {A B : AbelianVariety K} (e : A ≅ B) :
    isoToOver e.symm = (isoToOver e).symm := by
  apply Iso.ext
  simp

/-- Forgetting a composite isomorphism over the base commutes with composition. -/
@[simp]
lemma isoToOver_trans {A B C : AbelianVariety K} (e : A ≅ B) (f : B ≅ C) :
    isoToOver (e.trans f) = (isoToOver e).trans (isoToOver f) :=
  Hom.toOverFunctor.mapIso_trans e f

/-- The underlying scheme isomorphism of the identity isomorphism is the identity. -/
@[simp]
lemma isoToScheme_refl (A : AbelianVariety K) :
    isoToScheme (Iso.refl A) = Iso.refl A.toScheme := by
  apply Iso.ext
  exact Hom.toSchemeHom_id A

/-- Forgetting an inverse isomorphism of schemes commutes with taking inverses. -/
@[simp]
lemma isoToScheme_symm {A B : AbelianVariety K} (e : A ≅ B) :
    isoToScheme e.symm = (isoToScheme e).symm := by
  apply Iso.ext
  simp only [isoToScheme_hom, Iso.symm_hom, isoToScheme_inv]

/-- Forgetting a composite isomorphism of schemes commutes with composition. -/
@[simp]
lemma isoToScheme_trans {A B C : AbelianVariety K} (e : A ≅ B) (f : B ≅ C) :
    isoToScheme (e.trans f) = (isoToScheme e).trans (isoToScheme f) := by
  apply Iso.ext
  exact Hom.toSchemeHom_comp e.hom f.hom

/-- Isomorphic abelian varieties have equal topological Krull dimension. -/
lemma dim_eq_of_iso {A B : AbelianVariety K} (e : A ≅ B) :
    A.dim = B.dim :=
  (isoToScheme e).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq

/-- Forgetting an abelian variety to its underlying scheme over `Spec K` reflects isomorphisms:
`Hom.toOverFunctor` is the fully faithful inclusion into commutative group objects followed by
the forgetful functors of `CommGrp`, `Grp` and `Mon`, the last of which reflects isomorphisms. -/
instance : (Hom.toOverFunctor (K := K)).ReflectsIsomorphisms :=
  inferInstanceAs (inducedFunctor (fun A : AbelianVariety K ↦ CommGrp.mk A.toOver) ⋙
    CommGrp.forget₂Grp _ ⋙ Grp.forget₂Mon _ ⋙ Mon.forget _).ReflectsIsomorphisms

/-- The underlying scheme morphism of an isomorphism of abelian varieties is an isomorphism. -/
instance isIso_toSchemeHom {A B : AbelianVariety K} (f : A ⟶ B) [IsIso f] :
    IsIso (Hom.toSchemeHom f) :=
  -- `Hom.toSchemeHom f` is `(Hom.toOverHom f).left`, which `Over.forget_map` identifies (by `rfl`)
  -- with the image of `Hom.toOverFunctor.map f` under `Over.forget`.
  (Over.forget (Spec (.of K))).map_isIso (Hom.toOverFunctor.map f)

/-- A homomorphism of abelian varieties is an isomorphism if its underlying scheme map is one. -/
lemma isIso_of_isIso_toSchemeHom {A B : AbelianVariety K} (f : A ⟶ B)
    [IsIso (Hom.toSchemeHom f)] : IsIso f := by
  have : IsIso ((Over.forget (Spec (.of K))).map (Hom.toOverHom f)) := by
    rw [Over.forget_map]
    exact ‹IsIso (Hom.toSchemeHom f)›
  have : IsIso (Hom.toOverFunctor.map f) :=
    isIso_of_reflects_iso (Hom.toOverHom f) (Over.forget (Spec (.of K)))
  exact isIso_of_reflects_iso f Hom.toOverFunctor

/-- A homomorphism of abelian varieties is an isomorphism if and only if its underlying scheme
map is one. -/
lemma isIso_toSchemeHom_iff {A B : AbelianVariety K} (f : A ⟶ B) :
    IsIso (Hom.toSchemeHom f) ↔ IsIso f :=
  ⟨fun _ ↦ isIso_of_isIso_toSchemeHom f, fun _ ↦ inferInstance⟩

end

end AbelianVariety

end AlgebraicGeometry

end TauCeti
