/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory

/-!
# Linearization of finite isocrystals

Over a field with an automorphism, linearizing the semilinear Frobenius embeds the category
of finite isocrystals fully faithfully into the category of linearized Frobenius modules.
Its essential image consists exactly of the objects with finite-dimensional carrier, so finite
isocrystals are equivalent to finite linearized Frobenius modules (`linearizationEquivalence`).
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {K : Type u} [CommRing E] [Field K] [Algebra E K] (σ : K ≃ₐ[E] K)

/-- The linearized Frobenius module on the underlying space of a finite isocrystal. -/
-- Expose the carrier identity used in the types of the Frobenius projection lemmas below.
@[expose] def toFrobeniusModuleCat {σ : K ≃ₐ[E] K} (D : FiniteIsocrystal.{u} σ) :
    FrobeniusModuleCat (σ : K →+* K) := by
  -- Supply the ring-equivalence instance explicitly: synthesis does not identify the two
  -- coercion paths from the algebra automorphism to a ring homomorphism.
  have := ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap
    (M := D.toModuleCat) (N := D.toModuleCat) σ.toRingEquiv D.frobeniusEquiv
  exact FrobeniusModuleCat.ofFrobenius (σ := σ.toRingEquiv) D.toModuleCat
    D.frobeniusEquiv.toLinearMap

@[simp] theorem toFrobeniusModuleCat_carrier {σ : K ≃ₐ[E] K} (D : FiniteIsocrystal.{u} σ) :
    D.toFrobeniusModuleCat.carrier = D.toModuleCat := (rfl)

@[simp] theorem toFrobeniusModuleCat_frobeniusEquiv {σ : K ≃ₐ[E] K} (D : FiniteIsocrystal.{u} σ) :
    D.toFrobeniusModuleCat.frobeniusEquiv (σ := σ.toRingEquiv) = D.frobeniusEquiv :=
  FrobeniusModuleCat.frobeniusEquiv_ofFrobenius (σ := σ.toRingEquiv) _ _

@[simp] theorem toFrobeniusModuleCat_frobenius {σ : K ≃ₐ[E] K} (D : FiniteIsocrystal.{u} σ) :
    D.toFrobeniusModuleCat.frobenius = D.frobenius := by
  simpa only [D.toFrobeniusModuleCat_frobeniusEquiv, D.toLinearMap_frobeniusEquiv,
    AlgEquiv.toRingEquiv_toRingHom] using
    (FrobeniusModuleCat.toLinearMap_frobeniusEquiv (σ := σ.toRingEquiv)
      D.toFrobeniusModuleCat).symm

/-- A horizontal map of finite isocrystals induces a map of their linearizations. -/
def toFrobeniusModuleCatMap {σ : K ≃ₐ[E] K} {D D' : FiniteIsocrystal.{u} σ} (f : D ⟶ D') :
    D.toFrobeniusModuleCat ⟶ D'.toFrobeniusModuleCat :=
  FrobeniusModuleCat.homMkOfFrobenius (ModuleCat.ofHom f.hom) fun x ↦ by
    rw [toFrobeniusModuleCat_frobenius, toFrobeniusModuleCat_frobenius]
    exact f.hom_frobenius x

@[simp] theorem toFrobeniusModuleCatMap_hom_f {σ : K ≃ₐ[E] K} {D D' : FiniteIsocrystal.{u} σ}
    (f : D ⟶ D') : (toFrobeniusModuleCatMap f).hom.f = ModuleCat.ofHom f.hom :=
  FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _

/-- Linearize the semilinear Frobenius of a finite isocrystal, keeping the underlying
vector spaces and horizontal linear maps. -/
-- Expose the object map so the public morphism projection lemmas need no carrier transports.
@[expose] def linearizationFunctor :
    FiniteIsocrystal.{u} σ ⥤ FrobeniusModuleCat (σ : K →+* K) where
  obj D := D.toFrobeniusModuleCat
  map f := toFrobeniusModuleCatMap f
  map_id D := FrobeniusModuleCat.hom_ext
    ((toFrobeniusModuleCatMap_hom_f (𝟙 D)).trans
      (FrobeniusModuleCat.id_hom_f D.toFrobeniusModuleCat).symm)
  map_comp f g := by
    apply FrobeniusModuleCat.hom_ext
    simp only [FrobeniusModuleCat.comp_hom_f, toFrobeniusModuleCatMap_hom_f]
    exact (forget₂ (FiniteIsocrystal σ) (ModuleCat K)).map_comp f g

@[simp] theorem linearizationFunctor_obj (D : FiniteIsocrystal.{u} σ) :
    (linearizationFunctor σ).obj D = D.toFrobeniusModuleCat := (rfl)

@[simp] theorem linearizationFunctor_map_hom_f {D D' : FiniteIsocrystal.{u} σ} (f : D ⟶ D') :
    ((linearizationFunctor σ).map f).hom.f = ModuleCat.ofHom f.hom :=
  toFrobeniusModuleCatMap_hom_f f

/-- Forgetting the linearization recovers the underlying vector space functor. -/
@[simp] theorem linearizationFunctor_comp_forget :
    linearizationFunctor σ ⋙ FrobeniusModuleCat.forget _ =
      forget₂ (FiniteIsocrystal.{u} σ) (ModuleCat K) := by
  refine CategoryTheory.Functor.ext (F := linearizationFunctor σ ⋙ FrobeniusModuleCat.forget _)
    (G := forget₂ _ _) (fun _ ↦ rfl) ?_
  intro D D' f
  simp only [Functor.comp_map,
    FrobeniusModuleCat.forget_map, linearizationFunctor_map_hom_f]
  -- The object maps agree definitionally, so the two transports are identities.
  exact ModuleCat.hom_ext (forget₂_map f).symm

/-- Linearization induces a bijection on horizontal maps with inverse given by the
underlying linear map. -/
def fullyFaithfulLinearizationFunctor : (linearizationFunctor σ).FullyFaithful where
  preimage {D D'} f := ofHom f.hom.f.hom fun x ↦ by
    rw [← D.toFrobeniusModuleCat_frobenius, ← D'.toFrobeniusModuleCat_frobenius]
    exact FrobeniusModuleCat.map_frobenius f x
  map_preimage _ := FrobeniusModuleCat.hom_ext (linearizationFunctor_map_hom_f _ _)
  preimage_map _ := hom_ext (congrArg ModuleCat.Hom.hom (linearizationFunctor_map_hom_f _ _))

@[simp] theorem fullyFaithfulLinearizationFunctor_preimage_hom {D D' : FiniteIsocrystal.{u} σ}
    (f : (linearizationFunctor σ).obj D ⟶ (linearizationFunctor σ).obj D') :
    ((fullyFaithfulLinearizationFunctor σ).preimage f).hom = f.hom.f.hom := (rfl)

instance : (linearizationFunctor σ).Full := (fullyFaithfulLinearizationFunctor σ).full
instance : (linearizationFunctor σ).Faithful := (fullyFaithfulLinearizationFunctor σ).faithful

/-- Finite-dimensionality is the only obstruction for a linearized Frobenius module over a
field with an automorphism to come from a finite isocrystal. -/
@[simp] theorem linearizationFunctor_essImage_iff (M : FrobeniusModuleCat (σ : K →+* K)) :
    (linearizationFunctor σ).essImage M ↔ FiniteDimensional K M.carrier := by
  constructor
  · rintro ⟨D, ⟨i⟩⟩
    -- Forgetting the linearization gives an isomorphism from the underlying space of D.
    have : Module.Finite K ((FrobeniusModuleCat.forget _).obj ((linearizationFunctor σ).obj D)) :=
      D.finite
    exact Module.Finite.equiv ((FrobeniusModuleCat.forget _).mapIso i).toLinearEquiv
  · intro h
    let D : FiniteIsocrystal σ :=
      ⟨M.carrier, M.frobenius, M.frobenius_bijective (σ := σ.toRingEquiv)⟩
    refine ⟨D, ⟨FrobeniusModuleCat.isoMkOfFrobenius (Iso.refl M.carrier) fun x ↦ ?_⟩⟩
    -- The local constructor D has Frobenius M.frobenius definitionally, and the identity
    -- carrier isomorphism acts as the identity on both sides of the intertwining equation.
    exact DFunLike.congr_fun D.toFrobeniusModuleCat_frobenius x

/-- The linearization of a finite isocrystal is a finite linearized Frobenius module. -/
theorem isFG_linearizationFunctor_obj (D : FiniteIsocrystal.{u} σ) :
    FrobeniusModuleCat.isFG (σ : K →+* K) ((linearizationFunctor σ).obj D) :=
  FrobeniusModuleCat.isFG_iff.mpr
    ((linearizationFunctor_essImage_iff σ _).mp ((linearizationFunctor σ).obj_mem_essImage D))

/-- Linearization is an equivalence of finite isocrystals with finite linearized Frobenius
modules. -/
-- The functor is exposed: the type of the lemma on morphisms depends on its object map.
@[expose] def linearizationEquivalence :
    FiniteIsocrystal.{u} σ ≌ (FrobeniusModuleCat.isFG (σ : K →+* K)).FullSubcategory :=
  let F := (FrobeniusModuleCat.isFG (σ : K →+* K)).lift (linearizationFunctor σ)
    (isFG_linearizationFunctor_obj σ)
  have : F.IsEquivalence := (ObjectProperty.isEquivalence_lift_iff _ _ _).mpr <| by
    rw [ObjectProperty.isoClosure_eq_self]
    ext M
    rw [linearizationFunctor_essImage_iff, FrobeniusModuleCat.isFG_iff]
  F.asEquivalence

@[simp] theorem linearizationEquivalence_functor_obj_obj (D : FiniteIsocrystal.{u} σ) :
    ((linearizationEquivalence σ).functor.obj D).obj = D.toFrobeniusModuleCat := (rfl)

@[simp] theorem linearizationEquivalence_functor_map_hom {D D' : FiniteIsocrystal.{u} σ}
    (f : D ⟶ D') : ((linearizationEquivalence σ).functor.map f).hom =
      (linearizationFunctor σ).map f := (rfl)

end TauCeti.FiniteIsocrystal
