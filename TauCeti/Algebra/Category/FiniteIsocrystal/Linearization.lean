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

/-- The linearization of a finite isocrystal is a finite linearized Frobenius module. -/
theorem isFG_linearizationFunctor_obj (D : FiniteIsocrystal.{u} σ) :
    FrobeniusModuleCat.isFG (σ : K →+* K) ((linearizationFunctor σ).obj D) :=
  FrobeniusModuleCat.isFG_iff.mpr D.finite

/-- Linearization is an equivalence of finite isocrystals with finite linearized Frobenius
modules. Its inverse keeps the underlying vector space and the semilinear Frobenius. -/
-- The functors are exposed: the types of the lemmas on morphisms depend on their object maps.
@[expose] def linearizationEquivalence :
    FiniteIsocrystal.{u} σ ≌ (FrobeniusModuleCat.isFG (σ : K →+* K)).FullSubcategory where
  functor := (FrobeniusModuleCat.isFG (σ : K →+* K)).lift (linearizationFunctor σ)
    (isFG_linearizationFunctor_obj σ)
  inverse :=
    { obj M :=
        { toModuleCat := M.obj.carrier
          finite := FrobeniusModuleCat.isFG_iff.mp M.property
          frobenius := M.obj.frobenius
          frobenius_bijective := M.obj.frobenius_bijective (σ := σ.toRingEquiv) }
      map f := ofHom f.hom.hom.f.hom (FrobeniusModuleCat.map_frobenius f.hom) }
  unitIso := NatIso.ofComponents
    (fun D ↦ isoMk (LinearEquiv.refl K D) fun x ↦ by
      -- The inverse functor keeps the semilinear Frobenius by definition, so the Frobenius of the
      -- image of `D` is that of its linearization, and `LinearEquiv.refl` acts as the identity.
      exact (DFunLike.congr_fun D.toFrobeniusModuleCat_frobenius x).symm)
    fun f ↦ by
      -- Both composites have the underlying map `f.hom`, since the unit is the identity.
      refine hom_ext ((hom_comp _ _).trans (Eq.trans ?_ (hom_comp _ _).symm))
      exact ((congrArg (LinearMap.comp · f.hom) (isoMk_hom_hom _ _)).trans
        (congrArg ModuleCat.Hom.hom (linearizationFunctor_map_hom_f σ f)).symm).trans
          (congrArg (LinearMap.comp _) (isoMk_hom_hom _ _)).symm
  counitIso := NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _
      (FrobeniusModuleCat.isoMkOfFrobenius (Iso.refl M.obj.carrier) fun x ↦ by
        -- The inverse object has the Frobenius `M.obj.frobenius` by definition, and the identity
        -- isomorphism acts as the identity on both sides.
        exact DFunLike.congr_fun (toFrobeniusModuleCat_frobenius _) x))
    fun f ↦ by
      -- By `ObjectProperty.FullSubcategory.comp_hom`, which holds by `rfl`, `.hom` of a composite
      -- is the composite in `FrobeniusModuleCat`. The inverse functor sends `f` by definition to
      -- the morphism with underlying map `f.hom.hom.f`.
      exact ObjectProperty.hom_ext _ (FrobeniusModuleCat.isoMkOfFrobenius_hom_naturality
        _ _ _ _ _ _
        ((Category.comp_id _).trans ((linearizationFunctor_map_hom_f σ _).trans
          (Category.id_comp f.hom.hom.f).symm)))
  functor_unitIso_comp D := by
    -- The counit is the identity on carriers, so the composite has the underlying map of the unit.
    apply ObjectProperty.hom_ext
    apply FrobeniusModuleCat.hom_ext
    exact (FrobeniusModuleCat.comp_hom_f _ _).trans ((congrArg (_ ≫ ·)
      (FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f _ _)).trans ((Category.comp_id _).trans
        ((linearizationFunctor_map_hom_f σ _).trans
          (congrArg ModuleCat.ofHom (isoMk_hom_hom _ _)))))

/-- The equivalence sends a finite isocrystal to its linearization. -/
@[simp] theorem linearizationEquivalence_functor_obj_obj (D : FiniteIsocrystal.{u} σ) :
    ((linearizationEquivalence σ).functor.obj D).obj = D.toFrobeniusModuleCat := (rfl)

/-- On morphisms, the equivalence is the linearization functor. -/
@[simp] theorem linearizationEquivalence_functor_map_hom {D D' : FiniteIsocrystal.{u} σ}
    (f : D ⟶ D') : ((linearizationEquivalence σ).functor.map f).hom =
      (linearizationFunctor σ).map f := (rfl)

section Inverse

variable (M : (FrobeniusModuleCat.isFG (σ : K →+* K)).FullSubcategory)

/-- The inverse equivalence keeps the underlying vector space. -/
@[simp] theorem linearizationEquivalence_inverse_obj_toModuleCat :
    ((linearizationEquivalence σ).inverse.obj M).toModuleCat = M.obj.carrier := (rfl)

/-- The inverse equivalence keeps the semilinear Frobenius. -/
@[simp] theorem linearizationEquivalence_inverse_obj_frobenius :
    ((linearizationEquivalence σ).inverse.obj M).frobenius = M.obj.frobenius := (rfl)

/-- The inverse equivalence keeps the underlying linear map of a morphism. -/
@[simp] theorem linearizationEquivalence_inverse_map_hom
    {M N : (FrobeniusModuleCat.isFG (σ : K →+* K)).FullSubcategory} (f : M ⟶ N) :
    ((linearizationEquivalence σ).inverse.map f).hom = f.hom.hom.f.hom := (rfl)

/-- The unit of `linearizationEquivalence` is the identity on the underlying spaces. -/
@[simp] theorem linearizationEquivalence_unitIso_hom_app_hom (D : FiniteIsocrystal.{u} σ) :
    ((linearizationEquivalence σ).unitIso.hom.app D).hom = LinearMap.id :=
  isoMk_hom_hom _ _

/-- The inverse of the unit of `linearizationEquivalence` is the identity on the underlying
spaces. -/
@[simp] theorem linearizationEquivalence_unitIso_inv_app_hom (D : FiniteIsocrystal.{u} σ) :
    ((linearizationEquivalence σ).unitIso.inv.app D).hom = LinearMap.id :=
  isoMk_inv_hom _ _

/-- The counit of `linearizationEquivalence` is the identity on carriers. -/
@[simp] theorem linearizationEquivalence_counitIso_hom_app_hom_hom_f :
    ((linearizationEquivalence σ).counitIso.hom.app M).hom.hom.f = 𝟙 M.obj.carrier :=
  FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f _ _

/-- The inverse of the counit of `linearizationEquivalence` is the identity on carriers. -/
@[simp] theorem linearizationEquivalence_counitIso_inv_app_hom_hom_f :
    ((linearizationEquivalence σ).counitIso.inv.app M).hom.hom.f = 𝟙 M.obj.carrier :=
  FrobeniusModuleCat.isoMkOfFrobenius_inv_hom_f _ _

end Inverse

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
    let N : (FrobeniusModuleCat.isFG (σ : K →+* K)).FullSubcategory :=
      ⟨M, FrobeniusModuleCat.isFG_iff.mpr h⟩
    exact ⟨(linearizationEquivalence σ).inverse.obj N,
      ⟨(ObjectProperty.ι _).mapIso ((linearizationEquivalence σ).counitIso.app N)⟩⟩

end TauCeti.FiniteIsocrystal
