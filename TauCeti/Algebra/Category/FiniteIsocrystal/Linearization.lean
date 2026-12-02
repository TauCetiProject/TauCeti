/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv

/-!
# Linearization of finite isocrystals

Over a field with an automorphism, linearizing the semilinear Frobenius embeds the category
of finite isocrystals fully faithfully into the category of linearized Frobenius modules.
Its essential image consists exactly of the objects with finite-dimensional carrier.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {K : Type u} [CommRing E] [Field K] [Algebra E K] (σ : K ≃ₐ[E] K)

/-- The linearized Frobenius module on the underlying space of a finite isocrystal. -/
@[expose] def toFrobeniusModule {σ : K ≃ₐ[E] K} (D : FiniteIsocrystal.{u} σ) :
    FrobeniusModuleCat (σ : K →+* K) :=
  FrobeniusModuleCat.ofFrobeniusEquiv (σ := σ.toRingEquiv) D.toModuleCat D.frobeniusEquiv

@[simp] theorem toFrobeniusModule_carrier {σ : K ≃ₐ[E] K} (D : FiniteIsocrystal.{u} σ) :
    D.toFrobeniusModule.carrier = D.toModuleCat := (rfl)

@[simp] theorem toFrobeniusModule_frobenius {σ : K ≃ₐ[E] K} (D : FiniteIsocrystal.{u} σ) :
    D.toFrobeniusModule.frobenius = D.frobenius :=
  (FrobeniusModuleCat.frobenius_ofFrobeniusEquiv (σ := σ.toRingEquiv) D.toModuleCat
    D.frobeniusEquiv).trans D.toLinearMap_frobeniusEquiv

/-- Linearize the semilinear Frobenius of a finite isocrystal, keeping the underlying
vector spaces and horizontal linear maps. -/
@[expose] def linearizationFunctor :
    FiniteIsocrystal.{u} σ ⥤ FrobeniusModuleCat (σ : K →+* K) where
  obj D := D.toFrobeniusModule
  map {D D'} f := FrobeniusModuleCat.homMkOfFrobenius (ModuleCat.ofHom f.hom) fun x ↦ by
    rw [toFrobeniusModule_frobenius, toFrobeniusModule_frobenius]
    exact f.hom_frobenius x
  map_id D := FrobeniusModuleCat.hom_ext
    ((FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _).trans
      (FrobeniusModuleCat.id_hom_f D.toFrobeniusModule).symm)
  map_comp f g := by
    apply FrobeniusModuleCat.hom_ext
    rw [FrobeniusModuleCat.comp_hom_f]
    -- The constructor keeps the carrier definitionally, so its projection lemma applies.
    erw [FrobeniusModuleCat.homMkOfFrobenius_hom_f, FrobeniusModuleCat.homMkOfFrobenius_hom_f,
      FrobeniusModuleCat.homMkOfFrobenius_hom_f]
    exact (forget₂ (FiniteIsocrystal σ) (ModuleCat K)).map_comp f g

@[simp] theorem linearizationFunctor_obj (D : FiniteIsocrystal.{u} σ) :
    (linearizationFunctor σ).obj D = D.toFrobeniusModule := (rfl)

@[simp] theorem linearizationFunctor_map_hom_f {D D' : FiniteIsocrystal.{u} σ} (f : D ⟶ D') :
    ((linearizationFunctor σ).map f).hom.f = ModuleCat.ofHom f.hom :=
  FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _

/-- Forgetting the linearization recovers the underlying vector space functor. -/
@[simp] theorem linearizationFunctor_comp_forget :
    linearizationFunctor σ ⋙ FrobeniusModuleCat.forget _ =
      forget₂ (FiniteIsocrystal.{u} σ) (ModuleCat K) := by
  refine CategoryTheory.Functor.ext (F := linearizationFunctor σ ⋙ FrobeniusModuleCat.forget _)
    (G := forget₂ _ _) (fun _ ↦ rfl) ?_
  intro D D' f
  simp only [Functor.comp_map,
    FrobeniusModuleCat.forget_map, linearizationFunctor_map_hom_f]
  rfl

/-- Linearization induces a bijection on horizontal maps with inverse given by the
underlying linear map. -/
def fullyFaithfulLinearizationFunctor : (linearizationFunctor σ).FullyFaithful where
  preimage {D D'} f := ofHom f.hom.f.hom fun x ↦ by
    rw [← D.toFrobeniusModule_frobenius, ← D'.toFrobeniusModule_frobenius]
    exact FrobeniusModuleCat.map_frobenius f x
  map_preimage _ := FrobeniusModuleCat.hom_ext (linearizationFunctor_map_hom_f _ _)
  preimage_map _ := hom_ext (congrArg ModuleCat.Hom.hom (linearizationFunctor_map_hom_f _ _))

instance : (linearizationFunctor σ).Full := (fullyFaithfulLinearizationFunctor σ).full
instance : (linearizationFunctor σ).Faithful := (fullyFaithfulLinearizationFunctor σ).faithful

/-- Finite-dimensionality is the only obstruction for a linearized Frobenius module over a
field with an automorphism to come from a finite isocrystal. -/
@[simp] theorem linearizationFunctor_essImage_iff (M : FrobeniusModuleCat (σ : K →+* K)) :
    (linearizationFunctor σ).essImage M ↔ FiniteDimensional K M.carrier := by
  constructor
  · rintro ⟨D, ⟨i⟩⟩
    let : Module.Finite K ((FrobeniusModuleCat.forget _).obj ((linearizationFunctor σ).obj D)) :=
      D.finite
    exact Module.Finite.equiv ((FrobeniusModuleCat.forget _).mapIso i).toLinearEquiv
  · intro h
    let D : FiniteIsocrystal σ :=
      ⟨M.carrier, M.frobenius, M.frobenius_bijective (σ := σ.toRingEquiv)⟩
    refine ⟨D, ⟨FrobeniusModuleCat.isoMkOfFrobenius (Iso.refl M.carrier) fun x ↦ ?_⟩⟩
    exact DFunLike.congr_fun D.toFrobeniusModule_frobenius x

end TauCeti.FiniteIsocrystal
