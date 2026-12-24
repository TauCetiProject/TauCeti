/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.Map
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.NatIso

/-!
# Hahn series functors

Coefficient maps act on Hahn series of additive groups and of commutative rings.
The two constructions agree after forgetting multiplication.
-/

public noncomputable section

open CategoryTheory

universe u v
namespace HahnSeries

variable (Γ : Type v) [PartialOrder Γ]

/-- The Hahn series functor on additive commutative groups. -/
@[expose] def addSeriesFunctor : AddCommGrpCat.{max u v} ⥤ AddCommGrpCat.{max u v} where
  obj A := AddCommGrpCat.of (HahnSeries Γ A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun s ↦ s.map f.hom
      map_zero' := HahnSeries.map_zero f.hom.toZeroHom
      map_add' _ _ := HahnSeries.map_add f.hom }
  map_id U := by
    apply AddCommGrpCat.ext
    intro s
    apply HahnSeries.ext
    funext i
    simp
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro s
    apply HahnSeries.ext
    funext i
    simp
    -- The composite applies the two bundled additive homomorphisms in succession.
    rfl

@[simp]
theorem addSeriesFunctor_map_coeff {A B : AddCommGrpCat.{max u v}} (f : A ⟶ B)
    (s : HahnSeries Γ A) (i : Γ) :
    ((addSeriesFunctor Γ).map f s).coeff i = f (s.coeff i) := by rfl

variable [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]

/-- The Hahn series functor on commutative rings. -/
@[expose] def ringSeriesFunctor : CommRingCat.{max u v} ⥤ CommRingCat.{max u v} where
  obj A := CommRingCat.of (HahnSeries Γ A)
  map f := CommRingCat.ofHom (HahnSeries.mapRingHom f.hom)
  map_id U := by
    apply CommRingCat.hom_ext
    exact HahnSeries.mapRingHom_id
  map_comp f g := by
    apply CommRingCat.hom_ext
    exact HahnSeries.mapRingHom_comp f.hom g.hom

@[simp]
theorem ringSeriesFunctor_map {A B : CommRingCat.{max u v}} (f : A ⟶ B) :
    (ringSeriesFunctor Γ).map f =
      CommRingCat.ofHom (HahnSeries.mapRingHom (Γ := Γ) f.hom) := by rfl

local notation "forgetRing" => (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

/-- Forgetting multiplication commutes with the Hahn series construction. -/
def seriesForgetIso :
    forgetRing ⋙ addSeriesFunctor.{u, v} Γ ≅ ringSeriesFunctor Γ ⋙ forgetRing :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    apply AddCommGrpCat.ext
    intro s
    apply HahnSeries.ext
    funext i
    -- The forgetful functors and the identity components leave functions unchanged.
    exact (HahnSeries.coeff_mapRingHom f.hom s i).symm)

@[simp]
theorem seriesForgetIso_hom_app (A : CommRingCat.{max u v}) :
    (seriesForgetIso Γ).hom.app A = 𝟙 (AddCommGrpCat.of (HahnSeries Γ A)) := by rfl

@[simp]
theorem seriesForgetIso_inv_app (A : CommRingCat.{max u v}) :
    (seriesForgetIso Γ).inv.app A = 𝟙 (AddCommGrpCat.of (HahnSeries Γ A)) := by rfl

end HahnSeries
