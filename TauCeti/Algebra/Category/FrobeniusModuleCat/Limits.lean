/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers

/-!
# Limits and colimits of linearized Frobenius modules

Extension of scalars preserves colimits. Hence a colimit of the underlying modules carries an
invertible linearization, induced by the linearizations on the diagram. The same construction
works for each limit preserved by extension of scalars. In both cases the universal maps are
horizontal, so the forgetful functor creates the corresponding (co)limits. In particular this
computes cokernels on underlying modules, and kernels as well when scalar extension is exact.
Since coequalizers exist for every scalar endomorphism, the category is idempotent complete.

The construction uses Mathlib's isomorphisms of (co)limit points induced by a natural isomorphism
of diagrams, as in the construction of (co)limits in the Drinfeld centre in
`TauCeti.CategoryTheory.Monoidal.Center.Limits`.
-/

public section

universe w v u

namespace TauCeti.FrobeniusModuleCat

open CategoryTheory Limits

variable {S : Type u} [CommRing S] {σ : S →+* S}
variable {J : Type w} [Category.{v} J] {K : J ⥤ FrobeniusModuleCat σ}

variable (σ) in
/-- The linearization is natural in the horizontal maps of Frobenius modules. -/
noncomputable def linearizationNatIso : forget σ ⋙ ModuleCat.extendScalars σ ≅ forget σ :=
  NatIso.ofComponents (fun M ↦ M.linearization) (fun f ↦ map_hom_f_comp_linearization_hom f)

@[simp] theorem linearizationNatIso_hom_app (M : FrobeniusModuleCat σ) :
    (linearizationNatIso σ).hom.app M = M.linearization.hom := (rfl)

@[simp] theorem linearizationNatIso_inv_app (M : FrobeniusModuleCat σ) :
    (linearizationNatIso σ).inv.app M = M.linearization.inv := (rfl)

/-- A cone of Frobenius modules is limiting if its underlying cone of modules is limiting. -/
instance forgetReflectsLimit : ReflectsLimit K (forget σ) where
  reflects {c} hc := by
    refine ⟨IsLimit.ofFaithful (forget σ) hc (fun s ↦ homMk (hc.lift ((forget σ).mapCone s)) ?_)
      (fun _ ↦ homMk_hom_f _ _)⟩
    let l : s.pt.carrier ⟶ c.pt.carrier := hc.lift ((forget σ).mapCone s)
    have fac (j : J) : l ≫ (c.π.app j).hom.f = (s.π.app j).hom.f := hc.fac _ j
    apply hc.hom_ext
    intro j
    calc
      ((ModuleCat.extendScalars σ).map l ≫ c.pt.linearization.hom) ≫ (c.π.app j).hom.f =
          (ModuleCat.extendScalars σ).map (s.π.app j).hom.f ≫ (K.obj j).linearization.hom := by
        rw [Category.assoc, ← map_hom_f_comp_linearization_hom, ← Functor.map_comp_assoc, fac]
      _ = (s.pt.linearization.hom ≫ l) ≫ (c.π.app j).hom.f := by
        rw [Category.assoc, fac]
        exact map_hom_f_comp_linearization_hom (s.π.app j)

/-- The forgetful functor detects colimit cocones of Frobenius modules. -/
instance forgetReflectsColimit : ReflectsColimit K (forget σ) where
  reflects {c} hc := by
    refine ⟨IsColimit.ofFaithful (forget σ) hc (fun s ↦ homMk (hc.desc ((forget σ).mapCocone s)) ?_)
      (fun _ ↦ homMk_hom_f _ _)⟩
    let d : c.pt.carrier ⟶ s.pt.carrier := hc.desc ((forget σ).mapCocone s)
    have fac (j : J) : (c.ι.app j).hom.f ≫ d = (s.ι.app j).hom.f := hc.fac _ j
    apply (isColimitOfPreserves (ModuleCat.extendScalars σ) hc).hom_ext
    intro j
    calc
      (ModuleCat.extendScalars σ).map (c.ι.app j).hom.f ≫
          (ModuleCat.extendScalars σ).map d ≫ s.pt.linearization.hom =
          (ModuleCat.extendScalars σ).map (s.ι.app j).hom.f ≫ s.pt.linearization.hom := by
        rw [← Functor.map_comp_assoc, fac]
      _ = (ModuleCat.extendScalars σ).map (c.ι.app j).hom.f ≫ c.pt.linearization.hom ≫ d := by
        have h := map_hom_f_comp_linearization_hom_assoc (c.ι.app j) d
        simp only [Functor.const_obj_obj] at h
        rw [h, fac]
        exact map_hom_f_comp_linearization_hom (s.ι.app j)

/-- Forgetting the linearization creates any limit preserved by the scalar extension. -/
noncomputable instance forgetCreatesLimit
    [PreservesLimit (K ⋙ forget σ) (ModuleCat.extendScalars σ)] : CreatesLimit K (forget σ) where
  lifts c hc := by
    let F := ModuleCat.extendScalars σ
    let hF := isLimitOfPreserves F hc
    let a := Functor.isoWhiskerLeft K (linearizationNatIso σ)
    let M : FrobeniusModuleCat σ := ⟨c.pt, hF.conePointsIsoOfNatIso hc a⟩
    have he (j : J) : M.linearization.hom ≫ c.π.app j =
        F.map (c.π.app j) ≫ (K.obj j).linearization.hom :=
      (hF.conePointsIsoOfNatIso_hom_comp hc a j).trans
        (congrArg (F.map (c.π.app j) ≫ ·) (linearizationNatIso_hom_app (K.obj j)))
    let leg (j : J) : M ⟶ K.obj j := homMk (c.π.app j) (he j).symm
    have hleg (j : J) : (leg j).hom.f = c.π.app j := homMk_hom_f _ _
    let t : Cone K := {
      pt := M
      π.app := leg
      π.naturality _ _ f := by
        apply hom_ext
        simp only [Functor.const_obj_map, comp_hom_f, hleg]
        exact (c.w f).symm }
    exact ⟨t, Cone.ext (Iso.refl _) (fun j ↦ (hleg j).trans (Category.id_comp _).symm)⟩

/-- Forgetting the linearization creates colimits for every ring endomorphism. -/
noncomputable instance forgetCreatesColimit : CreatesColimit K (forget σ) where
  lifts c hc := by
    let F := ModuleCat.extendScalars σ
    let hF := isColimitOfPreserves F hc
    let a := Functor.isoWhiskerLeft K (linearizationNatIso σ)
    let M : FrobeniusModuleCat σ := ⟨c.pt, hF.coconePointsIsoOfNatIso hc a⟩
    have he (j : J) : F.map (c.ι.app j) ≫ M.linearization.hom =
        (K.obj j).linearization.hom ≫ c.ι.app j :=
      (hF.comp_coconePointsIsoOfNatIso_hom hc a j).trans
        (congrArg (· ≫ c.ι.app j) (linearizationNatIso_hom_app (K.obj j)))
    let leg (j : J) : K.obj j ⟶ M := homMk (c.ι.app j) (he j)
    have hleg (j : J) : (leg j).hom.f = c.ι.app j := homMk_hom_f _ _
    let t : Cocone K := {
      pt := M
      ι.app := leg
      ι.naturality _ _ f := by
        apply hom_ext
        simp only [Functor.const_obj_map, comp_hom_f, hleg]
        exact c.w f }
    exact ⟨t, Cocone.ext (Iso.refl _) (fun j ↦ (Category.comp_id _).trans (hleg j))⟩

noncomputable instance [PreservesLimitsOfShape J (ModuleCat.extendScalars.{u, u, u} σ)] :
    CreatesLimitsOfShape J (forget σ) where

noncomputable instance [PreservesLimitsOfSize.{v, w} (ModuleCat.extendScalars.{u, u, u} σ)] :
    CreatesLimitsOfSize.{v, w} (forget σ) where

noncomputable instance : CreatesColimitsOfSize.{v, w} (forget σ) where
  CreatesColimitsOfShape := {}

instance [HasLimitsOfShape J (ModuleCat.{u} S)]
    [PreservesLimitsOfShape J (ModuleCat.extendScalars.{u, u, u} σ)] :
    HasLimitsOfShape J (FrobeniusModuleCat σ) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget σ)

instance [HasColimitsOfShape J (ModuleCat.{u} S)] : HasColimitsOfShape J (FrobeniusModuleCat σ) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget σ)

instance [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)] :
    HasFiniteLimits (FrobeniusModuleCat σ) := ⟨fun _ _ _ ↦ inferInstance⟩

instance [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} σ)] :
    PreservesFiniteLimits (forget σ) := ⟨fun _ _ _ ↦ inferInstance⟩

instance [HasLimitsOfSize.{v, w} (ModuleCat.{u} S)]
    [PreservesLimitsOfSize.{v, w} (ModuleCat.extendScalars.{u, u, u} σ)] :
    HasLimitsOfSize.{v, w} (FrobeniusModuleCat σ) :=
  hasLimits_of_hasLimits_createsLimits (forget σ)

instance [HasColimitsOfSize.{v, w} (ModuleCat.{u} S)] :
    HasColimitsOfSize.{v, w} (FrobeniusModuleCat σ) :=
  hasColimits_of_hasColimits_createsColimits (forget σ)

/-- Idempotent endomorphisms of linearized Frobenius modules split, for every scalar endomorphism:
the image of `p` is the coequalizer of `p` and the identity. -/
instance : IsIdempotentComplete (FrobeniusModuleCat σ) :=
  Idempotents.isIdempotentComplete_iff_opposite.mp <|
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mpr
      fun _ _ _ ↦ inferInstance

end TauCeti.FrobeniusModuleCat
