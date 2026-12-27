/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Pullback

/-!
# Comparisons of rigidifications on two axes

A family trivialized along intersecting axes has compatible pullback comparisons.
The formulas here transport them through commuting diagrams, including when the two axes
are interchanged. They apply to arbitrary rigidified line bundles.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Transport a trivialization of the second axis through a map of the two-axis diagrams. -/
def transportNormalization {W A B Y W' A' B' Y' : Scheme.{u}}
    {s : A ⟶ Y} {t : B ⟶ Y} {u₁ : W ⟶ A} {v : W ⟶ B}
    {s' : A' ⟶ Y'} {t' : B' ⟶ Y'} {u₁' : W' ⟶ A'} {v' : W' ⟶ B'}
    {a : Y' ⟶ Y} {b : A' ⟶ A} {c : B' ⟶ B} {r : W' ⟶ W}
    (w : v ≫ t = u₁ ≫ s) (w' : v' ≫ t' = u₁' ≫ s')
    (hs : s' ≫ a = b ≫ s) (ht : t' ≫ a = c ≫ t)
    (hu : u₁' ≫ b = r ≫ u₁) (hv : v' ≫ c = r ≫ v)
    (L : RigidifiedLineBundle s) (i : RigidifiedIso (L.pullback w) (.trivial v)) :
    RigidifiedIso ((L.pullback hs).pullback w') (.trivial v') :=
  (comparePullbackRoutes w' hs hv w ht hu L).trans
    ((i.pullback hv).trans (RigidifiedIso.pullbackTrivial hv))

/-- On the underlying bundle, transport is the pullback of the given trivialization. -/
@[simp]
theorem transportNormalization_iso {W A B Y W' A' B' Y' : Scheme.{u}}
    {s : A ⟶ Y} {t : B ⟶ Y} {u₁ : W ⟶ A} {v : W ⟶ B}
    {s' : A' ⟶ Y'} {t' : B' ⟶ Y'} {u₁' : W' ⟶ A'} {v' : W' ⟶ B'}
    {a : Y' ⟶ Y} {b : A' ⟶ A} {c : B' ⟶ B} {r : W' ⟶ W}
    (w : v ≫ t = u₁ ≫ s) (w' : v' ≫ t' = u₁' ≫ s')
    (hs : s' ≫ a = b ≫ s) (ht : t' ≫ a = c ≫ t)
    (hu : u₁' ≫ b = r ≫ u₁) (hv : v' ≫ c = r ≫ v)
    (L : RigidifiedLineBundle s) (i : RigidifiedIso (L.pullback w) (.trivial v)) :
    (transportNormalization w w' hs ht hu hv L i).iso =
      RigidifiedLineBundle.pullbackRigidification ht L.lineBundle.obj i.iso := by
  ext1
  simp only [transportNormalization, RigidifiedIso.trans_iso, comparePullbackRoutes_iso,
    RigidifiedIso.pullback_iso, RigidifiedIso.pullbackTrivial_iso]
  exact (RigidifiedLineBundle.pullbackRigidification_hom_eq_pullbackCompIsoOfCommSq
    ht L.lineBundle.obj i.iso).symm

/-- Interchange the axes, using the original rigidification on the new second axis. -/
def flipAxisNormalization {W A B Y : Scheme.{u}}
    {s : A ⟶ Y} {t : B ⟶ Y} {u : W ⟶ A} {v : W ⟶ B} (w : v ≫ t = u ≫ s)
    (L : RigidifiedLineBundle s) (i : RigidifiedIso (L.pullback w) (.trivial v)) :
    RigidifiedIso ((RigidifiedLineBundle.mk L.lineBundle i.iso).pullback w.symm) (.trivial u) := by
  refine ⟨L.rigidification, ?_⟩
  let α : (Scheme.Modules.pullback t).obj L.lineBundle.obj ≅ 𝟙_ B.Modules := i.iso
  have hi := i.comm
  -- Compare the two restrictions using the same unit and square comparisons.
  change (Scheme.Modules.pullback v).map α.hom ≫ (pullbackObjUnitIso v).hom =
    (RigidifiedLineBundle.pullbackRigidification w L.lineBundle.obj L.rigidification).hom at hi
  -- The goal is the same compatibility equation for the flipped square.
  change (Scheme.Modules.pullback u).map L.rigidification.hom ≫ (pullbackObjUnitIso u).hom =
    (RigidifiedLineBundle.pullbackRigidification w.symm L.lineBundle.obj α).hom
  rw [RigidifiedLineBundle.pullbackRigidification_hom_eq_pullbackCompIsoOfCommSq] at hi ⊢
  rw [← pullbackCompIsoOfCommSq_inv_app_eq_flip (CommSq.mk w), hi, ← Category.assoc]
  simp

/-- The underlying trivialization after switching axes is the original rigidification. -/
@[simp]
theorem flipAxisNormalization_iso {W A B Y : Scheme.{u}}
    {s : A ⟶ Y} {t : B ⟶ Y} {u : W ⟶ A} {v : W ⟶ B} (w : v ≫ t = u ≫ s)
    (L : RigidifiedLineBundle s) (i : RigidifiedIso (L.pullback w) (.trivial v)) :
    (flipAxisNormalization w L i).iso = L.rigidification := (rfl)

end

end TauCeti.AlgebraicGeometry
