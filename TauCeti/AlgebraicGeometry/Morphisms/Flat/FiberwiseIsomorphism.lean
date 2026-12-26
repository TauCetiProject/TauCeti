/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Fiber
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.ClosedFiber
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Recognizing isomorphisms in proper families

A proper finitely presented morphism from a flat family is an isomorphism if it is one
on every fibre (`isIso_of_isIso_pullback_fiberι`). Over a local ring, for proper families
with flat, finitely presented source, it suffices to check the closed fibre
(`isIso_of_isIso_pullback_closedFiber`). Neither criterion assumes flatness of the morphism.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S : Scheme.{u}}

private theorem finrank_eq_one_of_isIso_pullback_fiberι (f : X ⟶ Y) (g : Y ⟶ S)
    [Flat f] [IsFinite f] (y : Y) (h : IsIso (pullback.snd f (g.fiberι (g y)))) :
    f.finrank y = 1 := by
  have hr := f.finrank_pullback_snd (g.fiberι (g y)) (g.asFiber y)
  rw [fiberι_asFiber, finrank_eq_one_of_isIso] at hr
  exact hr.symm

/-- A proper morphism of finite presentation from a flat family is an isomorphism when its
restriction to every fibre of the target family is an isomorphism. -/
theorem isIso_of_isIso_pullback_fiberι (f : X ⟶ Y) (g : Y ⟶ S) [IsProper f]
    [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (h : ∀ s : S, IsIso (pullback.snd f (g.fiberι s))) : IsIso f := by
  have hf (y : Y) : IsIso (f.fiberToSpecResidueField y) :=
    fiberToSpecResidueField_mem_of_pullback_fiberι (MorphismProperty.isomorphisms _) f g y (h _)
  have : LocallyQuasiFinite f := locallyQuasiFinite_iff_isFinite_fiber.mpr fun y ↦ by
    have := hf y
    infer_instance
  have := IsFinite.of_isProper_of_locallyQuasiFinite f
  have := f.flat_of_flat_pullback_fiberι g fun s ↦ by have := h s; infer_instance
  apply f.isIso_iff_finrank_eq.mpr
  exact funext fun y ↦ finrank_eq_one_of_isIso_pullback_fiberι f g y (h _)

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- A morphism between proper families over a local ring with flat, finitely presented
source is an isomorphism if its restriction to the closed fibre is an isomorphism. -/
theorem isIso_of_isIso_pullback_closedFiber (f : X ⟶ Y) (g : Y ⟶ Spec (.of R))
    [IsProper (f ≫ g)] [IsProper g] [LocallyOfFinitePresentation (f ≫ g)] [Flat (f ≫ g)]
    (h : IsIso (pullback.snd f (g.fiberι (IsLocalRing.closedPoint R)))) : IsIso f := by
  have := IsProper.of_comp f g
  have := locallyOfFinitePresentation_of_comp f g
  have := f.isFinite_of_isFinite_pullback_closedFiber g inferInstance
  have := f.flat_of_flat_pullback_closedFiber g inferInstance
  let U : Y.Opens := ⟨{y | f.finrank y = 1}, f.isLocallyConstant_finrank.isOpen_fiber 1⟩
  have hmem (y : Y) : y ∈ U ↔ f.finrank y = 1 := Iff.rfl
  have hU : U = ⊤ := g.eq_top_of_closedFiber_subset U fun y hy ↦
    (hmem y).mpr (finrank_eq_one_of_isIso_pullback_fiberι f g y (hy ▸ h))
  exact f.isIso_iff_finrank_eq.mpr (funext fun y ↦ (hmem y).mp (hU ▸ Set.mem_univ y))

end AlgebraicGeometry.Scheme.Hom
