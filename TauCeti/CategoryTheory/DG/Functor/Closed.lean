/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Functor.Category

/-!
# Closed morphisms of DG functors

A closed degree-zero DG natural transformation gives a morphism in the ordinary category
underlying the DG category of functors. This functor lets an isomorphism of DG functors
act on enriched Hom complexes.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.DGFunctor

universe v u

variable (R : Type v) [CommRing R] (C : Type v) (D : Type u)
  [DGCategory R C] [DGCategory R D]

/-- Regard a DG natural transformation as a closed morphism in the DG category of
functors. This functor is the identity on objects. -/
-- The object projection must reduce in degreewise computations on Hom complexes.
@[expose]
def toDGClosed : DGFunctor R C D ⥤
    ForgetEnrichment (CochainComplex (ModuleCat.{v} R) ℤ) (DGFunctor R C D) where
  obj M := ForgetEnrichment.of _ M
  map α := dgClosedHomOf R (homEquivDGCycles R _ _ α).val (homEquivDGCycles R _ _ α).property
  map_id M := by
    apply dgClosedHom_injective R
    rw [dgClosedHom_dgClosedHomOf, dgClosedHom_id]
    exact homEquivDGCycles_id (F := M) R
  map_comp α β := by
    apply dgClosedHom_injective R
    rw [dgClosedHom_dgClosedHomOf, dgClosedHom_comp, dgClosedHom_dgClosedHomOf,
      dgClosedHom_dgClosedHomOf]
    exact homEquivDGCycles_comp R α β

variable {C D}

/-- The closed category has the same DG functors as objects. -/
@[simp]
theorem toDGClosed_obj (M : DGFunctor R C D) :
    (toDGClosed R C D).obj M = ForgetEnrichment.of _ M :=
  (rfl)

/-- The closed morphism induced by a natural transformation is its image in the
degree-zero cycles of the Hom complex. -/
@[simp]
theorem dgClosedHom_toDGClosed_map {M N : DGFunctor R C D} (α : M ⟶ N) :
    dgClosedHom R ((toDGClosed R C D).map α) = (homEquivDGCycles R M N α).val :=
  dgClosedHom_dgClosedHomOf R _ _

end TauCeti.DGFunctor
