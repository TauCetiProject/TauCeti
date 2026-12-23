/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Finite flat coverings of affine schemes

A finite family of affine scheme morphisms belongs to the flat precoverage exactly when the
product of the corresponding ring maps is faithfully flat.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

universe u

/-- The product of a finite family of ring maps is faithfully flat exactly when the corresponding
family of affine scheme morphisms is flat and jointly surjective. -/
theorem faithfullyFlat_pi_iff_mem_flat_precoverage {ι : Type*} [_root_.Finite ι]
    {A : CommRingCat.{u}} {B : ι → CommRingCat.{u}} (f : ∀ i, A ⟶ B i) :
    (RingHom.pi fun i ↦ (f i).hom).FaithfullyFlat ↔
      Presieve.ofArrows (fun i ↦ Spec (B i)) (fun i ↦ Spec.map (f i)) ∈
        Scheme.precoverage @Flat (Spec A) := by
  refine (faithfullyFlat_pi_iff _).trans ?_
  refine Iff.trans ?_ (Scheme.ofArrows_mem_precoverage_iff (@Flat.{u})
    (f := fun i ↦ Spec.map (f i))).symm
  simp only [Set.mem_range, Spec.map_apply]
  exact and_comm.trans (and_congr Iff.rfl (forall_congr' fun i ↦
    (HasRingHomProperty.Spec_iff (P := @Flat.{u}) (φ := f i)).symm))

end TauCeti
