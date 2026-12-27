/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Sections and the image of a special fibre

In any pullback square defining a special fibre, its image is the preimage of the closed
point. In particular it contains the value of any section at the closed point.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti

/-- The projection is a left inverse to a section on underlying points. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.leftInverse_of_comp_eq_id
    {S X : Scheme.{u}} {s : S ⟶ X} {π : X ⟶ S} (hs : s ≫ π = 𝟙 S) :
    Function.LeftInverse π s := by
  intro x
  rw [← Scheme.Hom.comp_apply, hs]
  rfl

/-- The image of any cartesian presentation of the special fibre is the preimage
of the closed point of the base. -/
theorem range_fst_of_isPullback_residue {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{u}} {π : X ⟶ Spec (.of R)} {g : Y ⟶ X}
    {f : Y ⟶ Spec (.of (ResidueField R))}
    (H : IsPullback g f π (Spec.map (CommRingCat.ofHom (residue R)))) :
    Set.range g = π ⁻¹' {closedPoint R} :=
  (Scheme.Pullback.range_fst_of_isPullback H).trans
    ((Scheme.Pullback.range_fst π (Spec.map (CommRingCat.ofHom (residue R)))).symm.trans
      (range_specialFiberι R π))

end TauCeti
