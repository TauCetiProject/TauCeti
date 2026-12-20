/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-!
# Formal smoothness of stalk quotients for smooth closed subschemes

For a smooth closed subscheme over an affine base, the quotient
of the ambient stalk at each point of the subscheme by the defining ideal is formally smooth.
-/

public section

open CategoryTheory Opposite TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- The quotient identification respects the scalar action from the base scheme. -/
@[simp]
theorem stalkQuotientStalkIdealEquiv_algebraMap (I : X.IdealSheafData)
    [I.subscheme.Over (Spec (.of k))] [I.subschemeι.IsOver (Spec (.of k))]
    (y : I.subscheme) (a : k) :
    I.stalkQuotientStalkIdealEquiv y
      (algebraMap k (X.presheaf.stalk (I.subschemeι y) ⧸ I.stalkIdeal (I.subschemeι y)) a) =
      algebraMap k (I.subscheme.presheaf.stalk y) a := by
  rw [IsScalarTower.algebraMap_apply k (X.presheaf.stalk (I.subschemeι y)),
    Ideal.Quotient.algebraMap_eq, I.stalkQuotientStalkIdealEquiv_mk]
  exact Scheme.Hom.stalkMap_algebraMap k I.subschemeι y a

/-- At a point of a smooth closed subscheme, the ambient stalk quotient is formally smooth. -/
theorem formallySmooth_stalkQuotient_of_smooth_subscheme
    {I : X.IdealSheafData} [Smooth (I.subschemeι ≫ X ↘ Spec (.of k))]
    {x : X} (hxI : x ∈ I.support) :
    Algebra.FormallySmooth k (X.presheaf.stalk x ⧸ I.stalkIdeal x) := by
  let : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
  -- The local Over instance uses the composite of the inclusion and the structure map.
  have : Smooth (I.subscheme ↘ Spec (.of k)) := ‹Smooth (I.subschemeι ≫ X ↘ Spec (.of k))›
  obtain ⟨y, rfl⟩ : x ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  have := formallySmooth_stalk_of_smooth (k := k) y
  let : I.subschemeι.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact .of_equiv (AlgEquiv.ofCommutes (I.stalkQuotientStalkIdealEquiv y)
    (I.stalkQuotientStalkIdealEquiv_algebraMap y)).symm

end AlgebraicGeometry.Scheme.IdealSheafData
