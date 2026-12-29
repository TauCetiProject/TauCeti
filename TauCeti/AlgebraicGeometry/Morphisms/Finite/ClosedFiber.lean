/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# Finiteness on the closed fibre

For a proper morphism whose source is universally closed over a local ring, finiteness
can be checked after restriction to the closed fibre of the target.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]

/-- If the restriction of a proper morphism to the closed fibre over
a local ring is finite and the source is universally closed, the morphism is finite. -/
theorem isFinite_of_isFinite_pullback_closedFiber (f : X ⟶ Y) (g : Y ⟶ Spec (.of R))
    [IsProper f] [UniversallyClosed (f ≫ g)]
    (h : IsFinite (pullback.snd f (g.fiberι (IsLocalRing.closedPoint R)))) : IsFinite f := by
  have : LocallyQuasiFinite f := f.quasiFiniteLocus_eq_top_iff.mp <|
    (f ≫ g).eq_top_of_closedFiber_subset f.quasiFiniteLocus fun x hx ↦ by
      have hy : g (f x) = IsLocalRing.closedPoint R :=
        (Scheme.Hom.comp_apply f g x).symm.trans hx
      have hf := f.fiberToSpecResidueField_mem_of_pullback_fiberι (P := @IsFinite) g (f x)
        (hy ▸ h)
      exact f.quasiFiniteAt_of_isFinite_fiberToSpecResidueField (x := x)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end AlgebraicGeometry.Scheme.Hom
