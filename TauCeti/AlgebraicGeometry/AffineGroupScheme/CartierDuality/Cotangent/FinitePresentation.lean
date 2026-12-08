/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent
public import TauCeti.RingTheory.Kaehler.Section
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Finite presentation of conormal modules of finite locally free groups

The conormal functor on finite locally free commutative affine group schemes takes
values in finitely presented modules over the base ring. No noetherian hypothesis
is needed, so this applies in particular over nondiscrete valuation rings.

The coordinate Hopf algebra is finite projective over the base and hence finitely
presented as an algebra. Mathlib supplies finite presentation of its relative
Kähler differentials; `AlgHom.kerCotangentEquivTensorKaehler` identifies their
pullback at the counit with the augmentation ideal modulo its square. This gives
finite presentations for computations of the Fitting ideals of invariant differentials.
-/

public section

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

/-- The conormal of a finite locally free commutative affine group scheme is finitely
presented over the base ring. -/
instance instFinitePresentationCotangentSpaceFunctorObj {R : Type u} [CommRing R]
    (G : (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))ᵒᵖ) :
    Module.FinitePresentation R ((cotangentSpaceFunctor R).obj G) := by
  have : Module.FinitePresentation R (coordinateHopfAlgebra R G.unop) :=
    Module.finitePresentation_of_projective R _
  rw [cotangentSpaceFunctor_obj]
  infer_instance

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
