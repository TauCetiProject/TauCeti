/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Images of proper smooth families under finite flat surjections

Let `q : X ⟶ Q` be a finite flat surjection of finite presentation over a scheme `S`, for instance
a finite étale one. If `X` is proper and smooth of relative dimension `d` over `S` with
geometrically connected fibres, then `Q` is proper and smooth of relative dimension `d` over `S`
with geometrically integral fibres.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Let `q : X ⟶ Q` be a finite flat surjection of finite presentation and `π : Q ⟶ S` a morphism.
If `q ≫ π` is proper, smooth of relative dimension `d` and geometrically connected, then `π` is
proper, smooth of relative dimension `d` and geometrically integral. -/
theorem isProper_smoothOfRelativeDimension_geometricallyIntegral_of_comp_isFinite_flat_surjective
    {d : ℕ} {X Q S : Scheme.{u}} (q : X ⟶ Q) (π : Q ⟶ S) [IsFinite q] [Flat q]
    [LocallyOfFinitePresentation q] [Surjective q] [IsProper (q ≫ π)]
    [SmoothOfRelativeDimension d (q ≫ π)] [GeometricallyConnected (q ≫ π)] :
    IsProper π ∧ SmoothOfRelativeDimension d π ∧ GeometricallyIntegral π := by
  have : Smooth (q ≫ π) := SmoothOfRelativeDimension.smooth d _
  have : LocallyOfFinitePresentation π := .of_comp_isFinite_flat_surjective q π
  have : IsSeparated π := .of_comp_surjective q π
  have : Smooth π := .of_comp_surjective q π
  have := GeometricallyConnected.of_comp_surjective q π
  exact ⟨.of_comp_surjective q π, .of_comp_locallyQuasiFinite_flat_surjective q π, inferInstance⟩

end AlgebraicGeometry
