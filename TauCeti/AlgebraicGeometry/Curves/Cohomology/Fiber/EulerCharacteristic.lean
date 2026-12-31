/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Euler characteristics on proper fibres of dimension at most one

For a finitely presented module with base-flat stalks on a proper scheme of relative dimension at
most one, the Euler characteristic of its residue fibres is locally constant over a Noetherian
affine base. Fibre cohomology vanishes in degrees at least two, so the Euler characteristic is the
difference of the degree-zero and degree-one ranks. The fibres may be singular, reducible or
nonreduced.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))]
  [TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (X ↘ Spec (.of R))]

/-- The Euler characteristic of a finitely presented quasi-coherent module with base-flat
stalks is locally constant on the residue fibres of a proper scheme of relative dimension at most
one over a Noetherian affine base. These fibres have cohomology only in degrees zero and one. -/
theorem isLocallyConstant_eulerCharBelow_two_fiber_of_relativeDimensionLE_one
    (M : X.Modules) [M.IsFinitePresentation]
    (hM : ∀ x, Module.Flat R (M.presheaf.stalk x)) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
      Scheme.Modules.eulerCharBelow p.asIdeal.ResidueField (Limits.pullback (X ↘ Spec (.of R)) ξ)
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R)) ξ)).obj M) 2 := by
  let f := X ↘ Spec (.of R)
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  refine TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber M hM
    (Scheme.Modules.finite_cohomology_of_isProper R M) 2 ?_
  intro p n hn
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  have : IsProper (Limits.pullback f ξ ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper (pullback.snd f ξ))
  have : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
      (Limits.pullback f ξ ↘ Spec (.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (pullback.snd f ξ))
  have : IsNoetherian (Limits.pullback f ξ) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
      (Limits.pullback f ξ ↘ Spec (.of p.asIdeal.ResidueField))
  exact subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one _
    ((TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field
      (Limits.pullback f ξ ↘ Spec (.of p.asIdeal.ResidueField))).mp inferInstance) n hn

end AlgebraicGeometry.Scheme.Modules
