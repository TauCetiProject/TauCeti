/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim

import TauCeti.AlgebraicGeometry.Modules.Differentials.SmoothOpen
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Tilde
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.ImageIdeal

/-!
# Fitting ideals of the relative differentials

On an affine scheme `Spec A` over `Spec R`, the Fitting ideal sheaves of `Ω_{Spec A/R}` are those
of the Fitting ideals of `Ω[A⁄R]`. For any `X` locally of finite presentation over `Spec R`, the
`d`-th Fitting ideal of `Ω_{X/R}` is the unit ideal on the smooth locus of dimension `d`, where
`Ω_{X/R}` has rank `d`. So a morphism `⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` whose image contains this ideal is an
isomorphism there.

## Main results

* `TauCeti.AlgebraicGeometry.fittingIdeal_relativeDifferentials_Spec`: the Fitting ideal sheaves of
  `Ω_{Spec A/R}` are those of the Fitting ideals of `Ω[A⁄R]`.
* `TauCeti.AlgebraicGeometry.isIso_pullback_smoothLocusOfDim_ι_of_fittingIdeal_le_imageIdealSheaf`:
  a morphism `⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` whose image contains the `d`-th Fitting ideal of `Ω_{X/R}` is an
  isomorphism over the smooth locus of dimension `d`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Scheme.Modules KaehlerDifferential

namespace TauCeti.AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R]

/-- On `Spec A`, the `k`-th Fitting ideal sheaf of the relative differentials is the ideal sheaf of
the `k`-th Fitting ideal of `Ω[A⁄R]`. -/
@[simp]
theorem fittingIdeal_relativeDifferentials_Spec (A : CommRingCat.{u}) [Algebra R A]
    [Module.Finite A Ω[A⁄R]]
    (hA : ∀ U : (Spec A).affineOpens,
      Module.Finite Γ(Spec A, U) Γ((Spec A).relativeDifferentials R, U)) (k : ℕ) :
    ((Spec A).relativeDifferentials R).fittingIdeal hA k =
      .ofIdealSpec (TauCeti.fittingIdeal A Ω[A⁄R] k) :=
  (Scheme.Modules.fittingIdeal_congr hA (relativeDifferentialsSpecIso R A) k).trans
    (fittingIdeal_tilde (.of A Ω[A⁄R]) _ k)

/-- A morphism `⋀ᵈ Ω_{X/R} ⟶ 𝒪_X` whose image contains the `d`-th Fitting ideal of `Ω_{X/R}` is an
isomorphism over the smooth locus of dimension `d`. -/
theorem isIso_pullback_smoothLocusOfDim_ι_of_fittingIdeal_le_imageIdealSheaf {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))] {d : ℕ}
    (φ : (exteriorPower d).obj (X.relativeDifferentials R) ⟶ 𝟙_ X.Modules)
    (hφ : (X.relativeDifferentials R).fittingIdeal (fun _ ↦ inferInstance) d ≤
      φ.imageIdealSheaf) :
    IsIso ((pullback (smoothLocusOfDim R X d).ι).map φ ≫
      (pullbackObjUnitIso (smoothLocusOfDim R X d).ι).hom) :=
  have hF := isFiniteLocallyFree_pullback_relativeDifferentials R (smoothLocusOfDim R X d).ι
  φ.isIso_pullback_of_fittingIdeal_le_imageIdealSheaf _ hφ _ hF
    (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d hF)

end TauCeti.AlgebraicGeometry
