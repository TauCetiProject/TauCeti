/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.EffectiveCartierDivisor
public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf.DerivedPullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable

/-!
# Derived inverse images of structure sheaves of effective Cartier divisors

Let `D = V(𝒥)` be an effective Cartier divisor on a formal scheme `X` and `f : Z ⟶ X` a morphism of
formal schemes. The sheaf `Tor₁(𝒪_D, 𝒪_Z)`, the homology in degree `-1` of the derived inverse image
`Lf^* 𝒪_D`, measures how far the inverse image `f⁻¹ D` is from being an effective Cartier divisor:
it vanishes exactly when `f⁻¹ D` is one (`isZero_homology_neg_one_derivedPullback_iff`, in the
namespace `TauCeti.FormalScheme.IdealSheafData.IsEffectiveCartier`).

The ideal sheaf of `D` is a line bundle, hence flat
(`TauCeti.FormalScheme.IdealSheafData.IsEffectiveCartier.preservesFiniteLimits_tensorLeft`), so the
two-term complex `𝒥 ⟶ 𝒪_X` is K-flat. Therefore it computes the whole of `Lf^* 𝒪_D`
(`TauCeti.FormalScheme.IdealSheafData.derivedPullbackCokernelιIso`), and `Torₙ(𝒪_D, 𝒪_Z) = 0` for
`n ≠ 0, 1` (`TauCeti.FormalScheme.IdealSheafData.isZero_homology_derivedPullback_cokernel_ι_of_ne`).

## References

* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. 35 (2022), 705–797, Lemma 10.4.2.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w w' u

namespace TauCeti.FormalScheme.IdealSheafData

open _root_.SheafOfModules.Submodule TauCeti.SheafOfModules

variable {X Z : FormalScheme.{u}} {𝒥 : X.IdealSheafData}

/-- The ideal sheaf of an effective Cartier divisor is flat. -/
theorem IsEffectiveCartier.preservesFiniteLimits_tensorLeft (h : 𝒥.IsEffectiveCartier) :
    PreservesFiniteLimits (tensorLeft 𝒥.toSheafOfModules) :=
  have : PreservesLimits (tensorLeft 𝒥.toSheafOfModules) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree (R := X.sheaf) _
      h.isFiniteLocallyFree
  inferInstance

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Z.Modules]

/-- **Vanishing of `Tor₁`.** For an effective Cartier divisor `D` on `X` and a morphism `f : Z ⟶ X`,
the sheaf `Tor₁(𝒪_D, 𝒪_Z)`, the homology in degree `-1` of `Lf^* 𝒪_D`, vanishes exactly when `f⁻¹ D`
is an effective Cartier divisor. -/
theorem IsEffectiveCartier.isZero_homology_neg_one_derivedPullback_iff
    (h : 𝒥.IsEffectiveCartier) (f : Z ⟶ X) :
    IsZero ((DerivedCategory.homologyFunctor Z.Modules (-1)).obj
        ((derivedPullback (𝒪X := X.sheaf) (𝒪Y := Z.sheaf) (toRingCatSheafHom f)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj (cokernel 𝒥.ι)))) ↔
      (𝒥.extension f).IsEffectiveCartier :=
  isZero_homology_neg_one_derivedPullback_cokernel_ι_iff.trans (h.mono_pullback_map_ι_iff f)

end TauCeti.FormalScheme.IdealSheafData
