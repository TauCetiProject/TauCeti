/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.EffectiveCartierDivisor
public import TauCeti.AlgebraicGeometry.FormalScheme.IdealSheaf.DerivedPullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Homology.Monoidal.KFlat.Total

/-!
# Derived inverse images of structure sheaves of effective Cartier divisors

Let `D = V(𝒥)` be an effective Cartier divisor on a formal scheme `X` and `f : Z ⟶ X` a morphism of
formal schemes. The sheaf `Tor₁(𝒪_D, 𝒪_Z)`, the homology in degree `-1` of the derived inverse image
`Lf^* 𝒪_D`, measures how far the inverse image `f⁻¹ D` is from being an effective Cartier divisor:
it vanishes exactly when `f⁻¹ D` is one (`isZero_homology_neg_one_derivedPullback_iff`, in the
namespace `TauCeti.FormalScheme.IdealSheafData.IsEffectiveCartier`).

The ideal sheaf of `D` is a line bundle, so the two-term complex `𝒥 ⟶ 𝒪_X` is K-flat
(`TauCeti.FormalScheme.IdealSheafData.isKFlat_double_ι`). Therefore it computes the whole of
`Lf^* 𝒪_D` (`TauCeti.FormalScheme.IdealSheafData.derivedPullbackCokernelιIso`), and
`Torₙ(𝒪_D, 𝒪_Z) = 0` for `n ≠ 0, 1`
(`TauCeti.FormalScheme.IdealSheafData.isZero_homology_derivedPullback_cokernel_ι_of_ne`).

## References

* C. Li and W. Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, J. Amer. Math.
  Soc. 35 (2022), 705–797, Lemma 10.4.2.
-/

public section

open CategoryTheory Limits HomologicalComplex MonoidalCategory

universe w w' u

namespace TauCeti.FormalScheme.IdealSheafData

open _root_.SheafOfModules.Submodule TauCeti.SheafOfModules

variable {X Z : FormalScheme.{u}} {𝒥 : X.IdealSheafData}

/-- If the ideal sheaf `𝒥` is a finite locally free module, for instance if it is the ideal sheaf of
an effective Cartier divisor, the complex `𝒥 ⟶ 𝒪_X` is K-flat. -/
theorem isKFlat_double_ι
    (h : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf 𝒥.toSheafOfModules) :
    CochainComplex.IsKFlat (double 𝒥.ι ComplexShape.up_rel_neg_one_zero) := by
  let K : CochainComplex X.Modules ℤ := double 𝒥.ι ComplexShape.up_rel_neg_one_zero
  have hne := ComplexShape.ne_of_up_rel ComplexShape.up_rel_neg_one_zero
  have : K.IsStrictlyGE (-1) := (CochainComplex.isStrictlyGE_iff K _).mpr fun i hi ↦
    isZero_double_X _ _ i (by lia) (by lia)
  have : K.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff K _).mpr fun i hi ↦
    isZero_double_X _ _ i (by lia) (by lia)
  let P := SheafOfModules.isFiniteLocallyFree X.ringCatSheaf
  have hK (i : ℤ) : P (K.X i) := by
    by_cases h₀ : i = -1
    · exact h₀ ▸ P.prop_of_iso (doubleXIso₀ 𝒥.ι _).symm h
    by_cases h₁ : i = 0
    · exact h₁ ▸ P.prop_of_iso (doubleXIso₁ 𝒥.ι _ hne).symm (isFiniteLocallyFree_unit X)
    · exact P.prop_of_isZero (isZero_double_X _ _ i h₀ h₁)
  have (i : ℤ) : PreservesLimits (tensorLeft (K.X i)) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree (R := X.sheaf) (K.X i) (hK i)
  exact CochainComplex.isKFlat_of_bounded_flat K (-1) 0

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
