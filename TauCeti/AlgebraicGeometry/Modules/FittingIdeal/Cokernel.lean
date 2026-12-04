/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback

import Mathlib.Algebra.Category.ModuleCat.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.FiniteType

/-!
# Fitting ideal sheaves of cokernels

Cokernels related by a commutative square of isomorphisms have the same Fitting ideal sheaves.
We compute the Fitting ideals of the cokernel of an associated sheaf map on a spectrum and
transport it under pullback. These formulas use the affine equivalence
for quasi-coherent sheaves and the Fitting ideal base change theorem.

Adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/FittingIdeal.lean
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

/-- Cokernels of two morphisms related by a commutative square of isomorphisms have the same
Fitting ideal sheaves. -/
theorem fittingIdeal_cokernel_congr {M N M' N' : X.Modules} {f : M ⟶ N} {g : M' ⟶ N'}
    [(cokernel f).IsQuasicoherent] [(cokernel f).IsFiniteType]
    [(cokernel g).IsQuasicoherent] [(cokernel g).IsFiniteType]
    (e₁ : M ≅ M') (e₂ : N ≅ N') (h : f ≫ e₂.hom = e₁.hom ≫ g) (k : ℕ) :
    (cokernel f).fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k =
      (cokernel g).fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k :=
  fittingIdeal_congr _ (cokernel.mapIso f g e₁ e₂ h) k

/-- The Fitting ideal sheaf of the cokernel of an associated sheaf map on a spectrum
is induced by the Fitting ideal of the corresponding module cokernel. -/
theorem fittingIdeal_cokernel_tilde {R : CommRingCat.{u}}
    {M N : ModuleCat.{u} R} [Module.Finite R N] (f : M ⟶ N) (k : ℕ) :
    (cokernel (tilde.map f)).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k =
      Scheme.IdealSheafData.ofIdealTop
        ((TauCeti.fittingIdeal R (N ⧸ LinearMap.range f.hom) k).map
          (Scheme.ΓSpecIso R).inv.hom) := by
  let Q := ModuleCat.of R (N ⧸ LinearMap.range f.hom)
  let e := ModuleCat.cokernelIsoRangeQuotient f
  let e' : tilde Q ≅ cokernel (tilde.map f) :=
    (tilde.functor R).mapIso e.symm ≪≫ PreservesCokernel.iso (tilde.functor R) f
  have h := fittingIdeal_congr (M := tilde Q)
    (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) e' k
  rw [← h, fittingIdeal_Spec]
  have : Module.Finite R ((𝟭 (ModuleCat R)).obj Q) :=
    inferInstanceAs (Module.Finite R (N ⧸ LinearMap.range f.hom))
  have := Module.Finite.equiv (tilde.toTildeΓNatIso.app Q).toLinearEquiv
  exact congrArg (fun I : Ideal R ↦
    Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom))
    (TauCeti.fittingIdeal_congr (tilde.toTildeΓNatIso.app Q).toLinearEquiv.symm k)

/-- The Fitting ideal sheaf of the cokernel of a map of quasi-coherent modules
commutes with pullback. -/
theorem fittingIdeal_cokernel_pullback {Y : Scheme.{u}} (p : Y ⟶ X)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType]
    (f : M ⟶ N) (k : ℕ) :
    (cokernel ((pullback p).map f)).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k =
      ((cokernel f).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) k).comap p :=
  (fittingIdeal_congr (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property)
    (PreservesCokernel.iso (pullback p) f).symm k).trans (fittingIdeal_pullback p _ k)

end AlgebraicGeometry.Scheme.Modules
