/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Annihilator
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.WeakKernels
public import TauCeti.RingTheory.MvPolynomial.XYQuotient

/-!
# Tests: finitely generated projective modules without weak kernels

For a nontrivial commutative ring `k`, let `A = k[x, y₀, y₁, …]/(x yᵢ)ᵢ` (`TauCeti.XYQuotient k`).
The annihilator of `x` is not finitely generated (`TauCeti.XYQuotient.not_fg_ker_mulLeft_x`). So
multiplication by `x` has no weak kernel among finitely generated projective `A`-modules. By the
Freyd-Auslander criterion the finitely presented functors on them are not closed under kernels;
and since kernels in `mod (proj A)`, however computed, would give weak kernels in `proj A`, the
category `mod (proj A)` has no kernels and is not abelian.
-/

public section

namespace TauCeti.Examples.NonNoetherianFreyd

open CategoryTheory Limits

universe u

variable (k : Type u) [CommRing k] [Nontrivial k]

/-- **Multiplication by `x` has no weak kernel** among finitely generated projective modules over
`k[x, y₀, y₁, …]/(x yᵢ)ᵢ`. -/
theorem not_hasWeakKernel_mulLeftHom_x :
    ¬ HasWeakKernel (FiniteProjectiveModules.mulLeftHom (XYQuotient.x k)) :=
  fun _ ↦ XYQuotient.not_fg_ker_mulLeft_x k
    (FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel _)

/-- `proj A` has no weak kernels, for `A = k[x, y₀, y₁, …]/(x yᵢ)ᵢ`. -/
theorem not_hasWeakKernels :
    ¬ HasWeakKernels (finiteProjectiveModules (XYQuotient k)).FullSubcategory :=
  fun _ ↦ not_hasWeakKernel_mulLeftHom_x k inferInstance

/-- By the Freyd-Auslander criterion, the finitely presented functors on finitely generated
projective modules over `k[x, y₀, y₁, …]/(x yᵢ)ᵢ` are not closed under kernels. -/
theorem not_isClosedUnderKernels : ¬ (isFinitelyPresentedFunctor
    (finiteProjectiveModules (XYQuotient k)).FullSubcategory).IsClosedUnderKernels := by
  rw [← hasWeakKernels_iff_isClosedUnderKernels]
  exact not_hasWeakKernels k

/-- **`mod (proj A)` has no kernels** for `A = k[x, y₀, y₁, …]/(x yᵢ)ᵢ`, however they are
computed, since they would give weak kernels in `proj A`. -/
theorem not_hasKernels : ¬ HasKernels (isFinitelyPresentedFunctor
    (finiteProjectiveModules (XYQuotient k)).FullSubcategory).FullSubcategory :=
  fun _ ↦ not_hasWeakKernels k hasWeakKernels_of_hasKernels

/-- **`mod (proj A)` is not abelian** for `A = k[x, y₀, y₁, …]/(x yᵢ)ᵢ`: an abelian structure,
with any preadditive structure, has kernels for the unique zero morphisms. -/
theorem isEmpty_abelian : IsEmpty (Abelian (isFinitelyPresentedFunctor
    (finiteProjectiveModules (XYQuotient k)).FullSubcategory).FullSubcategory) := by
  refine ⟨fun hA ↦ not_hasKernels k ?_⟩
  convert hA.has_kernels
  exact Subsingleton.elim _ _

end TauCeti.Examples.NonNoetherianFreyd
