/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over

/-!
# The standard integral model of a split torus

For a commutative ring `O` with an algebra map to a commutative ring `K`, the split torus
`𝔾_m^n` over `O`, with coordinate algebra `O[ℤⁿ]`, is a smooth affine `O`-model of `𝔾_m^n` over
`K` (`TauCeti.IntegralModel.SmoothModel.splitTorus`). When `O` is local and `K` is a field the
model is reductive, so its integral points satisfy `TauCeti.IntegralModel.IsHyperspecialSubgroup`.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.splitTorus`: the standard model of `𝔾_m^n`.
* `TauCeti.IntegralModel.SmoothModel.isReductive_splitTorus`: it is reductive over a local ring
  with a field `K`.
* `TauCeti.IntegralModel.SmoothModel.isHyperspecialSubgroup_splitTorus`: its integral points
  satisfy `IsHyperspecialSubgroup`.
-/

public section

open CategoryTheory

namespace TauCeti.IntegralModel.SmoothModel

universe u

section CommRing

variable (O K : Type u) [CommRing O] [CommRing K] [Algebra O K]

/-- The standard smooth model `𝔾_{m,O}^n` of `𝔾_{m,K}^n`, with coordinate algebra `O[ℤⁿ]` and
generic fiber identified by `K ⊗[O] O[ℤⁿ] ≅ K[ℤⁿ]`. -/
noncomputable def splitTorus (n : ℕ) :
    SmoothModel O K
      (DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (ULift.{u} (Fin n)))) where
  coord := DiagonalizableGroup.coordinateRing O (SplitTorus.characterGroup (ULift.{u} (Fin n)))
  smooth :=
    have : AddGroup.FG (ULift.{u} (Fin n) →₀ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
    GroupScheme.algebraSmooth_monoidAlgebra (ULift.{u} (Fin n) →₀ ℤ) O
  genericFiberIso := DiagonalizableGroup.baseChangeCoordinateRingIso O K _

/-- The coordinate algebra of the standard model is the coordinate algebra of `𝔾_m^n` over
`O`. -/
@[simp]
theorem splitTorus_coord (n : ℕ) :
    (splitTorus O K n).coord =
      DiagonalizableGroup.coordinateRing O (SplitTorus.characterGroup (ULift.{u} (Fin n))) :=
  (rfl)

/-- The generic fiber isomorphism of the standard model is the base change isomorphism of the
group algebra, transported along `splitTorus_coord`. -/
@[simp]
theorem splitTorus_genericFiberIso (n : ℕ) :
    (splitTorus O K n).genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K))
        (splitTorus_coord O K n)) ≪≫
        DiagonalizableGroup.baseChangeCoordinateRingIso O K _ := by
  -- `splitTorus_coord` holds by `rfl`, so the transport `eqToHom` is the identity.
  ext1
  exact (Category.id_comp _).symm

end CommRing

variable (O K : Type u) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K]

/-- **The standard model `𝔾_{m,O}^n` is a reductive model of `𝔾_{m,K}^n`.** -/
theorem isReductive_splitTorus (n : ℕ) : (splitTorus O K n).IsReductive :=
  isReductive_of_reductiveCommHopfAlgPropertyOver
    (SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing O n)

/-- The two selected base changes of the standard model of `𝔾_m^n` are geometrically connected. -/
theorem hasConnectedFibers_splitTorus (n : ℕ) : (splitTorus O K n).HasConnectedFibers :=
  (isReductive_splitTorus O K n).hasConnectedFibers

/-- The integral points of the standard model `𝔾_{m,O}^n` satisfy `IsHyperspecialSubgroup O`. -/
theorem isHyperspecialSubgroup_splitTorus (n : ℕ) :
    IsHyperspecialSubgroup O (splitTorus O K n).integralPoints :=
  (isReductive_splitTorus O K n).isHyperspecialSubgroup

end TauCeti.IntegralModel.SmoothModel
