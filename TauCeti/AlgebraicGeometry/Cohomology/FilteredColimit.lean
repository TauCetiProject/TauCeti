/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FilteredColimit
import TauCeti.Topology.Sheaves.Cohomology.FilteredColimit

/-!
# Cohomology of sheaves of modules commutes with filtered colimits

For every quasi-compact quasi-separated open `U` of a scheme `X` and every `n`, the cohomology
`Hⁿ(U, -)` of sheaves of `𝒪_X`-modules commutes with filtered colimits: the canonical map
`colim_j Hⁿ(U, K_j) ⟶ Hⁿ(U, colim_j K_j)` is an isomorphism for every filtered diagram `K`. On a
quasi-compact quasi-separated scheme the same holds for `Hⁿ(X, -)`. The modules need not be
quasi-coherent.

The cohomology of a sheaf of modules is that of its underlying abelian sheaf, and forgetting the
module structure preserves colimits, so this is the statement for abelian sheaves on a space with a
basis of quasi-compact open sets
(`TauCeti.Topology.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation`).

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.Modules.preservesColimitsOfShape_cohomologyOnFunctor`: on a
  quasi-compact quasi-separated open, `Hⁿ(U, -)` preserves filtered colimits;
* `TauCeti.AlgebraicGeometry.Scheme.Modules.preservesColimitsOfShape_cohomologyFunctor`: on a
  quasi-compact quasi-separated scheme, `Hⁿ(X, -)` preserves filtered colimits;
* `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_forall_isFiniteType_of_mono`: on such
  a scheme, `Hⁿ(X, M)` vanishes for a quasi-coherent `M` if it does for all quasi-coherent
  submodules of `M` of finite type.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.2.9 (on a
  Noetherian space, for all abelian sheaves).
* [Stacks: Tag 0739](https://stacks.math.columbia.edu/tag/0739).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe w w' u

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (n : ℕ) (J : Type w) [Category.{w'} J] [EssentiallySmall.{u} J]
  [IsFiltered J]

/-- **Cohomology commutes with filtered colimits of sheaves of modules.** For a quasi-compact
quasi-separated open `U` of a scheme `X`, the cohomology `Hⁿ(U, -)` of sheaves of modules on `X`
preserves essentially small filtered colimits. -/
theorem preservesColimitsOfShape_cohomologyOnFunctor {U : X.Opens} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) :
    PreservesColimitsOfShape J (cohomologyOnFunctor X n U) := by
  have : HasColimitsOfShape J AddCommGrpCat.{u} := hasColimitsOfShape_of_essentiallySmall J _
  have := TauCeti.Topology.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation
    hU hU' n J
  have := TauCeti.SheafOfModules.preservesColimitsOfShape_toSheaf (R := X.ringCatSheaf) J
  exact comp_preservesColimitsOfShape (SheafOfModules.toSheaf X.ringCatSheaf) _

/-- **Cohomology commutes with filtered colimits of sheaves of modules.** On a quasi-compact
quasi-separated scheme `X`, the cohomology `Hⁿ(X, -)` of sheaves of modules preserves essentially
small filtered colimits. -/
theorem preservesColimitsOfShape_cohomologyFunctor [CompactSpace X] [QuasiSeparatedSpace X] :
    PreservesColimitsOfShape J (cohomologyFunctor X n) := by
  have := preservesColimitsOfShape_cohomologyOnFunctor (X := X) n J (U := ⊤) isCompact_univ
    isQuasiSeparated_univ
  let e : cohomologyOnFunctor X n ⊤ ≅ cohomologyFunctor X n :=
    Functor.isoWhiskerLeft (SheafOfModules.toSheaf X.ringCatSheaf)
      (Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ n isTerminalTop)
  exact preservesColimitsOfShape_of_natIso e

end TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

/-- **Vanishing of cohomology from submodules of finite type.** Let `M` be a quasi-coherent module
on a quasi-compact quasi-separated scheme. If `Hⁿ(X, N) = 0` for every quasi-coherent submodule `N`
of `M` of finite type, then `Hⁿ(X, M) = 0`. -/
theorem subsingleton_cohomology_of_forall_isFiniteType_of_mono {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (h : ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType] (i : N ⟶ M) [Mono i],
      Subsingleton (Cohomology N n)) :
    Subsingleton (Cohomology M n) := by
  have := preservesColimitsOfShape_cohomologyFunctor (X := X) n M.FiniteTypeSubobjectIndex
  have hz := (isColimitOfPreserves (cohomologyFunctor X n) M.finiteTypeSubobjectIsColimit).isZero_pt
    (Functor.isZero _ fun j ↦
      have : Subsingleton ((cohomologyFunctor X n).obj (M.finiteTypeSubobjectDiagram.obj j)) :=
        h _ (M.finiteTypeSubobjectCocone.ι.app j ≫ eqToHom M.finiteTypeSubobjectCocone_pt)
      AddCommGrpCat.isZero_of_subsingleton
        ((cohomologyFunctor X n).obj (M.finiteTypeSubobjectDiagram.obj j)))
  rw [Functor.mapCocone_pt, M.finiteTypeSubobjectCocone_pt] at hz
  exact AddCommGrpCat.subsingleton_of_isZero hz

end AlgebraicGeometry.Scheme.Modules
