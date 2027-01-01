/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Evaluation
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.Modules.Restriction.Closed
import TauCeti.CategoryTheory.Monoidal.Closed.Equivalence
import TauCeti.CategoryTheory.Monoidal.Closed.Naturality

/-!
# Internal Hom under pullback along open immersions

The canonical internal-Hom comparison is invertible for any open immersion,
with arbitrary source and target module sheaves
(`Scheme.Modules.isIso_pullback_ihomComparison_app_of_isOpenImmersion`). Restriction commutes
with internal Hom without a finiteness hypothesis. The restriction--pullback isomorphism
identifies that restriction comparison with the canonical pullback comparison by evaluation.
In particular, pullback preserves internal duals of arbitrary module sheaves.

## References

* The Stacks Project, Tag 0C6I (base change for sheaf Hom).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal Functor.OplaxMonoidal
open AlgebraicGeometry

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry

private theorem isIso_pullback_ihomComparison_app_of_restrictFunctor
    {U Y : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    (M N : Y.Modules)
    (hR : IsIso (((Scheme.Modules.restrictFunctor j).ihomComparison M).app N)) :
    IsIso (((Scheme.Modules.pullback j).ihomComparison M).app N) := by
  let P := Scheme.Modules.pullback j
  let σ := (Scheme.Modules.restrictFunctorIsoPullback j).inv
  have hm : μ P M ((ihom M).obj N) ≫ σ.app (M ⊗ (ihom M).obj N) =
      (σ.app M ⊗ₘ σ.app ((ihom M).obj N)) ≫
        μ (Scheme.Modules.restrictFunctor j) M ((ihom M).obj N) := by
    apply (cancel_epi (δ P M ((ihom M).obj N))).mp
    rw [Functor.Monoidal.δ_μ_assoc]
    rw [← Category.assoc,
      ← Scheme.Modules.restrictFunctorIsoPullback_inv_app_tensor,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact (P.isIso_ihomComparison_app_iff_of_natIso (Scheme.Modules.restrictFunctor j)
    (Scheme.Modules.restrictFunctorIsoPullback j).symm M N hm).mpr hR

/-- Pullback to an open subscheme commutes with internal Hom of arbitrary module sheaves. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.isIso_pullback_ihomComparison_app
    {Y : Scheme.{u}} (U : Y.Opens) (M N : Y.Modules) :
    IsIso (((Scheme.Modules.pullback U.ι).ihomComparison M).app N) :=
  isIso_pullback_ihomComparison_app_of_restrictFunctor U.ι M N
    (Scheme.Modules.isIso_restrictFunctor_ihomComparison_app U M N)

/-- Pullback along any open immersion commutes with internal Hom of arbitrary module sheaves. -/
instance
    _root_.AlgebraicGeometry.Scheme.Modules.isIso_pullback_ihomComparison_app_of_isOpenImmersion
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M N : X.Modules) :
    IsIso (((Scheme.Modules.pullback j).ihomComparison M).app N) := by
  have := Scheme.Opens.isIso_pullback_ihomComparison_app j.opensRange M N
  have : IsIso (((Scheme.Modules.pullback j.isoOpensRange.hom).ihomComparison
      ((Scheme.Modules.pullback j.opensRange.ι).obj M)).app
      ((Scheme.Modules.pullback j.opensRange.ι).obj N)) :=
    (NatTrans.isIso_iff_isIso_app _).mp
      ((Scheme.Modules.pullback j.isoOpensRange.hom).ihomComparison_isIso_of_equivalence _) _
  have hcomp : IsIso
      (((Scheme.Modules.pullback (j.isoOpensRange.hom ≫ j.opensRange.ι)).ihomComparison M).app
        N) :=
    (Scheme.Hom.isIso_pullback_ihomComparison_app_comp_iff j.isoOpensRange.hom
      j.opensRange.ι M N).mpr (Functor.map_isIso _ _)
  exact Scheme.Hom.isoOpensRange_hom_ι j ▸ hcomp

/-- Pullback along an open immersion preserves the internal dual of any module sheaf. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.isIso_pullbackInternalDualComparison_of_isOpenImmersion
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) :
    IsIso (j.pullbackInternalDualComparison M) := by
  rw [Scheme.Hom.pullbackInternalDualComparison_def]
  infer_instance

end TauCeti.AlgebraicGeometry

end
