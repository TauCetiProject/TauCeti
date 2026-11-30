/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Universe
public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.AlgebraicGeometry.Sites.Proetale.EtaleComparison

/-!
# The étale to pro-étale comparison with lifted coefficients

The comparison lifts the values of a sheaf on the small étale site to the universe used for
pro-étale cohomology, then applies the inverse image of the inclusion of sites.

* `Scheme.proetaleComparison` compares sheaves of modules over a fixed ring.
* `Scheme.proetaleComparisonAddCommGrp` compares sheaves of abelian groups.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ]

/-- Sheafification on the pro-étale site for modules in the pro-étale cohomology universe. -/
instance hasSheafify_proetale_moduleCat : HasSheafify (ProEt.topology X) (ModuleCat.{u + 1} Λ) := by
  let J := (equivSmallModel.{u + 1} X.ProEt).inverse.inducedTopology (ProEt.topology X)
  have : HasSheafify J (ModuleCat.{u + 1} Λ) := TauCeti.hasSheafify_moduleCat.{u, u + 1, 0} Λ J
  exact hasSheafifyEssentiallySmallSite.{u, u + 1, u + 1, u + 2, u + 1} _ _

/-- The comparison sends a sheaf of modules on the small étale site to the inverse image of
its universe lift on the pro-étale site. -/
noncomputable def proetaleComparison :
    Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ) ⥤
      Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ) :=
  sheafCompose _ (ModuleCat.uliftFunctor.{u + 1} Λ) ⋙
    proetalePullback X (ModuleCat.{u + 1} Λ)

/-- For modules, the comparison is the universe lift followed by the pro-étale inverse image. -/
theorem proetaleComparison_def :
    proetaleComparison X Λ =
      sheafCompose (smallEtaleTopology X) (ModuleCat.uliftFunctor.{u + 1, u} Λ) ⋙
        proetalePullback X (ModuleCat.{u + 1} Λ) := by
  rfl

/-- The étale to pro-étale comparison for sheaves of abelian groups. -/
noncomputable def proetaleComparisonAddCommGrp :
    Sheaf (smallEtaleTopology X) AddCommGrpCat.{u} ⥤
      Sheaf (ProEt.topology X) AddCommGrpCat.{u + 1} :=
  sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1} ⋙
    proetalePullback X AddCommGrpCat.{u + 1}

/-- For abelian groups, the comparison is the universe lift followed by the pro-étale inverse
image. -/
theorem proetaleComparisonAddCommGrp_def :
    proetaleComparisonAddCommGrp X =
      sheafCompose (smallEtaleTopology X) AddCommGrpCat.uliftFunctor.{u + 1} ⋙
        proetalePullback X AddCommGrpCat.{u + 1} := by
  rfl

end AlgebraicGeometry.Scheme
