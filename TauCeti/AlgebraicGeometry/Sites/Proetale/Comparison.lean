/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Universe
public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.AlgebraicGeometry.Sites.Proetale.EtaleComparison
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.ULift

/-!
# The étale to pro-étale comparison with lifted coefficients

The comparison lifts the values of a sheaf on the small étale site to the universe used for
pro-étale cohomology, then applies the inverse image of the inclusion of sites.

* `Scheme.proetaleComparison` compares sheaves of modules over a fixed ring.
* `Scheme.proetaleComparisonAddCommGrp` compares sheaves of abelian groups.
* `Scheme.proetaleComparisonAddCommGrpConstantSheafIso`: the abelian-group comparison sends the
  constant sheaf with value `M` to the constant pro-étale sheaf with value the universe lift of
  `M`. The universe lift preserves sheafification on the small étale site
  (`Scheme.preservesSheafification_smallEtaleTopology_uliftFunctor`, through the dense subsite
  of affine étale schemes), so it commutes with constant sheaves; the inclusion of the étale site
  into the pro-étale site is final, so its inverse image preserves constant sheaves.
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

/-- The universe lift of abelian groups preserves sheafification on the small affine étale site,
which is essentially small. -/
instance AffineEtale.preservesSheafification_topology_uliftFunctor :
    (AffineEtale.topology X).PreservesSheafification AddCommGrpCat.uliftFunctor.{u + 1, u} := by
  have := GrothendieckTopology.preservesSheafification_addCommGrpCat_uliftFunctor
    ((equivSmallModel.{u} X.AffineEtale).inverse.inducedTopology (AffineEtale.topology X))
  exact GrothendieckTopology.PreservesSheafification.transport (A := AddCommGrpCat.{u})
    (AffineEtale.topology X)
    ((equivSmallModel.{u} X.AffineEtale).inverse.inducedTopology (AffineEtale.topology X))
    (equivSmallModel.{u} X.AffineEtale).inverse AddCommGrpCat.{u + 1} _

/-- The universe lift of abelian groups preserves sheafification on the small étale site, of
which the small affine étale site is a dense subsite. -/
instance preservesSheafification_smallEtaleTopology_uliftFunctor :
    (smallEtaleTopology X).PreservesSheafification AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  GrothendieckTopology.PreservesSheafification.transport (A := AddCommGrpCat.{u})
    (smallEtaleTopology X) (AffineEtale.topology X) (AffineEtale.Spec X) AddCommGrpCat.{u + 1} _

/-- **The comparison of constant sheaves.** The étale to pro-étale comparison for abelian groups
sends the constant étale sheaf with value `M` to the constant pro-étale sheaf with value the
universe lift of `M`: the universe lift commutes with constant sheaves, as it preserves
sheafification, and the inverse image along the final inclusion `toProEt X` preserves constant
sheaves. -/
noncomputable def proetaleComparisonAddCommGrpConstantSheafIso (M : AddCommGrpCat.{u}) :
    (proetaleComparisonAddCommGrp X).obj ((constantSheaf (smallEtaleTopology X) _).obj M) ≅
      (constantSheaf (ProEt.topology X) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.uliftFunctor.{u + 1}.obj M) :=
  (proetalePullback X AddCommGrpCat.{u + 1}).mapIso
      ((constantCommuteCompose _ AddCommGrpCat.uliftFunctor.{u + 1}).app M) ≪≫
    (toProEt X).sheafPullbackConstantSheafIso _ _ _ _

end AlgebraicGeometry.Scheme
