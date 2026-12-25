/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Homology of combinatorial spheres

The realization theorem for combinatorial spheres and the ordered-simplicial/singular comparison
identify their ordered simplicial homology with the ordinary homology of a topological sphere.
-/

public section

open AbstractSimplicialComplex CategoryTheory CategoryTheory.Limits Metric Set

universe u

namespace PreAbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {A : AbstractSimplicialComplex ι} {n q : ℕ}
  (R : Type u) [CommRing R]

/-- **Positive-degree ordered simplicial homology of a combinatorial sphere vanishes away from
the top degree.** -/
theorem IsCombinatorialSphere.isZero_orderedSimplicialHomology_of_ne
    (h : IsCombinatorialSphere A.toPreAbstractSimplicialComplex n) (hq : q + 1 ≠ n) :
    IsZero ((TauCeti.orderedSimplicialChainComplex A R).homology (q + 1)) := by
  let r : Realization A ≃ₜ
      {x : Realization A // x.val.support ∈ A.toPreAbstractSimplicialComplex} :=
    (Homeomorph.Set.univ (Realization A)).symm.trans
      (Homeomorph.setCongr (show (Set.univ : Set (Realization A)) =
        {x | x.val.support ∈ A.toPreAbstractSimplicialComplex} from
          Set.ext fun x ↦ by
            simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
            exact support_mem A x))
  obtain ⟨s⟩ := h.nonempty_homeomorph_sphere (A := A) le_rfl
  let e : Realization A ≃ₜ TopCat.sphere.{u} n :=
    (r.trans s).trans (TauCeti.sphereHomeomorphTopCatSphere (by simp))
  have hs : IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.sphere.{u} n)) :=
    TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of R R) hq
  have hr : IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (Realization A))) :=
    hs.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (q + 1)).obj
      (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo e))
  exact hr.of_iso (TauCeti.orderedSimplicialHomologyIsoSingularHomology A R (q + 1))

/-- The first ordered simplicial homology of a combinatorial sphere of dimension other than one
vanishes. -/
theorem IsCombinatorialSphere.isZero_orderedSimplicialHomology_one
    (h : IsCombinatorialSphere A.toPreAbstractSimplicialComplex n) (hn : n ≠ 1) :
    IsZero ((TauCeti.orderedSimplicialChainComplex A R).homology 1) := by
  simpa using h.isZero_orderedSimplicialHomology_of_ne R (q := 0) (by simpa using hn.symm)

end PreAbstractSimplicialComplex
