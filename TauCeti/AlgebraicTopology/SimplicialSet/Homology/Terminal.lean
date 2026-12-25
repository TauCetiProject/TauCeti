/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Homology and the map to a point

This file records basic facts about the map that a simplicial set `X` induces on homology by its
map to the terminal simplicial set, the point. The statement that this map is an isomorphism on
`Hₙ` expresses that `X` has the homology of a point in degree `n`, without reduced homology.

## Main results

* `SSet.homologyMap_comp_homologyMap_terminal`: the maps to the homology of a point are compatible
  with maps of simplicial sets.
* `SSet.isZero_homology_terminal`: the homology of a point vanishes in positive degrees.
* `SSet.isIso_homology₀ε_terminal`: the zeroth homology of a point is the coefficient object.
* `SSet.epi_homologyMap_terminal`: the map to the homology of a point is an epimorphism for a
  nonempty simplicial set.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Preadditive A]
  [CategoryWithHomology A]

namespace SSet

/-- The maps to a point induced on homology commute with maps of simplicial sets. -/
@[reassoc (attr := simp)]
lemma homologyMap_comp_homologyMap_terminal {X Y : SSet.{w}} (f : X ⟶ Y) (R : A) (n : ℕ) :
    SSet.homologyMap f R n ≫ SSet.homologyMap (terminal.from Y) R n =
      SSet.homologyMap (terminal.from X) R n := by
  rw [← SSet.homologyMap_comp, terminal.hom_ext (f ≫ terminal.from Y)]

/-- The terminal simplicial set has no homology in positive degrees. -/
lemma isZero_homology_terminal (R : A) {n : ℕ} (hn : n ≠ 0) :
    IsZero ((⊤_ SSet.{w}).homology R n) := by
  have e := (homologyFunctor R n).mapIso
    (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀)
  rw [homologyFunctor_obj, homologyFunctor_obj] at e
  exact e.isZero_iff.2 (isZero_homology_of_hasDimensionLT _ _ n 1)

/-- The augmentation of the zeroth homology of the terminal simplicial set is an isomorphism. -/
instance isIso_homology₀ε_terminal (R : A) : IsIso ((⊤_ SSet.{w}).homology₀ε R) := by
  rw [← homologyMap_homology₀ε R (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).hom]
  infer_instance

/-- The map from a nonempty simplicial set to the terminal one is an epimorphism on homology. -/
lemma epi_homologyMap_terminal (X : SSet.{w}) [X.Nonempty] (R : A) (n : ℕ) :
    Epi (SSet.homologyMap (terminal.from X) R n) := by
  let i : ⊤_ SSet.{w} ⟶ X := SSet.const (Classical.arbitrary (X _⦋0⦌))
  have h : SSet.homologyMap i R n ≫ SSet.homologyMap (terminal.from X) R n = 𝟙 _ := by
    rw [← SSet.homologyMap_comp, terminal.hom_ext (i ≫ _) (𝟙 _), SSet.homologyMap_id]
  exact epi_of_epi_fac h

end SSet
