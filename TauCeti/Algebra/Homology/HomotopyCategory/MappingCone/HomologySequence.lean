/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.Algebra.Homology.HomotopyCofiber.HomologySequence

/-!
# The homology sequence of a mapping cone of cochain complexes

For a morphism `φ : F ⟶ G` of `ℤ`-indexed cochain complexes in an abelian category, the mapping
cone `CochainComplex.mappingCone φ` sits in the long exact sequence

`H^i(F) ⟶ H^i(G) ⟶ H^i(cone φ) ⟶ H^(i + 1)(F) ⟶ H^(i + 1)(G)`,

whose maps are `homologyMap φ`, the map `homologyMap (mappingCone.inr φ)` induced by the inclusion
of `G` in the cone, and the connecting map `CochainComplex.mappingCone.homologyδ`. The sequence is
natural in `φ`, along the maps of cones `CochainComplex.mappingCone.map`.

By definition, `CochainComplex.mappingCone φ` and `mappingCone.inr φ` are the homotopy cofiber
`HomologicalComplex.homotopyCofiber φ` and its inclusion `homotopyCofiber.inr φ`, for which the
homology sequence is proved in `TauCeti.Algebra.Homology.HomotopyCofiber.HomologySequence`. This
file crosses these definitions once, so that users of `mappingCone` need not unfold them.

## Main definitions

* `CochainComplex.mappingCone.homologyδ`: the connecting map `H^i(cone φ) ⟶ H^(i + 1)(F)`.

## Main results

* `CochainComplex.mappingCone.exact_homologyMap_homologyMap_inr`,
  `CochainComplex.mappingCone.exact_homologyMap_inr_homologyδ`,
  `CochainComplex.mappingCone.exact_homologyδ_homologyMap`: the homology sequence of a mapping cone
  is exact.
* `CochainComplex.mappingCone.homologyMap_inr_comp_homologyMap_map`,
  `CochainComplex.mappingCone.homologyMap_map_comp_homologyδ`: it is natural in `φ`.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace CochainComplex.mappingCone

variable {A : Type u} [Category.{v} A] [Abelian A] {F G : CochainComplex A ℤ} (φ : F ⟶ G) (i : ℤ)

-- `CochainComplex.mappingCone φ` and `CochainComplex.mappingCone.inr φ` are by definition
-- `HomologicalComplex.homotopyCofiber φ` and `HomologicalComplex.homotopyCofiber.inr φ`, for which
-- the homology sequence is proved. The declarations of this file cross these definitions by
-- unfolding them, so that their statements only mention the mapping cone.

/-- The connecting map `H^i(mappingCone φ) ⟶ H^(i + 1)(F)` of the homology sequence of a mapping
cone. -/
def homologyδ : (mappingCone φ).homology i ⟶ F.homology (i + 1) :=
  homotopyCofiber.homologyδ φ (fun a ↦ ⟨a - 1, by simp⟩) i (i + 1) rfl

/-- The connecting map of a mapping cone is that of the underlying homotopy cofiber. -/
lemma homologyδ_eq :
    homologyδ φ i = homotopyCofiber.homologyδ φ (fun a ↦ ⟨a - 1, by simp⟩) i (i + 1) rfl :=
  (rfl)

@[reassoc (attr := simp)]
lemma homologyMap_comp_homologyMap_inr :
    homologyMap φ i ≫ homologyMap (inr φ) i = 0 :=
  homotopyCofiber.homologyMap_comp_homologyMap_inr φ (fun a ↦ ⟨a - 1, by simp⟩) i

@[reassoc (attr := simp)]
lemma homologyMap_inr_comp_homologyδ :
    homologyMap (inr φ) i ≫ homologyδ φ i = 0 :=
  homotopyCofiber.homologyMap_inr_comp_homologyδ φ _ i (i + 1) rfl

@[reassoc (attr := simp)]
lemma homologyδ_comp_homologyMap :
    homologyδ φ i ≫ homologyMap φ (i + 1) = 0 :=
  homotopyCofiber.homologyδ_comp_homologyMap φ _ i (i + 1) rfl

/-- **The homology sequence of a mapping cone** is exact at `H^i(G)`. -/
theorem exact_homologyMap_homologyMap_inr :
    (ShortComplex.mk _ _ (homologyMap_comp_homologyMap_inr φ i)).Exact :=
  homotopyCofiber.exact_homologyMap_homologyMap_inr φ (fun a ↦ ⟨a - 1, by simp⟩) i

/-- **The homology sequence of a mapping cone** is exact at `H^i(mappingCone φ)`. -/
theorem exact_homologyMap_inr_homologyδ :
    (ShortComplex.mk _ _ (homologyMap_inr_comp_homologyδ φ i)).Exact :=
  homotopyCofiber.exact_homologyMap_inr_homologyδ φ _ i (i + 1) rfl

/-- **The homology sequence of a mapping cone** is exact at `H^(i + 1)(F)`. -/
theorem exact_homologyδ_homologyMap :
    (ShortComplex.mk _ _ (homologyδ_comp_homologyMap φ i)).Exact :=
  homotopyCofiber.exact_homologyδ_homologyMap φ _ i (i + 1) rfl

variable {F' G' : CochainComplex A ℤ} (φ' : F' ⟶ G') (a : F ⟶ F') (b : G ⟶ G')
  (comm : φ ≫ b = a ≫ φ')

/-- The map to the homology of a mapping cone is natural in the morphism. -/
@[reassoc]
lemma homologyMap_inr_comp_homologyMap_map :
    homologyMap (inr φ) i ≫ homologyMap (map φ φ' a b comm) i =
      homologyMap b i ≫ homologyMap (inr φ') i := by
  rw [← homologyMap_comp, ← homologyMap_comp, map_eq_mapOfHomotopy,
    triangleMapOfHomotopy_comm₂]

/-- The connecting map of the homology sequence of a mapping cone is natural in the morphism. -/
@[reassoc]
lemma homologyMap_map_comp_homologyδ :
    homologyMap (map φ φ' a b comm) i ≫ homologyδ φ' i = homologyδ φ i ≫ homologyMap a (i + 1) := by
  rw [← mapArrowHom_eq_map]
  exact homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ φ _ φ' _ i (i + 1) rfl

end CochainComplex.mappingCone
