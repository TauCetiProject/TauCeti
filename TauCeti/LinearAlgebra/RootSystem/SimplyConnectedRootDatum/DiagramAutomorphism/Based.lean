/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Word
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Based.Aut
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism.Orbit

/-!
# Diagram automorphisms preserve the positive roots

A symmetry `σ` of the Bourbaki-numbered Dynkin diagram of a valid `TauCeti.DynkinType` induces the
automorphism `TauCeti.DynkinType.rationalDiagramAut` of the rational root system, which carries
the simple root at node `i` to the simple root at node `σ i`. It therefore fixes the pinned base
`TauCeti.DynkinType.rationalBase`, so it is a based automorphism in the sense of
`RootPairing.Base.basedAut`, and the induced permutation `TauCeti.DynkinType.diagramRootPerm` of
the root enumeration maps the positive roots of that base onto themselves.

This is the root-datum fact behind the statement that a graph automorphism of a Chevalley group
carries positive root subgroups to positive root subgroups, and so preserves the Borel subgroup as
well as the torus.

## Main results

* `TauCeti.DynkinType.rationalDiagramAut_mem_basedAut`: the rational diagram automorphism fixes
  the pinned base.
* `TauCeti.DynkinType.diagramAut_mem_basedAut`: the diagram automorphism of the simply connected
  root datum fixes its pinned base.
* `TauCeti.DynkinType.image_diagramRootPerm_posRoots`: the induced permutation of the roots maps
  the positive roots onto themselves.
* `TauCeti.DynkinType.diagramRootPerm_mem_posRoots_iff` and
  `TauCeti.DynkinType.isPos_diagramRootPerm_iff`: a root is positive exactly when its image is.
* `TauCeti.DynkinType.weylGroupEquiv_diagramAut_simplyConnectedWeylWordProd`: the action of the
  diagram automorphism on the Weyl group permutes the letters of a word in the simple reflections.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §4.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.15.
-/

public section

namespace TauCeti.DynkinType

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-- **A diagram automorphism fixes the pinned base**: it carries the simple root at node `i` to
the simple root at node `σ i`, so it is a based automorphism of the rational root system. -/
theorem rationalDiagramAut_mem_basedAut :
    rationalDiagramAut ht hσ ∈ (t.rationalBase ht).basedAut := by
  refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr fun k hk => ?_
  obtain ⟨i, hi⟩ := (t.simpleSupportEquiv ht).surjective ⟨k, hk⟩
  have hk' : k = t.simpleIndex ht i := by rw [← coe_simpleSupportEquiv, hi]
  rw [hk', rationalDiagramAut_indexEquiv, diagramRootPerm_simpleIndex]
  exact simpleIndex_mem_support (σ i)

/-- **A diagram automorphism fixes the pinned base of the integral datum**: the automorphism
`TauCeti.DynkinType.diagramAut` of the simply connected root datum carries simple roots to simple
roots, so it is a based automorphism. -/
theorem diagramAut_mem_basedAut :
    diagramAut ht hσ ∈ (t.simplyConnectedBase ht).basedAut := by
  refine RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr fun k hk => ?_
  rw [diagramAut_indexEquiv]
  exact diagramRootPerm_mem_support ht hσ hk

/-- **A diagram automorphism permutes the positive roots**: the induced permutation of the root
enumeration maps the positive roots of the pinned base onto themselves. -/
@[simp] theorem image_diagramRootPerm_posRoots :
    diagramRootPerm ht hσ '' posRoots (t.rationalRootSystem ht) (t.rationalBase ht) =
      posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [← rationalDiagramAut_indexEquiv]
  exact RootPairing.Base.image_posRoots_of_mem_basedAut (rationalDiagramAut_mem_basedAut ht hσ)

/-- A root is positive exactly when its image under a diagram automorphism is positive. -/
theorem diagramRootPerm_mem_posRoots_iff {k : Fin t.numRoots} :
    diagramRootPerm ht hσ k ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) ↔
      k ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  conv_lhs => rw [← image_diagramRootPerm_posRoots ht hσ]
  exact (diagramRootPerm ht hσ).injective.mem_set_image

/-- A diagram automorphism preserves positivity of roots. -/
-- `TauCeti.mem_posRoots` rewrites membership in `posRoots` to `IsPos`, so this is the simp form.
@[simp] theorem isPos_diagramRootPerm_iff {k : Fin t.numRoots} :
    (t.rationalBase ht).IsPos (diagramRootPerm ht hσ k) ↔ (t.rationalBase ht).IsPos k := by
  simp only [← mem_posRoots]
  exact diagramRootPerm_mem_posRoots_iff ht hσ

/-- The action of the diagram automorphism on the Weyl group permutes the letters of a word in the
simple reflections. -/
@[simp]
theorem weylGroupEquiv_diagramAut_simplyConnectedWeylWordProd (l : List (Fin t.rank)) :
    (t.diagramAut ht hσ).weylGroupEquiv (t.simplyConnectedWeylWordProd ht l) =
      t.simplyConnectedWeylWordProd ht (l.map σ) := by
  simp only [simplyConnectedWeylWordProd_eq_prod_map, map_list_prod, List.map_map,
    Function.comp_def, RootPairing.Equiv.weylGroupEquiv_ofIdx, diagramAut_indexEquiv,
    diagramRootPerm_simpleIndex]

end TauCeti.DynkinType
