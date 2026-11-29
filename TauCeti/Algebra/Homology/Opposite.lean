/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.Opposite

/-!
# Opposite complexes: cycles and naturality of the homology of an unopposite complex

For a homological complex `K` in an opposite category `Vᵒᵖ`, Mathlib identifies the homology of
the complex `K.unop` in `V` with the unopposite of the homology of `K`
(`HomologicalComplex.homologyUnop`), and proves that the analogous identification
`HomologicalComplex.homologyOp` is natural (`HomologicalComplex.homologyOp_hom_naturality`).
This file records the naturality of `homologyUnop` itself.

It is what lets a morphism of chain complexes of projectives, read through the contravariant
functor `Hom(-, Y)`, be compared with the induced map on the cohomology of the `Hom`-complexes:
Mathlib's computation of `Ext` from a projective resolution passes through `homologyUnop`.

Mathlib also identifies the cycles of `K.op` in degree `i` with the opposite of the opcycles of
`K` (`HomologicalComplex.cyclesOpIso`). Under this identification the inclusion of the cycles of
`K.op` is the opposite of the projection of `K` onto its opcycles.

## Main results

* `HomologicalComplex.cyclesOpIso_inv_op_iCycles`: the inverse of `cyclesOpIso`, followed by
  the inclusion of the cycles of `K.op`, is the opposite of the projection onto the opcycles.
* `TauCeti.HomologicalComplex.homologyUnop_inv_naturality`: the inverse of `homologyUnop` is
  natural in the complex.
-/

public section

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

variable {V : Type*} [Category* V] [Limits.HasZeroMorphisms V] {ι : Type*} {c : ComplexShape ι}

/-- Under the identification `cyclesOpIso` of the cycles of `K.op` in degree `i` with the opposite
of the opcycles of `K`, the inclusion of the cycles of `K.op` is the opposite of the projection of
`K` onto its opcycles. -/
@[reassoc (attr := simp)]
lemma cyclesOpIso_inv_op_iCycles (K : HomologicalComplex V c) (i : ι) [K.HasHomology i] :
    (K.cyclesOpIso i).inv ≫ K.op.iCycles i = (K.pOpcycles i).op :=
  (K.sc i).cyclesOpIso_inv_op_iCycles

end HomologicalComplex

namespace TauCeti.HomologicalComplex

variable {V : Type*} [Category* V] [Limits.HasZeroMorphisms V] {ι : Type*} {c : ComplexShape ι}

/-- **`homologyUnop` is natural.** For a morphism `φ : K ⟶ L` of complexes in `Vᵒᵖ`, the square
comparing the unopposite of `homologyMap φ` with the homology map of the unopposite morphism
`L.unop ⟶ K.unop` commutes. -/
@[reassoc]
theorem homologyUnop_inv_naturality {K L : HomologicalComplex Vᵒᵖ c} (φ : K ⟶ L) (i : ι)
    [K.HasHomology i] [L.HasHomology i] :
    (homologyMap φ i).unop ≫ (K.homologyUnop i).inv =
      (L.homologyUnop i).inv ≫ homologyMap ((unopFunctor _ _).map φ.op) i := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  -- `homologyUnop` is by definition the unopposite of `homologyOp` of the unopposite complex, and
  -- applying `opFunctor` to the unopposite of `φ` gives back `φ` definitionally.
  exact congrArg Quiver.Hom.unop (homologyOp_hom_naturality ((unopFunctor _ _).map φ.op) i)

end TauCeti.HomologicalComplex
