/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Cellular.Basic
public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Last.Defect

/-!
# Restriction of Temperley–Lieb Gram matrices

Deleting the last boundary point of a half-diagram splits the cell basis into those whose last
point is a defect and those whose last point ends an arc. Adjoining a last defect to two
half-diagrams adds a straight strand on the right of the diagram obtained by gluing them
(`TauCeti.TLDiagram.mk_glue_lastDefectEquiv_symm`). Consequently, on the half-diagrams whose last
point is a defect, the Gram matrix of the cell with `k + 1` through strands of the algebra on
`n + 1` strands is the Gram matrix of the cell with `k` through strands of the algebra on `n`
strands (`TauCeti.TLAlg.gramMatrix_cellularBasis_lastDefectEquiv_symm`). This holds over every
commutative ring and at every loop value.

## Main results

* `TauCeti.TLAlg.gramMatrix_cellularBasis_lastDefectEquiv_symm`: the Gram matrix restricts to the
  smaller Gram matrix on the half-diagrams with a last defect.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §4.
-/

public section

namespace TauCeti

namespace TLAlg

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- **Restricting the Gram matrix to half-diagrams with a last defect.** Over any commutative
ring `R` and at every loop value `δ`, take two half-diagrams `t` and `u` on `n` points with
`k` defects and adjoin a defect after the last point of each. Their entry in the Gram matrix of
the cell with `k + 1` through strands on `n + 1` strands equals the original entry: the added
defects are joined by one additional through strand and create no circle. -/
@[simp]
theorem gramMatrix_cellularBasis_lastDefectEquiv_symm (k : Fin (n + 1))
    (t u : HalfDiagram n k) :
    (cellularBasis R δ (n + 1)).gramMatrix k.succ
        ((HalfDiagram.lastDefectEquiv n k).symm t).val
        ((HalfDiagram.lastDefectEquiv n k).symm u).val =
      (cellularBasis R δ n).gramMatrix k t u := by
  have hid : ((HalfDiagram.lastDefectEquiv k k).symm (HalfDiagram.id k)).val =
      HalfDiagram.id (k + 1) :=
    Subsingleton.elim _ _
  have hu := TLDiagram.mk_glue_lastDefectEquiv_symm (HalfDiagram.id k) u 0
  have ht := TLDiagram.mk_glue_lastDefectEquiv_symm t (HalfDiagram.id k) 0
  rw [hid] at hu ht
  rw [gramMatrix_cellularBasis, gramMatrix_cellularBasis]
  simp only [Fin.val_succ]
  rw [hu, ht, TLDiagram.tensor_comp_tensor, TLDiagram.id_comp,
    TLDiagram.through_tensor_id_one, TLDiagram.circles_tensor, TLDiagram.circles_id, add_zero]
  simp only [Nat.add_right_cancel_iff]

end TLAlg

end TauCeti
