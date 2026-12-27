/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Sesquilinear
public import TauCeti.Algebra.TemperleyLieb.Category.Adjoint
public import TauCeti.Algebra.TemperleyLieb.Category.Gram

/-!
# Hermitian forms on the Temperley–Lieb cell modules

The half-diagram basis defines a real structure when the loop value is real. Conjugating
the first argument of the usual cell form gives a Hermitian form for which the adjoint
of the action of a diagram algebra element is the action of its diagram adjoint.
The identification of Gram matrices in `CellularBasis.toMatrix₂_cellBasis_cellSesqForm`
allows the same integral polynomial to compute both determinants at every specialization,
including singular parameters.

For the bilinear form on half-diagrams see D. Ridout and Y. Saint-Aubin, *Standard modules,
induction and the structure of the Temperley–Lieb algebra*, §§3–4.
-/

public section

namespace TauCeti.TLAlg

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}
variable [StarRing R] [hδ : Fact (IsSelfAdjoint δ)] (k : Fin (n + 1))

/-- At a self-adjoint loop value every half-diagram Gram entry is self-adjoint. -/
theorem isSelfAdjoint_gramMatrix_cellularBasis (s t : HalfDiagram n k) :
    IsSelfAdjoint ((cellularBasis R δ n).gramMatrix k s t) :=
  (cellularBasis R δ n).isSelfAdjoint_gramMatrix k
    (mapRingHom (starRingEnd R) hδ.out.star_eq n) (mapRingHom_smul _ _)
    (mapRingHom_cellularBasis_basis _ _) s t

/-- The sesquilinear form on half-diagrams is Hermitian at a self-adjoint loop value. -/
theorem isSymm_cellSesqForm_cellularBasis :
    ((cellularBasis R δ n).cellSesqForm k).IsSymm :=
  ((cellularBasis R δ n).isSymm_cellSesqForm_iff k).mpr
    (isSelfAdjoint_gramMatrix_cellularBasis k)

/-- Conjugating half-diagram coordinates intertwines the action with coefficient conjugation
on diagrams. -/
@[simp]
theorem coordConj_smul_cellularBasis (a : TLAlg R δ n) (x : (cellularBasis R δ n).CellModule k) :
    ((cellularBasis R δ n).cellBasis k).coordConj (a • x) =
      conjEquivOfStarEq hδ.out.star_eq n a • ((cellularBasis R δ n).cellBasis k).coordConj x := by
  rw [conjEquivOfStarEq_apply]
  exact (cellularBasis R δ n).coordConj_smul k
    (mapRingHom (starRingEnd R) hδ.out.star_eq n) (mapRingHom_smul _ _)
    (mapRingHom_cellularBasis_basis _ _) a x

/-- **Adjoint invariance of the Hermitian cell form.** Moving an algebra element to the
second argument both reflects the diagram and conjugates its coefficients. -/
theorem cellSesqForm_cellularBasis_smul (a : TLAlg R δ n)
    (x y : (cellularBasis R δ n).CellModule k) :
    (cellularBasis R δ n).cellSesqForm k (a • x) y =
      (cellularBasis R δ n).cellSesqForm k x (adjoint a • y) := by
  rw [CellularBasis.cellSesqForm_smul _ _ (mapRingHom (starRingEnd R) hδ.out.star_eq n)
    (mapRingHom_smul _ _) (mapRingHom_cellularBasis_basis _ _), cellularBasis_antiInvolution_apply,
    MulOpposite.unop_op, adjoint_eq_star_conjEquivOfStarEq, conjEquivOfStarEq_apply]

end TauCeti.TLAlg
