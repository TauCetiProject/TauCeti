/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.TitsSystem
import TauCeti.GroupTheory.TitsSystem.Parabolic.Normalizer

/-!
# Pointwise normalizers of closed overgroups of the upper-triangular subgroup of `SLₙ₊₁`

A closed subgroup scheme of `SLₙ₊₁` containing the upper-triangular subgroup has no additional
rational points in its normalizer: its defining Hopf ideal is fixed by conjugation by a rational
point `g` exactly when `g` belongs to the subgroup. Equivalently, the stabilizer of that ideal
under the rational-point conjugation action is the subgroup of rational points it cuts out. In
particular the upper-triangular Borel subgroup of `SLₙ₊₁` is its own normalizer on rational points,
which is the hypothesis of the classification of equivariant morphisms between quotients by
overgroups of a Borel subgroup
(`HopfIdeal.IsBorelOverAlgClosed.isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap`).

The point subgroup is self-normalizing by the special-linear Tits system and
`TitsSystem.normalizer_eq_of_subgroupB_le`. The converse at the level of ideals uses conjugation on
all value algebras, not point separation, so no smoothness or reducedness assumption on the closed
subgroup is required, even in positive characteristic. These are pointwise statements, not
assertions about normalizer subgroup schemes.

The unit group of the field is assumed nontrivial, as required by the Tits system built from the
monomial matrices. In particular this applies over algebraically closed fields.

## Main declarations

* `TauCeti.SpecialLinear.UpperTriangular.normalizer_quotientPointsSubgroup`: the rational points
  of a closed overgroup of the upper-triangular subgroup form a self-normalizing subgroup.
* `TauCeti.SpecialLinear.UpperTriangular.conjugate_eq_self_iff`: a rational point fixes the
  defining ideal of such an overgroup exactly when it is one of its rational points.
* `TauCeti.SpecialLinear.UpperTriangular.stabilizer_eq_quotientPointsSubgroup`: the same statement
  for the conjugation action on Hopf ideals.
* `TauCeti.SpecialLinear.UpperTriangular.conjugate_eq_conjugate_iff_inv_mul_mem`: two rational
  conjugates of such an overgroup coincide exactly when the conjugating points lie in the same
  coset of its rational points.

## References

* T. A. Springer, *Linear Algebraic Groups*, second edition (1998), §8.3.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.49.
* The argument is the special-linear counterpart of
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Normalizer`.
-/

public section

namespace TauCeti.SpecialLinear.UpperTriangular

universe u

variable {k : Type u} [Field k] [Nontrivial kˣ] {n : ℕ}
variable (I : HopfIdeal k (SpecialLinear.coordinateHopfAlgebra k (n + 1)))

/-- The rational-point subgroup of any closed overgroup of the upper-triangular subgroup of
`SLₙ₊₁` is self-normalizing. No reducedness hypothesis on the subgroup scheme is needed. -/
theorem normalizer_quotientPointsSubgroup (hI : I ≤ definingHopfIdeal k (n + 1)) :
    Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup (SpecialLinear.coordinateHopfAlgebra k (n + 1)) I
          (CommAlgCat.of k k) : Set _) =
      CommHopfAlgCat.quotientPointsSubgroup (SpecialLinear.coordinateHopfAlgebra k (n + 1)) I
        (CommAlgCat.of k k) := by
  let e := SpecialLinear.pointsMulEquiv (R := k) (A := k) (n + 1)
  let P := CommHopfAlgCat.quotientPointsSubgroup
    (SpecialLinear.coordinateHopfAlgebra k (n + 1)) I (CommAlgCat.of k k)
  have hB : (slTitsSystem k n).subgroupB ≤ P.map e.toMonoidHom := by
    rw [slTitsSystem_subgroupB]
    intro g hg
    apply Subgroup.mem_map_equiv.mpr
    exact CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ hI _
      ((mem_definingPointsSubgroup_iff k (n + 1) _).mpr (by simpa [e] using hg))
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [Subgroup.map_equiv_normalizer_eq, (slTitsSystem k n).normalizer_eq_of_subgroupB_le hB]

/-- A rational point fixes the defining ideal of a closed overgroup of the upper-triangular
subgroup of `SLₙ₊₁` exactly when it belongs to that closed subgroup. -/
theorem conjugate_eq_self_iff (hI : I ≤ definingHopfIdeal k (n + 1))
    (g : WithConv (SpecialLinear.coordinateHopfAlgebra k (n + 1) →ₐ[k] k)) :
    I.conjugate g = I ↔
      g ∈ CommHopfAlgCat.quotientPointsSubgroup (SpecialLinear.coordinateHopfAlgebra k (n + 1)) I
        (CommAlgCat.of k k) := by
  refine ⟨fun hg ↦ ?_, I.conjugate_eq_self_of_mem_quotientPointsSubgroup⟩
  rw [← normalizer_quotientPointsSubgroup I hI]
  exact I.mem_normalizer_quotientPointsSubgroup_of_conjugate_eq_self g hg

/-- Under rational-point conjugation, the stabilizer of the ideal of a closed overgroup of the
upper-triangular subgroup of `SLₙ₊₁` is precisely its subgroup of rational points. -/
theorem stabilizer_eq_quotientPointsSubgroup (hI : I ≤ definingHopfIdeal k (n + 1)) :
    MulAction.stabilizer (WithConv (SpecialLinear.coordinateHopfAlgebra k (n + 1) →ₐ[k] k)) I =
      CommHopfAlgCat.quotientPointsSubgroup (SpecialLinear.coordinateHopfAlgebra k (n + 1)) I
        (CommAlgCat.of k k) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, HopfIdeal.smul_eq_conjugate, conjugate_eq_self_iff I hI]

/-- Two rational conjugates of a closed overgroup of the upper-triangular subgroup of `SLₙ₊₁`
coincide exactly when the conjugating points agree modulo its rational points. For the
upper-triangular subgroup itself, the conjugates `g B g⁻¹` are thus indexed by the cosets
`g B(k)`. -/
theorem conjugate_eq_conjugate_iff_inv_mul_mem (hI : I ≤ definingHopfIdeal k (n + 1))
    (g h : WithConv (SpecialLinear.coordinateHopfAlgebra k (n + 1) →ₐ[k] k)) :
    I.conjugate g = I.conjugate h ↔
      g⁻¹ * h ∈ CommHopfAlgCat.quotientPointsSubgroup
        (SpecialLinear.coordinateHopfAlgebra k (n + 1)) I (CommAlgCat.of k k) := by
  rw [← conjugate_eq_self_iff I hI, HopfIdeal.conjugate_mul]
  refine ⟨fun hgh ↦ by rw [← hgh, HopfIdeal.conjugate_inv_conjugate], fun hgh ↦ ?_⟩
  simpa only [HopfIdeal.conjugate_conjugate_inv, eq_comm] using
    congrArg (HopfIdeal.conjugate · g) hgh

end TauCeti.SpecialLinear.UpperTriangular
