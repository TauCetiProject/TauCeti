/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.LinearAlgebra.JordanChevalley.Commuting
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.PointFaithful

/-!
# Jordan decomposition of commuting algebraic-group points

The Jordan decomposition of algebraic-group points respects commuting products. If two points
commute, then all of their reconstructed Jordan factors commute across the two decompositions,
and the semisimple and unipotent parts of their product are the corresponding products. In
particular the decomposition respects powers. It also respects conjugation.

The proof checks the linear result in every finite-dimensional comodule and then uses Tannakian
reconstruction to separate points. This compatibility is a standard structural property of the
pointwise Jordan decomposition.

## Main declarations

* `TauCeti.HopfAlgebra.Point.commute_semisimplePart_left_of_commute` and
  `TauCeti.HopfAlgebra.Point.commute_unipotentPart_left_of_commute`: each Jordan factor commutes
  with every point commuting with the original point.
* `TauCeti.HopfAlgebra.Point.commute_semisimplePart_semisimplePart_of_commute`: semisimple parts
  of commuting points commute.
* `TauCeti.HopfAlgebra.Point.commute_semisimplePart_unipotentPart_of_commute` and
  `TauCeti.HopfAlgebra.Point.commute_unipotentPart_semisimplePart_of_commute`: the two
  cross-commutation statements.
* `TauCeti.HopfAlgebra.Point.commute_unipotentPart_unipotentPart_of_commute`: unipotent parts of
  commuting points commute.
* `TauCeti.HopfAlgebra.Point.jordanDecomposition_mul_of_commute`: the ordered decomposition of a
  commuting product is the componentwise product.
* `TauCeti.HopfAlgebra.Point.semisimplePart_mul_of_commute` and
  `TauCeti.HopfAlgebra.Point.unipotentPart_mul_of_commute`: the two factor formulas.
* `TauCeti.HopfAlgebra.Point.semisimplePart_pow` and `TauCeti.HopfAlgebra.Point.unipotentPart_pow`:
  the factors of a power.
* `TauCeti.HopfAlgebra.Point.jordanDecomposition_mul_mul_inv`: the ordered decomposition of a
  conjugate, with the factor formulas `TauCeti.HopfAlgebra.Point.semisimplePart_mul_mul_inv` and
  `TauCeti.HopfAlgebra.Point.unipotentPart_mul_mul_inv`.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

open LinearMap WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra
namespace Point

universe u

variable (k H K : Type u) [Field k] [CommRing H] [_root_.HopfAlgebra k H]
  [Field K] [Algebra k K] [PerfectField K]

/-- The semisimple factor of a point commutes with every point that commutes with the original
point. -/
theorem commute_semisimplePart_left_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    Commute (semisimplePart k H K g) h := by
  apply (Tannaka.commute_iff_forall_ofLinearEquiv_pointsAction k H K).2
  intro M
  rw [ofLinearEquiv_pointsAction_semisimplePart]
  exact GeneralLinearGroup.commute_semisimplePart_left_of_commute
    ((GeneralLinearGroup.commute_ofLinearEquiv_iff _ _).2
      (hgh.map (Comodule.pointsAction M)))

/-- The unipotent factor of a point commutes with every point that commutes with the original
point. -/
theorem commute_unipotentPart_left_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    Commute (unipotentPart k H K g) h := by
  apply (Tannaka.commute_iff_forall_ofLinearEquiv_pointsAction k H K).2
  intro M
  rw [ofLinearEquiv_pointsAction_unipotentPart]
  exact GeneralLinearGroup.commute_unipotentPart_left_of_commute
    ((GeneralLinearGroup.commute_ofLinearEquiv_iff _ _).2
      (hgh.map (Comodule.pointsAction M)))

/-- The semisimple parts of two commuting algebraic-group points commute. -/
theorem commute_semisimplePart_semisimplePart_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    Commute (semisimplePart k H K g) (semisimplePart k H K h) :=
  commute_semisimplePart_left_of_commute k H K
    (commute_semisimplePart_left_of_commute k H K hgh.symm).symm

/-- The semisimple part of the first of two commuting points commutes with the unipotent part of
the second. -/
theorem commute_semisimplePart_unipotentPart_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    Commute (semisimplePart k H K g) (unipotentPart k H K h) :=
  commute_semisimplePart_left_of_commute k H K
    (commute_unipotentPart_left_of_commute k H K hgh.symm).symm

/-- The unipotent part of the first of two commuting points commutes with the semisimple part of
the second. -/
theorem commute_unipotentPart_semisimplePart_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    Commute (unipotentPart k H K g) (semisimplePart k H K h) :=
  commute_unipotentPart_left_of_commute k H K
    (commute_semisimplePart_left_of_commute k H K hgh.symm).symm

/-- The unipotent parts of two commuting algebraic-group points commute. -/
theorem commute_unipotentPart_unipotentPart_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    Commute (unipotentPart k H K g) (unipotentPart k H K h) :=
  commute_unipotentPart_left_of_commute k H K
    (commute_unipotentPart_left_of_commute k H K hgh.symm).symm

/-- The semisimple part of a product of commuting algebraic-group points is the product of their
semisimple parts. -/
theorem semisimplePart_mul_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    semisimplePart k H K (g * h) =
      semisimplePart k H K g * semisimplePart k H K h := by
  apply Tannaka.fgPoint_ext_of_forall_ofLinearEquiv_pointsAction k H K
  intro M
  simp only [ofLinearEquiv_pointsAction_semisimplePart, map_mul,
    GeneralLinearGroup.ofLinearEquiv_mul]
  exact GeneralLinearGroup.semisimplePart_mul_of_commute
    ((GeneralLinearGroup.commute_ofLinearEquiv_iff _ _).2
      (hgh.map (Comodule.pointsAction M)))

/-- The unipotent part of a product of commuting algebraic-group points is the product of their
unipotent parts. -/
theorem unipotentPart_mul_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    unipotentPart k H K (g * h) =
      unipotentPart k H K g * unipotentPart k H K h := by
  apply Tannaka.fgPoint_ext_of_forall_ofLinearEquiv_pointsAction k H K
  intro M
  simp only [ofLinearEquiv_pointsAction_unipotentPart, map_mul,
    GeneralLinearGroup.ofLinearEquiv_mul]
  exact GeneralLinearGroup.unipotentPart_mul_of_commute
    ((GeneralLinearGroup.commute_ofLinearEquiv_iff _ _).2
      (hgh.map (Comodule.pointsAction M)))

/-- The Jordan decomposition of a product of commuting algebraic-group points is the
componentwise product of their Jordan decompositions. -/
theorem jordanDecomposition_mul_of_commute
    {g h : WithConv (H →ₐ[k] K)} (hgh : Commute g h) :
    jordanDecomposition k H K (g * h) =
      (semisimplePart k H K g * semisimplePart k H K h,
        unipotentPart k H K g * unipotentPart k H K h) := by
  apply Prod.ext
  · simpa only [jordanDecomposition_fst] using
      semisimplePart_mul_of_commute k H K hgh
  · simpa only [jordanDecomposition_snd] using
      unipotentPart_mul_of_commute k H K hgh

/-- The semisimple part of a power of a point is the power of its semisimple part. -/
@[simp]
theorem semisimplePart_pow (g : WithConv (H →ₐ[k] K)) (n : ℕ) :
    semisimplePart k H K (g ^ n) = semisimplePart k H K g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, semisimplePart_one]
  | succ n ih =>
    rw [pow_succ, semisimplePart_mul_of_commute k H K (Commute.pow_self g n), ih, pow_succ]

/-- The unipotent part of a power of a point is the power of its unipotent part. -/
@[simp]
theorem unipotentPart_pow (g : WithConv (H →ₐ[k] K)) (n : ℕ) :
    unipotentPart k H K (g ^ n) = unipotentPart k H K g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, unipotentPart_one]
  | succ n ih =>
    rw [pow_succ, unipotentPart_mul_of_commute k H K (Commute.pow_self g n), ih, pow_succ]

/-- The Jordan decomposition of a conjugate of a point is the conjugate of its Jordan
decomposition. -/
theorem jordanDecomposition_mul_mul_inv (g h : WithConv (H →ₐ[k] K)) :
    jordanDecomposition k H K (h * g * h⁻¹) =
      (h * semisimplePart k H K g * h⁻¹, h * unipotentPart k H K g * h⁻¹) := by
  refine ((eq_jordanDecomposition_iff k H K _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩).symm
  · exact (isSemisimplePoint_def _).mp ((isSemisimplePoint_conj_iff _ h).mpr
      ((isSemisimplePoint_def _).mpr (isSemisimple_pointsAction_semisimplePart k H K g)))
  · exact (isUnipotentPoint_conj_iff _ h).mpr (isUnipotentPoint_unipotentPart k H K g)
  · exact (commute_semisimplePart_unipotentPart k H K g).map (MulAut.conj h)
  · rw [conj_mul, semisimplePart_mul_unipotentPart]

/-- The semisimple part of a conjugate of a point is the conjugate of its semisimple part. -/
@[simp]
theorem semisimplePart_mul_mul_inv (g h : WithConv (H →ₐ[k] K)) :
    semisimplePart k H K (h * g * h⁻¹) = h * semisimplePart k H K g * h⁻¹ := by
  rw [← jordanDecomposition_fst, jordanDecomposition_mul_mul_inv]

/-- The unipotent part of a conjugate of a point is the conjugate of its unipotent part. -/
@[simp]
theorem unipotentPart_mul_mul_inv (g h : WithConv (H →ₐ[k] K)) :
    unipotentPart k H K (h * g * h⁻¹) = h * unipotentPart k H K g * h⁻¹ := by
  rw [← jordanDecomposition_snd, jordanDecomposition_mul_mul_inv]

end Point
end TauCeti.HopfAlgebra
