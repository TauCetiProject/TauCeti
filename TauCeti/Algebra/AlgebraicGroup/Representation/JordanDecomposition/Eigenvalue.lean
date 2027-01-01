/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.EigenvalueGroup
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.Eigenspace.Commute
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Eigenvalues of the semisimple part of a point

Let `G = Spec H` be an affine group over a perfect field `k` and let `g ∈ G(k)`. On every
representation of `G`, the point `g` and its semisimple part have the same maximal generalized
eigenspaces for the scalars in `k`, hence the same eigenvalues in `k`: the unipotent part commutes
with the semisimple part and acts locally unipotently. In particular the two points have the same
eigenvalue group `TauCeti.HopfAlgebra.eigenvalueSubgroup`.

On a finite-dimensional representation the two also have the same characteristic polynomial. So a
point with values in an extension field `K` of characteristic zero is mixed exactly when its
semisimple part is.

## Main results

* `TauCeti.HopfAlgebra.maxGenEigenspace_basePointsRepresentation_semisimplePart`: the maximal
  generalized eigenspaces.
* `TauCeti.HopfAlgebra.hasEigenvalue_basePointsRepresentation_semisimplePart_iff`: the eigenvalues.
* `TauCeti.HopfAlgebra.hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff`: the
  eigenvalues of a conjugate of the semisimple part.
* `TauCeti.HopfAlgebra.exists_hasEigenvalue_pow_eq_of_isConj_semisimplePart_pow`: over an
  algebraically closed field, points whose semisimple parts have conjugate `n`-th powers, for some
  `n ≠ 0`, have the same eigenvalues up to `n`-th roots of unity.
* `TauCeti.HopfAlgebra.eigenvalueSubgroup_semisimplePart`: the eigenvalue group.
* `TauCeti.HopfAlgebra.isMixedPoint_semisimplePart_iff`: mixedness. In particular mixedness depends
  only on the conjugacy class of the semisimple part
  (`TauCeti.HopfAlgebra.isMixedPoint_iff_of_isConj_semisimplePart`).

## References

* A. Borel, *Linear Algebraic Groups*, second edition, Springer (1991), §4.4.
-/

public section

open WithConv

namespace TauCeti

namespace HopfAlgebra

universe u

variable {k H : Type u} [Field k] [PerfectField k] [CommRing H] [_root_.HopfAlgebra k H]
  (g : WithConv (H →ₐ[k] k)) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] (μ : k)

/-- On every representation, a point and its semisimple part have the same maximal generalized
eigenspaces. -/
@[simp]
theorem maxGenEigenspace_basePointsRepresentation_semisimplePart :
    (Comodule.basePointsRepresentation (R := k) (H := H) M
      (Point.semisimplePart k H k g)).maxGenEigenspace μ =
      (Comodule.basePointsRepresentation (R := k) (H := H) M g).maxGenEigenspace μ := by
  have hu : IsUnipotentPoint (Point.unipotentPart k H k g) :=
    Point.isUnipotentPoint_unipotentPart k H k g
  have h := ((Point.commute_semisimplePart_unipotentPart k H k g).map
    (Comodule.basePointsRepresentation (R := k) (H := H) M)).maxGenEigenspace_mul
      (hu.maxGenEigenspace_basePointsRepresentation_one_eq_top M) μ
  rw [← map_mul, Point.semisimplePart_mul_unipotentPart] at h
  exact h.symm

/-- On every representation, a point and its semisimple part have the same eigenvalues. -/
@[simp]
theorem hasEigenvalue_basePointsRepresentation_semisimplePart_iff :
    (Comodule.basePointsRepresentation (R := k) (H := H) M
      (Point.semisimplePart k H k g)).HasEigenvalue μ ↔
      (Comodule.basePointsRepresentation (R := k) (H := H) M g).HasEigenvalue μ := by
  rw [← Module.End.maxGenEigenspace_ne_bot_iff, ← Module.End.maxGenEigenspace_ne_bot_iff,
    maxGenEigenspace_basePointsRepresentation_semisimplePart]

/-- On every representation, a point has the same eigenvalues as every conjugate of its semisimple
part. -/
theorem hasEigenvalue_basePointsRepresentation_conj_semisimplePart_iff (x : WithConv (H →ₐ[k] k)) :
    (Comodule.basePointsRepresentation (R := k) (H := H) M
      (x * Point.semisimplePart k H k g * x⁻¹)).HasEigenvalue μ ↔
      (Comodule.basePointsRepresentation (R := k) (H := H) M g).HasEigenvalue μ := by
  rw [← Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation,
    Comodule.hasEigenvalue_endOfPoint_mul_mul_inv_iff,
    Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation,
    hasEigenvalue_basePointsRepresentation_semisimplePart_iff]

/-- Over an algebraically closed field, if the semisimple parts of `g` and `g'` have conjugate
`n`-th powers for some `n ≠ 0`, then on every representation each eigenvalue of `g` has the same
`n`-th power as some eigenvalue of `g'`. -/
theorem exists_hasEigenvalue_pow_eq_of_isConj_semisimplePart_pow {k H : Type u} [Field k]
    [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H] {g g' : WithConv (H →ₐ[k] k)}
    {n : ℕ} (hn : n ≠ 0)
    (h : IsConj (Point.semisimplePart k H k g ^ n) (Point.semisimplePart k H k g' ^ n))
    {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] {μ : k}
    (hμ : (Comodule.basePointsRepresentation (R := k) (H := H) M g).HasEigenvalue μ) :
    ∃ ν, ν ^ n = μ ^ n ∧
      (Comodule.basePointsRepresentation (R := k) (H := H) M g').HasEigenvalue ν := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have hpow := ((hasEigenvalue_basePointsRepresentation_semisimplePart_iff g M μ).2 hμ).pow n
  rw [← map_pow, ← Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation,
    ← Comodule.hasEigenvalue_endOfPoint_mul_mul_inv_iff c, hc,
    Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation, map_pow] at hpow
  obtain ⟨ν, hν, h'⟩ := hpow.exists_pow_eq hn
  exact ⟨ν, hν, (hasEigenvalue_basePointsRepresentation_semisimplePart_iff g' M ν).1 h'⟩

/-- A point and its semisimple part have the same eigenvalue group. -/
@[simp]
theorem eigenvalueSubgroup_semisimplePart :
    eigenvalueSubgroup (Point.semisimplePart k H k g) = eigenvalueSubgroup g := by
  have h (M : FGComoduleCat.{u, u, u} k H) (z : kˣ) :
      (Comodule.basePointsRepresentation (R := k) (H := H) M
        (Point.semisimplePart k H k g)).HasEigenvalue (z : k) ↔
      (Comodule.basePointsRepresentation (R := k) (H := H) M g).HasEigenvalue (z : k) :=
    hasEigenvalue_basePointsRepresentation_semisimplePart_iff g M z
  ext z
  constructor <;> intro hz
  · obtain ⟨M, hM⟩ := exists_hasEigenvalue_of_mem_eigenvalueSubgroup hz
    exact mem_eigenvalueSubgroup_of_hasEigenvalue ((h M z).mp hM)
  · obtain ⟨M, hM⟩ := exists_hasEigenvalue_of_mem_eigenvalueSubgroup hz
    exact mem_eigenvalueSubgroup_of_hasEigenvalue ((h M z).mpr hM)

/-- A point is mixed exactly when its semisimple part is: on every representation, the two have the
same characteristic polynomial. -/
@[simp]
theorem isMixedPoint_semisimplePart_iff {k H K : Type u} [Field k] [CommRing H]
    [_root_.HopfAlgebra k H] [Field K] [PerfectField K] [Algebra k K] [Algebra ℚ K] {q : ℝ}
    {g : WithConv (H →ₐ[k] K)} :
    IsMixedPoint q (Point.semisimplePart k H K g) ↔ IsMixedPoint q g := by
  have h (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M] :
      IsMixed q (Comodule.endOfPoint M (Point.semisimplePart k H K g).ofConv) ↔
        IsMixed q (Comodule.endOfPoint M g.ofConv) := by
    refine isMixed_iff_of_charpoly_eq ?_
    rw [Point.endOfPoint_semisimplePart k H K g (FGComoduleCat.of (R := k) (C := H) M),
      LinearMap.GeneralLinearGroup.charpoly_semisimplePart,
      LinearMap.GeneralLinearGroup.val_ofLinearEquiv, Comodule.pointsAction_toLinearMap]
  simp only [isMixedPoint_def, h]

/-- Points with conjugate semisimple parts are mixed at the same time. -/
theorem isMixedPoint_iff_of_isConj_semisimplePart {k H K : Type u} [Field k] [CommRing H]
    [_root_.HopfAlgebra k H] [Field K] [PerfectField K] [Algebra k K] [Algebra ℚ K] {q : ℝ}
    {g g' : WithConv (H →ₐ[k] K)}
    (h : IsConj (Point.semisimplePart k H K g) (Point.semisimplePart k H K g')) :
    IsMixedPoint q g ↔ IsMixedPoint q g' := by
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  rw [← isMixedPoint_semisimplePart_iff (g := g'), ← hx, isMixedPoint_conj_iff,
    isMixedPoint_semisimplePart_iff]

end HopfAlgebra

end TauCeti
