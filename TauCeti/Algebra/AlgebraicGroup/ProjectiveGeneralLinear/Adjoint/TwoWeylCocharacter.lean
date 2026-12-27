/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.TwoWeylCocharacter
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Adjoint.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Base
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.Lie.GeneralLinear.Borel

/-!
# The parabolic subgroup of `2ρ^∨` in the projective general linear group

For the diagonal torus of `PGL_{r+1}` and the base of simple roots `ε_i - ε_(i+1)`, let `2ρ^∨` be
the sum of the positive coroots. This file computes the Lie algebra of the dynamic parabolic
subgroup `P(2ρ^∨)` with values in any algebra `B`: the tangent vector given by a matrix `A` over `B`
lies in it exactly when `A` is upper triangular. The condition does not depend on the choice of `A`,
which is determined up to a scalar matrix.

The weight of the matrix unit `E_ij` for `2ρ^∨` is `2 (j - i)`, and the Lie algebra of `P(2ρ^∨)` is
the scalar extension to `B` of the part of nonnegative weight.

## Main results

*
  `TauCeti.ProjectiveGeneralLinear.tangentOfMatrix_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff`:
  the Lie algebra of `P(2ρ^∨)` consists of the tangent vectors of upper triangular matrices.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21.
* The analogous statement for `GL_(n+1)`, over the base ring, is
  `TauCeti.GeneralLinear.lieSubalgebra_parabolicDefiningHopfIdeal_twoWeylCocharacter`.
-/

public section

open Matrix TensorProduct

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.ProjectiveGeneralLinear

universe u v

variable {R : Type u} [CommRing R] {r : ℕ}
  [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra (r + 1) R))]

/-- The adjoint weight spaces of the characters which pair nonnegatively with `2ρ^∨` lie in the
filtration step of nonnegative weights. -/
private theorem adjointWeightSpace_le_weightFiltration {χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hχ : 0 ≤ DiagonalizableGroup.pairing χ
      ((diagonalRootDatum.{u} r).twoWeylCocharacter (diagonalRootBase r))) :
    Derivation.adjointWeightSpace (diagonalTorusCoordinateMap r R).hom χ ≤
      ((diagonalTorusCoordinateMap r R).hom.cocharacter
        ((diagonalRootDatum.{u} r).twoWeylCocharacter (diagonalRootBase r))).weightFiltration
          (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra (r + 1) R))) 0 :=
  (Derivation.adjointWeightSpace_eq_weightSpace _ χ).le.trans <|
    (le_iSup₂_of_le χ hχ le_rfl).trans (BialgHom.weightFiltration_cocharacter _ _ _ 0).ge

/-- The matrix units `E_ij` with `i ≤ j` have nonnegative weight for `2ρ^∨`. -/
private theorem tangentOfMatrix_single_mem_weightFiltration {i j : Fin (r + 1)} (hij : i ≤ j) :
    (Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
        (tangentOfMatrix (r + 1) (single i j 1)) ∈
      ((diagonalTorusCoordinateMap r R).hom.cocharacter
        ((diagonalRootDatum.{u} r).twoWeylCocharacter (diagonalRootBase r))).weightFiltration
          (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra (r + 1) R))) 0 := by
  obtain rfl | hij := hij.eq_or_lt
  · refine adjointWeightSpace_le_weightFiltration (χ := 1) (by simp)
      (mem_adjointWeightSpace_one_of_isDiag ?_)
    rw [← diagonal_single]
    exact isDiag_diagonal _
  · let p : SplitTorus.CoordinateRootIndex (Fin (r + 1)) := ⟨(i, j), hij.ne⟩
    refine adjointWeightSpace_le_weightFiltration
      (χ := .ofAdd ((diagonalRootDatum.{u} r).root p)) ?_ ?_
    · rwa [RootPairing.pairing_ofAdd_root_twoWeylCocharacter_nonneg_iff, mem_posRoots,
        diagonalRootBase_isPos_iff]
    · rw [← cotangentLinearEquiv_rootVector p, LinearEquiv.symm_apply_apply]
      exact rootVector_mem_adjointWeightSpace p

/-- The tangent vectors of nonnegative weight for `2ρ^∨` are given by upper triangular matrices. -/
private theorem weightFiltration_le_map_upperTriangular :
    ((diagonalTorusCoordinateMap r R).hom.cocharacter
        ((diagonalRootDatum.{u} r).twoWeylCocharacter (diagonalRootBase r))).weightFiltration
          (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra (r + 1) R))) 0 ≤
      (upperTriangular R (Fin (r + 1))).toSubmodule.map
        ((Derivation.cotangentLinearEquiv (R := R) (B := R)).symm.toLinearMap ∘ₗ
          (tangentOfMatrix (R := R) (B := R) (r + 1)).toLinearMap) := by
  refine (BialgHom.weightFiltration_cocharacter _ _ _ 0).le.trans (iSup₂_le fun χ hχ v hv ↦ ?_)
  replace hv := (Derivation.adjointWeightSpace_eq_weightSpace _ χ).ge hv
  obtain ⟨X, hX⟩ := tangentOfMatrix_surjective (r + 1) (Derivation.cotangentLinearEquiv v)
  obtain rfl := (LinearEquiv.symm_apply_eq _).2 hX
  refine ⟨X, mem_upperTriangular_iff.2 fun i j hij ↦ ?_, rfl⟩
  refine apply_eq_zero_of_mem_adjointWeightSpace (p := ⟨(i, j), hij.ne'⟩) hv ?_
  rintro rfl
  rw [RootPairing.pairing_ofAdd_root_twoWeylCocharacter_nonneg_iff, mem_posRoots,
    diagonalRootBase_isPos_iff] at hχ
  exact hχ.not_gt hij

variable {B : Type v} [CommRing B] [Algebra R B]

/-- **The Lie algebra of `P(2ρ^∨)` in `PGL_{r+1}` consists of the upper triangular matrices**, over
every coefficient algebra `B`: the tangent vector of a matrix `A` lies in it exactly when `A` is
upper triangular. -/
theorem tangentOfMatrix_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) B} :
    tangentOfMatrix (R := R) (r + 1) A ∈ (Cocharacter.parabolicDefiningHopfIdeal
      ((diagonalTorusCoordinateMap r R).hom.cocharacter
        ((diagonalRootDatum.{u} r).twoWeylCocharacter
          (diagonalRootBase r)))).lieSubalgebra (B := B) ↔
      A.IsUpperTriangular := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Derivation.tangentScalarExtensionEquiv.surjective
      (tangentOfMatrix (R := R) (r + 1) A)
    rw [← hx,
      BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff] at h
    have hle : (upperTriangular R (Fin (r + 1))).toSubmodule.map
        ((Derivation.cotangentLinearEquiv (R := R) (B := R)).symm.toLinearMap ∘ₗ
          (tangentOfMatrix (R := R) (B := R) (r + 1)).toLinearMap) ≤
        Submodule.comap (TensorProduct.mk R B _ 1)
          ((((upperTriangular B (Fin (r + 1))).toSubmodule.map
            (tangentOfMatrix (R := R) (B := B) (r + 1)).toLinearMap).comap
              Derivation.tangentScalarExtensionEquiv.toLinearMap).restrictScalars R) := by
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨(1 : B) • X.map (algebraMap R B), mem_upperTriangular_iff.2 fun i j hij ↦ by
        simp [mem_upperTriangular_iff.1 hX i j hij],
        (tangentScalarExtensionEquiv_tmul_tangentOfMatrix _ 1 X).symm⟩
    obtain ⟨A', hA', h'⟩ := (Submodule.baseChange_le_iff_le_comap ..).2
      (weightFiltration_le_map_upperTriangular.trans hle) h
    obtain ⟨c, rfl⟩ := (tangentOfMatrix_eq_iff (r + 1)).1 (hx.symm.trans h'.symm)
    exact BlockTriangular.add (mem_upperTriangular_iff_blockTriangular.1 hA')
      (blockTriangular_diagonal _)
  · intro hA
    rw [matrix_eq_sum_single A, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_sum]
    refine sum_mem fun j _ ↦ ?_
    obtain hij | hij := le_or_gt i j
    · have hs : single i j (A i j) = A i j • (single i j (1 : R)).map (algebraMap R B) := by simp
      rw [hs, ← tangentScalarExtensionEquiv_tmul_tangentOfMatrix,
        BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff]
      exact Submodule.tmul_mem_baseChange_of_mem _ (tangentOfMatrix_single_mem_weightFiltration hij)
    · rw [hA hij, single_zero, map_zero]
      exact zero_mem _

end TauCeti.ProjectiveGeneralLinear
