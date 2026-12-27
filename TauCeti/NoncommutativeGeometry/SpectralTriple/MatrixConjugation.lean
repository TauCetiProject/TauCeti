/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SpectralTriple.FixedAlgebra
public import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.Conjugation
import Mathlib.Data.Matrix.Basis

/-!
# Coordinate conjugation and fixed matrices

`exists_mul_notMem_fixedSubmodule` gives a faithful real spectral triple in every finite
dimension at least two for which the fixed elements are not closed under multiplication.

The example uses the defining representation of a full matrix algebra. Coordinate conjugation with
zero Dirac operator gives a real structure of KO-dimension one. Its opposite action is
transpose. Already in dimension two, the symmetric matrices fail to be a subalgebra,
so the real-structure signs alone do not ensure multiplicative closure of fixed elements.
-/

public section

open Matrix MulOpposite

namespace TauCeti.SpectralTriple.RealStructure

/-- For every finite index type `ι` with at least two elements, `Matrix ι ι ℂ` admits a faithful
spectral triple on `EuclideanSpace ℂ ι` with a real structure of KO-dimension one and two fixed
elements whose product is not fixed. -/
theorem exists_mul_notMem_fixedSubmodule (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    ∃ (S : SpectralTriple (Matrix ι ι ℂ) (EuclideanSpace ℂ ι))
      (R : S.RealStructure 1), Function.Injective S.rep ∧
        ∃ a ∈ R.antiunitary.fixedSubmodule S.rep,
          ∃ b ∈ R.antiunitary.fixedSubmodule S.rep,
            a * b ∉ R.antiunitary.fixedSubmodule S.rep := by
  let π := (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toStarAlgHom
  let e := EuclideanSpace.basisFun ι ℂ
  let S := SpectralTriple.ofFiniteDimensional π 0 (IsSelfAdjoint.zero _)
  let R : S.RealStructure 1 := ofFiniteDimensional π 0 (IsSelfAdjoint.zero _) e.conjugation
    (by simp) (by simp)
  have hπ : Function.Injective S.rep := by
    rw [SpectralTriple.ofFiniteDimensional_rep]
    exact EquivLike.injective (toEuclideanCLM (n := ι) (𝕜 := ℂ))
  have htr (M : Matrix ι ι ℂ) :
      R.antiunitary.oppositeRep S.rep (op M) = S.rep Mᵀ := by
    ext x i
    simp [R, S, π, e, LinearIsometryEquiv.oppositeRep_apply_apply, ← map_star,
      mulVec, dotProduct, Matrix.star_eq_conjTranspose]
  have hfix (M : Matrix ι ι ℂ) : M ∈ R.antiunitary.fixedSubmodule S.rep ↔ Mᵀ = M := by
    rw [LinearIsometryEquiv.mem_fixedSubmodule_iff, htr, hπ.eq_iff]
  -- Take a coordinate projection and the swap on a two-dimensional coordinate plane.
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine ⟨S, R, hπ, single i i 1, (hfix _).mpr ?_, single i j 1 + single j i 1,
    (hfix _).mpr ?_, ?_⟩
  · simp
  · simp [add_comm]
  · rw [hfix]
    simp only [mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij,
      one_mul, add_zero, transpose_single]
    intro h
    simpa [hij, hij.symm] using congrArg (fun M ↦ M i j) h

end TauCeti.SpectralTriple.RealStructure
