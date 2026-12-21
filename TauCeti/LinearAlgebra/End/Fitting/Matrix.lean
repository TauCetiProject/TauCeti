/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.LinearAlgebra.End.Fitting.Basic
import TauCeti.LinearAlgebra.End.Stable

/-!
# The Fitting decomposition in matrix form

For an endomorphism `F` of a finite-dimensional vector space, the Fitting decomposition of
`TauCeti.LinearAlgebra.End.Fitting.Basic` splits the space into the stable range
`⨅ n, range (F ^ n)`, on which `F` is bijective, and the generalized kernel
`⨆ n, ker (F ^ n)`, on which `F` is nilpotent. In a basis adapted to this splitting the matrix of
`F` is block diagonal with an invertible and a nilpotent block.

## Main results

* `Module.End.exists_basis_toMatrix_eq_fromBlocks`: the Fitting decomposition in matrix form.
* `Matrix.exists_mul_mul_eq_reindex_fromBlocks`: every square matrix over a field is similar to
  a block diagonal matrix with an invertible and a nilpotent block.

The proofs are adapted from the private lemma `exists_fitting_matrix` and from the proof of
`exists_weierstrassDecomposition` in `NASC/StiffAndGeometric/StiffEquations.lean` of lean-NASC
(https://github.com/bjbraams/lean-NASC).
-/

public section

open Matrix

namespace Module.End

section Field

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The Fitting decomposition in matrix form: every endomorphism of a finite-dimensional vector
space has, in a suitable basis indexed by `Fin r ⊕ Fin s`, a block diagonal matrix
`diag (R, S)` with `R` invertible and `S` nilpotent. -/
theorem exists_basis_toMatrix_eq_fromBlocks (F : Module.End K E) :
    ∃ (r s : ℕ) (b : Module.Basis (Fin r ⊕ Fin s) K E)
      (R : Matrix (Fin r) (Fin r) K) (S : Matrix (Fin s) (Fin s) K),
      IsUnit R.det ∧ IsNilpotent S ∧ LinearMap.toMatrix b b F = fromBlocks R 0 0 S := by
  set U : Submodule K E := ⨅ n, LinearMap.range (F ^ n)
  set V : Submodule K E := ⨆ n, LinearMap.ker (F ^ n)
  have hU : ∀ x ∈ U, F x ∈ U := LinearMap.mapsTo_iInf_range_pow F
  have hV : ∀ x ∈ V, F x ∈ V := LinearMap.mapsTo_iSup_ker_pow F
  have hR :=
    (Module.End.isStable_of_isArtinian_of_isNoetherian F).bijective_restrict_iInf_range_pow hU
  have hS := LinearMap.isNilpotent_restrict_iSup_ker_pow F hV
  let w := U.prodEquivOfIsCompl V (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow F).symm
  let bu := Module.finBasis K U
  let bv := Module.finBasis K V
  refine ⟨_, _, (bu.prod bv).map w, LinearMap.toMatrix bu bu (F.restrict hU),
    LinearMap.toMatrix bv bv (F.restrict hV), ?_, ?_, ?_⟩
  · exact LinearEquiv.isUnit_det (LinearEquiv.ofBijective (F.restrict hU) hR) bu bu
  · obtain ⟨k, hk⟩ := hS
    exact ⟨k, by rw [LinearMap.toMatrix_pow, hk, map_zero]⟩
  · have hF (p : U × V) : F (w p) = w ((F.restrict hU) p.1, (F.restrict hV) p.2) := by
      simp only [w, Submodule.coe_prodEquivOfIsCompl', map_add, LinearMap.coe_restrict_apply]
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, Module.Basis.map_apply, hF, Module.Basis.map_repr]

end Field

end Module.End

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The Fitting decomposition of a square matrix: every square matrix `M` over a field is similar,
after splitting its indices as `Fin r ⊕ Fin s`, to a block diagonal matrix `diag (R, S)` with `R`
invertible and `S` nilpotent: `T M Q = diag (R, S)` with `T Q = 1`. -/
theorem exists_mul_mul_eq_reindex_fromBlocks (M : Matrix ι ι K) :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ ι) (T Q : Matrix ι ι K)
      (R : Matrix (Fin r) (Fin r) K) (S : Matrix (Fin s) (Fin s) K),
      T * Q = 1 ∧ IsUnit R.det ∧ IsNilpotent S ∧ T * M * Q = reindex e e (fromBlocks R 0 0 S) := by
  obtain ⟨r, s, b, R, S, hR, hS, hblocks⟩ :=
    Module.End.exists_basis_toMatrix_eq_fromBlocks M.mulVecLin
  have hcard : Fintype.card (Fin r ⊕ Fin s) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  set e := Fintype.equivOfCardEq hcard
  set std := Pi.basisFun K ι
  refine ⟨r, s, e, (b.reindex e).toMatrix std, std.toMatrix (b.reindex e), R, S,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, hR, hS, ?_⟩
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b.reindex e) std
    (b.reindex e) std M.mulVecLin
  rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin] at h
  rw [h, ← hblocks]
  ext i j
  simp [LinearMap.toMatrix_apply]

end Matrix
