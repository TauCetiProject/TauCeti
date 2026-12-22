/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection

/-!
# Isotropic frames and the isotropic frame of a splitting

Let `K` be a field whose involution is not the identity, `A` a hermitian matrix on `n`, and
`D = (k, l, ι)` an isotropic splitting of `A` along `p` (`TauCeti.IsotropicSplitting`). An
*isotropic frame* is an `n × m` matrix `X` with linearly independent columns and `Xᴴ A X = 0`. By
Witt's theorem an isotropic frame with at most `|p|` columns is `g` applied to columns of `k`, for
some `g` in the unitary group `U(A)`, and one with at least `|p|` columns contains `g k` among
its columns. In both cases the columns of `X` are orthogonal to those of `g k`. For
frames with exactly `|p|` columns, `IsotropicSplitting/WittOrbit.lean` describes the orbit.

In the reduction theory of `U(A)` the frame `X` consists of the short vectors of a basis adapted to
an adelic point, and the rational isotropic subspace `g k K^p` orthogonal to it is then adapted to
that point.

## Main results

* `TauCeti.IsotropicSplitting.exists_mul_k_submatrix_eq`: an isotropic frame with columns indexed
  by a subset of `p` is `g` applied to these columns of `k`.
* `TauCeti.IsotropicSplitting.exists_conjTranspose_mul_mul_mul_k_eq_zero`: every isotropic frame is
  orthogonal to `g k` for some `g ∈ U(A)`.

## Attribution

Adapted from `New.SiegelWeil.exists_isometry_orthogonal` in
`src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
matrix is the Gram matrix of a hermitian space over a CM field and the core is zero, so that the
frame has at most `|p|` columns; here the core is arbitrary.

## References

* E. Artin, *Geometric Algebra*, Interscience, 1957, Chapter III (Witt's theorem).
-/

public section

open Matrix

variable {K : Type*} [Field K] [StarRing K] {n n₀ p m : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] [Fintype m]
  {A : Matrix n n K} {A₀ : Matrix n₀ n₀ K} {X : Matrix n m K}

namespace TauCeti.IsotropicSplitting

variable (D : IsotropicSplitting A A₀ p)

/-- **Witt's theorem for a part of the isotropic frame.** Over a field whose involution is not the
identity, let the columns of the isotropic frame `X` be indexed by a subset `e` of `p`. Then some
`g ∈ U(A)` carries the columns `e` of `k` to `X`. -/
theorem exists_mul_k_submatrix_eq (hσ : ∃ z : K, star z ≠ z) (e : m ↪ p)
    (hX : Function.Injective X.mulVec) (hXX : Xᴴ * A * X = 0) :
    ∃ g : unitaryGroupOf A, ((g : GL n K) : Matrix n n K) * D.k.submatrix id e = X := by
  classical
  have hk : D.kCoord.submatrix e id * D.k.submatrix id e = 1 := by
    rw [← submatrix_mul _ _ e id e Function.bijective_id, D.kCoord_mul_k,
      submatrix_one _ e.injective]
  have hkk : (D.k.submatrix id e)ᴴ * A * D.k.submatrix id e = 0 := by
    rw [conjTranspose_submatrix_id_mul_mul_submatrix_id, D.gram_kk]
    simp
  obtain ⟨g, -, hg⟩ := unitaryGroupOf.exists_mem_mul_eq_of_conjTranspose_mul_mul_eq hσ
    D.isHermitian
    (Nondegenerate.of_det_ne_zero ((isUnit_iff_isUnit_det A).1 D.isUnit).ne_zero).separatingLeft
    (G := ⊤) (fun _ _ _ ↦ Subgroup.mem_top _) (mulVec_injective_of_mul_eq_one hk) hX
    (hkk.trans hXX.symm)
  exact ⟨g, hg⟩

/-- **Every isotropic frame is orthogonal to a translate of `k`.** Over a field whose involution is
not the identity, let `D` be a splitting of `A` with isotropic frame `k`. For every isotropic frame
`X` there is `g ∈ U(A)` such that the columns of `X` are orthogonal to those of `g k`. -/
theorem exists_conjTranspose_mul_mul_mul_k_eq_zero (hσ : ∃ z : K, star z ≠ z)
    (hX : Function.Injective X.mulVec) (hXX : Xᴴ * A * X = 0) :
    ∃ g : unitaryGroupOf A, Xᴴ * A * (((g : GL n K) : Matrix n n K) * D.k) = 0 := by
  classical
  rcases le_total (Fintype.card m) (Fintype.card p) with hcard | hcard
  · -- `X` is `g` applied to some columns of `k`.
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨g, rfl⟩ := D.exists_mul_k_submatrix_eq hσ e hX hXX
    have hg : ((g : GL n K) : Matrix n n K)ᴴ * A * ((g : GL n K) : Matrix n n K) = A :=
      mem_unitaryGroupOf_iff.1 g.property
    refine ⟨g, ?_⟩
    calc _ = (D.k.submatrix id e)ᴴ * (((g : GL n K) : Matrix n n K)ᴴ * A *
          ((g : GL n K) : Matrix n n K)) * D.k := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by
          rw [hg, conjTranspose_submatrix_id_mul_mul, D.gram_kk]
          simp
  · -- `g k` consists of some columns of `X`.
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hXe : Function.Injective (X.submatrix id e).mulVec :=
      mulVec_injective_iff.2 ((mulVec_injective_iff.1 hX).comp e e.injective)
    obtain ⟨g, hg⟩ := D.exists_mul_k_submatrix_eq hσ (.refl p) hXe <| by
      rw [conjTranspose_submatrix_id_mul_mul_submatrix_id, hXX]
      simp
    refine ⟨g, ?_⟩
    calc _ = Xᴴ * A * X.submatrix id e := congrArg (Xᴴ * A * ·) hg
      _ = (Xᴴ * A * X).submatrix id e := by
          rw [submatrix_mul _ _ id id e Function.bijective_id, submatrix_id_id]
      _ = 0 := by
          rw [hXX]
          simp

end TauCeti.IsotropicSplitting
