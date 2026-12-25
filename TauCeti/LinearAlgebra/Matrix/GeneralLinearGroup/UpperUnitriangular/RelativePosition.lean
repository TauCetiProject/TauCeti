/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Flag
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Basis.Triangular

/-!
# Relative position and the Bruhat double cosets of `GLₙ`

Let `b` be a basis of a vector space `V` over a field `K`, indexed by `Fin n`, let `E_j = b.flag j`
be the span of its first `j` vectors, and let `B` be the upper-triangular subgroup of `GLₙ(K)`,
acting on `V` through `b`. The double coset `B P_w B` of a permutation matrix `P_w` that
contains `g` is determined by the relative position of the flags `g E` and `E`:

`g ∈ B P_w B ↔ ∀ i j, dim (g E_i ⊓ E_j) = #{k | k < i ∧ w k < j}`.

Indeed `B` fixes every member of the flag `E`, so these dimensions depend only on the double coset
of `g`, and `P_w E_i` is spanned by the basis vectors `b (w k)` with `k < i`. In terms of the pivots
`Module.Basis.flagPivots` of a subspace relative to `E`, the pivots of `g E_i` are the `w k` with
`k < i`.

## Main results

* `Matrix.IsUpperTriangular.flagPivots_map_toLin`: an invertible upper-triangular matrix over a
  commutative ring preserves the pivots of every submodule.
* `TauCeti.flagPivots_map_toLin_flag_of_mem_doubleCoset`: the pivots of `g E_i` for `g ∈ B P_w B`.
* `TauCeti.mem_doubleCoset_permutationGL_iff_finrank`: the relative-position criterion.

## References

* W. Fulton, *Young tableaux*, London Mathematical Society Student Texts 35, Cambridge University
  Press (1997), §10.2, where these dimension conditions define the Schubert cells of the flag
  manifold.
-/

public section

open Matrix Module Finset

/-- An upper-triangular matrix whose determinant is a unit, acting through a basis `b`, preserves
the flag of `b`, and hence the pivots of every submodule relative to that flag. -/
theorem Matrix.IsUpperTriangular.flagPivots_map_toLin {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Basis (Fin n) R M) {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperTriangular) (hdet : IsUnit U.det) (W : Submodule R M) :
    b.flagPivots (W.map (Matrix.toLin b b U)) = b.flagPivots W := by
  have hinj : Function.Injective (Matrix.toLin b b U) :=
    (Matrix.toLinearEquiv b U hdet).injective
  ext i
  rw [Basis.mem_flagPivots_iff_not_le, Basis.mem_flagPivots_iff_not_le,
    ← hU.map_toLin_flag b hdet i.succ, ← hU.map_toLin_flag b hdet i.castSucc,
    ← Submodule.map_inf _ hinj, Submodule.map_le_map_iff_of_injective hinj,
    hU.map_toLin_flag b hdet, hU.map_toLin_flag b hdet]

namespace TauCeti

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- The pivots of the image of `b.flag i` under a permutation matrix `P_w` are the `w k` with
`k < i`. -/
private theorem flagPivots_map_toLin_permutationGL_flag (b : Basis (Fin n) K V)
    (w : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    b.flagPivots ((b.flag i).map
        (Matrix.toLin b b (permutationGL (k := K) w : Matrix (Fin n) (Fin n) K))) =
      ({k | k.castSucc < i} : Finset (Fin n)).image w := by
  have hP (k : Fin n) :
      Matrix.toLin b b (permutationGL (k := K) w : Matrix (Fin n) (Fin n) K) (b k) = b (w k) := by
    simp [Matrix.toLin_self, permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.symm_apply_eq]
  have hspan : (b.flag i).map
      (Matrix.toLin b b (permutationGL (k := K) w : Matrix (Fin n) (Fin n) K)) =
      Submodule.span K (Set.range fun s : ({k | k.castSucc < i} : Finset (Fin n)).image w ↦
        b s) := by
    simp_rw [Basis.flag, Submodule.map_span, Set.image_image, hP]
    congr 1
    ext x
    simp
  rw [hspan]
  exact Basis.flagPivots_span_eq (fun s ↦ b.self_mem_flag Fin.castSucc_lt_succ) fun s t _ ↦ by
    rw [b.repr_self]

/-- For `g ∈ B P_w B`, the pivots of the image of the flag subspace `b.flag i` under `g`, relative
to the flag of `b`, are the `w k` with `k < i`. -/
theorem flagPivots_map_toLin_flag_of_mem_doubleCoset (b : Basis (Fin n) K V)
    {w : Equiv.Perm (Fin n)} {g : GL (Fin n) K}
    (hg : g ∈ DoubleCoset.doubleCoset (permutationGL (k := K) w)
      (upperTriangularGroup (Fin n) K) (upperTriangularGroup (Fin n) K)) (i : Fin (n + 1)) :
    b.flagPivots ((b.flag i).map (Matrix.toLin b b (g : Matrix (Fin n) (Fin n) K))) =
      ({k | k.castSucc < i} : Finset (Fin n)).image w := by
  have hdet (h : GL (Fin n) K) : IsUnit (h : Matrix (Fin n) (Fin n) K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  rw [Units.val_mul, Units.val_mul, Matrix.toLin_mul b b b, Matrix.toLin_mul b b b,
    Submodule.map_comp, Submodule.map_comp,
    (UpperTriangularGroup.mem_iff.mp hy).map_toLin_flag b (hdet y),
    (UpperTriangularGroup.mem_iff.mp hx).flagPivots_map_toLin b (hdet x),
    flagPivots_map_toLin_permutationGL_flag]

/-- **The relative-position description of the Bruhat decomposition**: `g` lies in `B P_w B`
exactly when, for the flag `E = b.flag` of a basis `b`, the dimension of `g E_i ⊓ E_j` is the
number of `k < i` with `w k < j`, for all `0 ≤ i, j ≤ n`. -/
theorem mem_doubleCoset_permutationGL_iff_finrank (b : Basis (Fin n) K V)
    {w : Equiv.Perm (Fin n)} {g : GL (Fin n) K} :
    g ∈ DoubleCoset.doubleCoset (permutationGL (k := K) w)
        (upperTriangularGroup (Fin n) K) (upperTriangularGroup (Fin n) K) ↔
      ∀ i j : Fin (n + 1),
        finrank K ↥((b.flag i).map (Matrix.toLin b b (g : Matrix (Fin n) (Fin n) K)) ⊓ b.flag j) =
          #{k : Fin n | k.castSucc < i ∧ (w k).castSucc < j} := by
  have key {v : Equiv.Perm (Fin n)} (hv : g ∈ DoubleCoset.doubleCoset (permutationGL (k := K) v)
      (upperTriangularGroup (Fin n) K) (upperTriangularGroup (Fin n) K)) (i j : Fin (n + 1)) :
      finrank K ↥((b.flag i).map (Matrix.toLin b b (g : Matrix (Fin n) (Fin n) K)) ⊓ b.flag j) =
        #{k : Fin n | k.castSucc < i ∧ (v k).castSucc < j} := by
    rw [b.finrank_inf_flag, flagPivots_map_toLin_flag_of_mem_doubleCoset b hv, filter_image,
      card_image_of_injective _ v.injective, filter_filter]
  refine ⟨key, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_mem_doubleCoset_permutationGL g
  -- The dimensions determine the pivots `{w k | k < i}` for every `i`, and hence `w`.
  have himage (i : Fin (n + 1)) : ({k | k.castSucc < i} : Finset (Fin n)).image v =
      ({k | k.castSucc < i} : Finset (Fin n)).image w := by
    rw [← flagPivots_map_toLin_flag_of_mem_doubleCoset b hv]
    refine Basis.flagPivots_eq_iff.mpr fun j ↦ ?_
    rw [h, filter_image, card_image_of_injective _ w.injective, filter_filter]
  have hlt (x : Fin n) (i : Fin (n + 1)) :
      (v.symm x).castSucc < i ↔ (w.symm x).castSucc < i := by
    simpa [← Equiv.eq_symm_apply] using congrArg (x ∈ ·) (himage i)
  have hvw : v = w := Equiv.symm_bijective.injective <| Equiv.ext fun x ↦ le_antisymm
    (Fin.castSucc_lt_succ_iff.mp ((hlt x _).mpr Fin.castSucc_lt_succ))
    (Fin.castSucc_lt_succ_iff.mp ((hlt x _).mp Fin.castSucc_lt_succ))
  exact hvw ▸ hv

end TauCeti
