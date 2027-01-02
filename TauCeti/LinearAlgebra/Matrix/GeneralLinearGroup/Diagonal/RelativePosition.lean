/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Flag
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Basis.Triangular
import TauCeti.Order.WellFounded.Injective

/-!
# Bruhat double cosets and the relative position of flags

Let `E` be the standard complete flag of `kⁿ`, whose member `E_i` is spanned by the first `i`
standard basis vectors, and let `B` be the upper-triangular subgroup of `GLₙ(k)`, the stabilizer of
`E`. For `g ∈ GLₙ(k)` the flag `g E` consists of the spans of the initial segments of the columns of
`g`. This file shows that the Bruhat double coset `B P_w B` of `g` is the *relative position* of
`g E` with respect to `E`: it is determined by the dimensions of the intersections `E_j ∩ g E_i`,
and `g ∈ B P_w B` exactly when

`dim (E_j ∩ g E_i) = #{l < i | w l < j}` for all `0 ≤ i, j ≤ n`.

Equivalently, the pivots of `g E_i` relative to `E`, in the sense of `Module.Basis.flagPivots`, are
the values of `w` at the indices below `i`. The statements hold over every field, including `𝔽₂`.

## Main results

* `TauCeti.mem_doubleCoset_permutationGL_iff_flagPivots`: `g ∈ B P_w B` exactly when, for every
  `i`, the pivots of `g E_i` are the `w l` with `l < i`.
* `TauCeti.mem_doubleCoset_permutationGL_iff_finrank`: `g ∈ B P_w B` exactly when
  `dim (E_j ∩ g E_i) = #{l < i | w l < j}` for all `i` and `j`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10.
-/

public section

open Finset Matrix Module Submodule

namespace TauCeti

/-- A permutation matrix carries the standard flag term of rank `i` to the span of
the basis vectors indexed by the first `i` values of the permutation. -/
theorem map_flag_permutationGL {k : Type*} [CommSemiring k] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    ((Pi.basisFun k (Fin n)).flag i).map (permutationGL (k := k) w).val.mulVecLin =
      span k (Pi.basisFun k (Fin n) ''
        (({l | l.castSucc < i} : Finset (Fin n)).map w.toEmbedding : Finset _)) := by
  rw [Basis.flag, map_span, coe_map, Set.image_image, Set.image_image]
  have hcol (j : Fin n) : (permutationGL (k := k) w).val.col j = Pi.single (w j) 1 := by
    funext l
    simpa [Matrix.col_apply, Matrix.one_apply, Pi.single_apply] using
      coe_mul_permutationGL_apply (1 : GL (Fin n) k) w l j
  simp only [mulVecLin_apply, Pi.basisFun_apply, mulVec_single_one, hcol,
    Equiv.coe_toEmbedding, coe_filter, mem_univ, true_and]

variable {k : Type*} [Field k] {n : ℕ}

/-- For `g ∈ B P_w B`, the pivots of `g E_i` are the values of `w` at the indices below `i`. -/
private theorem flagPivots_map_flag_of_mem_doubleCoset {g : GL (Fin n) k} {w : Equiv.Perm (Fin n)}
    (hg : g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) w)
      (upperTriangularGroup (Fin n) k) (upperTriangularGroup (Fin n) k)) (i : Fin (n + 1)) :
    (Pi.basisFun k (Fin n)).flagPivots
        (((Pi.basisFun k (Fin n)).flag i).map (g : Matrix (Fin n) (Fin n) k).mulVecLin) =
      ({l | l.castSucc < i} : Finset (Fin n)).map w.toEmbedding := by
  set E := Pi.basisFun k (Fin n)
  obtain ⟨b, hb, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  -- Elements of `B` preserve the standard flag.
  have hflag {u : GL (Fin n) k} (hu : u ∈ upperTriangularGroup (Fin n) k) (j : Fin (n + 1)) :
      (E.flag j).map (u : Matrix (Fin n) (Fin n) k).mulVecLin = E.flag j := by
    rw [← toLin'_apply', ← toLin_eq_toLin']
    exact (UpperTriangularGroup.mem_iff.mp hu).map_toLin_flag _
      ((isUnit_iff_isUnit_det _).mp u.isUnit) j
  -- `mulVecLin b` is the linear map underlying the linear equivalence attached to `b`.
  have hb' : (b : Matrix (Fin n) (Fin n) k).mulVecLin =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k) (GeneralLinearGroup.toLin b) :
        (Fin n → k) →ₗ[k] Fin n → k) := by
    rw [LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap, GeneralLinearGroup.coe_toLin]
  have hflagb := hflag hb
  rw [hb'] at hflagb
  rw [Units.val_mul, Units.val_mul, mulVecLin_mul, mulVecLin_mul, map_comp, map_comp, hflag hc,
    map_flag_permutationGL, hb', Basis.flagPivots_map_of_map_flag_eq _ hflagb,
    E.flagPivots_span_image]

/-- **The Bruhat double coset in terms of pivots**: over any field, `g ∈ B P_w B` exactly when, for
every `i`, the pivots of `g E_i` relative to the standard flag `E` are the values of `w` at the
indices below `i`. -/
theorem mem_doubleCoset_permutationGL_iff_flagPivots {g : GL (Fin n) k}
    {w : Equiv.Perm (Fin n)} :
    g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) w)
        (upperTriangularGroup (Fin n) k) (upperTriangularGroup (Fin n) k) ↔
      ∀ i : Fin (n + 1), (Pi.basisFun k (Fin n)).flagPivots
          (((Pi.basisFun k (Fin n)).flag i).map (g : Matrix (Fin n) (Fin n) k).mulVecLin) =
        ({l | l.castSucc < i} : Finset (Fin n)).map w.toEmbedding := by
  refine ⟨flagPivots_map_flag_of_mem_doubleCoset, fun h ↦ ?_⟩
  -- `g` lies in some `B P_v B`; then `v` and `w` have the same images of initial segments.
  obtain ⟨v, hv⟩ := exists_mem_doubleCoset_permutationGL g
  have hle : (v⁻¹ * w : Equiv.Perm (Fin n)) ≤ (id : Fin n → Fin n) := fun l ↦ by
    have hl : w l ∈ ({m | m.castSucc < l.succ} : Finset (Fin n)).map w.toEmbedding := by simp
    rw [← h, flagPivots_map_flag_of_mem_doubleCoset hv] at hl
    simpa [← Equiv.eq_symm_apply, Fin.castSucc_lt_succ_iff] using hl
  rwa [← inv_mul_eq_one.mp
    (DFunLike.coe_injective ((v⁻¹ * w).injective.eq_id_of_le_id hle))]

/-- **The Bruhat double coset as a relative position of flags**: over any field, `g ∈ B P_w B`
exactly when `dim (E_j ∩ g E_i) = #{l < i | w l < j}` for all `i` and `j`, where `E` is the
standard flag. -/
theorem mem_doubleCoset_permutationGL_iff_finrank {g : GL (Fin n) k} {w : Equiv.Perm (Fin n)} :
    g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) w)
        (upperTriangularGroup (Fin n) k) (upperTriangularGroup (Fin n) k) ↔
      ∀ i j : Fin (n + 1),
        finrank k ↥((Pi.basisFun k (Fin n)).flag j ⊓
            ((Pi.basisFun k (Fin n)).flag i).map (g : Matrix (Fin n) (Fin n) k).mulVecLin) =
          #{l : Fin n | l.castSucc < i ∧ (w l).castSucc < j} := by
  rw [mem_doubleCoset_permutationGL_iff_flagPivots]
  refine forall_congr' fun i ↦ Basis.flagPivots_eq_iff.trans (forall_congr' fun j ↦ ?_)
  rw [inf_comm, filter_map, card_map, filter_filter]
  simp only [Function.comp_apply, Equiv.coe_toEmbedding]

end TauCeti
