/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.Projector
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Reverse
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.PathIdeal
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Continuous right path projections on the regular Hecke carrier

Inversion of permutation indices conjugates a left path projection into right multiplication
by the same path idempotent. These right projections are symmetric, form a complete orthogonal
family, commute with the left regular generators, and vary continuously for all positive `Q`,
including `Q = 1`. Their ranges are the PBW coordinate images of the simple left ideals `H e_t`.
They select the simple rest modules needed in the regular shuffle representation.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 2.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix

variable {n : ℕ}

/-- Right multiplication by a tableau path idempotent on the fixed permutation carrier,
obtained by inverting both indices of the left path projection. -/
noncomputable def regularRightPathProjector (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Matrix (Equiv.Perm (Fin (n + 1))) (Equiv.Perm (Fin (n + 1))) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ (Equiv.inv _) (regularPathProjector Q t)

/-- The entries of a right path projection are the inverted-index entries of the left one. -/
@[simp]
theorem regularRightPathProjector_apply (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (v w : Equiv.Perm (Fin (n + 1))) :
    regularRightPathProjector Q t v w = regularPathProjector Q t v⁻¹ w⁻¹ :=
  (rfl)

/-- The inverted-index matrix is right multiplication by the algebraic path idempotent. -/
theorem regularRightPathProjector_eq_toMatrix (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularRightPathProjector ((q : ℝ) ^ 2) t =
      LinearMap.toMatrix (basisTw q (permCoxeterSystem (n + 1)))
        (basisTw q (permCoxeterSystem (n + 1)))
          (LinearMap.mulRight ℝ (seminormalPathIdempotent hn t)) := by
  classical
  rw [CoxeterSystem.toMatrix_mulRight_eq_submatrix_leftMulMatrix,
    reverse_seminormalPathIdempotent, ← regularPathProjector_eq_leftMulMatrix q hq hn]
  rfl

/-- Right path projections act on PBW coordinates by right multiplication. -/
theorem regularRightPathProjector_mulVec_repr (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (x : TypeAHeckeAlgebra ℝ q (n + 1)) :
    regularRightPathProjector ((q : ℝ) ^ 2) t *ᵥ
        (basisTw q (permCoxeterSystem (n + 1))).repr x =
      (basisTw q (permCoxeterSystem (n + 1))).repr (x * seminormalPathIdempotent hn t) := by
  classical
  rw [regularRightPathProjector_eq_toMatrix q hq hn,
    LinearMap.toMatrix_mulVec_repr, LinearMap.mulRight_apply]

/-- Right path projections are continuous on the whole positive half-line. -/
@[fun_prop]
theorem continuousOn_regularRightPathProjector
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ContinuousOn (fun Q : ℝ => regularRightPathProjector Q t) (Set.Ioi 0) := by
  exact continuousOn_pi.mpr fun v => continuousOn_pi.mpr fun w =>
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_regularPathProjector t) v⁻¹) w⁻¹

/-- The right path projections are symmetric in the fixed Euclidean coordinates. -/
@[simp]
theorem transpose_regularRightPathProjector (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (regularRightPathProjector Q t)ᵀ = regularRightPathProjector Q t := by
  ext v w
  exact congrFun (congrFun (transpose_regularPathProjector Q t) v⁻¹) w⁻¹

/-- The right path projections form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_regularRightPathProjector {Q : ℝ} (hQ : 0 < Q) :
    CompleteOrthogonalIdempotents (regularRightPathProjector (n := n) Q) := by
  classical
  exact (completeOrthogonalIdempotents_regularPathProjector hQ).map
    (Matrix.reindexAlgEquiv ℝ ℝ (Equiv.inv (Equiv.Perm (Fin (n + 1))))).toRingHom

/-- Products of right path projections retain exactly the matching path. -/
@[simp]
theorem regularRightPathProjector_mul {Q : ℝ} (hQ : 0 < Q)
    (t u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularRightPathProjector Q t * regularRightPathProjector Q u =
      if t = u then regularRightPathProjector Q t else 0 :=
  (completeOrthogonalIdempotents_regularRightPathProjector hQ).toOrthogonalIdempotents.mul_eq t u

/-- Right path projections resolve the identity. -/
@[simp]
theorem sum_regularRightPathProjector {Q : ℝ} (hQ : 0 < Q) :
    ∑ t, regularRightPathProjector (n := n) Q t = 1 :=
  (completeOrthogonalIdempotents_regularRightPathProjector hQ).complete

/-- Right path projections commute with every left regular generator. -/
theorem commute_regularRightPathProjector_heckeLeftMatrix (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (j : Fin n) :
    Commute (regularRightPathProjector Q t)
      ((permCoxeterSystem (n + 1)).heckeLeftMatrix (Real.sqrt Q) j) := by
  have h := (commute_regularPathProjector_heckeRightMatrix Q t j).map
    (Matrix.reindexAlgEquiv ℝ ℝ (Equiv.inv _))
  have he : Matrix.reindexAlgEquiv ℝ ℝ (Equiv.inv (Equiv.Perm (Fin (n + 1))))
      ((permCoxeterSystem (n + 1)).heckeRightMatrix (Real.sqrt Q) j) =
        (permCoxeterSystem (n + 1)).heckeLeftMatrix (Real.sqrt Q) j := by
    ext v w
    simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Equiv.inv_symm,
      Equiv.inv_apply, CoxeterSystem.heckeRightMatrix_eq_submatrix,
      Matrix.submatrix_apply, inv_inv]
  rw [he] at h
  exact h

/-- The range of the right projection is precisely the PBW coordinate image of `H e_t`. -/
theorem mem_range_regularRightPathProjector_iff (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (x : TypeAHeckeAlgebra ℝ q (n + 1)) :
    (basisTw q (permCoxeterSystem (n + 1))).equivFun x ∈
        LinearMap.range (regularRightPathProjector ((q : ℝ) ^ 2) t).mulVecLin ↔
      x ∈ Ideal.span {seminormalPathIdempotent hn t} := by
  classical
  let b := basisTw q (permCoxeterSystem (n + 1))
  rw [LinearMap.mem_range, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨y, rfl⟩ := b.equivFun.surjective v
    refine ⟨y, b.equivFun.injective ?_⟩
    simpa only [Module.Basis.equivFun_apply, Matrix.mulVecLin_apply,
      regularRightPathProjector_mulVec_repr q hq hn, b] using hv
  · rintro ⟨y, rfl⟩
    exact ⟨b.equivFun y, by
      simpa only [Module.Basis.equivFun_apply, Matrix.mulVecLin_apply] using
        regularRightPathProjector_mulVec_repr q hq hn t y⟩

/-- PBW coordinates identify the simple left path ideal with the range of the right
orthogonal projection. -/
noncomputable def regularRightPathProjectorRangeEquiv (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Ideal.span {seminormalPathIdempotent hn t} ≃ₗ[ℝ]
      LinearMap.range (regularRightPathProjector ((q : ℝ) ^ 2) t).mulVecLin := by
  classical
  apply (basisTw q (permCoxeterSystem (n + 1))).equivFun.ofSubmodules
    ((Ideal.span {seminormalPathIdempotent hn t}).restrictScalars ℝ)
  ext v
  obtain ⟨x, rfl⟩ := (basisTw q (permCoxeterSystem (n + 1))).equivFun.surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    mem_range_regularRightPathProjector_iff q hq hn]
  rfl

/-- The range equivalence uses exactly the fixed PBW coordinates. -/
@[simp]
theorem regularRightPathProjectorRangeEquiv_apply (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (x : Ideal.span {seminormalPathIdempotent hn t}) :
    (regularRightPathProjectorRangeEquiv q hq hn t x : Equiv.Perm (Fin (n + 1)) → ℝ) =
      (basisTw q (permCoxeterSystem (n + 1))).equivFun x := by
  classical
  exact LinearEquiv.ofSubmodules_apply _ _ _

/-- The inverse range equivalence reconstructs the element from its PBW coordinates. -/
@[simp]
theorem regularRightPathProjectorRangeEquiv_symm_apply (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (v : LinearMap.range (regularRightPathProjector ((q : ℝ) ^ 2) t).mulVecLin) :
    ((regularRightPathProjectorRangeEquiv q hq hn t).symm v : TypeAHeckeAlgebra ℝ q (n + 1)) =
      (basisTw q (permCoxeterSystem (n + 1))).equivFun.symm v := by
  classical
  exact LinearEquiv.ofSubmodules_symm_apply _ _ _

/-- A right path projection has rank equal to the number of standard tableaux of its shape. -/
theorem rank_regularRightPathProjector {Q : ℝ} (hQ : 0 < Q)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Matrix.rank (regularRightPathProjector Q t) =
      standardCount (YoungDiagram.ofPartition t.1) := by
  let q : ℝˣ := Units.mk0 (Real.sqrt Q) (Real.sqrt_pos.mpr hQ).ne'
  have hq : 0 < (q : ℝ) := Real.sqrt_pos.mpr hQ
  have hn (d : ℕ) (hd : 0 < d) (_ : d ≤ n + 1) :
      additiveContent ((q : ℝ) ^ 2) d ≠ 0 :=
    additiveContent_natCast_ne_zero_of_pos (sq_pos_of_pos hq) hd
  have he : Q = (q : ℝ) ^ 2 := (Real.sq_sqrt hQ.le).symm
  rw [he, ← Matrix.finrank_range_mulVecLin,
    ← (regularRightPathProjectorRangeEquiv q hq hn t).finrank_eq,
    finrank_span_singleton_seminormalPathIdempotent]

end TauCeti.TypeAHeckeAlgebra
