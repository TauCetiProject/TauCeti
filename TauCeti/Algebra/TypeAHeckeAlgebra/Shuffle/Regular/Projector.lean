/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Regular.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.RightProjector
public import TauCeti.LinearAlgebra.Matrix.Rank.Continuous

/-!
# Continuous Young and path projections on the regular shuffle carrier

Let `H_(n+1)^reg` be the left regular module of the type-A Hecke algebra on `n + 1` strands. Its
shuffle module `Sh_k(H_(n+1)^reg)` (`TauCeti.TypeAHeckeAlgebra.shuffleRep`) is a module over the
Hecke algebra on `k + n + 1` strands. In the coordinates given by the masks and the PBW basis
`T_w` (`TauCeti.TypeAHeckeAlgebra.regularShuffleBasis`) all these modules live on one fixed
carrier, the functions on `ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))`. For a positive real
parameter the `T_w` are orthonormal for the regular trace form, so this carrier is the
orthonormal-mask Hilbert space `Sh_k(H_(n+1)^reg)` in Euclidean coordinates.

For `Q > 0`, on this carrier the rescaled generators `g_i = √Q T_i` act by the explicit matrices
`TauCeti.TypeAHeckeAlgebra.regularShuffleMatrix`, whose entries are `Q`, `Q - 1`, `-√Q`, or
entries of the left regular matrices `CoxeterSystem.heckeLeftMatrix`. They are symmetric and
continuous in `Q`, including at `Q = 1`.

For a standard tableau `t` of a partition of `n + 1`, the matrix
`B_t = 1_masks ⊗ right(e_t)` (`TauCeti.TypeAHeckeAlgebra.regularShuffleRightProjector`) applies
the continuous right path projection `TauCeti.TypeAHeckeAlgebra.regularRightPathProjector` at
every mask. It commutes with the whole action of the big Hecke algebra, because right
multiplication commutes with the left regular action, lifted maskwise by
`TauCeti.TypeAHeckeAlgebra.compLeft_comp_shuffleRep`. For a partition `Λ` of `k + n + 1`, the
central Young projector `z_Λ(Q)` (`TauCeti.TypeAHeckeAlgebra.regularShuffleYoungProjector`) is the
action of the sum of the seminormal path idempotents of shape `Λ`. Expanding it in the PBW basis
gives coefficients from the continuous regular Young projector
`TauCeti.TypeAHeckeAlgebra.regularYoungProjector`, which makes `z_Λ` continuous through `Q = 1`.

Consequently `z_Λ(Q) B_t(Q)` is a continuous family of orthogonal projections on one fixed
finite-dimensional Euclidean space, and its rank is the same at every `Q > 0`. This is the rank
transport supplied by `ContinuousOn.matrix_rank_mul_eq_of_isIdempotentElem`, used to compute
the multiplicities of the parabolic Pieri rule at `Q = 1`.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.regularShuffleRightProjector`: the projections `B_t`.
* `TauCeti.TypeAHeckeAlgebra.regularShuffleYoungProjector`: the central Young projectors `z_Λ`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.commute_regularShuffleRightProjector_regularShuffleRep`: `B_t`
  commutes with the action of every element of the big Hecke algebra.
* `TauCeti.TypeAHeckeAlgebra.continuousOn_regularShuffleYoungProjector`: `z_Λ` is continuous on
  `Q > 0`.
* `isStarProjection_regularShuffleYoungProjector_mul_regularShuffleRightProjector`:
  `z_Λ B_t` is an orthogonal projection.
* `rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector_eq`:
  its rank is independent of `Q > 0`.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, for induction from parabolic subalgebras.
* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 2.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R] {k n : ℕ}

/-- The projection `B_t = 1_masks ⊗ right(e_t)` on the regular shuffle carrier applies
`TauCeti.TypeAHeckeAlgebra.regularRightPathProjector` to the PBW coordinates independently
at each mask. -/
noncomputable def regularShuffleRightProjector (k : ℕ) (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
      (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) ℝ :=
  (1 : Matrix (ShuffleMask k (n + 1)) (ShuffleMask k (n + 1)) ℝ) ⊗ₖ
    regularRightPathProjector Q t

open Classical in
/-- The entries of `B_t`. -/
@[simp]
theorem regularShuffleRightProjector_apply (k : ℕ) (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (x y : ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) :
    regularShuffleRightProjector k Q t x y =
      if x.1 = y.1 then regularRightPathProjector Q t x.2 y.2 else 0 := by
  simp [regularShuffleRightProjector, Matrix.one_apply]

/-- `B_t` is symmetric. -/
@[simp]
theorem transpose_regularShuffleRightProjector (k : ℕ) (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (regularShuffleRightProjector k Q t)ᵀ = regularShuffleRightProjector k Q t := by
  rw [regularShuffleRightProjector, ← kroneckerMap_transpose, transpose_one,
    transpose_regularRightPathProjector]

/-- `B_t` varies continuously on the whole positive half-line, including `Q = 1`. -/
@[fun_prop]
theorem continuousOn_regularShuffleRightProjector (k : ℕ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ContinuousOn (fun Q : ℝ => regularShuffleRightProjector k Q t) (Set.Ioi 0) := by
  refine continuousOn_pi.mpr fun x => continuousOn_pi.mpr fun y => ?_
  simp only [regularShuffleRightProjector, kroneckerMap_apply]
  exact continuousOn_const.mul (continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_regularRightPathProjector t) x.2) y.2)

/-- The projections `B_t` are pairwise orthogonal idempotents at every positive parameter. -/
theorem regularShuffleRightProjector_mul (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (t u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularShuffleRightProjector k Q t * regularShuffleRightProjector k Q u =
      if t = u then regularShuffleRightProjector k Q t else 0 := by
  rw [regularShuffleRightProjector, regularShuffleRightProjector, ← mul_kronecker_mul, one_mul,
    regularRightPathProjector_mul hQ]
  split_ifs <;> simp

/-- `B_t` is idempotent at every positive parameter. -/
theorem isIdempotentElem_regularShuffleRightProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    IsIdempotentElem (regularShuffleRightProjector k Q t) := by
  simp [IsIdempotentElem, regularShuffleRightProjector_mul k hQ]

/-- The projections `B_t` resolve the identity at every positive parameter. -/
@[simp]
theorem sum_regularShuffleRightProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    ∑ t, regularShuffleRightProjector (n := n) k Q t = 1 := by
  classical
  -- View the Kronecker product as a linear map in its second factor to apply map_sum.
  change ∑ t, Matrix.kroneckerBilinear (R := ℝ)
      (1 : Matrix (ShuffleMask k (n + 1)) (ShuffleMask k (n + 1)) ℝ)
      (regularRightPathProjector Q t) = 1
  rw [← map_sum, sum_regularRightPathProjector hQ]
  exact Matrix.one_kronecker_one

/-- The right shuffle projectors form a complete orthogonal family at positive parameters. -/
theorem completeOrthogonalIdempotents_regularShuffleRightProjector (k : ℕ)
    {Q : ℝ} (hQ : 0 < Q) :
    CompleteOrthogonalIdempotents (regularShuffleRightProjector (n := n) k Q) := by
  classical
  exact ⟨OrthogonalIdempotents.iff_mul_eq.mpr (regularShuffleRightProjector_mul k hQ),
    sum_regularShuffleRightProjector k hQ⟩

/-- For `q > 0`, `B_t` at `Q = q²` is the matrix of right multiplication by the path
idempotent `e_t` for the Hecke parameter `q`, applied at every mask. -/
theorem regularShuffleRightProjector_eq_toMatrix (q : ℝˣ) (hq : 0 < (q : ℝ))
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularShuffleRightProjector k ((q : ℝ) ^ 2) t =
      LinearMap.toMatrix (regularShuffleBasis q k n) (regularShuffleBasis q k n)
        ((LinearMap.mulRight ℝ
          (seminormalPathIdempotent (additiveContent_sq_ne_zero hq) t)).compLeft
          (ShuffleMask k (n + 1))) := by
  classical
  ext ⟨S, v⟩ ⟨S', w⟩
  rw [regularShuffleRightProjector_apply, LinearMap.toMatrix_apply,
    regularRightPathProjector_eq_toMatrix q hq (additiveContent_sq_ne_zero hq),
    LinearMap.toMatrix_apply]
  by_cases h : S = S' <;>
    simp [h, coe_basisTw]

/-- For `q > 0`, `B_t` evaluated at `Q = q²` commutes with the whole Hecke action
at parameter `q` on the regular shuffle carrier. -/
theorem commute_regularShuffleRightProjector_regularShuffleRep (q : ℝˣ) (hq : 0 < (q : ℝ))
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (x : TypeAHeckeAlgebra ℝ q (k + (n + 1))) :
    Commute (regularShuffleRightProjector k ((q : ℝ) ^ 2) t) (regularShuffleRep q k n x) := by
  have hn := additiveContent_sq_ne_zero (m := n + 1) hq
  have h := compLeft_comp_shuffleRep (k := k)
    (ρ := Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q (n + 1)))
    (ρ' := Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q (n + 1)))
    (LinearMap.mulRight ℝ (seminormalPathIdempotent hn t))
    (fun i => LinearMap.ext fun y => by simp [mul_assoc]) x
  have hm := congrArg (LinearMap.toMatrixAlgEquiv (regularShuffleBasis q k n)) h
  simp only [← Module.End.mul_eq_comp, map_mul] at hm
  rw [regularShuffleRightProjector_eq_toMatrix q hq, regularShuffleRep_eq_toMatrixAlgEquiv]
  exact hm

/-- The central Young projector `z_Λ(Q)` on the regular shuffle carrier: for `Q > 0`, the action
of the sum of the seminormal path idempotents of shape `Λ` in `H_(k+n+1)(√Q)`, in the PBW
coordinates `TauCeti.TypeAHeckeAlgebra.regularShuffleBasis`. It is `0` for `Q ≤ 0`. -/
noncomputable def regularShuffleYoungProjector (k : ℕ) (Q : ℝ) (Λ : (k + (n + 1)).Partition) :
    Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
      (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) ℝ :=
  if hQ : 0 < Q then
    regularShuffleRep (Real.sqrtUnit hQ) k n
      (∑ t, seminormalPathIdempotent (additiveContent_sq_ne_zero (Real.sqrtUnit_pos hQ)) ⟨Λ, t⟩)
  else 0

/-- At a positive parameter, the Young projector is the action of the path-idempotent sum. -/
theorem regularShuffleYoungProjector_of_pos (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector k Q Λ = regularShuffleRep (Real.sqrtUnit hQ) k n
      (∑ t, seminormalPathIdempotent
        (additiveContent_sq_ne_zero (Real.sqrtUnit_pos hQ)) ⟨Λ, t⟩) := by
  simp only [regularShuffleYoungProjector, hQ, ↓reduceDIte]

/-- The Young projector vanishes at nonpositive parameters. -/
@[simp]
theorem regularShuffleYoungProjector_eq_zero_of_nonpos (k : ℕ) {Q : ℝ} (hQ : Q ≤ 0)
    (Λ : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector (n := n) k Q Λ = 0 := by
  simp [regularShuffleYoungProjector, not_lt.mpr hQ]

/-- At a positive unit parameter `q`, the Young projector at `Q = q²` is the action of the sum
of the path idempotents of shape `Λ`. -/
theorem regularShuffleYoungProjector_sq (q : ℝˣ) (hq : 0 < (q : ℝ))
    (Λ : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector k ((q : ℝ) ^ 2) Λ =
      regularShuffleRep q k n
        (∑ t, seminormalPathIdempotent (additiveContent_sq_ne_zero hq) ⟨Λ, t⟩) := by
  have hQ : 0 < (q : ℝ) ^ 2 := sq_pos_of_pos hq
  have hu : Real.sqrtUnit hQ = q := Real.sqrtUnit_sq_eq hq
  have key : ∀ (q' : ℝˣ) (_ : q' = q)
      (hn' : ∀ d : ℕ, 0 < d → d ≤ k + (n + 1) → additiveContent ((q' : ℝ) ^ 2) d ≠ 0),
      regularShuffleRep q' k n (∑ t, seminormalPathIdempotent hn' ⟨Λ, t⟩) =
        regularShuffleRep q k n
        (∑ t, seminormalPathIdempotent (additiveContent_sq_ne_zero hq) ⟨Λ, t⟩) := by
    rintro q' rfl hn'
    rfl
  simp only [regularShuffleYoungProjector_of_pos _ hQ]
  exact key _ hu _

/-- For `q > 0`, the Young projector at `Q = q²` commutes with the whole shuffle
Hecke action at parameter `q`. -/
theorem commute_regularShuffleYoungProjector_regularShuffleRep (q : ℝˣ) (hq : 0 < (q : ℝ))
    (Λ : (k + (n + 1)).Partition) (x : TypeAHeckeAlgebra ℝ q (k + (n + 1))) :
    Commute (regularShuffleYoungProjector k ((q : ℝ) ^ 2) Λ) (regularShuffleRep q k n x) := by
  rw [regularShuffleYoungProjector_sq q hq]
  exact (commute_sum_seminormalPathIdempotent (additiveContent_sq_ne_zero hq) Λ x).map
    (regularShuffleRep q k n)

/-- The Young projectors are idempotent at every positive parameter. -/
theorem isIdempotentElem_regularShuffleYoungProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition) :
    IsIdempotentElem (regularShuffleYoungProjector (n := n) k Q Λ) := by
  simp only [regularShuffleYoungProjector_of_pos _ hQ]
  have he := (completeOrthogonalIdempotents_seminormalPathIdempotent
    (additiveContent_sq_ne_zero (Real.sqrtUnit_pos hQ))).toOrthogonalIdempotents.embedding
      ⟨Sigma.mk Λ, sigma_mk_injective⟩
  exact he.isIdempotentElem_sum.map _

/-- The Young projectors of distinct shapes are orthogonal at every positive parameter. -/
theorem regularShuffleYoungProjector_mul (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (Λ Λ' : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector (n := n) k Q Λ * regularShuffleYoungProjector k Q Λ' =
      if Λ = Λ' then regularShuffleYoungProjector k Q Λ else 0 := by
  classical
  simp only [regularShuffleYoungProjector_of_pos _ hQ, ← map_mul]
  by_cases h : Λ = Λ'
  · subst Λ'
    simp [Finset.sum_mul, Finset.mul_sum, seminormalPathIdempotent_mul]
  · simp [Finset.sum_mul, Finset.mul_sum, seminormalPathIdempotent_mul, h]

/-- The Young projectors resolve the identity at every positive parameter. -/
@[simp]
theorem sum_regularShuffleYoungProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    ∑ Λ : (k + (n + 1)).Partition, regularShuffleYoungProjector (n := n) k Q Λ = 1 := by
  simp only [regularShuffleYoungProjector_of_pos _ hQ, ← map_sum]
  rw [← Fintype.sum_sigma (fun t => seminormalPathIdempotent _ t), sum_seminormalPathIdempotent,
    map_one]

/-- The young shuffle projectors form a complete orthogonal family at positive parameters. -/
theorem completeOrthogonalIdempotents_regularShuffleYoungProjector (k : ℕ)
    {Q : ℝ} (hQ : 0 < Q) :
    CompleteOrthogonalIdempotents (regularShuffleYoungProjector (n := n) k Q) := by
  classical
  exact ⟨OrthogonalIdempotents.iff_mul_eq.mpr (regularShuffleYoungProjector_mul k hQ),
    sum_regularShuffleYoungProjector k hQ⟩

/-- The Young projectors are symmetric at every parameter. -/
@[simp]
theorem transpose_regularShuffleYoungProjector (k : ℕ) (Q : ℝ) (Λ : (k + (n + 1)).Partition) :
    (regularShuffleYoungProjector (n := n) k Q Λ)ᵀ = regularShuffleYoungProjector k Q Λ := by
  by_cases hQ : 0 < Q
  · rw [regularShuffleYoungProjector_of_pos _ hQ]
    rw [transpose_regularShuffleRep, map_sum]
    simp only [reverse_seminormalPathIdempotent]
  · rw [regularShuffleYoungProjector_eq_zero_of_nonpos _ (le_of_not_gt hQ), transpose_zero]

/-- The Young projectors commute with `B_t` at every parameter. -/
theorem commute_regularShuffleYoungProjector_regularShuffleRightProjector (k : ℕ) (Q : ℝ)
    (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Commute (regularShuffleYoungProjector k Q Λ) (regularShuffleRightProjector k Q t) := by
  by_cases hQ : 0 < Q
  · rw [regularShuffleYoungProjector_of_pos _ hQ]
    have h := commute_regularShuffleRightProjector_regularShuffleRep (Real.sqrtUnit hQ)
      (Real.sqrtUnit_pos hQ) t
      (∑ t, seminormalPathIdempotent (additiveContent_sq_ne_zero (Real.sqrtUnit_pos hQ)) ⟨Λ, t⟩)
    rw [Real.sqrtUnit_sq hQ] at h
    exact h.symm
  · rw [regularShuffleYoungProjector_eq_zero_of_nonpos _ (le_of_not_gt hQ)]
    exact Commute.zero_left _

/-- The PBW expansion of a Young projector on the regular shuffle carrier: its coefficients are
the entries of the regular Young projector, and each `T_w` acts through a reduced word in the
explicit generator matrices. Every factor is continuous in `Q > 0`. -/
private theorem regularShuffleYoungProjector_eq_sum (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector k Q Λ =
      ∑ w : Equiv.Perm (Fin (k + (n + 1))), regularYoungProjector (n := k + n) Q Λ w 1 •
        ((Classical.choose ((permCoxeterSystem (k + (n + 1))).exists_isReduced w)).map
          fun i => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (Real.sqrt Q) i).prod := by
  classical
  let q := Real.sqrtUnit hQ
  let cs := permCoxeterSystem (k + (n + 1))
  have hn := additiveContent_sq_ne_zero (m := k + (n + 1)) (Real.sqrtUnit_pos hQ)
  let z : TypeAHeckeAlgebra ℝ q (k + (n + 1)) := ∑ t, seminormalPathIdempotent hn ⟨Λ, t⟩
  have hcoef (w : Equiv.Perm (Fin (k + (n + 1)))) :
      regularYoungProjector (n := k + n) Q Λ w 1 = (basisTw q cs).repr z w := by
    have h (t) := regularPathProjector_eq_leftMulMatrix (n := k + n) q
      (Real.sqrtUnit_pos hQ) hn ⟨Λ, t⟩
    simp only [q, Real.sqrtUnit_sq hQ] at h
    rw [regularYoungProjector_def]
    simp only [h, ← map_sum]
    rw [Algebra.leftMulMatrix_eq_repr_mul, coe_basisTw, Tw_one, mul_one]
    rfl
  have hTw (w : Equiv.Perm (Fin (k + (n + 1)))) :
      regularShuffleRep q k n (Tw q cs w) =
        ((Classical.choose (cs.exists_isReduced w)).map
          fun i => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (Real.sqrt Q) i).prod := by
    obtain ⟨hω, hw⟩ := Classical.choose_spec (cs.exists_isReduced w)
    conv_lhs => rw [hw, Tw_wordProd cs hω, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, regularShuffleRep_T]
    simp [q, Real.coe_sqrtUnit]
  have hz : z = ∑ w, (basisTw q cs).repr z w • Tw q cs w := by
    conv_lhs => rw [← (basisTw q cs).sum_repr z]
    simp only [coe_basisTw]
  have hprojector : regularShuffleYoungProjector k Q Λ = regularShuffleRep q k n z := by
    simp only [regularShuffleYoungProjector_of_pos _ hQ, q, z]
  rw [hprojector]
  rw [hz, map_sum]
  simp only [map_smul, hTw, hcoef]

/-- The Young projectors vary continuously on the whole positive half-line, including
`Q = 1`. -/
@[fun_prop]
theorem continuousOn_regularShuffleYoungProjector (k : ℕ) (Λ : (k + (n + 1)).Partition) :
    ContinuousOn (fun Q : ℝ => regularShuffleYoungProjector (n := n) k Q Λ) (Set.Ioi 0) := by
  refine ContinuousOn.congr (f := fun Q : ℝ =>
      ∑ w : Equiv.Perm (Fin (k + (n + 1))), regularYoungProjector (n := k + n) Q Λ w 1 •
        ((Classical.choose ((permCoxeterSystem (k + (n + 1))).exists_isReduced w)).map
          fun i => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (Real.sqrt Q) i).prod) ?_
    fun Q hQ => regularShuffleYoungProjector_eq_sum k hQ Λ
  refine continuousOn_finsetSum _ fun w _ => ?_
  have hc : ContinuousOn (fun Q : ℝ => regularYoungProjector (n := k + n) Q Λ w 1) (Set.Ioi 0) :=
    continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_regularYoungProjector (n := k + n) Λ) w) 1
  have hg (i : Fin (k + (n + 1) - 1)) : ContinuousOn
      (fun Q : ℝ => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (Real.sqrt Q) i) (Set.Ioi 0) :=
    ((Real.continuous_sqrt.continuousOn).inv₀ fun Q hQ => (Real.sqrt_pos.mpr hQ).ne').smul
      ((continuous_regularShuffleMatrix i).comp Real.continuous_sqrt).continuousOn
  exact hc.smul (continuousOn_list_prod _ fun i _ => hg i)

/-- At every positive parameter, each right shuffle path projector is an orthogonal projection. -/
theorem isStarProjection_regularShuffleRightProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    IsStarProjection (regularShuffleRightProjector k Q t) := by
  refine ⟨isIdempotentElem_regularShuffleRightProjector k hQ t, ?_⟩
  simp only [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    transpose_regularShuffleRightProjector]

/-- At every positive parameter, each shuffle Young projector is an orthogonal projection. -/
theorem isStarProjection_regularShuffleYoungProjector (k : ℕ) {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition) :
    IsStarProjection (regularShuffleYoungProjector (n := n) k Q Λ) := by
  refine ⟨isIdempotentElem_regularShuffleYoungProjector k hQ Λ, ?_⟩
  simp only [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    transpose_regularShuffleYoungProjector]

/-- At every positive parameter, `z_Λ B_t` is an orthogonal projection of the fixed Euclidean
carrier: a symmetric idempotent matrix. -/
theorem isStarProjection_regularShuffleYoungProjector_mul_regularShuffleRightProjector (k : ℕ)
    {Q : ℝ} (hQ : 0 < Q) (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    IsStarProjection (regularShuffleYoungProjector k Q Λ * regularShuffleRightProjector k Q t) :=
  (isStarProjection_regularShuffleYoungProjector k hQ Λ).mul
    (isStarProjection_regularShuffleRightProjector k hQ t)
    (commute_regularShuffleYoungProjector_regularShuffleRightProjector k Q Λ t)

/-- `z_Λ B_t` varies continuously on the whole positive half-line, including `Q = 1`. -/
@[fun_prop]
theorem continuousOn_regularShuffleYoungProjector_mul_regularShuffleRightProjector (k : ℕ)
    (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ContinuousOn
      (fun Q : ℝ => regularShuffleYoungProjector k Q Λ * regularShuffleRightProjector k Q t)
      (Set.Ioi 0) :=
  (continuousOn_regularShuffleYoungProjector k Λ).mul
    (continuousOn_regularShuffleRightProjector k t)

/-- **Rank constancy.** The rank of `z_Λ B_t` on the fixed regular shuffle carrier is the same at
all positive parameters, so it may be computed at `Q = 1`. -/
theorem rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector_eq (k : ℕ)
    {Q Q' : ℝ} (hQ : 0 < Q) (hQ' : 0 < Q') (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (regularShuffleYoungProjector k Q Λ * regularShuffleRightProjector k Q t).rank =
      (regularShuffleYoungProjector k Q' Λ * regularShuffleRightProjector k Q' t).rank :=
  ContinuousOn.matrix_rank_mul_eq_of_isIdempotentElem
    (continuousOn_regularShuffleYoungProjector k Λ)
    (continuousOn_regularShuffleRightProjector k t)
    (fun _ hQ => isIdempotentElem_regularShuffleYoungProjector k hQ Λ)
    (fun _ hQ => isIdempotentElem_regularShuffleRightProjector k hQ t)
    (fun Q _ => commute_regularShuffleYoungProjector_regularShuffleRightProjector k Q Λ t)
    isPreconnected_Ioi hQ hQ'

end TauCeti.TypeAHeckeAlgebra
