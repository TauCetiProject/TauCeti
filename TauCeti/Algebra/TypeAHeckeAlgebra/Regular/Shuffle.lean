/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.RightProjector
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Matrix
public import TauCeti.LinearAlgebra.Matrix.Rank.Continuous

/-!
# Continuous projections on the regular shuffle carrier

The shuffle module `Sh_k(H_l^reg)` of the left regular module of the Hecke algebra on `l`
strands is realized on the fixed carrier indexed by `ShuffleMask k l × Equiv.Perm (Fin l)`: a
mask together with a PBW index. In these coordinates the generators `g_i = √Q T_i` of the Hecke
algebra on `k + l` strands have the explicit matrices
`TauCeti.TypeAHeckeAlgebra.regularShuffleMatrix k l Q i`, which are symmetric and continuous in
`Q`, including through `Q = 1`. For every positive `q` the whole shuffle action is the algebra
map `TauCeti.TypeAHeckeAlgebra.regularShuffleRep k l q`, sending `g_i` to the matrix at `Q = q ^ 2`
and the reversal anti-automorphism to the transpose.

For a standard tableau `t` of a partition `ν` of `l = n + 1`, the projection
`B_ν(Q) = 1 ⊗ right(e_t)`, `TauCeti.TypeAHeckeAlgebra.regularShuffleRestProjector`, applies the
right path projection of the rest module at every mask. Since right multiplication commutes with
the left regular action, `B_ν(Q)` commutes with every shuffle generator, for every `Q`. For a
partition `Λ` of `k + l`, the central Young projection
`TauCeti.TypeAHeckeAlgebra.regularShuffleYoungProjector k Q Λ` is the image of the central shape
idempotent of the Hecke algebra on `k + l` strands. It is continuous on `Q > 0`, since its PBW
coordinates are a column of the continuous regular Young projection.

Hence `z_Λ(Q) B_ν(Q)` is a continuous family of orthogonal projections on one fixed
finite-dimensional Euclidean space, and its rank is the same for all `Q > 0`
(the theorem
`rank_regularShuffleYoungProjector_mul_regularShuffleRestProjector_eq_of_pos`
below).
Since the range of `right(e_t)` is a single copy of the Specht module `S^ν`, this rank measures
the `S^Λ`-isotypic part of `Sh_k(S^ν)`, and its constancy is what transports the parabolic
induction rule from the symmetric group at `Q = 1` to every positive parameter. Neither that
identification nor the value of the rank at `Q = 1` is proved in this file.

## References

* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2.
* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open Matrix
open scoped Kronecker

section Generators

variable (k l : ℕ)

/-- The matrix of `g_i = √Q T_i` on the regular shuffle carrier: the shuffle matrix whose rest
matrices are the left regular Hecke matrices at `√Q`. -/
noncomputable def regularShuffleMatrix (Q : ℝ) (i : Fin (k + l - 1)) :
    Matrix (ShuffleMask k l × Equiv.Perm (Fin l)) (ShuffleMask k l × Equiv.Perm (Fin l)) ℝ :=
  shuffleMatrix k (Real.sqrt Q) ((permCoxeterSystem l).heckeLeftMatrix (Real.sqrt Q)) i

/-- The regular shuffle matrices are the shuffle matrices of the left regular matrices. -/
theorem regularShuffleMatrix_def (Q : ℝ) (i : Fin (k + l - 1)) :
    regularShuffleMatrix k l Q i =
      shuffleMatrix k (Real.sqrt Q) ((permCoxeterSystem l).heckeLeftMatrix (Real.sqrt Q)) i :=
  (rfl)

/-- The regular shuffle matrices depend continuously on `Q`, including at `Q = 1`. -/
@[fun_prop]
theorem continuous_regularShuffleMatrix (i : Fin (k + l - 1)) :
    Continuous fun Q : ℝ => regularShuffleMatrix k l Q i :=
  continuous_shuffleMatrix Real.continuous_sqrt
    (fun j => (permCoxeterSystem l).continuous_heckeLeftMatrix_sqrt j) i

/-- The regular shuffle matrices are symmetric. -/
@[simp]
theorem transpose_regularShuffleMatrix (Q : ℝ) (i : Fin (k + l - 1)) :
    (regularShuffleMatrix k l Q i)ᵀ = regularShuffleMatrix k l Q i :=
  transpose_shuffleMatrix _ (fun j => (permCoxeterSystem l).transpose_heckeLeftMatrix _ j) i

/-- The shuffle action on the left regular module, in the product of the mask basis and the
PBW basis. -/
noncomputable def regularShuffleRep (q : ℝˣ) :
    TypeAHeckeAlgebra ℝ q (k + l) →ₐ[ℝ]
      Matrix (ShuffleMask k l × Equiv.Perm (Fin l)) (ShuffleMask k l × Equiv.Perm (Fin l)) ℝ :=
  (LinearMap.toMatrixAlgEquiv (shuffleBasis k l (basisTw q (permCoxeterSystem l)))).toAlgHom.comp
    (shuffleRep k (Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q l)))

variable {k l}

/-- The entries of the regular shuffle action are PBW coordinates. -/
theorem regularShuffleRep_apply (q : ℝˣ) (x : TypeAHeckeAlgebra ℝ q (k + l))
    (a b : ShuffleMask k l × Equiv.Perm (Fin l)) :
    regularShuffleRep k l q x a b =
      (basisTw q (permCoxeterSystem l)).repr
        (shuffleRep k (Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q l)) x
          (Pi.single b.1 (Tw q (permCoxeterSystem l) b.2)) a.1) a.2 := by
  simp [regularShuffleRep, LinearMap.toMatrixAlgEquiv_apply]

/-- At any unit parameter, the shuffle generators act by the explicit shuffle matrices. -/
theorem regularShuffleRep_T_eq_shuffleMatrix (q : ℝˣ) (i : Fin (k + l - 1)) :
    regularShuffleRep k l q (T q i) = (q : ℝ)⁻¹ •
      shuffleMatrix k (q : ℝ) ((permCoxeterSystem l).heckeLeftMatrix (q : ℝ)) i := by
  classical
  have h := shuffleMatrix_eq_toMatrix (k := k) (Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q l))
    (basisTw q (permCoxeterSystem l)) (G := (permCoxeterSystem l).heckeLeftMatrix (q : ℝ))
    (fun j => by
      rw [CoxeterSystem.heckeLeftMatrix_eq_leftMulMatrix, Algebra.leftMulMatrix_apply,
        map_smul]) i
  rw [h, map_smul, smul_smul, inv_mul_cancel₀ (Units.ne_zero q), one_smul]
  ext a b
  simp [regularShuffleRep, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]

/-- At a positive parameter `q`, the generator `g_i = q T_i` acts on the regular shuffle carrier
by the explicit matrix at `Q = q ^ 2`. -/
theorem regularShuffleRep_T {q : ℝˣ} (hq : 0 < (q : ℝ)) (i : Fin (k + l - 1)) :
    regularShuffleRep k l q (T q i) = (q : ℝ)⁻¹ • regularShuffleMatrix k l ((q : ℝ) ^ 2) i := by
  simpa only [regularShuffleMatrix_def, Real.sqrt_sq hq.le] using
    regularShuffleRep_T_eq_shuffleMatrix q i

/-- At any unit parameter the regular shuffle action intertwines reversal with transposition. -/
theorem regularShuffleRep_reverse {q : ℝˣ}
    (x : TypeAHeckeAlgebra ℝ q (k + l)) :
    regularShuffleRep k l q (reverse q x) = (regularShuffleRep k l q x)ᵀ := by
  have hx : x ∈ Algebra.adjoin ℝ (Set.range (T (n := k + l) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [reverse_T, regularShuffleRep_T_eq_shuffleMatrix, transpose_smul,
      transpose_shuffleMatrix _ (fun j => (permCoxeterSystem l).transpose_heckeLeftMatrix _ j)]
  | algebraMap r =>
    rw [reverse_algebraMap, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_transpose]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, transpose_add]
  | mul x y _ _ hx hy => rw [reverse_mul, map_mul, map_mul, hx, hy, transpose_mul]

end Generators

section RestProjector

variable {k n : ℕ}

/-- The projection `B_ν = 1 ⊗ right(e_t)` on the regular shuffle carrier: right multiplication by
the path idempotent of `t` on the rest module, at every mask. -/
noncomputable def regularShuffleRestProjector (k : ℕ) (Q : ℝ)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
      (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) ℝ :=
  (1 : Matrix (ShuffleMask k (n + 1)) (ShuffleMask k (n + 1)) ℝ) ⊗ₖ regularRightPathProjector Q t

/-- The projection `B_ν` is the identity on masks tensored with the right path projection. -/
theorem regularShuffleRestProjector_def (Q : ℝ)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    regularShuffleRestProjector k Q t =
      (1 : Matrix (ShuffleMask k (n + 1)) (ShuffleMask k (n + 1)) ℝ) ⊗ₖ
        regularRightPathProjector Q t :=
  (rfl)

/-- The projections `B_ν` are continuous on the whole positive half-line. -/
@[fun_prop]
theorem continuousOn_regularShuffleRestProjector
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    ContinuousOn (fun Q : ℝ => regularShuffleRestProjector k Q t) (Set.Ioi 0) := by
  refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
  -- Expose the Kronecker entry explicitly: simp unfolds it before kronecker_apply can fire.
  change ContinuousOn (fun Q : ℝ =>
    (1 : Matrix (ShuffleMask k (n + 1)) (ShuffleMask k (n + 1)) ℝ) a.1 b.1 *
      regularRightPathProjector Q t a.2 b.2) (Set.Ioi 0)
  exact continuousOn_const.mul
    (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_regularRightPathProjector t) a.2) b.2)

/-- The projections `B_ν` are symmetric. -/
@[simp]
theorem transpose_regularShuffleRestProjector (Q : ℝ)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    (regularShuffleRestProjector k Q t)ᵀ = regularShuffleRestProjector k Q t := by
  simp only [regularShuffleRestProjector_def, ← kroneckerMap_transpose,
    transpose_one, transpose_regularRightPathProjector]

/-- The projections `B_ν` attached to different paths are orthogonal idempotents. -/
@[simp]
theorem regularShuffleRestProjector_mul {Q : ℝ} (hQ : 0 < Q)
    (t u : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    regularShuffleRestProjector k Q t * regularShuffleRestProjector k Q u =
      if t = u then regularShuffleRestProjector k Q t else 0 := by
  rw [regularShuffleRestProjector_def, regularShuffleRestProjector_def, ← mul_kronecker_mul,
    one_mul, regularRightPathProjector_mul hQ]
  split_ifs <;> simp

/-- Each `B_ν` is idempotent. -/
theorem isIdempotentElem_regularShuffleRestProjector {Q : ℝ} (hQ : 0 < Q)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    IsIdempotentElem (regularShuffleRestProjector k Q t) := by
  rw [IsIdempotentElem, regularShuffleRestProjector_mul hQ]
  simp

/-- The projections `B_ν` over all paths resolve the identity. -/
@[simp]
theorem sum_regularShuffleRestProjector {Q : ℝ} (hQ : 0 < Q) :
    ∑ t, regularShuffleRestProjector (n := n) k Q t = 1 := by
  simp only [regularShuffleRestProjector_def]
  rw [← one_kronecker_one, ← sum_regularRightPathProjector hQ]
  exact (map_sum (kroneckerBilinear (R := ℝ) (1 : Matrix (ShuffleMask k (n + 1)) _ ℝ)) _ _).symm

/-- `B_ν` commutes with every regular shuffle generator, at every parameter. -/
theorem commute_regularShuffleRestProjector_regularShuffleMatrix (Q : ℝ)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν))
    (i : Fin (k + (n + 1) - 1)) :
    Commute (regularShuffleRestProjector k Q t) (regularShuffleMatrix k (n + 1) Q i) :=
  (commute_shuffleMatrix_one_kronecker (l := n + 1) _
    (fun j => commute_regularRightPathProjector_heckeLeftMatrix Q t j) i).symm

/-- At a positive parameter `q`, `B_ν` at `Q = q ^ 2` commutes with the whole regular shuffle
action. -/
theorem commute_regularShuffleRestProjector_regularShuffleRep {q : ℝˣ} (hq : 0 < (q : ℝ))
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν))
    (x : TypeAHeckeAlgebra ℝ q (k + (n + 1))) :
    Commute (regularShuffleRestProjector k ((q : ℝ) ^ 2) t) (regularShuffleRep k (n + 1) q x) := by
  have hx : x ∈ Algebra.adjoin ℝ (Set.range (T (n := k + (n + 1)) q)) := by
    rw [adjoin_range_T]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [regularShuffleRep_T hq]
    exact (commute_regularShuffleRestProjector_regularShuffleMatrix _ t i).smul_right _
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add_right hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_right hy

end RestProjector

section YoungProjector

variable {k n : ℕ}

/-- The central Young projection `z_Λ(Q)` on the regular shuffle carrier: for `Q > 0`, the image
of the central shape idempotent of `Λ` under the regular shuffle action at `q = √Q`. It is zero
for `Q ≤ 0`. -/
noncomputable def regularShuffleYoungProjector (k : ℕ) (Q : ℝ) (Λ : (k + (n + 1)).Partition) :
    Matrix (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1)))
      (ShuffleMask k (n + 1) × Equiv.Perm (Fin (n + 1))) ℝ :=
  if hQ : 0 < Q then
    regularShuffleRep k (n + 1) (Real.sqrtUnit hQ)
      (seminormalCentralIdempotent (fun _ hd _ => additiveContent_natCast_ne_zero_of_pos
        (sq_pos_of_pos (Real.sqrtUnit_pos hQ)) hd) Λ)
  else 0

/-- At `Q = q ^ 2` with `q > 0`, the central Young projection is the image of the central shape
idempotent under the regular shuffle action at `q`. -/
theorem regularShuffleYoungProjector_eq_regularShuffleRep {q : ℝˣ} (hq : 0 < (q : ℝ))
    (Λ : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector k ((q : ℝ) ^ 2) Λ =
      regularShuffleRep k (n + 1) q (seminormalCentralIdempotent
        (fun _ hd _ => additiveContent_natCast_ne_zero_of_pos (sq_pos_of_pos hq) hd) Λ) := by
  simp only [regularShuffleYoungProjector, sq_pos_of_pos hq, ↓reduceDIte]
  -- The two parameters are equal units, but they index different Hecke algebras.
  have key : ∀ q₁ q₂ : ℝˣ, q₁ = q₂ →
      ∀ (h₁ : ∀ d : ℕ, 0 < d → d ≤ k + (n + 1) → additiveContent ((q₁ : ℝ) ^ 2) d ≠ 0)
        (h₂ : ∀ d : ℕ, 0 < d → d ≤ k + (n + 1) → additiveContent ((q₂ : ℝ) ^ 2) d ≠ 0),
        regularShuffleRep k (n + 1) q₁ (seminormalCentralIdempotent h₁ Λ) =
          regularShuffleRep k (n + 1) q₂ (seminormalCentralIdempotent h₂ Λ) := by
    rintro _ _ rfl _ _
    rfl
  exact key _ _ (Units.ext (by simpa only [Real.val_sqrtUnit] using Real.sqrt_sq hq.le)) _ _

/-- The central Young projection vanishes off the positive half-line. -/
theorem regularShuffleYoungProjector_of_nonpos {Q : ℝ} (hQ : Q ≤ 0)
    (Λ : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector k Q Λ = 0 := by
  simp [regularShuffleYoungProjector, hQ.not_gt]

/-- Central Young projections of different shapes are orthogonal idempotents. -/
@[simp]
theorem regularShuffleYoungProjector_mul {Q : ℝ} (hQ : 0 < Q) (Λ Λ' : (k + (n + 1)).Partition) :
    regularShuffleYoungProjector k Q Λ * regularShuffleYoungProjector k Q Λ' =
      if Λ = Λ' then regularShuffleYoungProjector k Q Λ else 0 := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝˣ, 0 < (q : ℝ) ∧ (q : ℝ) ^ 2 = Q :=
    ⟨Real.sqrtUnit hQ, Real.sqrtUnit_pos hQ, Real.sqrtUnit_sq hQ⟩
  simp only [regularShuffleYoungProjector_eq_regularShuffleRep hq, ← map_mul,
    seminormalCentralIdempotent_mul]
  split_ifs <;> simp

/-- Each central Young projection is idempotent. -/
theorem isIdempotentElem_regularShuffleYoungProjector {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition) :
    IsIdempotentElem (regularShuffleYoungProjector k Q Λ) := by
  rw [IsIdempotentElem, regularShuffleYoungProjector_mul hQ]
  simp

/-- The central Young projections resolve the identity. -/
@[simp]
theorem sum_regularShuffleYoungProjector {Q : ℝ} (hQ : 0 < Q) :
    ∑ Λ : (k + (n + 1)).Partition, regularShuffleYoungProjector k Q Λ = 1 := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝˣ, 0 < (q : ℝ) ∧ (q : ℝ) ^ 2 = Q :=
    ⟨Real.sqrtUnit hQ, Real.sqrtUnit_pos hQ, Real.sqrtUnit_sq hQ⟩
  simp only [regularShuffleYoungProjector_eq_regularShuffleRep hq, ← map_sum,
    sum_seminormalCentralIdempotent, map_one]

/-- The central Young projections are symmetric. -/
@[simp]
theorem transpose_regularShuffleYoungProjector (Q : ℝ) (Λ : (k + (n + 1)).Partition) :
    (regularShuffleYoungProjector k Q Λ)ᵀ = regularShuffleYoungProjector k Q Λ := by
  rcases le_or_gt Q 0 with hQ | hQ
  · rw [regularShuffleYoungProjector_of_nonpos hQ, transpose_zero]
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝˣ, 0 < (q : ℝ) ∧ (q : ℝ) ^ 2 = Q :=
    ⟨Real.sqrtUnit hQ, Real.sqrtUnit_pos hQ, Real.sqrtUnit_sq hQ⟩
  rw [regularShuffleYoungProjector_eq_regularShuffleRep hq, ← regularShuffleRep_reverse,
    reverse_seminormalCentralIdempotent]

/-- At a positive parameter, a central Young projection commutes with the whole regular shuffle
action. -/
theorem commute_regularShuffleYoungProjector_regularShuffleRep {q : ℝˣ} (hq : 0 < (q : ℝ))
    (Λ : (k + (n + 1)).Partition) (x : TypeAHeckeAlgebra ℝ q (k + (n + 1))) :
    Commute (regularShuffleYoungProjector k ((q : ℝ) ^ 2) Λ) (regularShuffleRep k (n + 1) q x) := by
  rw [regularShuffleYoungProjector_eq_regularShuffleRep hq]
  have hc : Commute (seminormalCentralIdempotent
      (fun _ hd _ => additiveContent_natCast_ne_zero_of_pos (sq_pos_of_pos hq) hd) Λ) x :=
    (Subalgebra.mem_center_iff.mp (seminormalCentralIdempotent_mem_center _ Λ) x).symm
  exact hc.map _

/-- At a positive parameter, a central Young projection commutes with every regular shuffle
generator. -/
theorem commute_regularShuffleYoungProjector_regularShuffleMatrix {Q : ℝ} (hQ : 0 < Q)
    (Λ : (k + (n + 1)).Partition) (i : Fin (k + (n + 1) - 1)) :
    Commute (regularShuffleYoungProjector k Q Λ) (regularShuffleMatrix k (n + 1) Q i) := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝˣ, 0 < (q : ℝ) ∧ (q : ℝ) ^ 2 = Q :=
    ⟨Real.sqrtUnit hQ, Real.sqrtUnit_pos hQ, Real.sqrtUnit_sq hQ⟩
  have h := (commute_regularShuffleYoungProjector_regularShuffleRep hq Λ (T q i)).smul_right
    (q : ℝ)
  rwa [regularShuffleRep_T hq, smul_smul, mul_inv_cancel₀ hq.ne', one_smul] at h

/-- Central Young projections commute with the rest projections `B_ν`. -/
theorem commute_regularShuffleYoungProjector_regularShuffleRestProjector (Q : ℝ)
    (Λ : (k + (n + 1)).Partition)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    Commute (regularShuffleYoungProjector k Q Λ) (regularShuffleRestProjector k Q t) := by
  rcases le_or_gt Q 0 with hQ | hQ
  · rw [regularShuffleYoungProjector_of_nonpos hQ]
    exact Commute.zero_left _
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝˣ, 0 < (q : ℝ) ∧ (q : ℝ) ^ 2 = Q :=
    ⟨Real.sqrtUnit hQ, Real.sqrtUnit_pos hQ, Real.sqrtUnit_sq hQ⟩
  rw [regularShuffleYoungProjector_eq_regularShuffleRep hq]
  exact (commute_regularShuffleRestProjector_regularShuffleRep hq t _).symm

/-- The PBW coordinates of a central shape idempotent are the identity column of the regular
Young projection. -/
private theorem basisTw_repr_seminormalCentralIdempotent {q : ℝˣ} (hq : 0 < (q : ℝ))
    (Λ : (k + (n + 1)).Partition) (w : Equiv.Perm (Fin (k + (n + 1)))) :
    (basisTw q (permCoxeterSystem (k + (n + 1)))).repr (seminormalCentralIdempotent
        (fun _ hd _ => additiveContent_natCast_ne_zero_of_pos (sq_pos_of_pos hq) hd) Λ) w =
      regularYoungProjector (n := k + n) ((q : ℝ) ^ 2) Λ w 1 := by
  rw [regularYoungProjector_def]
  simp only [regularPathProjector_eq_leftMulMatrix q hq
    (fun _ hd _ => additiveContent_natCast_ne_zero_of_pos (sq_pos_of_pos hq) hd)]
  rw [← map_sum, sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent,
    Algebra.leftMulMatrix_eq_repr_mul, coe_basisTw, Tw_one, mul_one]
  -- `k + n + 1` and `k + (n + 1)` are definitionally equal strand counts.
  rfl

/-- The central Young projections are continuous on the whole positive half-line, including
at `Q = 1`. -/
@[fun_prop]
theorem continuousOn_regularShuffleYoungProjector (Λ : (k + (n + 1)).Partition) :
    ContinuousOn (fun Q : ℝ => regularShuffleYoungProjector k Q Λ) (Set.Ioi 0) := by
  classical
  -- Expand the central idempotent in the PBW basis: its coordinates are entries of the
  -- continuous regular Young projection, and each `T_w` acts by a product of generator
  -- matrices along a fixed reduced word.
  choose ω hω using fun w : Equiv.Perm (Fin (k + (n + 1))) =>
    (permCoxeterSystem (k + (n + 1))).exists_isReduced w
  refine ContinuousOn.congr (f := fun Q => ∑ w, regularYoungProjector (n := k + n) Q Λ w 1 •
    ((ω w).map fun i => (Real.sqrt Q)⁻¹ • regularShuffleMatrix k (n + 1) Q i).prod) ?_ ?_
  · have hinv : ContinuousOn (fun Q : ℝ => (Real.sqrt Q)⁻¹) (Set.Ioi 0) :=
      Real.continuous_sqrt.continuousOn.inv₀ fun Q hQ => (Real.sqrt_pos.mpr hQ).ne'
    exact continuousOn_finsetSum _ fun w _ =>
      (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_regularYoungProjector Λ) w) 1).smul
        (continuousOn_list_prod _ fun i _ =>
          hinv.smul (continuous_regularShuffleMatrix k (n + 1) i).continuousOn)
  · intro Q hQ
    obtain ⟨q, hq, rfl⟩ : ∃ q : ℝˣ, 0 < (q : ℝ) ∧ (q : ℝ) ^ 2 = Q :=
      ⟨Real.sqrtUnit hQ, Real.sqrtUnit_pos hQ, Real.sqrtUnit_sq hQ⟩
    simp only [regularShuffleYoungProjector_eq_regularShuffleRep hq]
    conv_lhs => rw [← (basisTw q (permCoxeterSystem (k + (n + 1)))).sum_repr
      (seminormalCentralIdempotent _ Λ)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, basisTw_repr_seminormalCentralIdempotent hq, coe_basisTw, Real.sqrt_sq hq.le]
    congr 1
    conv_lhs => rw [(hω w).2]
    rw [Tw_wordProd _ (hω w).1, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => by simp [regularShuffleRep_T hq]

end YoungProjector

section Multiplicity

variable {k n : ℕ}

/-- For `Q > 0`, `z_Λ(Q) B_ν(Q)` is an orthogonal projection: a symmetric idempotent. -/
theorem isStarProjection_regularShuffleYoungProjector_mul_regularShuffleRestProjector {Q : ℝ}
    (hQ : 0 < Q) (Λ : (k + (n + 1)).Partition)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    IsStarProjection (regularShuffleYoungProjector k Q Λ * regularShuffleRestProjector k Q t) where
  isIdempotentElem := (isIdempotentElem_regularShuffleYoungProjector hQ Λ).mul_of_commute
    (commute_regularShuffleYoungProjector_regularShuffleRestProjector Q Λ t)
    (isIdempotentElem_regularShuffleRestProjector hQ t)
  isSelfAdjoint := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_regularShuffleYoungProjector, transpose_regularShuffleRestProjector]
    exact (commute_regularShuffleYoungProjector_regularShuffleRestProjector Q Λ t).symm.eq

/-- The projections `z_Λ(Q) B_ν(Q)` vary continuously on the positive half-line. -/
@[fun_prop]
theorem continuousOn_regularShuffleYoungProjector_mul_regularShuffleRestProjector
    (Λ : (k + (n + 1)).Partition)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    ContinuousOn
      (fun Q : ℝ => regularShuffleYoungProjector k Q Λ * regularShuffleRestProjector k Q t)
      (Set.Ioi 0) :=
  (continuousOn_regularShuffleYoungProjector Λ).mul (continuousOn_regularShuffleRestProjector t)

/-- **Rank constancy.** The rank of the continuous orthogonal projection `z_Λ(Q) B_ν(Q)` on the
regular shuffle carrier does not depend on the positive parameter `Q`; in particular it equals
its value at `Q = 1`. -/
theorem rank_regularShuffleYoungProjector_mul_regularShuffleRestProjector_eq_of_pos {Q Q' : ℝ}
    (hQ : 0 < Q) (hQ' : 0 < Q') (Λ : (k + (n + 1)).Partition)
    (t : Σ ν : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition ν)) :
    (regularShuffleYoungProjector k Q Λ * regularShuffleRestProjector k Q t).rank =
      (regularShuffleYoungProjector k Q' Λ * regularShuffleRestProjector k Q' t).rank :=
  (continuousOn_regularShuffleYoungProjector Λ).matrix_rank_mul_eq_of_isIdempotentElem
    (continuousOn_regularShuffleRestProjector t)
    (fun _ hQ => isIdempotentElem_regularShuffleYoungProjector hQ Λ)
    (fun _ hQ => isIdempotentElem_regularShuffleRestProjector hQ t)
    (fun Q _ => commute_regularShuffleYoungProjector_regularShuffleRestProjector Q Λ t)
    isPreconnected_Ioi hQ hQ'

end Multiplicity

end TauCeti.TypeAHeckeAlgebra
