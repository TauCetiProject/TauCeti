/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.Sqrt
public import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.JucysMurphy
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.SchurElement
import TauCeti.Combinatorics.Young.StandardTableau.Separation
public import TauCeti.Combinatorics.Young.StandardTableau.Order
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Pi

/-!
# Continuous tableau projectors on the regular Hecke carrier

For each standard tableau path, interpolate the additive Jucys–Murphy matrices against the
other addable cells of its preceding diagrams. The resulting matrices on the fixed
permutation carrier are continuous for every positive real parameter, including `Q = 1`.
They are the left regular matrices of the seminormal path idempotents, and form a complete
family of symmetric orthogonal projections. Their sums over an endpoint shape give continuous
central Young projections.

Only contents of competing addable cells of the same preceding diagram occur in a denominator.
In particular the construction uses neither division by `Q - 1` nor separation of equal
contents belonging to unrelated branches.

## References

* A. Mathas, *Seminormal forms and Gram determinants for cellular algebras*,
  J. Reine Angew. Math. 619 (2008), 141–173, Section 3.
* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 2.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau Matrix

variable {n : ℕ}

private abbrev Path (n : ℕ) :=
  Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)

private def pathCell (t : Path n) (i : Fin n) : ℕ × ℕ :=
  (t.2.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)).val

private def pathInitial (t : Path n) (i : Fin n) : YoungDiagram :=
  t.2.initialDiagram (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)

private theorem cellContent_pathCell (t : Path n) (i : Fin n) :
    YoungDiagram.cellContent (pathCell t i) =
      labelContent t.2.toTableau (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i) := by
  simp only [pathCell, labelContent_def]

private theorem pathCell_addable (t : Path n) (i : Fin n) :
    (pathInitial t i).IsAddable (pathCell t i) := by
  simpa only [pathInitial, pathCell, rowIndex_def, colIndex_def, Prod.mk.eta] using
    t.2.isAddable_initialDiagram (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)

private theorem mem_pathInitial (t : Path n) (i : Fin n) (c : ℕ × ℕ) :
    c ∈ pathInitial t i ↔ ∃ j < i, pathCell t j = c := by
  rw [pathInitial, StandardYoungTableau.mem_initialDiagram]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨Fin.cast (YoungDiagram.card_ofPartition t.1) j, hj, by
      simpa [pathCell, rowIndex_def, colIndex_def] using h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨Fin.cast (YoungDiagram.card_ofPartition t.1).symm j, hj, by
      simpa [pathCell, rowIndex_def, colIndex_def] using h⟩

private noncomputable def pathFactors (t : Path n) : List (Fin n × (ℕ × ℕ)) :=
  (List.finRange n).flatMap fun i =>
    ((pathInitial t i).addables.erase (pathCell t i)).toList.map (i, ·)

private theorem mem_pathFactors (t : Path n) (i : Fin n) (c : ℕ × ℕ) :
    (i, c) ∈ pathFactors t ↔ (pathInitial t i).IsAddable c ∧ c ≠ pathCell t i := by
  classical
  rcases c with ⟨a, b⟩
  simp [pathFactors, YoungDiagram.mem_addables, and_comm]

private noncomputable def pathScalar (Q : ℝ) (t u : Path n) : ℝ :=
  ((pathFactors t).map fun p =>
    (additiveContent Q (YoungDiagram.cellContent (pathCell u p.1)) -
      additiveContent Q (YoungDiagram.cellContent p.2)) /
    (additiveContent Q (YoungDiagram.cellContent (pathCell t p.1)) -
      additiveContent Q (YoungDiagram.cellContent p.2))).prod

private theorem path_denominator_ne_zero {Q : ℝ} (hQ : 0 < Q) (t : Path n)
    {i : Fin n} {c : ℕ × ℕ} (hc : (i, c) ∈ pathFactors t) :
    additiveContent Q (YoungDiagram.cellContent (pathCell t i)) -
      additiveContent Q (YoungDiagram.cellContent c) ≠ 0 := by
  obtain ⟨hc, hne⟩ := (mem_pathFactors t i c).mp hc
  exact sub_ne_zero.mpr fun h => hne <|
    (YoungDiagram.injOn_additiveContent_cellContent _ hQ) hc (pathCell_addable t i) h.symm

private theorem pathScalar_self {Q : ℝ} (hQ : 0 < Q) (t : Path n) :
    pathScalar Q t t = 1 := by
  apply List.prod_eq_one
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact div_self (path_denominator_ne_zero hQ t hp)

private theorem pathScalar_eq_zero {Q : ℝ} (hQ : 0 < Q) (t u : Path n) (hne : u ≠ t) :
    pathScalar Q t u = 0 := by
  by_contra hz
  have hcells (i : Fin n) : pathCell u i = pathCell t i := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have hp : pathInitial u i = pathInitial t i := by
        apply SetLike.ext
        intro c
        simp only [mem_pathInitial]
        exact exists_congr fun j => and_congr_right fun hj => by rw [ih j hj]
      by_contra hc
      have hm : (i, pathCell u i) ∈ pathFactors t :=
        (mem_pathFactors t i _).mpr ⟨hp ▸ pathCell_addable u i, hc⟩
      apply hz
      apply List.prod_eq_zero_iff.mpr
      exact List.mem_map.mpr ⟨(i, pathCell u i), hm, by simp⟩
  apply hne
  apply StandardYoungTableau.sigma_comp_labelContent_injective_of_injOn_addables
    (additiveContent Q) (fun μ _ => μ.injOn_additiveContent_cellContent hQ)
  funext i
  dsimp only
  rw [← cellContent_pathCell, ← cellContent_pathCell, hcells]

private theorem pathScalar_eq {Q : ℝ} (hQ : 0 < Q) (t u : Path n) :
    pathScalar Q t u = if u = t then 1 else 0 := by
  split_ifs with h
  · subst u; exact pathScalar_self hQ t
  · exact pathScalar_eq_zero hQ t u h

private noncomputable def regularPathFactor (Q : ℝ) (t : Path (n + 1))
    (p : Fin (n + 1) × (ℕ × ℕ)) :
    Matrix (Equiv.Perm (Fin (n + 1))) (Equiv.Perm (Fin (n + 1))) ℝ :=
  (additiveContent Q (YoungDiagram.cellContent (pathCell t p.1)) -
      additiveContent Q (YoungDiagram.cellContent p.2))⁻¹ •
    ((permCoxeterSystem (n + 1)).additiveJucysMurphyMatrix (Real.sqrt Q) p.1 -
      additiveContent Q (YoungDiagram.cellContent p.2) • 1)

/-- The regular tableau projector is the ordered Lagrange product of the additive
Jucys–Murphy matrices, using only competing addable cells of the preceding path. -/
noncomputable def regularPathProjector (Q : ℝ) (t : Σ μ : (n + 1).Partition,
    StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Matrix (Equiv.Perm (Fin (n + 1))) (Equiv.Perm (Fin (n + 1))) ℝ :=
  ((pathFactors t).map (regularPathFactor Q t)).prod

/-- The regular tableau projector as an ordered product over labels and the other addable
cells of each preceding diagram. -/
theorem regularPathProjector_def (Q : ℝ) (t : Σ μ : (n + 1).Partition,
    StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    let cell := fun i : Fin (n + 1) =>
      (t.2.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)).val
    let initial := fun i : Fin (n + 1) =>
      t.2.initialDiagram (Fin.cast (YoungDiagram.card_ofPartition t.1).symm i)
    regularPathProjector Q t =
      (((List.finRange (n + 1)).flatMap fun i =>
        ((initial i).addables.erase (cell i)).toList.map (i, ·)).map fun p =>
          (additiveContent Q (YoungDiagram.cellContent (cell p.1)) -
            additiveContent Q (YoungDiagram.cellContent p.2))⁻¹ •
          ((permCoxeterSystem (n + 1)).additiveJucysMurphyMatrix (Real.sqrt Q) p.1 -
            additiveContent Q (YoungDiagram.cellContent p.2) • 1)).prod := by
  rfl

/-- The explicit positive-real interpolation is the matrix of left multiplication by the
algebraic tableau path idempotent. -/
theorem regularPathProjector_eq_leftMulMatrix (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularPathProjector ((q : ℝ) ^ 2) t =
      Algebra.leftMulMatrix (basisTw q (permCoxeterSystem (n + 1)))
        (seminormalPathIdempotent hn t) := by
  classical
  let F := (Algebra.leftMulMatrix (basisTw q (permCoxeterSystem (n + 1)))).comp
    (seminormalDiagonal hn)
  let f (p : Fin (n + 1) × (ℕ × ℕ)) (u : Path (n + 1)) : ℝ :=
    (additiveContent ((q : ℝ) ^ 2) (YoungDiagram.cellContent (pathCell u p.1)) -
      additiveContent ((q : ℝ) ^ 2) (YoungDiagram.cellContent p.2)) /
    (additiveContent ((q : ℝ) ^ 2) (YoungDiagram.cellContent (pathCell t p.1)) -
      additiveContent ((q : ℝ) ^ 2) (YoungDiagram.cellContent p.2))
  have hf (p) : F (f p) = regularPathFactor ((q : ℝ) ^ 2) t p := by
    have heq : f p =
        (additiveContent ((q : ℝ) ^ 2) (YoungDiagram.cellContent (pathCell t p.1)) -
          additiveContent ((q : ℝ) ^ 2) (YoungDiagram.cellContent p.2))⁻¹ •
        ((fun u : Path (n + 1) => additiveContent ((q : ℝ) ^ 2)
          (YoungDiagram.cellContent (pathCell u p.1))) -
          additiveContent ((q : ℝ) ^ 2) (YoungDiagram.cellContent p.2) • 1) := by
      funext u
      simp [f, div_eq_mul_inv, mul_comm]
    rw [heq]
    simp only [F, AlgHom.comp_apply, map_smul, map_sub, map_one, cellContent_pathCell,
      seminormalDiagonal_additiveContent, regularPathFactor, Real.sqrt_sq hq.le,
      CoxeterSystem.additiveJucysMurphyMatrix_eq_leftMulMatrix]
  have heval : ((pathFactors t).map f).prod = Pi.single t 1 := by
    funext u
    have h := pathScalar_eq (sq_pos_of_pos hq) t u
    simpa only [pathScalar, Pi.list_prod_apply, List.map_map, Function.comp_def,
      Pi.single_apply, f] using h
  rw [regularPathProjector, ← List.map_congr_left (fun p _ => hf p)]
  have hm := map_list_prod F ((pathFactors t).map f)
  rw [List.map_map, heval] at hm
  simpa only [F, AlgHom.comp_apply, Function.comp_def, seminormalPathIdempotent_def] using hm.symm

/-- Tableau projectors vary continuously on the whole positive half-line. -/
@[fun_prop]
theorem continuousOn_regularPathProjector
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ContinuousOn (fun Q : ℝ => regularPathProjector Q t) (Set.Ioi 0) := by
  apply continuousOn_list_prod (pathFactors t)
  intro p hp
  obtain ⟨hc, hne⟩ := (mem_pathFactors t p.1 p.2).mp hp
  exact (YoungDiagram.continuousOn_inv_sub_additiveContent_cellContent
    (pathCell_addable t p.1) hc hne.symm).smul
      (((permCoxeterSystem (n + 1)).continuousOn_additiveJucysMurphyMatrix_sqrt p.1).sub
        ((continuousOn_additiveContent_pos _).smul continuousOn_const))

private theorem commute_regularPathFactor (Q : ℝ) (t : Path (n + 1))
    (p r : Fin (n + 1) × (ℕ × ℕ)) :
    Commute (regularPathFactor Q t p) (regularPathFactor Q t r) := by
  apply Commute.smul_left
  apply Commute.smul_right
  exact ((CoxeterSystem.commute_additiveJucysMurphyMatrix _ _ p.1 r.1).sub_right
    ((Commute.one_right _).smul_right _)).sub_left
      (((Commute.one_left _).sub_right ((Commute.one_left _).smul_right _)).smul_left _)

/-- The regular tableau projectors are symmetric matrices. Together with idempotence this
makes them orthogonal projections for the fixed Euclidean inner product. -/
@[simp]
theorem transpose_regularPathProjector (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    (regularPathProjector Q t)ᵀ = regularPathProjector Q t := by
  classical
  have ht (p) : (regularPathFactor Q t p)ᵀ = regularPathFactor Q t p := by
    simp [regularPathFactor]
  rw [regularPathProjector, transpose_list_prod, List.map_map]
  simp only [Function.comp_def, ht]
  exact (List.reverse_perm _).symm.prod_eq'
    (List.pairwise_map.mpr (List.pairwise_of_forall (commute_regularPathFactor Q t))) |>.symm

private theorem regularPathProjector_sqrt {Q : ℝ} (hQ : 0 < Q)
    (t : Path (n + 1)) :
    regularPathProjector Q t =
      Algebra.leftMulMatrix (basisTw (Real.sqrtUnit hQ) (permCoxeterSystem (n + 1)))
        (seminormalPathIdempotent (additiveContent_sq_ne_zero (Real.sqrtUnit_pos hQ)) t) := by
  simpa only [Real.sq_sqrtUnit hQ] using
    regularPathProjector_eq_leftMulMatrix (Real.sqrtUnit hQ) (Real.sqrtUnit_pos hQ) _ t

/-- The regular path matrices form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_regularPathProjector {Q : ℝ} (hQ : 0 < Q) :
    CompleteOrthogonalIdempotents (regularPathProjector (n := n) Q) := by
  classical
  have h := (completeOrthogonalIdempotents_seminormalPathIdempotent
    (additiveContent_sq_ne_zero (Real.sqrtUnit_pos hQ))).map
        (Algebra.leftMulMatrix
          (basisTw (Real.sqrtUnit hQ) (permCoxeterSystem (n + 1)))).toRingHom
  convert h using 1
  funext t
  exact regularPathProjector_sqrt hQ t

/-- Products of regular tableau projectors retain the selected path precisely when the
paths agree. -/
@[simp]
theorem regularPathProjector_mul {Q : ℝ} (hQ : 0 < Q)
    (t u : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularPathProjector Q t * regularPathProjector Q u =
      if t = u then regularPathProjector Q t else 0 :=
  (completeOrthogonalIdempotents_regularPathProjector hQ).toOrthogonalIdempotents.mul_eq t u

/-- The regular tableau projectors resolve the identity on the permutation carrier. -/
@[simp]
theorem sum_regularPathProjector {Q : ℝ} (hQ : 0 < Q) :
    ∑ t, regularPathProjector (n := n) Q t = 1 :=
  (completeOrthogonalIdempotents_regularPathProjector hQ).complete

/-- Every path has a nonzero regular projection at every positive parameter. -/
@[simp]
theorem regularPathProjector_ne_zero {Q : ℝ} (hQ : 0 < Q)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    regularPathProjector Q t ≠ 0 := by
  classical
  rw [regularPathProjector_sqrt hQ]
  let q := Real.sqrtUnit hQ
  have hi := Algebra.leftMulMatrix_injective (basisTw q (permCoxeterSystem (n + 1)))
  intro h
  exact seminormalPathIdempotent_ne_zero _ t (hi (h.trans (map_zero _).symm))

/-- Path projections commute with every right regular generator. -/
theorem commute_regularPathProjector_heckeRightMatrix (Q : ℝ)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))
    (j : Fin n) :
    Commute (regularPathProjector Q t)
      ((permCoxeterSystem (n + 1)).heckeRightMatrix (Real.sqrt Q) j) := by
  apply Commute.list_prod_left
  intro A hA
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hA
  exact ((CoxeterSystem.commute_additiveJucysMurphyMatrix_heckeRightMatrix _ _ p.1 j).sub_left
    ((Commute.one_left _).smul_left _)).smul_left _

/-- The sum of the path projections ending at `μ`, on the fixed permutation carrier. -/
noncomputable def regularYoungProjector (Q : ℝ) (μ : (n + 1).Partition) :
    Matrix (Equiv.Perm (Fin (n + 1))) (Equiv.Perm (Fin (n + 1))) ℝ :=
  ∑ t, regularPathProjector Q ⟨μ, t⟩

/-- A Young projection is the sum of its endpoint's path projections. -/
theorem regularYoungProjector_def (Q : ℝ) (μ : (n + 1).Partition) :
    regularYoungProjector Q μ = ∑ t, regularPathProjector Q ⟨μ, t⟩ :=
  (rfl)

/-- Young projections commute with every right regular generator. -/
theorem commute_regularYoungProjector_heckeRightMatrix (Q : ℝ) (μ : (n + 1).Partition)
    (j : Fin n) :
    Commute (regularYoungProjector Q μ)
      ((permCoxeterSystem (n + 1)).heckeRightMatrix (Real.sqrt Q) j) := by
  rw [regularYoungProjector_def]
  exact Commute.sum_left _ _ _ fun t _ => commute_regularPathProjector_heckeRightMatrix Q ⟨μ, t⟩ j

/-- The Young projections vary continuously through `Q = 1`. -/
@[fun_prop]
theorem continuousOn_regularYoungProjector (μ : (n + 1).Partition) :
    ContinuousOn (fun Q : ℝ => regularYoungProjector Q μ) (Set.Ioi 0) :=
  continuousOn_finsetSum _ fun t _ => continuousOn_regularPathProjector ⟨μ, t⟩

/-- The Young projections are symmetric in the fixed Euclidean coordinates. -/
@[simp]
theorem transpose_regularYoungProjector (Q : ℝ) (μ : (n + 1).Partition) :
    (regularYoungProjector Q μ)ᵀ = regularYoungProjector Q μ := by
  simp only [regularYoungProjector_def, transpose_sum, transpose_regularPathProjector]

/-- Young projections are pairwise orthogonal idempotents. -/
@[simp]
theorem regularYoungProjector_mul {Q : ℝ} (hQ : 0 < Q) (μ ν : (n + 1).Partition) :
    regularYoungProjector Q μ * regularYoungProjector Q ν =
      if μ = ν then regularYoungProjector Q μ else 0 := by
  classical
  by_cases h : μ = ν
  · subst ν
    simp [regularYoungProjector, Finset.sum_mul, Finset.mul_sum, regularPathProjector_mul hQ]
  · simp [regularYoungProjector, Finset.sum_mul, Finset.mul_sum, regularPathProjector_mul hQ, h]

/-- The Young projections form a resolution of the identity. -/
@[simp]
theorem sum_regularYoungProjector {Q : ℝ} (hQ : 0 < Q) :
    ∑ μ : (n + 1).Partition, regularYoungProjector Q μ = 1 := by
  simp only [regularYoungProjector_def]
  rw [← Fintype.sum_sigma]
  exact sum_regularPathProjector hQ

/-- Young projections commute with all left multiplication operators: they are the central
shape projections of the regular Hecke algebra. -/
theorem commute_regularYoungProjector_leftMulMatrix (q : ℝˣ) (hq : 0 < (q : ℝ))
    (μ : (n + 1).Partition) (x : TypeAHeckeAlgebra ℝ q (n + 1)) :
    Commute (regularYoungProjector ((q : ℝ) ^ 2) μ)
      (Algebra.leftMulMatrix (basisTw q (permCoxeterSystem (n + 1))) x) := by
  classical
  have hn := additiveContent_sq_ne_zero (m := n + 1) hq
  have h := (commute_sum_seminormalPathIdempotent hn μ x).map
    (Algebra.leftMulMatrix (basisTw q (permCoxeterSystem (n + 1))))
  simpa only [map_sum, regularYoungProjector_def,
    ← regularPathProjector_eq_leftMulMatrix q hq hn] using h

/-- At every positive parameter, Young projections commute with the left regular generators. -/
theorem commute_regularYoungProjector_heckeLeftMatrix {Q : ℝ} (hQ : 0 < Q)
    (μ : (n + 1).Partition) (i : Fin n) :
    Commute (regularYoungProjector Q μ)
      ((permCoxeterSystem (n + 1)).heckeLeftMatrix (Real.sqrt Q) i) := by
  classical
  have h := commute_regularYoungProjector_leftMulMatrix (Real.sqrtUnit hQ)
    (Real.sqrtUnit_pos hQ) μ ((Real.sqrtUnit hQ : ℝ) • T (n := n + 1) (Real.sqrtUnit hQ) i)
  rw [← CoxeterSystem.heckeLeftMatrix_eq_leftMulMatrix] at h
  rw [Real.sq_sqrtUnit hQ, Real.val_sqrtUnit] at h
  exact h

/-- **The Young projectors at `Q = 1`.** The first column of the regular Young projector of `μ`
holds the PBW coefficients of the central idempotent of `μ` in the group algebra of the symmetric
group: the entry at `w` is `(f^μ / (n + 1)!) χ^μ(w⁻¹)`, where `χ^μ` is the seminormal character
of shape `μ` at `q = 1`. -/
theorem regularYoungProjector_one_apply_one (μ : (n + 1).Partition)
    (w : Equiv.Perm (Fin (n + 1))) :
    regularYoungProjector 1 μ w 1 =
      standardCount (YoungDiagram.ofPartition μ) / (n + 1).factorial *
        seminormalCharacter (additiveContent_sq_ne_zero (q := ((1 : ℝˣ) : ℝ)) one_pos) μ
          (Tw 1 (permCoxeterSystem (n + 1)) w⁻¹) := by
  have hn := additiveContent_sq_ne_zero (q := ((1 : ℝˣ) : ℝ)) one_pos (m := n + 1)
  have h (t) := regularPathProjector_eq_leftMulMatrix (n := n) (1 : ℝˣ) one_pos hn ⟨μ, t⟩
  simp only [Units.val_one, one_pow] at h
  rw [regularYoungProjector_def]
  simp only [h, ← map_sum]
  rw [Algebra.leftMulMatrix_eq_repr_mul, coe_basisTw, Tw_one, mul_one,
    sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent,
    basisTw_repr_seminormalCentralIdempotent_of_eq_inv hn inv_one.symm]

end TauCeti.TypeAHeckeAlgebra
