/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Cancellation
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Representatives of nonunital K₀ with equal scalar parts

Let `ε : A⁺ → R` be the augmentation of a star algebra over a commutative star ring.
When projections over `R` cancel, `[p] - [q]` belongs to `K₀(A)` exactly when `ε(p) ∼ ε(q)`
by `TauCeti.ProjectionKZero.of_mk_eq_of_mk_iff_of_hasProjectionCancellation`.
For equivalent scalar parts,
`Matrix.isMurrayVonNeumannEquivalent_iff_exists_mem_unitary_mul_fromBlocks_mul_star`
gives a scalar unitary conjugating `p ⊕ 0` to a projection with scalar part `0 ⊕ ε(q)`.

Even without cancellation, `TauCeti.ProjectionKZero.exists_eq_sub_one` writes each class
as `[p] - [1]`. By `TauCeti.ProjectionKZero.of_mk_eq_of_mk_iff_exists_one`, adjoining a
common identity block makes the scalar projections equivalent. Conjugation then gives
`[e] - [0 ⊕ 1]` with `ε(e) = 0 ⊕ 1`, as needed for the trace pairing.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed. (1998), §§5.4–5.5.
-/

public section

open Algebra Matrix

namespace TauCeti.UnitizationKZero

variable {R A m n : Type*} [CommRing R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
  [Fintype m] [Fintype n] {p : Matrix m m (Unitization R A)} {q : Matrix n n (Unitization R A)}

omit [StarModule R A] in
private theorem isMurrayVonNeumannEquivalent_map_iff_exists_unitary_conj
    [DecidableEq m] [DecidableEq n]
    (hp : IsStarProjection p) {r : Matrix n n R} :
    IsMurrayVonNeumannEquivalent (p.map (Unitization.fstStarAlgHom R A)) r ↔
      ∃ u ∈ unitary (Matrix (m ⊕ n) (m ⊕ n) R),
        let U := u.map (algebraMap R (Unitization R A))
        (U * fromBlocks p 0 0 0 * star U).map (Unitization.fstStarAlgHom R A) =
          fromBlocks 0 0 0 r := by
  rw [isMurrayVonNeumannEquivalent_iff_exists_mem_unitary_mul_fromBlocks_mul_star
    (hp.matrix_map (Unitization.fstStarAlgHom R A))]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have hu : (u.map (algebraMap R (Unitization R A))).map (Unitization.fstStarAlgHom R A) = u := by
    simp only [Matrix.map_map, Function.comp_def, Unitization.fstStarAlgHom_apply,
      Unitization.fst_algebraMap, Algebra.algebraMap_self_apply, Matrix.map_id']
  simp [Matrix.map_mul, Matrix.star_map, fromBlocks_map, hu]

/-- When scalar projections cancel, a scalar unitary can make the scalar parts of
`p ⊕ 0` and `0 ⊕ q` identical exactly when `[p] - [q]` belongs to `K₀(A)`. -/
theorem of_mk_sub_of_mk_mem_iff_exists_unitary_conj_scalar_parts_eq [DecidableEq m]
    [DecidableEq n] (hc : HasProjectionCancellation R) (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    GrothendieckAddGroup.of (ProjectionMonoid.mk p hp) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk q hq) ∈ UnitizationKZero R A ↔
      ∃ u ∈ unitary (Matrix (m ⊕ n) (m ⊕ n) R),
        let U := u.map (algebraMap R (Unitization R A))
        (U * fromBlocks p 0 0 0 * star U).map (Unitization.fstStarAlgHom R A) =
          (fromBlocks 0 0 0 q).map (Unitization.fstStarAlgHom R A) := by
  rw [mem_iff, map_sub, sub_eq_zero, augmentation_def, ProjectionKZero.map_of_mk,
    ProjectionKZero.map_of_mk, ProjectionKZero.of_mk_eq_of_mk_iff_of_hasProjectionCancellation hc,
    NonUnitalStarRingHom.coe_ofClass,
    isMurrayVonNeumannEquivalent_map_iff_exists_unitary_conj hp]
  simp [fromBlocks_map]

/-- **Standard representatives for nonunital K₀.** Every class is a difference `[e] - [0 ⊕ 1]`
with the second projection equal to the scalar part of the first. -/
theorem exists_eq_sub_inl_fromBlocks_zero_one (x : UnitizationKZero R A) :
    ∃ (k l : ℕ) (e : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) (Unitization R A))
      (he : IsStarProjection e),
      e.map (Unitization.fstStarAlgHom R A) = fromBlocks 0 0 0 1 ∧
      (x : ProjectionKZero (Unitization R A)) = GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
        inl R A (GrothendieckAddGroup.of (ProjectionMonoid.mk (fromBlocks
          (0 : Matrix (Fin k) (Fin k) R) 0 0 (1 : Matrix (Fin l) (Fin l) R))
          ((IsStarProjection.zero _).fromBlocks_zero₁₂_zero₂₁ (.one _)))) := by
  let : Ring (Unitization R A) := Algebra.semiringToRing R
  obtain ⟨k, p, hp, l, hx⟩ := ProjectionKZero.exists_eq_sub_one x.val
  have hmem := x.property
  rw [hx, mem_iff, map_sub, sub_eq_zero, augmentation_def, ProjectionKZero.map_of_mk,
    ProjectionKZero.map_of_mk, ProjectionKZero.of_mk_eq_of_mk_iff_exists_one] at hmem
  obtain ⟨j, hj⟩ := hmem
  -- Reindex the stabilized projections so both blocks of the representative use finite ordinals.
  let P := fromBlocks p 0 0 (1 : Matrix (Fin j) (Fin j) (Unitization R A))
  have hP : IsStarProjection P := hp.fromBlocks_zero₁₂_zero₂₁ (.one _)
  let E := reindex finSumFinEquiv finSumFinEquiv P
  have hE : IsStarProjection E :=
    (hP.isMurrayVonNeumannEquivalent_reindex finSumFinEquiv).isStarProjection_right
  have hε : IsMurrayVonNeumannEquivalent (E.map (Unitization.fstStarAlgHom R A))
      (1 : Matrix (Fin (l + j)) (Fin (l + j)) R) := by
    unfold E
    rw [← Matrix.reindex_map]
    simpa [P, fromBlocks_map, Matrix.map_one] using hj.reindex finSumFinEquiv finSumFinEquiv
  obtain ⟨u, hu, huε⟩ := (isMurrayVonNeumannEquivalent_map_iff_exists_unitary_conj hE).1 hε
  have hU := Matrix.map_mem_unitary (algebraMap R (Unitization R A)) algebraMap_star_comm hu
  have hE₀ := hE.fromBlocks_zero₁₂_zero₂₁
    (IsStarProjection.zero (Matrix (Fin (l + j)) (Fin (l + j)) (Unitization R A)))
  have he := (hE₀.isMurrayVonNeumannEquivalent_mul_mul_star hU).isStarProjection_right
  refine ⟨k + j, l + j, _, he, huε, ?_⟩
  have hinl : inl R A (GrothendieckAddGroup.of (ProjectionMonoid.mk
      (1 : Matrix (Fin (l + j)) (Fin (l + j)) R) (.one _))) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk
        (1 : Matrix (Fin (l + j)) (Fin (l + j)) (Unitization R A)) (.one _)) := by
    rw [inl_def, ProjectionKZero.map_of_mk]
    simp [Matrix.map_one]
  rw [ProjectionMonoid.mk_mul_mul_star hE₀ hU, ProjectionMonoid.mk_fromBlocks_zero hE,
    ProjectionMonoid.mk_reindex hP, ProjectionMonoid.mk_fromBlocks hp (.one _),
    ProjectionMonoid.mk_zero_fromBlocks (.one _), hinl, hx]
  -- The common identity summand cancels in the group completion.
  rw [ProjectionMonoid.mk_one (m := Fin (l + j)), ProjectionMonoid.mk_one (m := Fin l),
    ProjectionMonoid.mk_one (m := Fin j)]
  simp only [Fintype.card_fin, add_smul, map_add, add_sub_add_right_eq_sub]

end TauCeti.UnitizationKZero
