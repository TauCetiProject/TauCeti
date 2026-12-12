/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.ProjectionKZero
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Representatives of nonunital K₀ with equal scalar parts

Write `ε : A⁺ → 𝕜` for the augmentation of a star algebra over `ℝ` or `ℂ`. A difference
`[p] - [q]` of projection classes over `A⁺` belongs to `K₀(A)` precisely when the scalar
projections `ε(p)` and `ε(q)` have equal rank. The matrices may have different sizes.
After padding by zeros, a scalar unitary conjugates the first projection to one with
the same scalar part as the second. Only scalar projections need cancellation here.

`TauCeti.UnitizationKZero.exists_eq_of_mk_sub_inl_of_mk` gives each class a representative
`[e] - [0 ⊕ 1]` with `ε(e) = 0 ⊕ 1`. In particular, the matrix difference has entries
in `A`, as needed to compute the trace pairing. No norm on `A` is needed.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed. (1998), §§5.4–5.5.
-/

public section

open Algebra Matrix

namespace TauCeti.UnitizationKZero

variable {𝕜 A m n : Type*} [RCLike 𝕜] [NonUnitalSemiring A] [StarRing A] [Module 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarModule 𝕜 A] [Fintype m] [Fintype n]
  {p : Matrix m m (Unitization 𝕜 A)} {q : Matrix n n (Unitization 𝕜 A)}

/-- A difference of projection classes over the unitization lies in `K₀(A)` exactly when
the scalar parts have equal rank. -/
theorem of_mk_sub_of_mk_mem_iff_rank_eq (hp : IsStarProjection p) (hq : IsStarProjection q) :
    GrothendieckAddGroup.of (ProjectionMonoid.mk p hp) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk q hq) ∈ UnitizationKZero 𝕜 A ↔
      (p.map (Unitization.fstStarAlgHom 𝕜 A)).rank =
        (q.map (Unitization.fstStarAlgHom 𝕜 A)).rank := by
  rw [mem_iff, map_sub, sub_eq_zero, ← (ProjectionKZero.rankAddEquiv 𝕜).injective.eq_iff]
  simp only [augmentation_def, ProjectionKZero.map_of_mk, ProjectionKZero.rankAddEquiv_of_mk,
    Nat.cast_inj, NonUnitalStarRingHom.coe_ofClass]

/-- After padding `p` and `q` into opposite corners, a scalar unitary can make their scalar
parts identical exactly when `[p] - [q]` belongs to `K₀(A)`. -/
theorem of_mk_sub_of_mk_mem_iff_exists_mem_unitary [DecidableEq m] [DecidableEq n]
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    GrothendieckAddGroup.of (ProjectionMonoid.mk p hp) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk q hq) ∈ UnitizationKZero 𝕜 A ↔
      ∃ u ∈ unitary (Matrix (m ⊕ n) (m ⊕ n) 𝕜),
        let U := u.map (algebraMap 𝕜 (Unitization 𝕜 A))
        (U * fromBlocks p 0 0 0 * star U).map (Unitization.fstStarAlgHom 𝕜 A) =
          (fromBlocks 0 0 0 q).map (Unitization.fstStarAlgHom 𝕜 A) := by
  rw [of_mk_sub_of_mk_mem_iff_rank_eq hp hq,
    ← isMurrayVonNeumannEquivalent_iff_rank_eq (hp.matrix_map (Unitization.fstStarAlgHom 𝕜 A))
      (hq.matrix_map (Unitization.fstStarAlgHom 𝕜 A)),
    isMurrayVonNeumannEquivalent_iff_exists_mem_unitary_mul_fromBlocks_mul_star
      (hp.matrix_map (Unitization.fstStarAlgHom 𝕜 A))]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have hu : (u.map (algebraMap 𝕜 (Unitization 𝕜 A))).map (Unitization.fstStarAlgHom 𝕜 A) = u := by
    ext i j
    simp
  simp [Matrix.map_mul, Matrix.star_map, fromBlocks_map, hu]

/-- **Standard representatives for nonunital K₀.** Every class is a difference `[e] - [0 ⊕ 1]`
with the second projection equal to the scalar part of the first. -/
theorem exists_eq_of_mk_sub_inl_of_mk (x : UnitizationKZero 𝕜 A) :
    ∃ (k l : ℕ) (e : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) (Unitization 𝕜 A))
      (he : IsStarProjection e),
      e.map (Unitization.fstStarAlgHom 𝕜 A) = fromBlocks 0 0 0 1 ∧
      (x : ProjectionKZero (Unitization 𝕜 A)) = GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
        inl 𝕜 A (GrothendieckAddGroup.of (ProjectionMonoid.mk (fromBlocks
          (0 : Matrix (Fin k) (Fin k) 𝕜) 0 0 (1 : Matrix (Fin l) (Fin l) 𝕜))
          ((IsStarProjection.zero _).fromBlocks_zero₁₂_zero₂₁ (.one _)))) := by
  -- The complement used in the difference-of-projections formula needs additive inverses.
  let : NonUnitalRing A :=
    { ‹NonUnitalSemiring A›, Module.addCommMonoidToAddCommGroup 𝕜 (M := A) with }
  obtain ⟨k, p, hp, l, hx⟩ := ProjectionKZero.exists_eq_sub_one x.val
  have hmem := x.property
  rw [hx] at hmem
  obtain ⟨u, hu, huε⟩ := (of_mk_sub_of_mk_mem_iff_exists_mem_unitary hp (.one _)).1 hmem
  have hU := Matrix.map_mem_unitary (algebraMap 𝕜 (Unitization 𝕜 A)) algebraMap_star_comm hu
  have h := (hp.isMurrayVonNeumannEquivalent_fromBlocks_zero (n := Fin l)).trans
    ((hp.fromBlocks_zero₁₂_zero₂₁ (.zero _)).isMurrayVonNeumannEquivalent_mul_mul_star hU)
  refine ⟨k, l, _, h.isStarProjection_right, ?_, ?_⟩
  · simpa [fromBlocks_map, Matrix.map_one] using huε
  · rw [hx, ← ProjectionMonoid.mk_eq_mk h, ProjectionMonoid.mk_zero_fromBlocks (.one _),
      inl_def, ProjectionKZero.map_of_mk]
    congr 2
    simp [Matrix.map_one]

end TauCeti.UnitizationKZero
