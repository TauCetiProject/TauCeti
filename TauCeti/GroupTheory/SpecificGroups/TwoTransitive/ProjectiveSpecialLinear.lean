/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Projectivization.MultipleTransitivity

/-!
# Multiple transitivity of `PSL(d, K)` on projective space

Let `K` be a field. The projective special linear group `PSL(ι, K)` acts faithfully on the points
of the projective space `ℙ K (ι → K)` (Mathlib). This file determines how transitive the action is.

* It is `2`-transitive over every field and in every dimension, because `SL(ι, K)` is.
* In dimension at least three it is not `3`-transitive: a linear map carries collinear points to
  collinear points, and there are three distinct collinear points as well as three non-collinear
  ones.
* On the projective line `ℙ¹(K) = ℙ K (Fin 2 → K)` only the identity of `PSL(2, K)` fixes three
  distinct points, so the action on ordered triples of distinct points is free. It is transitive
  exactly when every element of `K` is a square: an element of `GL(2, K)` moving one triple to
  another is unique up to a scalar factor, and a scalar multiple of it has determinant one exactly
  when its determinant is a square. For a finite field this means that `K` has characteristic
  two. So `PSL(2, 2^e)` is sharply `3`-transitive on its `2^e + 1` points, while for odd `q`
  the group `PSL(2, q)` is not `3`-transitive.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.isMultiplyPretransitive_two`: `PSL(ι, K)` is `2`-transitive
  on `ℙ K (ι → K)`.
* `Matrix.ProjectiveSpecialLinearGroup.not_isMultiplyPretransitive_three`: if `ι` has at least
  three elements, `PSL(ι, K)` is not `3`-transitive on `ℙ K (ι → K)`.
* `Matrix.ProjectiveSpecialLinearGroup.isCancelSMul_embedding_three`: `PSL(2, K)` acts freely on
  the ordered triples of distinct points of the projective line.
* `Matrix.ProjectiveSpecialLinearGroup.isMultiplyPretransitive_three_iff_forall_isSquare`:
  `PSL(2, K)` is `3`-transitive on the projective line exactly when every element of `K` is a
  square.
* `Matrix.ProjectiveSpecialLinearGroup.isMultiplyPretransitive_three_iff_ringChar_eq_two`: for a
  finite field `K`, `PSL(2, K)` is `3`-transitive on the projective line exactly when `K` has
  characteristic two.

## References

* P. J. Cameron, *Notes on classical groups*, §2.1, Theorem 2.4 and Exercise 2.4.
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups
open MulAction Projectivization

namespace Matrix.ProjectiveSpecialLinearGroup

section General

variable (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K]

/-- **`PSL(ι, K)` is `2`-transitive on projective space**, over every field. -/
instance isMultiplyPretransitive_two :
    IsMultiplyPretransitive (ProjectiveSpecialLinearGroup ι K) (ℙ K (ι → K)) 2 :=
  IsPretransitive.of_embedding (σ := QuotientGroup.mk)
    (f := ⟨id, fun g x ↦ (smul_proj_mk g x).symm⟩) Function.surjective_id

/-- **`PSL(ι, K)` is not `3`-transitive in dimension at least three**, over every field: it
preserves collinearity, and a projective space of dimension at least two has three distinct
collinear points as well as three non-collinear ones. -/
theorem not_isMultiplyPretransitive_three (h : 3 ≤ Fintype.card ι) :
    ¬ IsMultiplyPretransitive (ProjectiveSpecialLinearGroup ι K) (ℙ K (ι → K)) 3 := by
  intro hG
  refine Projectivization.not_isMultiplyPretransitive_three (SpecialLinearGroup ι K) K (ι → K)
    (by rw [rank_fun']; exact_mod_cast h) ⟨fun x y ↦ ?_⟩
  -- A triple-moving element of `PSL(ι, K)` lifts to `SL(ι, K)`.
  obtain ⟨g, hg⟩ := exists_smul_eq (ProjectiveSpecialLinearGroup ι K) x y
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨s, Function.Embedding.ext fun i ↦ ?_⟩
  rw [smul_apply, ← smul_proj_mk, ← smul_apply, hg]

end General

section ProjectiveLine

variable {K : Type*} [Field K]

/-- **`PSL(2, K)` acts freely on ordered triples of distinct points of the projective line**: an
element fixing three distinct points is the identity. -/
instance isCancelSMul_embedding_three :
    IsCancelSMul (ProjectiveSpecialLinearGroup (Fin 2) K) (Fin 3 ↪ ℙ K (Fin 2 → K)) := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun g p hg ↦ ?_
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g
  have hs : SpecialLinearGroup.toGL s ∈ stabilizer (GL (Fin 2) K) p := by
    rw [mem_stabilizer_iff]
    ext i
    rw [smul_apply, SpecialLinearGroup.toGL_smul_projectivization, ← smul_proj_mk, ← smul_apply,
      hg]
  rw [stabilizer_eq_center, SpecialLinearGroup.toGL_mem_center_iff] at hs
  exact (QuotientGroup.eq_one_iff s).2 hs

/-- **`PSL(2, K)` is `3`-transitive on the projective line exactly when every element of `K` is a
square.** An element of `GL(2, K)` moving one triple of distinct points to another is unique up to
a scalar factor, and some scalar multiple of it has determinant one exactly when its determinant
is a square. -/
theorem isMultiplyPretransitive_three_iff_forall_isSquare :
    IsMultiplyPretransitive (ProjectiveSpecialLinearGroup (Fin 2) K) (ℙ K (Fin 2 → K)) 3 ↔
      ∀ a : K, IsSquare a := by
  constructor
  · intro h a
    rcases eq_or_ne a 0 with rfl | ha
    · exact IsSquare.zero
    -- Compare the diagonal matrix `diag(a, 1)` with an element of `SL(2, K)` moving the triple
    -- `[1 : 0], [1 : 1], [0 : 1]` in the same way: they differ by a scalar matrix.
    let p : Fin 3 ↪ ℙ K (Fin 2 → K) :=
      ⟨![mk K ![1, 0] (by simp), mk K ![1, 1] (by simp), mk K ![0, 1] (by simp)], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩
    let d : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero (diagonal ![a, 1]) (by simp [ha])
    obtain ⟨g, hg⟩ := exists_smul_eq (ProjectiveSpecialLinearGroup (Fin 2) K) p (d • p)
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g
    have hs : (SpecialLinearGroup.toGL s)⁻¹ * d ∈ stabilizer (GL (Fin 2) K) p := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      ext i
      simp only [smul_apply]
      rw [SpecialLinearGroup.toGL_smul_projectivization, ← smul_proj_mk, ← smul_apply,
        ← smul_apply, hg]
    rw [stabilizer_eq_center, GeneralLinearGroup.center_eq_range_scalar] at hs
    obtain ⟨u, hu⟩ := hs
    rw [eq_inv_mul_iff_mul_eq] at hu
    have hdet : (u : K) ^ 2 = a := by
      simpa [d] using congr(Matrix.det ($hu : Matrix (Fin 2) (Fin 2) K))
    exact ⟨u, by rw [← hdet, sq]⟩
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    -- An element of `GL(2, K)` moving `x` to `y` has a square determinant, so it moves points as
    -- an element of `SL(2, K)` does.
    obtain ⟨g, hg⟩ := exists_smul_eq (GL (Fin 2) K) x y
    obtain ⟨r, hr⟩ := h (g : Matrix (Fin 2) (Fin 2) K).det
    obtain ⟨s, hs⟩ := GeneralLinearGroup.exists_specialLinearGroup_smul_eq_smul (g := g) (r := r)
      (by rw [hr, Fintype.card_fin, sq])
    refine ⟨s, Function.Embedding.ext fun i ↦ ?_⟩
    rw [smul_apply, smul_proj_mk, hs, ← smul_apply, hg]

/-- **Over a finite field, `PSL(2, K)` is `3`-transitive on the projective line exactly when `K`
has characteristic two**, that is, when the number of elements of `K` is even. -/
theorem isMultiplyPretransitive_three_iff_ringChar_eq_two [Finite K] :
    IsMultiplyPretransitive (ProjectiveSpecialLinearGroup (Fin 2) K) (ℙ K (Fin 2 → K)) 3 ↔
      ringChar K = 2 := by
  have := Fintype.ofFinite K
  rw [isMultiplyPretransitive_three_iff_forall_isSquare]
  refine ⟨fun h ↦ ?_, FiniteField.isSquare_of_char_two⟩
  by_contra hK
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hK
  exact ha (h a)

end ProjectiveLine

end Matrix.ProjectiveSpecialLinearGroup
