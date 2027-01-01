/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Dual.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular
import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Dual.Bidual
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity

/-!
# Duality of the minimal and maximal operator space structures

For a complex normed space `E`, the dual of the largest operator space structure on `E` is the
smallest one on `E*`, and conversely: `MAX(E)* = MIN(E*)` and `MIN(E)* = MAX(E*)`.

The first is the universal property of `MAX(E)`. For the second, the norms of `MAX(E*)` are tested
on matrices over its dual `MIN(E**)`, and local reflexivity replaces these by matrices over `MIN(E)`
that take the same values on finitely many functionals.

## Main declarations

* `TauCeti.OperatorSpace.dual_maximal`: `MAX(E)* = MIN(E*)`.
* `TauCeti.OperatorSpace.dual_minimal`: `MIN(E)* = MAX(E*)`.

## References

* D. P. Blecher and V. I. Paulsen, *Tensor products of operator spaces*, J. Funct. Anal. 99 (1991),
  262–292.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The duality `MAX(E)* = MIN(E*)`.** -/
@[simp]
theorem dual_maximal : (maximal E).dual = minimal (StrongDual ℂ E) :=
  ext_of_square fun _ _ ↦ eq_of_forall_ge_iff fun c ↦ by
    by_cases hc : 0 ≤ c
    · exact (matrixNorm_dual_le_iff hc).trans (matrixNorm_minimal_strongDual_le_iff hc).symm
    · exact iff_of_false (fun h ↦ hc (((maximal E).dual.matrixNorm_nonneg _).trans h))
        fun h ↦ hc (((minimal (StrongDual ℂ E)).matrixNorm_nonneg _).trans h)

variable {E} in
/-- **Local reflexivity for matrices over `MIN(E)`**: a matrix over `MIN(E**)` can be replaced by a
matrix over `MIN(E)` of almost the same norm that takes the same values on a finite-dimensional
space of functionals. -/
private theorem exists_matrixNorm_minimal_le {m n : Type*} [Fintype m] [Fintype n]
    (ψ : Matrix m n (StrongDual ℂ (StrongDual ℂ E))) (G : Submodule ℂ (StrongDual ℂ E))
    [FiniteDimensional ℂ G] {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Matrix m n E, (∀ i j, ∀ g ∈ G, g (x i j) = ψ i j g) ∧
      (minimal E).matrixNorm x ≤
        (1 + ε) * (minimal (StrongDual ℂ (StrongDual ℂ E))).matrixNorm ψ := by
  obtain ⟨x, hxG, hx⟩ :=
    exists_forall_mem_apply_eq_and_norm_sum_smul_le (fun i : m × n ↦ ψ i.1 i.2) G hε
  have hψ := (minimal (StrongDual ℂ (StrongDual ℂ E))).matrixNorm_nonneg ψ
  refine ⟨of fun i j ↦ x (i, j), fun i j ↦ hxG (i, j),
    (matrixNorm_minimal_le_iff_forall_norm_sum_le (by positivity)).2 fun w v ↦ ?_⟩
  have h := (hx fun i ↦ w i.1 * v i.2).2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  refine h.trans ?_
  rw [mul_assoc (1 + ε), mul_assoc (1 + ε)]
  gcongr
  exact (minimal _).norm_sum_smul_le_matrixNorm ψ w v

/-- **The duality `MIN(E)* = MAX(E*)`.** -/
@[simp]
theorem dual_minimal : (minimal E).dual = maximal (StrongDual ℂ E) := by
  refine ext_of_square fun n f ↦
    (matrixNorm_maximal_le_iff.1 le_rfl (minimal E).dual).antisymm ?_
  have hf := (minimal E).dual.matrixNorm_nonneg f
  -- Test the norm of `f` over `MAX(E*)` on a matrix `ψ` over its dual `MIN(E**)`.
  refine matrixNorm_le_iff_forall_dual.2 fun ψ hψ ↦ ?_
  rw [dual_maximal] at hψ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Replace `ψ` by a matrix `x` over `MIN(E)` that agrees with it on the entries of `f`.
  let G := Submodule.span ℂ (Set.range fun i : Fin n × Fin n ↦ f i.1 i.2)
  have : FiniteDimensional ℂ G := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨x, hxG, hx⟩ := exists_matrixNorm_minimal_le ψ G
    (ε := ε / ((minimal E).dual.matrixNorm f + 1)) (by positivity)
  have hψx : kroneckerMap (fun (χ : StrongDual ℂ (StrongDual ℂ E)) φ ↦ χ φ) ψ f =
      kroneckerMap (fun a (φ : StrongDual ℂ E) ↦ φ a) x f := by
    ext i j
    rw [kroneckerMap_apply, kroneckerMap_apply,
      hxG i.1 j.1 _ (Submodule.subset_span ⟨(i.2, j.2), rfl⟩)]
  rw [hψx, norm_ofMatrix_kroneckerMap_swap (fun (φ : StrongDual ℂ E) a ↦ φ a)]
  refine (norm_ofMatrix_kroneckerMap_apply_le (s := minimal E) f x).trans ?_
  calc _ ≤ (minimal E).dual.matrixNorm f *
        ((1 + ε / ((minimal E).dual.matrixNorm f + 1)) * 1) := by
        gcongr
        exact hx.trans (by gcongr)
    _ = (minimal E).dual.matrixNorm f + ε * ((minimal E).dual.matrixNorm f /
        ((minimal E).dual.matrixNorm f + 1)) := by ring
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

end OperatorSpace

end TauCeti
