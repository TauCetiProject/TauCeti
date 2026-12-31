/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Polynomial.RightDivision
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Left characteristic matrix factors from evaluation images

Suppose the images of the evaluations `A(z i)` of a polynomial matrix intersect
trivially. If the image of `scalar n (z i) - D` lies in the image of `A(z i)` for
every `i`, then `A = charmatrix D * M` for some polynomial matrix `M`.
-/

public section

open Polynomial
namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
section
variable {S : Type*} [CommRing S]

private theorem map_eval_charmatrix_mul_add (D : Matrix n n S) (M : Matrix n n S[X])
    (R : Matrix n n S) (s : S) :
    (charmatrix D * M + R.map C).map (eval s) = (scalar n s - D) * M.map (eval s) + R := by
  have hc : (R.map C).map (eval s) = R := by ext; simp
  rw [Matrix.map_add _ (fun _ _ ↦ eval_add), hc]
  simp only [← coe_evalRingHom, Matrix.map_mul]
  rw [coe_evalRingHom, map_eval_charmatrix]

/-- A left linear factor exists if its evaluated columns lie in the images of the
evaluated polynomial matrix and those images have trivial intersection. -/
theorem exists_eq_charmatrix_mul_of_mulVec_mem_range {ι : Type*}
    (A : Matrix n n S[X]) (z : ι → S)
    (h : ⨅ i, LinearMap.range (A.map (eval (z i))).mulVecLin = ⊥)
    (D : Matrix n n S)
    (hD : ∀ i x, (scalar n (z i) - D) *ᵥ x ∈ LinearMap.range (A.map (eval (z i))).mulVecLin) :
    ∃ M : Matrix n n S[X], A = charmatrix D * M := by
  obtain ⟨M, R, he⟩ : ∃ M : Matrix n n S[X], ∃ R : Matrix n n S,
      charmatrix D * M + R.map C = A := by
    refine ⟨(Aᵀ.divByCharmatrixRight Dᵀ)ᵀ, (Aᵀ.evalRight Dᵀ)ᵀ, ?_⟩
    simpa only [transpose_add, transpose_mul, ← charmatrix_transpose, transpose_transpose,
      transpose_map] using congrArg transpose (divByCharmatrixRight_mul_add_evalRight Aᵀ Dᵀ)
  have hr : R = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec, ← Submodule.mem_bot S, ← h, Submodule.mem_iInf]
    intro i
    have hu := congrArg (fun T ↦ T.map (eval (z i))) he
    rw [map_eval_charmatrix_mul_add] at hu
    rw [eq_sub_of_add_eq' hu, sub_mulVec, ← mulVec_mulVec,
      ← Matrix.mulVecLin_apply (A.map (eval (z i)))]
    exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _) (hD i _)
  exact ⟨M, by simpa [hr] using he.symm⟩

end

end Matrix
