/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Reflector

/-!
# Column reduction by Householder reflectors

Both `Matrix.exists_householder_isUpperHessenberg` and `Matrix.exists_householder_isUpperBidiagonal`
clear successive columns below a prescribed subdiagonal.
`Matrix.ColumnsVanishBelow.exists_reflection_mul` clears the next column by a left reflection,
while `Matrix.ColumnsVanishBelow.mul_reflection` preserves the zeros when a reflection acts on
later columns from the right. `Matrix.IsReflectorProduct.mul_reflection` records the successive
directions and the unitarity of the accumulated product.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lectures 26 and 31.
-/

public section

open scoped Matrix

namespace Matrix

open unitaryGroupOf

variable {m n k d : ℕ}

/-- The first `k` columns vanish below the `d`-th subdiagonal, with `d = 0` for the diagonal. -/
def ColumnsVanishBelow {R : Type*} [Zero R] (B : Matrix (Fin m) (Fin n) R) (k d : ℕ) : Prop :=
  ∀ i j, j.val < k → j.val + d < i.val → B i j = 0

theorem columnsVanishBelow_iff {R : Type*} [Zero R] {B : Matrix (Fin m) (Fin n) R} :
    B.ColumnsVanishBelow k d ↔ ∀ i j, j.val < k → j.val + d < i.val → B i j = 0 :=
  Iff.rfl

@[simp]
theorem columnsVanishBelow_zero {R : Type*} [Zero R] (B : Matrix (Fin m) (Fin n) R) :
    B.ColumnsVanishBelow 0 d :=
  fun _ _ h ↦ (Nat.not_lt_zero _ h).elim

section Products

variable {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]

/-- A unitary product of `k` Householder reflectors, in order, whose `j`-th direction
vanishes before coordinate `j + d`. -/
def IsReflectorProduct (P : Matrix (Fin m) (Fin m) 𝕜) (k d : ℕ) : Prop :=
  P ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧
    ∃ v : Fin k → Fin m → 𝕜, (∀ j i, i.val < j.val + d → v j i = 0) ∧
      P = (List.ofFn fun j ↦ ((reflection (isHermitian_one (α := 𝕜)) (v j) :
        GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)).prod

theorem isReflectorProduct_iff {P : Matrix (Fin m) (Fin m) 𝕜} :
    P.IsReflectorProduct k d ↔ P ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧
      ∃ v : Fin k → Fin m → 𝕜, (∀ j i, i.val < j.val + d → v j i = 0) ∧
        P = (List.ofFn fun j ↦ ((reflection (isHermitian_one (α := 𝕜)) (v j) :
          GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)).prod :=
  Iff.rfl

@[simp]
theorem isReflectorProduct_one :
    IsReflectorProduct (1 : Matrix (Fin m) (Fin m) 𝕜) 0 d :=
  ⟨one_mem _, Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- Append the next supported reflector on the right of the product. -/
theorem IsReflectorProduct.mul_reflection {P : Matrix (Fin m) (Fin m) 𝕜}
    (hP : IsReflectorProduct P k d) {w : Fin m → 𝕜} (hw : ∀ i, i.val < k + d → w i = 0) :
    IsReflectorProduct (P * ((reflection (isHermitian_one (α := 𝕜)) w :
      GL (Fin m) 𝕜) : Matrix (Fin m) (Fin m) 𝕜)) (k + 1) d := by
  obtain ⟨hU, v, hv, rfl⟩ := hP
  refine ⟨mul_mem hU (val_reflection_one_mem_unitary w), Fin.snoc v w, ?_, ?_⟩
  · intro j i hij
    induction j using Fin.lastCases with
    | last => simpa using hw i (by simpa using hij)
    | cast j => simpa using hv j i (by simpa using hij)
  · simp only [List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]

/-- A right reflection whose direction vanishes on the first `k` coordinates preserves
the zeros in the first `k` columns. -/
theorem ColumnsVanishBelow.mul_reflection {B : Matrix (Fin m) (Fin n) 𝕜}
    (hc : B.ColumnsVanishBelow k d) {w : Fin n → 𝕜} (hw : ∀ i, i.val < k → w i = 0) :
    (B * ((reflection (isHermitian_one (α := 𝕜)) w :
      GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)).ColumnsVanishBelow k d := by
  intro i j hj hij
  rw [← col_apply (_ * _) j i, col_mul_eq_mulVec_col, ← mulVec_single_one,
    reflection_one_mulVec_single (hw j hj), mulVec_single_one, col_apply]
  exact hc i j hj hij

end Products

/-- A left reflection supported from row `k + d` onward clears column `k` below that row
and preserves the reduced columns before it. -/
theorem ColumnsVanishBelow.exists_reflection_mul {𝕜 : Type*} [RCLike 𝕜]
    {B : Matrix (Fin m) (Fin n) 𝕜} (hc : B.ColumnsVanishBelow k d) :
    ∃ w : Fin m → 𝕜, (∀ i, i.val < k + d → w i = 0) ∧
      (((reflection (isHermitian_one (α := 𝕜)) w : GL (Fin m) 𝕜) :
        Matrix (Fin m) (Fin m) 𝕜) * B).ColumnsVanishBelow (k + 1) d := by
  by_cases h : k < n ∧ k + d < m
  swap
  · -- Outside the rectangle the zero direction gives the identity.
    refine ⟨0, fun _ _ ↦ rfl, ?_⟩
    suffices B.ColumnsVanishBelow (k + 1) d by simpa using this
    exact fun i j hj hij ↦ hc i j (by omega) hij
  obtain ⟨w, γ, hw, hcol, -⟩ := exists_reflection_mulVec_eq_add_single (B.col ⟨k, h.1⟩)
    (s := Finset.univ.filter fun i : Fin m ↦ k + d ≤ i.val) (i₀ := ⟨k + d, h.2⟩) (by simp)
  have hs (i : Fin m) (hi : i.val < k + d) : w i = 0 := hw i (by simpa using hi)
  refine ⟨w, hs, fun i j hj hij ↦ ?_⟩
  rw [← col_apply (_ * B) j i, col_mul_eq_mulVec_col]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · -- Earlier columns have disjoint support from the new direction.
    rw [reflection_one_mulVec_eq_self fun l ↦ ?_, col_apply]
    · exact hc i j hj hij
    · by_cases hl : l.val < k + d
      · exact Or.inl (hs l hl)
      · exact Or.inr (hc l j hj (by omega))
  · have hi : k + d < i.val := by omega
    have hne : i ≠ ⟨k + d, h.2⟩ := fun heq ↦ hi.ne (congrArg Fin.val heq).symm
    rw [show j = ⟨k, h.1⟩ from Fin.ext hj, hcol]
    simp [hi.le, hne]

end Matrix
