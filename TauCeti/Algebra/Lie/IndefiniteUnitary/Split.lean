/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.IndefiniteUnitary
public import TauCeti.Algebra.Lie.Orthogonal.Split
import TauCeti.Data.Matrix.Basis

/-!
# A maximal abelian subspace of `𝔭` for `𝔰𝔲(p, q)`

A real matrix in `𝔰𝔬(p, q)` is a complex matrix in `𝔰𝔲(p, q)`. This embedding
`TauCeti.so'ToSpecialIndefiniteUnitary` intertwines the involutions `X ↦ -Xᵀ` and `X ↦ -Xᴴ`.

For an injection `e : p → q`, let `𝔞` be the maximal abelian subspace of `𝔭 ⊆ 𝔰𝔬(p, q)` spanned by
the matrices `H_i = E_(i, e i) + E_(e i, i)` (`LieAlgebra.Orthogonal.splitCartanSubmodule e`). Its
image `TauCeti.splitSuCartan e` in `𝔰𝔲(p, q)` is maximal abelian in the `-1`-eigenspace of
`X ↦ -Xᴴ`. For this it suffices that a Hermitian `X ∈ 𝔰𝔲(p, q)` commuting with every `H_i` is a real
matrix. The diagonal blocks of `X` vanish, because `X` is Hermitian. Commuting with `H_i` forces the
entry of `X` at `(i, k)`, `k : q`, to vanish for `k ≠ e i`, and to be equal to the entry at
`(e i, i)`, its conjugate, for `k = e i`.

## Main definitions

* `TauCeti.so'ToSpecialIndefiniteUnitary`: the embedding of `𝔰𝔬(p, q)` in `𝔰𝔲(p, q)`.
* `TauCeti.splitSuCartan`: the span of the `H_i` in `𝔰𝔲(p, q)`.

## Main results

* `TauCeti.finrank_splitSuCartan`: `splitSuCartan e` has dimension `p`.
* `TauCeti.isMaximalAbelianInP_splitSuCartan`: it is maximal abelian in `𝔭` for injective `e`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Matrix Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- A real matrix is in `𝔰𝔬(p, q)` exactly when it is in `𝔲(p, q)` as a complex matrix. -/
theorem map_ofReal_mem_indefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℝ} :
    X.map Complex.ofReal ∈ indefiniteUnitaryLieAlgebra p q ↔ X ∈ so' p q ℝ := by
  rw [mem_indefiniteUnitaryLieAlgebra_iff_forall, mem_so'_iff_forall]
  refine forall₂_congr fun a b ↦ ?_
  have hJ (c : p ⊕ q) :
      indefiniteDiagonal p q ℂ c c = ((indefiniteDiagonal p q ℝ c c : ℝ) : ℂ) := by
    cases c <;> simp [indefiniteDiagonal]
  rw [map_apply, map_apply, hJ, hJ, Complex.star_def, Complex.conj_ofReal]
  norm_cast

/-- A real matrix is in `𝔰𝔬(p, q)` exactly when it is in `𝔰𝔲(p, q)` as a complex matrix. -/
theorem map_ofReal_mem_specialIndefiniteUnitaryLieAlgebra_iff
    {X : Matrix (p ⊕ q) (p ⊕ q) ℝ} :
    X.map Complex.ofReal ∈ specialIndefiniteUnitaryLieAlgebra p q ↔ X ∈ so' p q ℝ := by
  rw [mem_specialIndefiniteUnitaryLieAlgebra_iff, map_ofReal_mem_indefiniteUnitaryLieAlgebra_iff,
    and_iff_left_iff_imp]
  intro hX
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [diag_apply, map_apply, apply_self_of_mem_so' hX (.of_ne_zero two_ne_zero),
    Complex.ofReal_zero]

variable (p q) in
/-- The embedding of `𝔰𝔬(p, q)` in `𝔰𝔲(p, q)`, viewing a real matrix as a complex matrix. -/
noncomputable def so'ToSpecialIndefiniteUnitary :
    so' p q ℝ →ₗ⁅ℝ⁆ specialIndefiniteUnitaryLieAlgebra p q where
  toFun X := ⟨X.val.map Complex.ofReal,
    map_ofReal_mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr X.property⟩
  map_add' X Y := Subtype.ext <| Matrix.ext fun _ _ ↦ by simp
  map_smul' c X := Subtype.ext <| Matrix.ext fun _ _ ↦ by simp
  map_lie' {X Y} := Subtype.ext <| Matrix.ext fun _ _ ↦ by
    simp [Ring.lie_def, Matrix.mul_apply]

/-- `so'ToSpecialIndefiniteUnitary` views a real matrix as a complex matrix. -/
@[simp]
theorem coe_so'ToSpecialIndefiniteUnitary_apply (X : so' p q ℝ) :
    (so'ToSpecialIndefiniteUnitary p q X : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      (X : Matrix (p ⊕ q) (p ⊕ q) ℝ).map Complex.ofReal :=
  (rfl)

/-- `𝔰𝔬(p, q) → 𝔰𝔲(p, q)` is injective. -/
theorem so'ToSpecialIndefiniteUnitary_injective :
    Function.Injective (so'ToSpecialIndefiniteUnitary p q) := fun _ _ h ↦
  Subtype.ext <| Matrix.map_injective Complex.ofReal_injective (congrArg Subtype.val h)

/-- `𝔰𝔬(p, q) → 𝔰𝔲(p, q)` intertwines `X ↦ -Xᵀ` with `X ↦ -Xᴴ`. -/
theorem so'ToSpecialIndefiniteUnitary_restrictNegConjTranspose (X : so' p q ℝ) :
    so'ToSpecialIndefiniteUnitary p q
        ((so' p q ℝ).restrictNegConjTranspose (fun _ ↦ conjTranspose_mem_so') X) =
      (specialIndefiniteUnitaryLieAlgebra p q).restrictNegConjTranspose
        (fun _ ↦ conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra)
        (so'ToSpecialIndefiniteUnitary p q X) :=
  Subtype.ext <| Matrix.ext fun _ _ ↦ by simp

variable (e : p → q)

/-- The span in `𝔰𝔲(p, q)` of the matrices `H_i = E_(i, e i) + E_(e i, i)`: the image of
`LieAlgebra.Orthogonal.splitCartanSubmodule e` under `𝔰𝔬(p, q) → 𝔰𝔲(p, q)`. -/
noncomputable def splitSuCartan : Submodule ℝ (specialIndefiniteUnitaryLieAlgebra p q) :=
  (splitCartanSubmodule e).map
    (so'ToSpecialIndefiniteUnitary p q : so' p q ℝ →ₗ[ℝ] specialIndefiniteUnitaryLieAlgebra p q)

/-- `splitSuCartan e` is the image of `LieAlgebra.Orthogonal.splitCartanSubmodule e`. -/
theorem splitSuCartan_eq_map :
    splitSuCartan e = (splitCartanSubmodule e).map
      (so'ToSpecialIndefiniteUnitary p q :
        so' p q ℝ →ₗ[ℝ] specialIndefiniteUnitaryLieAlgebra p q) :=
  (rfl)

/-- `splitSuCartan e` has dimension `p`. -/
theorem finrank_splitSuCartan : finrank ℝ (splitSuCartan e) = Fintype.card p := by
  rw [splitSuCartan_eq_map, ← finrank_splitCartanSubmodule e]
  exact (Submodule.equivMapOfInjective _ so'ToSpecialIndefiniteUnitary_injective _).finrank_eq.symm

variable {e}

/-- The image of a real matrix is in `splitSuCartan e` exactly when the matrix is in
`LieAlgebra.Orthogonal.splitCartanSubmodule e`. -/
@[simp]
theorem so'ToSpecialIndefiniteUnitary_mem_splitSuCartan_iff {X : so' p q ℝ} :
    so'ToSpecialIndefiniteUnitary p q X ∈ splitSuCartan e ↔ X ∈ splitCartanSubmodule e :=
  so'ToSpecialIndefiniteUnitary_injective.mem_set_image

/-- The image of `H_i` in `𝔰𝔲(p, q)` is the complex matrix `E_(i, e i) + E_(e i, i)`. -/
theorem coe_so'ToSpecialIndefiniteUnitary_splitCartanElement (i : p) :
    (so'ToSpecialIndefiniteUnitary p q (splitCartanElement e i) : Matrix (p ⊕ q) (p ⊕ q) ℂ) =
      single (.inl i) (.inr (e i)) 1 + single (.inr (e i)) (.inl i) 1 := by
  rw [coe_so'ToSpecialIndefiniteUnitary_apply, coe_splitCartanElement]
  ext a b
  simp [single_apply, apply_ite Complex.ofReal]

/-- A Hermitian element of `𝔰𝔲(p, q)` commuting with every `H_i` is a real matrix. -/
private theorem mem_range_so'ToSpecialIndefiniteUnitary
    {Y : specialIndefiniteUnitaryLieAlgebra p q} (hY : (Y : Matrix (p ⊕ q) (p ⊕ q) ℂ).IsHermitian)
    (h : ∀ i, ⁅so'ToSpecialIndefiniteUnitary p q (splitCartanElement e i), Y⁆ = 0) :
    Y ∈ (so'ToSpecialIndefiniteUnitary p q).range := by
  have hYu := (mem_specialIndefiniteUnitaryLieAlgebra_iff.mp Y.property).1
  -- the entry at `(e i, k)` of `H_i Y = Y H_i`
  have hentry (i : p) (k : q) : Y.val (.inl i) (.inr k) =
      if k = e i then Y.val (.inr (e i)) (.inl i) else 0 := by
    have := congrFun (congrFun (congrArg Subtype.val (h i)) (.inr (e i))) (.inr k)
    simpa [-coe_so'ToSpecialIndefiniteUnitary_apply, Ring.lie_def,
      coe_so'ToSpecialIndefiniteUnitary_splitCartanElement, Matrix.add_mul, Matrix.mul_add,
      single_mul_apply, mul_single_apply, sub_eq_zero] using this
  have him (i : p) (k : q) : (Y.val (.inl i) (.inr k)).im = 0 := by
    by_cases hk : k = e i
    · have := hentry i k
      rw [ite_eq_left hk, ← hk] at this
      exact Complex.conj_eq_iff_im.mp ((hY.apply _ _).trans this.symm)
    · rw [hentry, ite_eq_right hk, Complex.zero_im]
  have hreal (a b : p ⊕ q) : (((Y.val a b).re : ℝ) : ℂ) = Y.val a b := by
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    rcases a with i | j <;> rcases b with i' | j'
    · rw [apply_eq_zero_of_mem_indefiniteUnitaryLieAlgebra_of_isHermitian hYu hY
        (by simp [indefiniteDiagonal]), Complex.zero_im]
    · exact (him i j').symm
    · rw [← hY.apply, Complex.star_def, Complex.conj_im, him, neg_zero]
    · rw [apply_eq_zero_of_mem_indefiniteUnitaryLieAlgebra_of_isHermitian hYu hY
        (by simp [indefiniteDiagonal]), Complex.zero_im]
  have hmap : (Y.val.map Complex.re).map Complex.ofReal = Y.val := Matrix.ext hreal
  refine (LieHom.mem_range _ _).mpr ⟨⟨Y.val.map Complex.re, ?_⟩, Subtype.ext hmap⟩
  rw [← map_ofReal_mem_specialIndefiniteUnitaryLieAlgebra_iff, hmap]
  exact Y.property

/-- **`splitSuCartan e` is a maximal abelian subspace of `𝔭 ⊆ 𝔰𝔲(p, q)`** for every injective
`e : p → q`. -/
theorem isMaximalAbelianInP_splitSuCartan (he : Function.Injective e) :
    ((specialIndefiniteUnitaryLieAlgebra p q).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra).IsMaximalAbelianInP
      (splitSuCartan e) :=
  (isMaximalAbelianInP_splitCartanSubmodule he).map_of_injective _
    so'ToSpecialIndefiniteUnitary_injective so'ToSpecialIndefiniteUnitary_restrictNegConjTranspose
    fun _ hY h ↦ mem_range_so'ToSpecialIndefiniteUnitary
      ((LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff _ _).mp hY)
      fun i ↦ h _ (splitCartanElement_mem_splitCartanSubmodule e i)

end TauCeti
