/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.IndefiniteUnitary.Split
public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary
import TauCeti.Data.Matrix.Basis

/-!
# A maximal abelian subspace of `𝔭` for `𝔰𝔭(p, q)`

The block matrix `diag(A, -Aᵀ)` is in `𝔰𝔭(p, q)` exactly when `A` is in `𝔲(p, q)`. This gives an
embedding `TauCeti.indefiniteUnitaryToQuaternionicUnitary` of `𝔲(p, q)` in `𝔰𝔭(p, q)`, which
commutes with the involutions `X ↦ -Xᴴ`.

For an injection `e : p → q`, let `𝔞` be the span of the matrices `H_i = E_(i, e i) + E_(e i, i)` in
`𝔰𝔲(p, q)` (`TauCeti.splitSuCartan e`), which is maximal abelian in the `-1`-eigenspace `𝔭`. Its
image `TauCeti.splitSpCartan e` in `𝔰𝔭(p, q)` is maximal abelian in the `-1`-eigenspace of
`X ↦ -Xᴴ`. For this it suffices that a Hermitian `X = [[A, B], [C, D]]` in `𝔰𝔭(p, q)` commuting with
every `diag(H_i, -H_i)` has `B = 0`. Then also `C = Bᴴ = 0`, and `D = -Aᵀ` always holds. Since `X`
is Hermitian, `B` vanishes on the two diagonal blocks of `p ⊕ q`, and
`H_i B + B H_i = 0` with the symmetry of `B` shows that its row `i : p` vanishes.

## Main definitions

* `TauCeti.indefiniteUnitaryToQuaternionicUnitary`: the embedding of `𝔲(p, q)` in `𝔰𝔭(p, q)`.
* `TauCeti.splitSpCartan`: the span of the `diag(H_i, -H_i)` in `𝔰𝔭(p, q)`.

## Main results

* `TauCeti.finrank_splitSpCartan`: `splitSpCartan e` has dimension `p`.
* `TauCeti.isMaximalAbelianInP_splitSpCartan`: it is maximal abelian in `𝔭` for injective `e`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Matrix Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- `diag(A, -Aᵀ)` is in `𝔰𝔭(p, q)` exactly when `A` is in `𝔲(p, q)`. -/
theorem fromBlocks_mem_quaternionicUnitaryLieAlgebra_iff {A : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    fromBlocks A 0 0 (-Aᵀ) ∈ quaternionicUnitaryLieAlgebra p q ↔
      A ∈ indefiniteUnitaryLieAlgebra p q := by
  have hl (a : p ⊕ q) : quaternionicUnitaryWeight (.inl a) = indefiniteDiagonal p q ℂ a a := by
    cases a <;> simp [indefiniteDiagonal]
  have hr (a : p ⊕ q) : quaternionicUnitaryWeight (.inr a) = indefiniteDiagonal p q ℂ a a := by
    cases a <;> simp [indefiniteDiagonal]
  rw [mem_quaternionicUnitaryLieAlgebra_iff_forall, mem_indefiniteUnitaryLieAlgebra_iff_forall]
  refine ⟨fun h a b ↦ by simpa [hl] using h.2.2.2 (.inl b) (.inl a), fun h ↦
    ⟨by simp, by simp, by simp, fun α β ↦ ?_⟩⟩
  rcases α with a | a <;> rcases β with b | b
  · simpa [hl] using h b a
  · simp
  · simp
  · simp only [hr, fromBlocks_apply₂₂, Matrix.neg_apply, transpose_apply, star_neg]
    have := h a b
    rcases indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one (R := ℂ) a with ha | ha <;>
      rcases indefiniteDiagonal_apply_self_eq_one_or_eq_neg_one (R := ℂ) b with hb | hb <;>
      rw [ha, hb] at this ⊢ <;>
      first | linear_combination this | linear_combination -this

variable (p q) in
/-- The embedding `A ↦ diag(A, -Aᵀ)` of `𝔲(p, q)` in `𝔰𝔭(p, q)`. -/
noncomputable def indefiniteUnitaryToQuaternionicUnitary :
    indefiniteUnitaryLieAlgebra p q →ₗ⁅ℝ⁆ quaternionicUnitaryLieAlgebra p q where
  toFun A := ⟨fromBlocks A.val 0 0 (-A.valᵀ),
    fromBlocks_mem_quaternionicUnitaryLieAlgebra_iff.mpr A.property⟩
  map_add' A B := Subtype.ext <| by simp [fromBlocks_add, add_comm]
  map_smul' c A := Subtype.ext <| by simp [fromBlocks_smul]
  map_lie' {A B} := Subtype.ext <| by
    simp [Ring.lie_def, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      add_comm]

/-- `indefiniteUnitaryToQuaternionicUnitary` sends `A` to `diag(A, -Aᵀ)`. -/
@[simp]
theorem coe_indefiniteUnitaryToQuaternionicUnitary_apply (A : indefiniteUnitaryLieAlgebra p q) :
    (indefiniteUnitaryToQuaternionicUnitary p q A :
        Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) =
      fromBlocks A.val 0 0 (-A.valᵀ) :=
  (rfl)

/-- `𝔲(p, q) → 𝔰𝔭(p, q)` is injective. -/
theorem indefiniteUnitaryToQuaternionicUnitary_injective :
    Function.Injective (indefiniteUnitaryToQuaternionicUnitary p q) := fun _ _ h ↦
  Subtype.ext (fromBlocks_inj.mp (congrArg Subtype.val h)).1

variable (p q) in
/-- The embedding `A ↦ diag(A, -Aᵀ)` of `𝔰𝔲(p, q)` in `𝔰𝔭(p, q)`. -/
private noncomputable def suToSp :
    specialIndefiniteUnitaryLieAlgebra p q →ₗ⁅ℝ⁆ quaternionicUnitaryLieAlgebra p q :=
  (indefiniteUnitaryToQuaternionicUnitary p q).comp
    (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le)

private theorem coe_suToSp_apply (A : specialIndefiniteUnitaryLieAlgebra p q) :
    (suToSp p q A).val = fromBlocks A.val 0 0 (-A.valᵀ) :=
  rfl

private theorem suToSp_injective : Function.Injective (suToSp p q) := fun _ _ h ↦
  Subtype.ext (fromBlocks_inj.mp (congrArg Subtype.val h)).1

variable (e : p → q)

/-- The span in `𝔰𝔭(p, q)` of the matrices `diag(H_i, -H_i)`, `H_i = E_(i, e i) + E_(e i, i)`: the
image of `splitSuCartan e` under `A ↦ diag(A, -Aᵀ)`. -/
noncomputable def splitSpCartan : Submodule ℝ (quaternionicUnitaryLieAlgebra p q) :=
  (splitSuCartan e).map (suToSp p q :
    specialIndefiniteUnitaryLieAlgebra p q →ₗ[ℝ] quaternionicUnitaryLieAlgebra p q)

/-- An element of `𝔰𝔭(p, q)` is in `splitSpCartan e` exactly when it is `diag(A, -Aᵀ)` for some `A` in
`splitSuCartan e`. -/
theorem mem_splitSpCartan_iff {X : quaternionicUnitaryLieAlgebra p q} :
    X ∈ splitSpCartan e ↔ ∃ A ∈ splitSuCartan e, fromBlocks A.val 0 0 (-A.valᵀ) = X.val := by
  simp only [splitSpCartan, mem_map, LieHom.coe_toLinearMap, Subtype.ext_iff, coe_suToSp_apply]

/-- `splitSpCartan e` has dimension `p`. -/
theorem finrank_splitSpCartan : finrank ℝ (splitSpCartan e) = Fintype.card p := by
  rw [← finrank_splitSuCartan e]
  exact (Submodule.equivMapOfInjective _ suToSp_injective _).finrank_eq.symm

variable {e}

/-- A Hermitian element of `𝔰𝔭(p, q)` commuting with every `diag(H_i, -H_i)` is `diag(A, -Aᵀ)` for some
`A ∈ 𝔰𝔲(p, q)`. -/
private theorem mem_range_suToSp {Y : quaternionicUnitaryLieAlgebra p q}
    (hY : Y.val.IsHermitian)
    (h : ∀ i, ⁅suToSp p q (so'ToSpecialIndefiniteUnitary p q (splitCartanElement e i)), Y⁆ = 0) :
    Y ∈ (suToSp p q).range := by
  obtain ⟨hB, -, hD, -⟩ := mem_quaternionicUnitaryLieAlgebra_iff_forall.mp Y.property
  have hzero := apply_eq_zero_of_mem_quaternionicUnitaryLieAlgebra_of_isHermitian Y.property hY
  -- the entry at `(e i, k)` of `H_i B + B H_i = 0`
  have hentry (i : p) (k : q) : Y.val (.inl (.inl i)) (.inr (.inr k)) +
      (if k = e i then Y.val (.inl (.inr (e i))) (.inr (.inl i)) else 0) = 0 := by
    have := congrFun (congrFun (congrArg Subtype.val (h i)) (.inl (.inr (e i)))) (.inr (.inr k))
    rw [LieSubalgebra.coe_bracket, coe_suToSp_apply,
      coe_so'ToSpecialIndefiniteUnitary_splitCartanElement, ← fromBlocks_toBlocks Y.val] at this
    simpa [Ring.lie_def, fromBlocks_multiply, Matrix.add_mul, Matrix.mul_add, single_mul_apply,
      mul_single_apply, toBlocks₁₂] using this
  have hB1 (i : p) (k : q) : Y.val (.inl (.inl i)) (.inr (.inr k)) = 0 := by
    have := hentry i k
    split_ifs at this with hk
    · rwa [hk, hB (.inr (e i)), ← two_mul, mul_eq_zero, or_iff_right two_ne_zero, ← hk] at this
    · rwa [add_zero] at this
  have hB0 (a b : p ⊕ q) : Y.val (.inl a) (.inr b) = 0 := by
    rcases a with i | j <;> rcases b with i' | j'
    · exact hzero _ _ (by simp)
    · exact hB1 i j'
    · rw [hB, hB1]
    · exact hzero _ _ (by simp)
  have hYb : fromBlocks Y.val.toBlocks₁₁ 0 0 (-Y.val.toBlocks₁₁ᵀ) = Y.val := by
    ext (a | a) (b | b)
    · rfl
    · exact (hB0 a b).symm
    · rw [fromBlocks_apply₂₁, Matrix.zero_apply, ← hY.apply, hB0, star_zero]
    · exact (hD a b).symm
  refine (LieHom.mem_range _ _).mpr ⟨⟨Y.val.toBlocks₁₁, ?_⟩, Subtype.ext hYb⟩
  refine mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr ⟨?_, ?_⟩
  · rw [← fromBlocks_mem_quaternionicUnitaryLieAlgebra_iff, hYb]
    exact Y.property
  · exact Finset.sum_eq_zero fun a _ ↦ hzero _ _ rfl

/-- **`splitSpCartan e` is a maximal abelian subspace of `𝔭 ⊆ 𝔰𝔭(p, q)`** for every injective
`e : p → q`. -/
theorem isMaximalAbelianInP_splitSpCartan (he : Function.Injective e) :
    ((quaternionicUnitaryLieAlgebra p q).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra).IsMaximalAbelianInP
      (splitSpCartan e) := by
  refine (isMaximalAbelianInP_splitSuCartan he).map_of_injective _ suToSp_injective
    (fun A ↦ Subtype.ext ?_) fun _ hY h ↦ mem_range_suToSp
      ((LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff _ _).mp hY)
      fun i ↦ h _ (so'ToSpecialIndefiniteUnitary_mem_splitSuCartan_iff.mpr
        (splitCartanElement_mem_splitCartanSubmodule e i))
  ext (a | a) (b | b) <;> simp [coe_suToSp_apply]

end TauCeti
