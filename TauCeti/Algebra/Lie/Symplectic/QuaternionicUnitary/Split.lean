/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.IndefiniteUnitary.Split
public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary.IndefiniteUnitary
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

/-- `𝔰𝔲(p, q) → 𝔰𝔭(p, q)` is injective. -/
private theorem comp_inclusion_injective :
    Function.Injective ((indefiniteUnitaryToQuaternionicUnitary p q).comp
      (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le)) := by
  rw [LieHom.coe_comp]
  exact indefiniteUnitaryToQuaternionicUnitary_injective.comp (LieSubalgebra.inclusion_injective _)

variable (e : p → q)

/-- The span in `𝔰𝔭(p, q)` of the matrices `diag(H_i, -H_i)`, `H_i = E_(i, e i) + E_(e i, i)`: the
image of `splitSuCartan e` under `A ↦ diag(A, -Aᵀ)`. -/
noncomputable def splitSpCartan : Submodule ℝ (quaternionicUnitaryLieAlgebra p q) :=
  (splitSuCartan e).map
    ((indefiniteUnitaryToQuaternionicUnitary p q).comp
      (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le) :
        specialIndefiniteUnitaryLieAlgebra p q →ₗ[ℝ] quaternionicUnitaryLieAlgebra p q)

/-- `splitSpCartan e` is the image of `splitSuCartan e` under the restriction to `𝔰𝔲(p, q)` of the
embedding `indefiniteUnitaryToQuaternionicUnitary`. -/
theorem splitSpCartan_eq_map :
    splitSpCartan e = (splitSuCartan e).map
      ((indefiniteUnitaryToQuaternionicUnitary p q).comp
        (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le) :
          specialIndefiniteUnitaryLieAlgebra p q →ₗ[ℝ] quaternionicUnitaryLieAlgebra p q) :=
  (rfl)

/-- `splitSpCartan e` is the span of the images of the `H_i` in `𝔰𝔭(p, q)`. By
`TauCeti.coe_indefiniteUnitaryToQuaternionicUnitary_splitCartanElement`, these are the matrices
`diag(H_i, -H_i)`. -/
theorem splitSpCartan_eq_span :
    splitSpCartan e = span ℝ (Set.range fun i ↦ indefiniteUnitaryToQuaternionicUnitary p q
      (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le
        (so'ToSpecialIndefiniteUnitary p q (splitCartanElement e i)))) := by
  rw [splitSpCartan_eq_map, splitSuCartan_eq_span, map_span, ← Set.range_comp']
  simp only [LieHom.coe_toLinearMap, LieHom.comp_apply]

/-- An element of `𝔰𝔭(p, q)` is in `splitSpCartan e` exactly when it is `diag(A, -Aᵀ)` for some
`A` in `splitSuCartan e`. -/
theorem mem_splitSpCartan_iff {X : quaternionicUnitaryLieAlgebra p q} :
    X ∈ splitSpCartan e ↔ ∃ A ∈ splitSuCartan e, fromBlocks A.val 0 0 (-A.valᵀ) = X.val := by
  simp [splitSpCartan_eq_map, Subtype.ext_iff]

/-- `splitSpCartan e` has dimension `p`. -/
theorem finrank_splitSpCartan : finrank ℝ (splitSpCartan e) = Fintype.card p := by
  rw [splitSpCartan_eq_map, ← finrank_splitSuCartan e]
  exact (Submodule.equivMapOfInjective _ comp_inclusion_injective _).finrank_eq.symm

variable {e}

/-- The image of `A` in `𝔰𝔭(p, q)` is in `splitSpCartan e` exactly when `A` is in
`splitSuCartan e`. -/
@[simp]
theorem indefiniteUnitaryToQuaternionicUnitary_mem_splitSpCartan_iff
    {A : specialIndefiniteUnitaryLieAlgebra p q} :
    indefiniteUnitaryToQuaternionicUnitary p q
      (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le A) ∈ splitSpCartan e ↔
        A ∈ splitSuCartan e := by
  simp [splitSpCartan_eq_map, indefiniteUnitaryToQuaternionicUnitary_injective.eq_iff,
    (LieSubalgebra.inclusion_injective _).eq_iff]

/-- The image of `H_i` in `𝔰𝔭(p, q)` is the matrix `diag(H_i, -H_i)`, for
`H_i = E_(i, e i) + E_(e i, i)`. -/
theorem coe_indefiniteUnitaryToQuaternionicUnitary_splitCartanElement (i : p) :
    (indefiniteUnitaryToQuaternionicUnitary p q
      (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le
        (so'ToSpecialIndefiniteUnitary p q (splitCartanElement e i))) :
        Matrix ((p ⊕ q) ⊕ (p ⊕ q)) ((p ⊕ q) ⊕ (p ⊕ q)) ℂ) =
      fromBlocks (single (.inl i) (.inr (e i)) 1 + single (.inr (e i)) (.inl i) 1) 0 0
        (-(single (.inl i) (.inr (e i)) 1 + single (.inr (e i)) (.inl i) 1)) := by
  rw [coe_indefiniteUnitaryToQuaternionicUnitary_apply, LieSubalgebra.coe_inclusion,
    coe_so'ToSpecialIndefiniteUnitary_splitCartanElement, transpose_add, transpose_single,
    transpose_single]
  exact congrArg (fun M ↦ fromBlocks _ 0 0 (-M)) (add_comm _ _)

/-- A Hermitian element of `𝔰𝔭(p, q)` commuting with every `diag(H_i, -H_i)` is `diag(A, -Aᵀ)` for
some `A ∈ 𝔰𝔲(p, q)`. -/
private theorem mem_range_of_lie_splitCartanElement_eq_zero {Y : quaternionicUnitaryLieAlgebra p q}
    (hY : Y.val.IsHermitian)
    (h : ∀ i, ⁅(indefiniteUnitaryToQuaternionicUnitary p q).comp
      (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le)
      (so'ToSpecialIndefiniteUnitary p q (splitCartanElement e i)), Y⁆ = 0) :
    Y ∈ ((indefiniteUnitaryToQuaternionicUnitary p q).comp
      (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le)).range := by
  obtain ⟨hB, -, hD, -⟩ := mem_quaternionicUnitaryLieAlgebra_iff_forall.mp Y.property
  have hzero := apply_eq_zero_of_mem_quaternionicUnitaryLieAlgebra_of_isHermitian Y.property hY
  -- the entry at `(e i, k)` of `H_i B + B H_i = 0`
  have hentry (i : p) (k : q) : Y.val (.inl (.inl i)) (.inr (.inr k)) +
      (if k = e i then Y.val (.inl (.inr (e i))) (.inr (.inl i)) else 0) = 0 := by
    have := congrFun (congrFun (congrArg Subtype.val (h i)) (.inl (.inr (e i)))) (.inr (.inr k))
    rw [LieSubalgebra.coe_bracket, LieHom.comp_apply,
      coe_indefiniteUnitaryToQuaternionicUnitary_splitCartanElement,
      ← fromBlocks_toBlocks Y.val] at this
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
  refine (LieHom.mem_range _ _).mpr ⟨⟨Y.val.toBlocks₁₁, ?_⟩,
    Subtype.ext <| (coe_indefiniteUnitaryToQuaternionicUnitary_apply _).trans hYb⟩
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
  rw [splitSpCartan_eq_map]
  exact (isMaximalAbelianInP_splitSuCartan he).map_of_injective _ comp_inclusion_injective
    (fun A ↦ (congrArg (indefiniteUnitaryToQuaternionicUnitary p q) (Subtype.ext (by simp))).trans
      (indefiniteUnitaryToQuaternionicUnitary_restrictNegConjTranspose
        (LieSubalgebra.inclusion specialIndefiniteUnitaryLieAlgebra_le A)))
    fun _ hY h ↦ mem_range_of_lie_splitCartanElement_eq_zero
      ((LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff _ _).mp hY)
      fun i ↦ h _ (so'ToSpecialIndefiniteUnitary_mem_splitSuCartan_iff.mpr
        (splitCartanElement_mem_splitCartanSubmodule e i))

end TauCeti
