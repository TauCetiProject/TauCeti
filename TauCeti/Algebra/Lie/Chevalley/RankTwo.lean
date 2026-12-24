/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
public import Mathlib.Algebra.Lie.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.StructureConstants
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Brackets of Chevalley root vectors in the rank-two cases

Let `c` be a table of Chevalley constants of a finite integral root pairing `P`, and write `N i j`
for its entries and `E i` for the vector `1 ⊗ eᵢ` in the scalar extension of the integral
Chevalley Lie algebra to a commutative ring. For two roots `α` and `β`, this file computes the
brackets of the vectors `E` at the roots named by each case of `RootPairing.IsRootSumCase`. The
brackets are in the divided form that the commutator relations of exponentials need: a
multiple bracket is written as `2` or `3` times an integer, and this integer is given by entries of
the table.

The divisions by `2` and by `3` are divisions in `ℤ`, and they are exact, since the absolute value
of an entry of the table is a string length.

## Main results

In all statements `γ = α + β`. A case and its exchange of `α` and `β` have the same brackets.

* `tmul_root_lie_tmul_root_of_root_eq_add` and
  `tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero`: the bracket of two root vectors.
* `tmul_root_lie_of_no_double`: the case where neither `α + γ` nor `β + γ` is a root.
* `tmul_root_lie_of_double_chain`: the case where `δ = α + γ` is a root, and `β + γ` and `α + δ`
  are none.
* `tmul_root_lie_of_triple_chain`: the chain of type `G₂`, where `α + γ` and `2α + γ` are roots.
* `tmul_root_lie_of_g2_short_pair`: the two short roots of type `G₂`, where `α + γ` and `γ + β` are
  roots.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 15.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2 and Theorem 5.2.2.
-/

public section

open Set
open scoped TensorProduct

namespace RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) {α β γ δ ε ζ : ι}

namespace ChevalleyConstants

/-- In a triple chain `β`, `γ = α + β`, `δ = α + γ`, `α + δ`, the entry at `α`, `γ` is even, and
the entries at `α`, `δ` and at `δ`, `γ` are divisible by three. -/
theorem mul_structConst_ediv_of_triple_chain (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root α + P.root δ) :
    2 * (c.structConst α γ / 2) = c.structConst α γ ∧
      3 * (c.structConst α δ / 3) = c.structConst α δ ∧
      3 * (c.structConst δ γ / 3) = c.structConst δ γ := by
  have := natAbs_of_triple_chain c.natAbs_structConst hγ hδ hε
  omega

/-- If `γ = α + β` is a root and `β + γ` is none, the entry at `α`, `γ` is even. -/
theorem two_mul_structConst_ediv_two (hγ : P.root γ = P.root α + P.root β)
    (hβγ : P.root β + P.root γ ∉ range P.root) :
    2 * (c.structConst α γ / 2) = c.structConst α γ := by
  by_cases hδ : P.root α + P.root γ ∈ range P.root
  · obtain ⟨δ, hδ⟩ := hδ
    by_cases hε : P.root α + P.root δ ∈ range P.root
    · obtain ⟨ε, hε⟩ := hε
      exact (c.mul_structConst_ediv_of_triple_chain hγ hδ hε).1
    · have h := c.structConst_eq_two_mul_sign_of_chain_le_two hγ
        (chainBotCoeff_add_chainTopCoeff_le_two_of_root_add_root_notMem_range_root hγ hδ hε hβγ)
      omega
  · simp [c.structConst_eq_zero_of_notMem_range _ _ hδ]

/-- If `γ = α + β`, `α + γ` and `γ + β` are roots, the entry at `α`, `β` is even, and the entries
at `α`, `γ` and at `γ`, `β` are divisible by three. -/
theorem mul_structConst_ediv_of_g2_short_pair (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root γ + P.root β) :
    2 * (c.structConst α β / 2) = c.structConst α β ∧
      3 * (c.structConst α γ / 3) = c.structConst α γ ∧
      3 * (c.structConst γ β / 3) = c.structConst γ β := by
  have := natAbs_of_g2_short_pair c.natAbs_structConst hγ hδ hε
  omega

end ChevalleyConstants

namespace ChevalleyLieAlgebra

variable {K : Type*} [CommRing K]

local notation "E" => (fun i : ι ↦ (1 : K) ⊗ₜ[ℤ] root c i)
local notation "N" => c.structConst

/-- If `αₖ = αᵢ + αⱼ`, the bracket of the scalar extended root vectors of `i` and `j` is the entry
of the table times the root vector of `k`. -/
theorem tmul_root_lie_tmul_root_of_root_eq_add {i j k : ι} (h : P.root k = P.root i + P.root j) :
    ⁅E i, E j⁆ = N i j • E k := by
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, root_lie_root_of_root_eq_add c h,
    TensorProduct.tmul_smul]

/-- If `αᵢ + αⱼ` is neither a root nor zero, the scalar extended root vectors of `i` and `j`
commute. -/
theorem tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero {i j : ι}
    (hnot : P.root i + P.root j ∉ range P.root) (hne : P.root i + P.root j ≠ 0) :
    ⁅E i, E j⁆ = 0 := by
  simp only [LieAlgebra.ExtendScalars.bracket_tmul,
    root_lie_root_of_notMem_of_add_ne_zero c hnot hne, TensorProduct.tmul_zero]

/-- If `γ = α + β` is a root and `α + γ` is none, the root vectors of `α` and `γ` commute. -/
private theorem tmul_root_lie_of_end (hγ : P.root γ = P.root α + P.root β)
    (hα : P.root α + P.root γ ∉ range P.root) : ⁅E α, E γ⁆ = 0 := by
  have := c.isReduced
  refine tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero c hα ?_
  simpa only [ne_eq, add_eq_zero_iff_eq_neg] using
    (P.root_ne_and_root_ne_neg_of_root_eq_add hγ).2

/-- **The brackets when only `γ = α + β` is a root.** The bracket of the root vectors of `α` and
`β` is `N α β` times that of `γ`, which commutes with both. -/
theorem tmul_root_lie_of_no_double (hγ : P.root γ = P.root α + P.root β)
    (hα : P.root α + P.root γ ∉ range P.root) (hβ : P.root β + P.root γ ∉ range P.root) :
    ⁅E α, E β⁆ = N α β • E γ ∧ ⁅E α, E γ⁆ = 0 ∧ ⁅E β, E γ⁆ = 0 :=
  ⟨tmul_root_lie_tmul_root_of_root_eq_add c hγ, tmul_root_lie_of_end c hγ hα,
    tmul_root_lie_of_end c (hγ.trans (add_comm _ _)) hβ⟩

/-- **The brackets along a double chain** `β`, `γ = α + β`, `δ = α + γ`, when `β + γ` and `α + δ`
are no roots. The double bracket is twice the integer `N α β * (N α γ / 2)` times the root vector
of `δ`. -/
theorem tmul_root_lie_of_double_chain (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hβ : P.root β + P.root γ ∉ range P.root)
    (hα : P.root α + P.root δ ∉ range P.root) :
    ⁅E α, E β⁆ = N α β • E γ ∧
      ⁅E α, ⁅E α, E β⁆⁆ = (2 * (N α β * (N α γ / 2))) • E δ ∧
      ⁅E α, E δ⁆ = 0 ∧ ⁅E β, E γ⁆ = 0 := by
  have hαβ := tmul_root_lie_tmul_root_of_root_eq_add (K := K) c hγ
  refine ⟨hαβ, ?_, tmul_root_lie_of_end c hδ hα,
    tmul_root_lie_of_end c (hγ.trans (add_comm _ _)) hβ⟩
  rw [mul_left_comm, c.two_mul_structConst_ediv_two hγ hβ, hαβ]
  simp only [← TensorProduct.tmul_smul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_smul,
    root_lie_root_of_root_eq_add c hδ, smul_smul]

/-- **The brackets along a triple chain** `β`, `γ = α + β`, `δ = α + γ`, `ε = α + δ`, with
`ζ = δ + γ`. The integers `N α β`, `d = N α β * (N α γ / 2)`, `d * (N α δ / 3)` and
`d * N α β * (N δ γ / 3)` are `1` or `-1` by `RootPairing.g2_short_long_coefficients_isUnit`. -/
theorem tmul_root_lie_of_triple_chain (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root α + P.root δ)
    (hζ : P.root ζ = P.root δ + P.root γ) :
    ⁅E α, E β⁆ = N α β • E γ ∧
      N α β • ⁅E α, E γ⁆ = (2 * (N α β * (N α γ / 2))) • E δ ∧
      (N α β * (N α γ / 2)) • ⁅E α, E δ⁆ =
        (3 * (N α β * (N α γ / 2) * (N α δ / 3))) • E ε ∧
      (N α β * (N α γ / 2) * N α β) • ⁅E δ, E γ⁆ =
        (3 * (N α β * (N α γ / 2) * N α β * (N δ γ / 3))) • E ζ ∧
      ⁅E α, E ε⁆ = 0 ∧ ⁅E β, E γ⁆ = 0 := by
  obtain ⟨h₂, h₃, h₃'⟩ := c.mul_structConst_ediv_of_triple_chain hγ hδ hε
  obtain ⟨hαε, -, hβγ, -⟩ :=
    root_add_root_notMem_range_root_and_ne_zero_of_triple_chain hγ hδ hε hζ
  refine ⟨tmul_root_lie_tmul_root_of_root_eq_add c hγ, ?_, ?_, ?_,
    tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero c hαε.1 hαε.2,
    tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero c hβγ.1 hβγ.2⟩
  · rw [tmul_root_lie_tmul_root_of_root_eq_add c hδ, smul_smul, mul_left_comm, h₂]
  · rw [tmul_root_lie_tmul_root_of_root_eq_add c hε, smul_smul, mul_left_comm, h₃]
  · rw [tmul_root_lie_tmul_root_of_root_eq_add c hζ, smul_smul, mul_left_comm, h₃']

/-- **The brackets of two short roots of type `G₂`**: `γ = α + β`, `δ = α + γ` and `ε = γ + β` are
roots. -/
theorem tmul_root_lie_of_g2_short_pair (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) (hε : P.root ε = P.root γ + P.root β) :
    ⁅E α, E β⁆ = (2 * (N α β / 2)) • E γ ∧
      (N α β / 2) • ⁅E α, E γ⁆ = (3 * (N α β / 2 * (N α γ / 3))) • E δ ∧
      (N α β / 2) • ⁅E γ, E β⁆ = (3 * (N α β / 2 * (N γ β / 3))) • E ε ∧
      ⁅E α, E δ⁆ = 0 ∧ ⁅E α, E ε⁆ = 0 ∧ ⁅E β, E ε⁆ = 0 := by
  obtain ⟨h₂, h₃, h₃'⟩ := c.mul_structConst_ediv_of_g2_short_pair hγ hδ hε
  obtain ⟨hαδ, hαε, -, hβε, -⟩ :=
    root_add_root_notMem_range_root_and_ne_zero_of_g2_short_pair hγ hδ hε
  refine ⟨?_, ?_, ?_, tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero c hαδ.1 hαδ.2,
    tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero c hαε.1 hαε.2,
    tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero c hβε.1 hβε.2⟩
  · rw [tmul_root_lie_tmul_root_of_root_eq_add c hγ, h₂]
  · rw [tmul_root_lie_tmul_root_of_root_eq_add c hδ, smul_smul, mul_left_comm, h₃]
  · rw [tmul_root_lie_tmul_root_of_root_eq_add c hε, smul_smul, mul_left_comm, h₃']

end ChevalleyLieAlgebra

end RootPairing
