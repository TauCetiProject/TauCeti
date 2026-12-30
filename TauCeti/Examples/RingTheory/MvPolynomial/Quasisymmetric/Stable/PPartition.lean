/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition.Complement
public import TauCeti.Examples.RingTheory.MvPolynomial.Quasisymmetric.Stable.LowDegree
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.PPartition.Fundamental

/-!
# P-partition enumerators of labelled posets with at most three elements

Checks of the fundamental theorem of P-partitions
(`TauCeti.stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric`), which writes the
P-partition enumerator `K_(P,γ)` of a labelled poset as the sum of the fundamental quasisymmetric
functions `F_α` of the descent compositions of the words `γ ∘ w`, for `w` the linear extensions of
`P`. The coefficients are taken in a commutative semiring `R`.

* For the chain with two elements, `K = F_(2)` if the labels increase and `K = F_(1,1)` if they
  decrease.
* For the antichain with two elements there are two linear extensions, and
  `K = F_(2) + F_(1,1) = F_(1)²`. The coordinate of `K` at `M_(2)` is `1`: a constant map on the
  antichain is counted for the word without descent only.
* For the poset `r < s`, `r < t` with the labels `γ(r) = 1`, `γ(s) = 0` and `γ(t) = 2`, the label
  words of the two linear extensions are `1 0 2` and `1 2 0`, and `K = F_(1,2) + F_(2,1)`.
* The empty poset has one linear extension, and `K = 1`.

## Implementation notes

The linear extensions are listed explicitly, and `decide` checks that there are no others.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), Theorem 1.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.2.
-/

public section

open DirectSum Finset

namespace TauCeti.Examples

/-! ### Compositions of `2` and `3` from their descents -/

/-- The composition of `2` with the descent `0` is `(1, 1)`. -/
theorem ofDescentSet_two_zero : Composition.ofDescentSet 2 {0} = Composition.ones 2 :=
  Composition.ofDescentSet_eq_iff.mpr (by decide)

/-- The composition of `3` with the descent `1` is `(2, 1)`. -/
theorem ofDescentSet_three_one : Composition.ofDescentSet 3 {1} = compositionTwoOne :=
  Composition.ofDescentSet_eq_iff.mpr (by decide)

/-- The composition of `3` with the descent `0` is `(1, 2)`. -/
theorem ofDescentSet_three_zero : Composition.ofDescentSet 3 {0} = compositionOneTwo :=
  Composition.ofDescentSet_eq_iff.mpr (by decide)

/-! ### The poset `r < s`, `r < t` -/

/-- The poset with three elements `r`, `s` and `t` and the relations `r < s` and `r < t`. -/
inductive VeePoset
  /-- The least element. -/
  | r
  /-- One of the two maximal elements. -/
  | s
  /-- The other maximal element. -/
  | t
  deriving DecidableEq

namespace VeePoset

instance : Fintype VeePoset := ⟨{.r, .s, .t}, fun x => by cases x <;> decide⟩

/-- The relations are `r ≤ x` and `x ≤ x`. -/
instance : LE VeePoset := ⟨fun a b => a = .r ∨ a = b⟩

instance : DecidableLE VeePoset := fun a b => inferInstanceAs (Decidable (a = .r ∨ a = b))

instance : PartialOrder VeePoset where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLT VeePoset := decidableLTOfDecidableLE

/-- The labelling of the poset `r < s`, `r < t` by `γ(r) = 1`, `γ(s) = 0` and `γ(t) = 2`. -/
def label : VeePoset → ℕ
  | .r => 1
  | .s => 0
  | .t => 2

/-- The linear extension `r, s, t` of the poset `r < s`, `r < t`. -/
def linearExtensionRST : Fin 3 ≃ VeePoset where
  toFun := ![.r, .s, .t]
  invFun
    | .r => 0
    | .s => 1
    | .t => 2
  left_inv := by decide
  right_inv := by decide

/-- The linear extension `r, t, s` of the poset `r < s`, `r < t`. -/
def linearExtensionRTS : Fin 3 ≃ VeePoset where
  toFun := ![.r, .t, .s]
  invFun
    | .r => 0
    | .t => 1
    | .s => 2
  left_inv := by decide
  right_inv := by decide

/-- The linear extensions of the poset `r < s`, `r < t` are `r, s, t` and `r, t, s`. -/
private theorem mem_linearExtensions_iff (w : Fin 3 ≃ VeePoset) :
    w ∈ ({linearExtensionRST, linearExtensionRTS} : Finset (Fin 3 ≃ VeePoset)) ↔
      StrictMono w.symm := by
  have h : ∀ w : Fin 3 ≃ VeePoset,
      w ∈ ({linearExtensionRST, linearExtensionRTS} : Finset (Fin 3 ≃ VeePoset)) ↔
        ∀ a b, a < b → w.symm a < w.symm b := by decide
  exact h w

end VeePoset

variable (R : Type*) [CommSemiring R]

/-- **The poset `r < s`, `r < t`** with the labels `γ(r) = 1`, `γ(s) = 0` and `γ(t) = 2`: the label
words `1 0 2` and `1 2 0` of the two linear extensions give `K = F_(1,2) + F_(2,1)`. -/
example : stablePPartitionEnumerator R VeePoset.label (by decide : Fintype.card VeePoset = 3) =
    stableFundamentalQuasisymmetric R compositionOneTwo +
      stableFundamentalQuasisymmetric R compositionTwoOne := by
  classical
  have h₁ : descentSet (VeePoset.label ∘ VeePoset.linearExtensionRST) = {0} :=
    descentSet_eq_iff.mpr (by decide)
  have h₂ : descentSet (VeePoset.label ∘ VeePoset.linearExtensionRTS) = {1} :=
    descentSet_eq_iff.mpr (by decide)
  rw [stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric (by decide),
    ← Finset.sum_subtype _ VeePoset.mem_linearExtensions_iff fun w =>
      stableFundamentalQuasisymmetric R
        (Composition.ofDescentSet 3 (descentSet (VeePoset.label ∘ w))),
    sum_pair (by decide), h₁, h₂, ofDescentSet_three_zero, ofDescentSet_three_one]

/-! ### Chains and the antichain with two elements, and the empty poset -/

/-- **The chain with increasing labels**: `K = F_(2)`. -/
example : stablePPartitionEnumerator R ![0, 1] (Fintype.card_fin 2) =
    stableFundamentalQuasisymmetric R (Composition.single 2 two_pos) := by
  have h : descentSet ![0, 1] = ∅ := descentSet_eq_empty_iff.mpr (by decide)
  rw [stablePPartitionEnumerator_fin, h, Composition.ofDescentSet_empty two_pos]

/-- **The chain with decreasing labels**: `K = F_(1,1)`. -/
example : stablePPartitionEnumerator R ![1, 0] (Fintype.card_fin 2) =
    stableFundamentalQuasisymmetric R (Composition.ones 2) := by
  have h : descentSet ![1, 0] = {0} := descentSet_eq_iff.mpr (by decide)
  rw [stablePPartitionEnumerator_fin, h, ofDescentSet_two_zero]

/-- The labelling of the antichain with two elements by `0` and `1`. -/
abbrev antichainLabel : Fin 1 ⊕ Fin 1 → ℕ := Sum.elim (fun _ => 0) fun _ => 1

/-- **The antichain with two elements**: `K = F_(2) + F_(1,1)`, from the label words `0 1` and `1 0`
of the two linear extensions. -/
theorem stablePPartitionEnumerator_antichainLabel :
    stablePPartitionEnumerator R antichainLabel (by simp : Fintype.card (Fin 1 ⊕ Fin 1) = 2) =
      stableFundamentalQuasisymmetric R (Composition.single 2 two_pos) +
        stableFundamentalQuasisymmetric R (Composition.ones 2) := by
  classical
  -- the two bijections `Fin 2 ≃ Fin 1 ⊕ Fin 1`, both of which are linear extensions
  let w₁ : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  let w₂ : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (Equiv.swap 0 1).trans w₁
  have hw : ∀ w : Fin 2 ≃ Fin 1 ⊕ Fin 1,
      w ∈ ({w₁, w₂} : Finset (Fin 2 ≃ Fin 1 ⊕ Fin 1)) ↔ StrictMono w.symm := fun w => by
    refine iff_of_true ?_ ?_
    · revert w; decide
    · rintro (a | a) (b | b) hab
      · exact absurd hab (by simp [Subsingleton.elim a b])
      · simp at hab
      · simp at hab
      · exact absurd hab (by simp [Subsingleton.elim a b])
  have h₁ : descentSet (antichainLabel ∘ w₁) = ∅ := descentSet_eq_empty_iff.mpr (by decide)
  have h₂ : descentSet (antichainLabel ∘ w₂) = {0} := descentSet_eq_iff.mpr (by decide)
  rw [stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric (by decide),
    ← Finset.sum_subtype _ hw fun w => stableFundamentalQuasisymmetric R
      (Composition.ofDescentSet 2 (descentSet (antichainLabel ∘ w))),
    sum_pair (by decide), h₁, h₂, Composition.ofDescentSet_empty two_pos, ofDescentSet_two_zero]

/-- The enumerator of the antichain is `F_(1)²`: the antichain is the disjoint union of two posets
with one element. -/
example : (of _ 2 (stablePPartitionEnumerator R antichainLabel
      (by simp : Fintype.card (Fin 1 ⊕ Fin 1) = 2)) : QuasisymmetricFunction R) =
    of _ 1 (stableFundamentalQuasisymmetric R (Composition.ones 1)) ^ 2 := by
  have : Subsingleton (Composition 1) :=
    Fintype.card_le_one_iff_subsingleton.mp (composition_card 1).le
  rw [of_stablePPartitionEnumerator_sumElim _ _ _ (Fintype.card_fin 1) (Fintype.card_fin 1),
    stablePPartitionEnumerator_fin, stablePPartitionEnumerator_fin, sq,
    Subsingleton.elim (Composition.ofDescentSet 1 _) (Composition.ones 1),
    Subsingleton.elim (Composition.ofDescentSet 1 (descentSet fun _ => 1)) (Composition.ones 1)]

/-- A constant map on the antichain is counted once, for the word without descent: the coordinate of
`K` at `M_(2)` is `1`. -/
example : (stableMonomialQuasisymmetricBasis R 2).repr
    (stablePPartitionEnumerator R antichainLabel (by simp : Fintype.card (Fin 1 ⊕ Fin 1) = 2))
      (Composition.single 2 two_pos) = 1 := by
  rw [stablePPartitionEnumerator_antichainLabel, stableFundamentalQuasisymmetric_single_two]
  simp [Composition.ext_iff]

/-- The empty poset has one linear extension, the empty word. -/
example : Nat.card {w : Fin 0 ≃ Fin 0 // StrictMono w.symm} = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨Equiv.refl _, fun a => a.elim0⟩⟩⟩

/-- **The empty poset**: `K = 1`. -/
example (γ : Fin 0 → ℕ) : (of _ 0 (stablePPartitionEnumerator R γ (Fintype.card_fin 0)) :
    QuasisymmetricFunction R) = 1 :=
  of_stablePPartitionEnumerator_of_isEmpty γ _

end TauCeti.Examples
