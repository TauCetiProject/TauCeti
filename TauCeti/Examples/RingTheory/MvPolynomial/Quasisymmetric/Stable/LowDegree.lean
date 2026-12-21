/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Antipode
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Monomial

/-!
# The quasisymmetric functions in degrees at most three

Checks of the ring `QSym_R` of quasisymmetric functions over a commutative semiring `R`, of its
monomial and fundamental bases `M_α` and `F_α`, of the inclusion `ι : Λ_R → QSym_R` and of its
Hopf structure, on the compositions of `n ≤ 3`. The image of `ι` and the antipode are taken over
a commutative ring.

* `F_(2) = M_(2) + M_(1,1) = ι(h₂)` and `F_(1,1) = M_(1,1) = ι(e₂)`;
* in two variables, `M_(2,1)` has the monomial `x₀² x₁` with coefficient `1` and not the monomial
  `x₀ x₁²`, so `M_(2,1)` is not symmetric: it is not in the image of `ι` once `R` is nontrivial.
  The symmetric function `m_(2,1)` is `ι(m_(2,1)) = M_(2,1) + M_(1,2)`;
* the product rules: `M_(1) M_(1) = M_(2) + 2 M_(1,1)`, the two quasi-shuffles of `(1)` and `(1)`
  with weight `(1,1)` giving the coefficient `2`, and `F_(1) F_(1) = F_(2) + F_(1,1)`;
* `Δ M_(2,1) = M_(2,1) ⊗ 1 + M_(2) ⊗ M_(1) + 1 ⊗ M_(2,1)`, with no term `M_(1) ⊗ M_(2)`, so
  the comultiplication of `QSym_R` is not cocommutative once `R` is nontrivial;
* the antipode: `S(M_(1,1)) = M_(1,1) + M_(2)`, which is `S(e₂) = h₂`, and `S(F_(2)) = F_(1,1)`.

## Implementation notes

The compositions of `2` and of `3` are listed by counting them (`composition_card`), and the
quasi-shuffles of `(1)` and `(1)` are counted by `decide`, after restating
`Composition.quasiShuffles` with a decidable predicate.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.1.
-/

public section

open DirectSum Finset TensorProduct TauCeti.QuasisymmetricFunction

namespace TauCeti.Examples

/-- The composition `(2, 1)` of `3`. -/
abbrev compositionTwoOne : Composition 3 := ⟨[2, 1], by simp, by simp⟩

/-- The composition `(1, 2)` of `3`. -/
abbrev compositionOneTwo : Composition 3 := ⟨[1, 2], by simp, by simp⟩

/-- The two compositions `(2)` and `(1, 1)` of `2`. -/
private theorem univ_composition_two :
    (univ : Finset (Composition 2)) = {Composition.single 2 two_pos, Composition.ones 2} := by
  refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
  rw [card_univ, composition_card,
    card_pair fun h => by simpa using congrArg Composition.length h]
  decide

/-- The four compositions `(3)`, `(2, 1)`, `(1, 2)` and `(1, 1, 1)` of `3`. -/
private theorem univ_composition_three :
    (univ : Finset (Composition 3)) =
      {Composition.single 3 three_pos, compositionTwoOne, compositionOneTwo,
        Composition.ones 3} := by
  refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
  rw [card_univ, composition_card, card_insert_of_notMem, card_insert_of_notMem, card_pair] <;>
    simp [Composition.ext_iff]

/-- Every composition of `n` is coarser than `(1, …, 1)`, and only `(1, …, 1)` refines it. -/
private theorem filter_univ_subset_boundaries {n : ℕ} :
    ({β | univ ⊆ β.boundaries} : Finset (Composition n)) = {Composition.ones n} := by
  ext β
  simp only [mem_filter, mem_univ, true_and, mem_singleton, univ_subset_iff]
  rw [← Composition.boundaries_ones, Composition.boundaries_injective.eq_iff]

/-- The quasi-shuffles as a filter with a computable predicate, for `decide`. -/
private theorem quasiShuffles_eq_filter {n m : ℕ} (α : Composition n) (β : Composition m)
    (γ : Composition (n + m)) :
    α.quasiShuffles β γ =
      univ.filter fun p : (Fin α.length → Fin γ.length) × (Fin β.length → Fin γ.length) =>
        (∀ a b, a < b → p.1 a < p.1 b) ∧ (∀ a b, a < b → p.2 a < p.2 b) ∧
          ∀ t, γ.blocksFun t =
            ∑ i with p.1 i = t, α.blocksFun i + ∑ j with p.2 j = t, β.blocksFun j := by
  ext p
  simp [StrictMono]

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- `M_α` depends on `α` only through its parts. -/
private theorem of_stableMonomialQuasisymmetric_congr {a b : ℕ} {α : Composition a}
    {β : Composition b} (h : α.blocks = β.blocks) :
    (of _ a (stableMonomialQuasisymmetric R α) : QuasisymmetricFunction R) =
      of _ b (stableMonomialQuasisymmetric R β) := by
  obtain rfl : a = b := α.blocks_sum.symm.trans (h ▸ β.blocks_sum)
  rw [Composition.ext h]

/-- `F_(2) = M_(2) + M_(1,1)`. -/
private theorem stableFundamentalQuasisymmetric_single_two :
    stableFundamentalQuasisymmetric R (Composition.single 2 two_pos) =
      stableMonomialQuasisymmetric R (Composition.single 2 two_pos) +
        stableMonomialQuasisymmetric R (Composition.ones 2) := by
  rw [stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric, filter_true_of_mem,
    univ_composition_two, sum_pair fun h => by simpa using congrArg Composition.length h]
  intro β _
  rw [Composition.boundaries_single]
  exact insert_subset β.zero_mem_boundaries (singleton_subset_iff.mpr β.last_mem_boundaries)

/-- `F_(1, …, 1) = M_(1, …, 1)`: only `(1, …, 1)` refines `(1, …, 1)`. -/
private theorem stableFundamentalQuasisymmetric_ones (n : ℕ) :
    stableFundamentalQuasisymmetric R (Composition.ones n) =
      stableMonomialQuasisymmetric R (Composition.ones n) := by
  rw [stableFundamentalQuasisymmetric_eq_sum_stableMonomialQuasisymmetric,
    Composition.boundaries_ones, filter_univ_subset_boundaries, sum_singleton]

/-- `ι(h₂) = F_(2)`. -/
example : stableSymmetricToQuasisymmetric R 2 (stableHsymm R 2) =
    stableFundamentalQuasisymmetric R (Composition.single 2 two_pos) :=
  stableSymmetricToQuasisymmetric_stableHsymm two_pos

/-- `ι(e₂) = F_(1,1)`. -/
example : stableSymmetricToQuasisymmetric R 2 (stableEsymm R 2) =
    stableFundamentalQuasisymmetric R (Composition.ones 2) :=
  stableSymmetricToQuasisymmetric_stableEsymm R 2

/-- The monomial symmetric function of the partition `(2, 1)` is `ι(m_(2,1)) = M_(2,1) + M_(1,2)`:
both compositions have the parts `2` and `1`. -/
example : stableSymmetricToQuasisymmetric R 3 (stableMsymm R ⟨{2, 1}, by simp, by simp⟩) =
    stableMonomialQuasisymmetric R compositionTwoOne +
      stableMonomialQuasisymmetric R compositionOneTwo := by
  rw [stableSymmetricToQuasisymmetric_stableMsymm, univ_composition_three]
  simp +decide [filter_insert, filter_singleton, Nat.Partition.ext_iff,
    Nat.Partition.ofComposition]

/-- The exponent vector of `x₀² x₁` is that of `M_(2,1)` along the identity of `Fin 2`. -/
private theorem sum_single_twoOne :
    ∑ i : Fin compositionTwoOne.length,
        Finsupp.single ((id : Fin compositionTwoOne.length → Fin 2) i)
          (compositionTwoOne.blocksFun i) =
      Finsupp.single 0 2 + Finsupp.single 1 1 :=
  Fin.sum_univ_two fun i : Fin 2 => Finsupp.single i (compositionTwoOne.blocksFun i)

/-- The exponent vector of `x₀ x₁²` is that of `M_(1,2)` along the identity of `Fin 2`. -/
private theorem sum_single_oneTwo :
    ∑ i : Fin compositionOneTwo.length,
        Finsupp.single ((id : Fin compositionOneTwo.length → Fin 2) i)
          (compositionOneTwo.blocksFun i) =
      Finsupp.single 0 1 + Finsupp.single 1 2 :=
  Fin.sum_univ_two fun i : Fin 2 => Finsupp.single i (compositionOneTwo.blocksFun i)

/-- In two variables, `M_(2,1)` has the monomial `x₀² x₁` with coefficient `1`. -/
private theorem coeff_specialization_twoOne_twoOne :
    (specialization R 2 (of _ 3 (stableMonomialQuasisymmetric R compositionTwoOne))).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 1) = 1 := by
  rw [specialization_of, stableQuasisymmetricProj_stableMonomialQuasisymmetric,
    ← sum_single_twoOne]
  exact coeff_sum_single_monomialQuasisymmetric_self compositionTwoOne fun _ _ h => h

/-- In two variables, `M_(2,1)` does not have the monomial `x₀ x₁²`. -/
private theorem coeff_specialization_twoOne_oneTwo :
    (specialization R 2 (of _ 3 (stableMonomialQuasisymmetric R compositionTwoOne))).coeff
      (Finsupp.single 0 1 + Finsupp.single 1 2) = 0 := by
  rw [specialization_of, stableQuasisymmetricProj_stableMonomialQuasisymmetric,
    ← sum_single_oneTwo, coeff_sum_single_monomialQuasisymmetric (σ := Fin 2) compositionTwoOne
      compositionOneTwo (φ := id) fun _ _ h => h]
  simp

/-- **The product rule for `M_(1) M_(1)`**: `M_(1) M_(1) = M_(2) + 2 M_(1,1)`. There is one
quasi-shuffle of `(1)` and `(1)` with weight `(2)`, which adds the two parts, and two with weight
`(1, 1)`, which place the part of either factor first. -/
private theorem of_ones_one_mul_of_ones_one :
    (of _ 1 (stableMonomialQuasisymmetric R (Composition.ones 1)) *
        of _ 1 (stableMonomialQuasisymmetric R (Composition.ones 1)) :
        QuasisymmetricFunction R) =
      of _ 2 (stableMonomialQuasisymmetric R (Composition.single 2 two_pos)) +
        2 • of _ 2 (stableMonomialQuasisymmetric R (Composition.ones 2)) := by
  have h₁ : ((Composition.ones 1).quasiShuffles (Composition.ones 1)
      (Composition.single 2 two_pos)).card = 1 := by
    rw [quasiShuffles_eq_filter]; decide
  have h₂ : ((Composition.ones 1).quasiShuffles (Composition.ones 1)
      (Composition.ones 2)).card = 2 := by
    rw [quasiShuffles_eq_filter]; decide
  rw [of_stableMonomialQuasisymmetric_mul_of_stableMonomialQuasisymmetric, univ_composition_two,
    sum_pair fun h => by simpa using congrArg Composition.length h, h₁, h₂, one_smul]

/-- **The product rule for `F_(1) F_(1)`**: `F_(1) F_(1) = F_(2) + F_(1,1)`. In the monomial basis
this is `M_(1) M_(1) = M_(2) + 2 M_(1,1)`, since `F_(1) = M_(1)`, `F_(2) = M_(2) + M_(1,1)` and
`F_(1,1) = M_(1,1)`. -/
example :
    (of _ 1 (stableFundamentalQuasisymmetric R (Composition.ones 1)) *
        of _ 1 (stableFundamentalQuasisymmetric R (Composition.ones 1)) :
        QuasisymmetricFunction R) =
      of _ 2 (stableFundamentalQuasisymmetric R (Composition.single 2 two_pos)) +
        of _ 2 (stableFundamentalQuasisymmetric R (Composition.ones 2)) := by
  rw [stableFundamentalQuasisymmetric_ones, of_ones_one_mul_of_ones_one,
    stableFundamentalQuasisymmetric_single_two, stableFundamentalQuasisymmetric_ones, map_add,
    two_nsmul, add_assoc]

/-- **The comultiplication of `M_(2,1)`**: `Δ M_(2,1) = M_(2,1) ⊗ 1 + M_(2) ⊗ M_(1) + 1 ⊗ M_(2,1)`,
from the three ways of cutting `(2, 1)` into an initial and a final segment. There is no term
`M_(1) ⊗ M_(2)`. -/
private theorem comul_of_stableMonomialQuasisymmetric_twoOne :
    Coalgebra.comul (R := R)
        (of _ 3 (stableMonomialQuasisymmetric R compositionTwoOne) : QuasisymmetricFunction R) =
      of _ 3 (stableMonomialQuasisymmetric R compositionTwoOne) ⊗ₜ 1 +
        of _ 2 (stableMonomialQuasisymmetric R (Composition.single 2 two_pos)) ⊗ₜ
          of _ 1 (stableMonomialQuasisymmetric R (Composition.ones 1)) +
        1 ⊗ₜ of _ 3 (stableMonomialQuasisymmetric R compositionTwoOne) := by
  rw [comul_of_stableMonomialQuasisymmetric]
  simp only [show compositionTwoOne.length = 2 from rfl, sum_range_succ, range_zero, sum_empty,
    zero_add]
  rw [of_stableMonomialQuasisymmetric_congr R (β := Composition.ones 0) (by simp),
    of_stableMonomialQuasisymmetric_zero,
    of_stableMonomialQuasisymmetric_congr R (β := compositionTwoOne) (by simp),
    of_stableMonomialQuasisymmetric_congr R (α := compositionTwoOne.take 1)
      (β := Composition.single 2 two_pos) (by simp),
    of_stableMonomialQuasisymmetric_congr R (α := compositionTwoOne.drop 1)
      (β := Composition.ones 1) (by simp),
    of_stableMonomialQuasisymmetric_congr R (α := compositionTwoOne.take 2)
      (β := compositionTwoOne) (by simp),
    of_stableMonomialQuasisymmetric_congr R (α := compositionTwoOne.drop 2)
      (β := Composition.ones 0) (by simp),
    of_stableMonomialQuasisymmetric_zero]
  abel

/-- **`QSym_R` is not cocommutative** over a nontrivial `R`: the coordinate of `Δ M_(2,1)` at
`M_(2) ⊗ M_(1)` is `1`, and at `M_(1) ⊗ M_(2)` it is `0`. -/
example [Nontrivial R] : ¬ Coalgebra.IsCocomm R (QuasisymmetricFunction R) := by
  intro _
  have h := congrArg (fun x => ((monomialBasis R).tensorProduct (monomialBasis R)).repr x
      (⟨2, Composition.single 2 two_pos⟩, ⟨1, Composition.ones 1⟩))
    (LinearMap.congr_fun (Coalgebra.comm_comp_comul R (QuasisymmetricFunction R))
      (of _ 3 (stableMonomialQuasisymmetric R compositionTwoOne)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    comul_of_stableMonomialQuasisymmetric_twoOne, map_add, TensorProduct.comm_tmul,
    ← of_stableMonomialQuasisymmetric_zero (R := R) (Composition.ones 0), _root_.add_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, monomialBasis_repr_of_stableMonomialQuasisymmetric,
    Finsupp.single_apply] at h
  simp at h

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- **`M_(2,1)` is not symmetric**: over a nontrivial `R` it is not in the image of
`ι : Λ_R → QSym_R`, since the specialization of `ι(f)` to two variables is symmetric while that of
`M_(2,1)` has the monomial `x₀² x₁` and not `x₀ x₁²`. -/
example [Nontrivial R] :
    (of _ 3 (stableMonomialQuasisymmetric R compositionTwoOne) : QuasisymmetricFunction R) ∉
      Set.range (SymmetricFunction.toQuasisymmetricFunction R) := by
  rintro ⟨f, hf⟩
  have hsymm := SymmetricFunction.isSymmetric_specialization 2 f (Equiv.swap 0 1)
  rw [← SymmetricFunction.specialization_toQuasisymmetricFunction, hf] at hsymm
  have h := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    (specialization R 2 (of _ 3 (stableMonomialQuasisymmetric R compositionTwoOne)))
    (Finsupp.single 0 1 + Finsupp.single 1 2)
  rw [hsymm, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm, coeff_specialization_twoOne_twoOne,
    coeff_specialization_twoOne_oneTwo] at h
  exact one_ne_zero h

/-- **The antipode of `M_(1,1)`**: `S(M_(1,1)) = M_(1,1) + M_(2)`, the sum over all compositions of
`2`, since every composition of `2` is coarser than `(1,1)`. Under `ι` this is `S(e₂) = h₂`. -/
example : HopfAlgebraStruct.antipode R
      (of _ 2 (stableMonomialQuasisymmetric R (Composition.ones 2)) : QuasisymmetricFunction R) =
    of _ 2 (stableMonomialQuasisymmetric R (Composition.ones 2)) +
      of _ 2 (stableMonomialQuasisymmetric R (Composition.single 2 two_pos)) := by
  rw [antipode_of_stableMonomialQuasisymmetric, Composition.reverse_ones,
    Composition.boundaries_ones]
  simp only [subset_univ, filter_true, univ_composition_two]
  rw [sum_pair fun h => by simpa using congrArg Composition.length h]
  simp [add_comm]

/-- **The antipode of `F_(2)`**: `S(F_(2)) = F_(1,1)`, the conjugate of `(2)` being `(1,1)`. Under
`ι` this is `S(h₂) = e₂`. -/
example : HopfAlgebraStruct.antipode R
      (of _ 2 (stableFundamentalQuasisymmetric R (Composition.single 2 two_pos)) :
        QuasisymmetricFunction R) =
    of _ 2 (stableFundamentalQuasisymmetric R (Composition.ones 2)) := by
  rw [antipode_of_stableFundamentalQuasisymmetric, Composition.conjugate_single]
  simp

end CommRing

end TauCeti.Examples
