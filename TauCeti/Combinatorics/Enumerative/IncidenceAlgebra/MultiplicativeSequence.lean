/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Order.Partition.Refinement

/-!
# Multiplicative sequences of incidence functions on the partition lattices

Let `Π_n` be the lattice of set partitions of `Fin n`, ordered by refinement. For `σ ≤ π` in `Π_n`,
the interval `[σ, π]` is a product of partition lattices, with one factor for each part `B` of `π`,
the lattice of partitions of the set of parts of `σ` inside `B`. A sequence `F` of incidence
functions, one on each `Π_n`, is *multiplicative* when it respects these products: there is a
function `f` with
`F_n(σ, π) = ∏_{B ∈ π} f(number of parts of σ inside B)` for all `n` and all `σ ≤ π`.

This file defines multiplicative sequences and shows that they correspond to the functions `f` on
the positive integers: every `f` comes from exactly one sequence `F`, and `f(n) = F_n(⊥, ⊤)` for
`n ≠ 0`, while `f(0)` plays no role. The zeta functions and the identity are multiplicative. The
convolution `F * G` of two multiplicative sequences has, for `n ≠ 0`, the value
`∑_π g(#π) ∏_{B ∈ π} f(#B)` at `(⊥, ⊤)`, which is the combinatorial form of the composition of
exponential generating functions.

## Main definitions

* `TauCeti.PartitionIncidence R`: the sequences of incidence functions on the lattices `Π_n`, with
  componentwise operations.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith`: `F` is multiplicative with the function `f`.
* `TauCeti.PartitionIncidence.IsMultiplicative`: `F` is multiplicative with some function.

## Main results

* `TauCeti.PartitionIncidence.existsUnique_isMultiplicativeWith`: for every `f` there is exactly
  one sequence that is multiplicative with `f`.
* `TauCeti.PartitionIncidence.IsMultiplicative.ext`: a multiplicative sequence is determined by its
  values at `(⊥, ⊤)` for `n ≠ 0`.
* `TauCeti.PartitionIncidence.isMultiplicativeWith_zeta` and
  `TauCeti.PartitionIncidence.isMultiplicativeWith_one`: the zeta functions are multiplicative with
  the constant `1`, and the identity is multiplicative with `n ↦ [n = 1]`.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith.mul_apply_bot_top_eq_sum`: the values of a
  convolution at `(⊥, ⊤)` for `n ≠ 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.1, the discussion of
  multiplicative functions around Lemma 5.1.10.
* P. Doubilet, G.-C. Rota and R. Stanley, *On the foundations of combinatorial theory VI. The idea
  of generating function*, Section 5.2.
* The definitions and proofs are adapted from
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `PartitionIncidence`, `IsPartitionMultiplicativeWith`
  and `IsPartitionMultiplicative` in `EnumerativeCombinatorics/Definitions.lean`, and
  `IsPartitionMultiplicativeWith.apply_bot`, `IsPartitionMultiplicativeWith.apply_top`,
  `IsPartitionMultiplicativeWith.apply_bot_top`, `IsPartitionMultiplicativeWith.eq`,
  `multiplicativeOfFun`, `isPartitionMultiplicativeWith_zeta`, `isPartitionMultiplicativeWith_one`
  and `mul_apply_bot_top_eq_sum` in
  `EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean`.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*}

/-- The sequences `F = (F_n)` of incidence functions on the lattices of set partitions of `Fin n`,
with the componentwise operations: `(F * G) n = F n * G n` is the convolution on the `n`-th
lattice. -/
abbrev PartitionIncidence (R : Type*) [Zero R] : Type _ :=
  ∀ n : ℕ, IncidenceAlgebra R (Finpartition (univ : Finset (Fin n)))

namespace PartitionIncidence

section CommMonoidWithZero

variable [CommMonoidWithZero R] {F G : PartitionIncidence R} {f g : ℕ → R} {n : ℕ}
  {σ π : Finpartition (univ : Finset (Fin n))}

/-- The sequence `F` is *multiplicative with `f`* when `F_n(σ, π)` is, for all `n` and all `σ ≤ π`,
the product over the parts `B` of `π` of the values of `f` at the number of parts of `σ` inside
`B`. -/
structure IsMultiplicativeWith (F : PartitionIncidence R) (f : ℕ → R) : Prop where
  /-- The value of `F` on an interval `[σ, π]`. -/
  apply_of_le ⦃n : ℕ⦄ ⦃σ π : Finpartition (univ : Finset (Fin n))⦄ (h : σ ≤ π) :
    F n σ π = ∏ B ∈ π.parts, f #{C ∈ σ.parts | C ⊆ B}

/-- The sequence `F` is *multiplicative* when it is multiplicative with some function. -/
def IsMultiplicative (F : PartitionIncidence R) : Prop :=
  ∃ f : ℕ → R, F.IsMultiplicativeWith f

/-- A sequence is multiplicative exactly when it is multiplicative with some function. -/
theorem isMultiplicative_iff : F.IsMultiplicative ↔ ∃ f : ℕ → R, F.IsMultiplicativeWith f :=
  Iff.rfl

namespace IsMultiplicativeWith

/-- A sequence that is multiplicative with a given function is multiplicative. -/
theorem isMultiplicative (hF : F.IsMultiplicativeWith f) : F.IsMultiplicative :=
  ⟨f, hF⟩

/-- On a lower interval `[⊥, π]`, a multiplicative sequence is a product over the sizes of the
parts of `π`. -/
theorem apply_bot (hF : F.IsMultiplicativeWith f) (π : Finpartition (univ : Finset (Fin n))) :
    F n ⊥ π = ∏ B ∈ π.parts, f #B := by
  rw [hF.apply_of_le bot_le]
  exact prod_congr rfl fun B _ ↦ by rw [Finpartition.card_filter_subset_bot B.subset_univ]

/-- For `n ≠ 0`, the value of a multiplicative sequence on an upper interval `[σ, ⊤]` is the value
of its function at the number of parts of `σ`. -/
theorem apply_top (hF : F.IsMultiplicativeWith f) (hn : n ≠ 0)
    (σ : Finpartition (univ : Finset (Fin n))) : F n σ ⊤ = f #σ.parts := by
  have : NeZero n := ⟨hn⟩
  rw [hF.apply_of_le le_top, Finpartition.parts_top univ_nonempty.ne_empty, prod_singleton,
    filter_true_of_mem fun C _ ↦ C.subset_univ]

/-- Away from `0`, the function of a multiplicative sequence is given by the values at
`(⊥, ⊤)`. -/
theorem apply_bot_top (hF : F.IsMultiplicativeWith f) (hn : n ≠ 0) : F n ⊥ ⊤ = f n := by
  rw [hF.apply_top hn, Finpartition.card_bot, card_fin]

/-- The diagonal values of a multiplicative sequence are powers of `f 1`. -/
theorem apply_self (hF : F.IsMultiplicativeWith f) (π : Finpartition (univ : Finset (Fin n))) :
    F n π π = f 1 ^ #π.parts := by
  rw [hF.apply_of_le le_rfl]
  exact prod_eq_pow_card fun B hB ↦ congrArg f <|
    (Finpartition.eq_iff_forall_card_filter_le_eq_one le_rfl).1 rfl B hB

/-- On the partitions of the empty set, a multiplicative sequence has the value `1`. -/
theorem apply_zero (hF : F.IsMultiplicativeWith f)
    (σ π : Finpartition (univ : Finset (Fin 0))) : F 0 σ π = 1 := by
  have hparts (ρ : Finpartition (univ : Finset (Fin 0))) : ρ.parts = ∅ :=
    Finpartition.parts_eq_empty_iff.2 univ_eq_empty
  rw [hF.apply_of_le (Finpartition.le_def.2 (by simp [hparts σ])), hparts π, prod_empty]

/-- Two functions belong to the same multiplicative sequence exactly when they agree away
from `0`. -/
theorem isMultiplicativeWith_iff (hF : F.IsMultiplicativeWith f) :
    F.IsMultiplicativeWith g ↔ ∀ n ≠ 0, f n = g n := by
  refine ⟨fun hG n hn ↦ by rw [← hF.apply_bot_top hn, hG.apply_bot_top hn], fun h ↦ ⟨?_⟩⟩
  intro n σ π hσπ
  rw [hF.apply_of_le hσπ]
  exact prod_congr rfl fun B hB ↦ h _ (Finpartition.filter_le_nonempty hσπ hB).card_ne_zero

/-- There is at most one sequence that is multiplicative with a given function. -/
theorem unique (hF : F.IsMultiplicativeWith f) (hG : G.IsMultiplicativeWith f) : F = G := by
  ext n σ π hσπ
  rw [hF.apply_of_le hσπ, hG.apply_of_le hσπ]

end IsMultiplicativeWith

/-- For every function `f` there is exactly one sequence that is multiplicative with `f`. -/
theorem existsUnique_isMultiplicativeWith (f : ℕ → R) :
    ∃! F : PartitionIncidence R, F.IsMultiplicativeWith f :=
  existsUnique_of_exists_of_unique
    ⟨fun _ ↦
      { toFun σ π := if σ ≤ π then ∏ B ∈ π.parts, f #{C ∈ σ.parts | C ⊆ B} else 0
        eq_zero_of_not_le' _ _ h := ite_eq_right h },
      ⟨fun _ _ _ h ↦ ite_eq_left h⟩⟩
    fun _ _ hF hG ↦ hF.unique hG

/-- A multiplicative sequence is multiplicative with its values at `(⊥, ⊤)`. -/
theorem IsMultiplicative.isMultiplicativeWith (hF : F.IsMultiplicative) :
    F.IsMultiplicativeWith fun n ↦ F n ⊥ ⊤ := by
  obtain ⟨f, hf⟩ := hF
  exact hf.isMultiplicativeWith_iff.2 fun n hn ↦ (hf.apply_bot_top hn).symm

/-- Two multiplicative sequences with the same values at `(⊥, ⊤)` for all `n ≠ 0` are equal. -/
theorem IsMultiplicative.ext (hF : F.IsMultiplicative) (hG : G.IsMultiplicative)
    (h : ∀ n ≠ 0, F n ⊥ ⊤ = G n ⊥ ⊤) : F = G :=
  hF.isMultiplicativeWith.unique (hG.isMultiplicativeWith.isMultiplicativeWith_iff.2
    fun n hn ↦ (h n hn).symm)

/-- The sequence of zeta functions is multiplicative with the constant function `1`. -/
theorem isMultiplicativeWith_zeta :
    IsMultiplicativeWith (fun _ ↦ IncidenceAlgebra.zeta R : PartitionIncidence R) 1 where
  apply_of_le n σ π h := by simp [IncidenceAlgebra.zeta_of_le h]

/-- The identity sequence is multiplicative with the function that is `1` at `1` and `0`
elsewhere. -/
theorem isMultiplicativeWith_one :
    IsMultiplicativeWith (1 : PartitionIncidence R) fun n ↦ if n = 1 then 1 else 0 where
  apply_of_le n σ π h := by
    rw [Pi.one_apply, IncidenceAlgebra.one_apply, prod_boole]
    congr 1
    exact propext (Finpartition.eq_iff_forall_card_filter_le_eq_one h)

end CommMonoidWithZero

/-- For `n ≠ 0`, the value at `(⊥, ⊤)` of the convolution of two multiplicative sequences, as a sum
over all set partitions of `Fin n`. -/
theorem IsMultiplicativeWith.mul_apply_bot_top_eq_sum [CommSemiring R]
    {F G : PartitionIncidence R} {f g : ℕ → R} {n : ℕ} (hF : F.IsMultiplicativeWith f)
    (hG : G.IsMultiplicativeWith g) (hn : n ≠ 0) :
    (F * G) n ⊥ ⊤ =
      ∑ π : Finpartition (univ : Finset (Fin n)), g #π.parts * ∏ B ∈ π.parts, f #B := by
  rw [Pi.mul_apply, IncidenceAlgebra.mul_apply, Icc_bot, Iic_top]
  exact sum_congr rfl fun π _ ↦ by rw [hF.apply_bot, hG.apply_top hn, mul_comm]

end PartitionIncidence

end TauCeti
