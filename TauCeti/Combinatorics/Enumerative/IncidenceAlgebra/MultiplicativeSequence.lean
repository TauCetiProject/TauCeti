/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Order.Partition.Refinement
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Units
import TauCeti.Order.Partition.Equiv
import TauCeti.Order.Partition.Icc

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
`n ≠ 0`, while `f(0)` plays no role. The zeta functions and the identity are multiplicative.

The convolution `F * G` of a sequence `F` multiplicative with `f` and a sequence `G` multiplicative
with `g` is multiplicative with `h(n) = ∑_{π ∈ Π_n} g(#π) ∏_{B ∈ π} f(#B)`, which is the
combinatorial form of the composition of exponential generating functions. The proof splits a sum
over an interval `[σ, π]` into a product over the parts of `π` with the interval decomposition
`Finpartition.iccOrderIso`. So the multiplicative sequences form a submonoid. Over a commutative
ring, a sequence multiplicative with `f` is a unit exactly when `f(1)` is a unit, and the inverse of
a multiplicative sequence is multiplicative; in particular the Möbius functions of the partition
lattices form a multiplicative sequence.

## Main definitions

* `TauCeti.PartitionIncidence R`: the sequences of incidence functions on the lattices `Π_n`, with
  componentwise operations.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith`: `F` is multiplicative with the function `f`.
* `TauCeti.PartitionIncidence.IsMultiplicative`: `F` is multiplicative with some function.
* `TauCeti.PartitionIncidence.multiplicativeSubmonoid R`: the submonoid of multiplicative
  sequences.

## Main results

* `TauCeti.PartitionIncidence.existsUnique_isMultiplicativeWith`: for every `f` there is exactly
  one sequence that is multiplicative with `f`.
* `TauCeti.PartitionIncidence.IsMultiplicative.ext`: a multiplicative sequence is determined by its
  values at `(⊥, ⊤)` for `n ≠ 0`.
* `TauCeti.PartitionIncidence.isMultiplicativeWith_zeta` and
  `TauCeti.PartitionIncidence.isMultiplicativeWith_one`: the zeta functions are multiplicative with
  the constant `1`, and the identity is multiplicative with `n ↦ [n = 1]`.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith.mul`: the convolution of multiplicative
  sequences is multiplicative, with the composition law above.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith.isUnit_iff`: a sequence multiplicative with `f`
  is a unit exactly when `f(1)` is a unit.
* `TauCeti.PartitionIncidence.IsMultiplicative.of_mul_eq_one`: a right inverse of a multiplicative
  sequence is multiplicative.
* `TauCeti.PartitionIncidence.isUnit_coe_multiplicativeSubmonoid_iff`: a multiplicative sequence is
  a unit exactly when it is a unit of the submonoid of multiplicative sequences.
* `TauCeti.PartitionIncidence.isMultiplicative_mu`: the Möbius functions of the partition lattices
  form a multiplicative sequence.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.1, the discussion of
  multiplicative functions around Lemma 5.1.10, and Proposition 5.1.12.
* P. Doubilet, G.-C. Rota and R. Stanley, *On the foundations of combinatorial theory VI. The idea
  of generating function*, Section 5.2.
* The definitions and proofs are adapted from
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `PartitionIncidence`, `IsPartitionMultiplicativeWith`
  and `IsPartitionMultiplicative` in `EnumerativeCombinatorics/Definitions.lean`, and
  `IsPartitionMultiplicativeWith.apply_bot`, `IsPartitionMultiplicativeWith.apply_top`,
  `IsPartitionMultiplicativeWith.apply_bot_top`, `IsPartitionMultiplicativeWith.eq`,
  `multiplicativeOfFun`, `isPartitionMultiplicativeWith_zeta` and
  `isPartitionMultiplicativeWith_one` in
  `EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean`. The proof of the
  composition law follows `mul_apply_bot_top_eq_sum`, `blockWeight`,
  `apply_mul_apply_eq_prod_blockWeight` and `isPartitionMultiplicativeWith_mul`, and the proof
  that inverses are multiplicative follows `multiplicativeInvFun`, `sum_eq_apply_bot_add` and
  `isPartitionMultiplicative_inv`, in the same file.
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

section CommSemiring

variable [CommSemiring R] {F G : PartitionIncidence R} {f g : ℕ → R}

/-- The summand `g(#t) ∏_{u ∈ t} f(#u)` is a function of the multiset of sizes of the members of
`t`. -/
private theorem mul_prod_card_eq {γ : Type*} (f g : ℕ → R) (t : Finset (Finset γ)) :
    g #t * ∏ u ∈ t, f #u = g (Multiset.card (t.val.map card)) * ((t.val.map card).map f).prod := by
  rw [Multiset.card_map, Multiset.map_map, prod_eq_multiset_prod, card_val, Function.comp_def]

/-- A sum over the partitions `ρ` of a finset `s` of `g(#ρ) ∏_{u ∈ ρ} f(#u)` is the same sum over
the partitions of `Fin #s`. -/
private theorem sum_finpartition_eq_sum_fin {β : Type*} [DecidableEq β] (f g : ℕ → R)
    (s : Finset β) :
    ∑ ρ : Finpartition s, g #ρ.parts * ∏ u ∈ ρ.parts, f #u =
      ∑ π : Finpartition (univ : Finset (Fin #s)), g #π.parts * ∏ B ∈ π.parts, f #B := by
  simp only [mul_prod_card_eq]
  exact sum_finpartition_eq_of_card_eq (card_fin _).symm
    fun m ↦ g (Multiset.card m) * (m.map f).prod

/-- **The composition law** (Stanley, EC2, Lemma 5.1.10). If `F` is multiplicative with `f` and
`G` with `g`, then the convolution `F * G` is multiplicative with
`h(n) = ∑_{π ∈ Π_n} g(#π) ∏_{B ∈ π} f(#B)`. -/
theorem IsMultiplicativeWith.mul (hF : F.IsMultiplicativeWith f) (hG : G.IsMultiplicativeWith g) :
    (F * G).IsMultiplicativeWith fun n ↦
      ∑ π : Finpartition (univ : Finset (Fin n)), g #π.parts * ∏ B ∈ π.parts, f #B where
  apply_of_le n σ π h := by
    set e := Finpartition.iccOrderIso h
    -- The summand at `T ∈ [σ, π]` is a product over the parts `b` of `π` of a function of the
    -- partition `e T b` of the parts of `σ` below `b`.
    have hsummand (T : Set.Icc σ π) : F n σ T * G n T π =
        ∏ b : π.parts, (g #(e T b).parts * ∏ u ∈ (e T b).parts, f #u) := by
      rw [hF.apply_of_le T.property.1, hG.apply_of_le T.property.2, prod_mul_distrib,
        ← Finpartition.prod_prod_filter_le T.property.2, ← prod_mul_distrib, ← prod_coe_sort,
        ← prod_mul_distrib]
      refine prod_congr rfl fun b _ ↦ ?_
      rw [Finpartition.card_parts_iccOrderIso_apply, Finpartition.parts_iccOrderIso_apply,
        prod_image, mul_comm]
      exact (Finpartition.injOn_filter_le T.property.1).mono (coe_subset.2 (filter_subset _ _))
    -- Through `e`, the sum over `[σ, π]` is a sum over families, which factors.
    rw [Pi.mul_apply, IncidenceAlgebra.mul_apply,
      sum_subtype (p := (· ∈ Set.Icc σ π)) (F := inferInstance) _ fun _ ↦ mem_Icc]
    simp only [hsummand]
    refine (e.toEquiv.sum_comp
      fun S ↦ ∏ b : π.parts, (g #(S b).parts * ∏ u ∈ (S b).parts, f #u)).trans ?_
    refine (Fintype.prod_sum fun (b : π.parts) (ρ : Finpartition {c ∈ σ.parts | c ≤ b.val}) ↦
      g #ρ.parts * ∏ u ∈ ρ.parts, f #u).symm.trans ?_
    rw [← prod_coe_sort π.parts]
    exact prod_congr rfl fun b _ ↦ sum_finpartition_eq_sum_fin f g _

/-- If `F` is multiplicative with `f` and `G` with `g`, then `F * G = 1` exactly when
`∑_π g(#π) ∏_{B ∈ π} f(#B)`, over the set partitions `π` of `Fin n`, is `1` for `n = 1` and `0` for
`n ≥ 2`. -/
theorem IsMultiplicativeWith.mul_eq_one_iff (hF : F.IsMultiplicativeWith f)
    (hG : G.IsMultiplicativeWith g) :
    F * G = 1 ↔ ∀ n ≠ 0, ∑ π : Finpartition (univ : Finset (Fin n)),
      g #π.parts * ∏ B ∈ π.parts, f #B = if n = 1 then 1 else 0 := by
  rw [← (hF.mul hG).isMultiplicativeWith_iff]
  exact ⟨fun h ↦ h ▸ isMultiplicativeWith_one, fun h ↦ h.unique isMultiplicativeWith_one⟩

/-- The convolution of two multiplicative sequences is multiplicative. -/
theorem IsMultiplicative.mul (hF : F.IsMultiplicative) (hG : G.IsMultiplicative) :
    (F * G).IsMultiplicative :=
  let ⟨_, hf⟩ := hF
  let ⟨_, hg⟩ := hG
  (hf.mul hg).isMultiplicative

variable (R) in
/-- The submonoid of the multiplicative sequences. -/
def multiplicativeSubmonoid : Submonoid (PartitionIncidence R) where
  carrier := {F | F.IsMultiplicative}
  mul_mem' := IsMultiplicative.mul
  one_mem' := isMultiplicativeWith_one.isMultiplicative

@[simp]
theorem mem_multiplicativeSubmonoid : F ∈ multiplicativeSubmonoid R ↔ F.IsMultiplicative :=
  Iff.rfl

end CommSemiring

section CommRing

variable [CommRing R] {F G : PartitionIncidence R} {f : ℕ → R}

/-- **Units.** A sequence that is multiplicative with `f` is a unit exactly when `f(1)` is a
unit. -/
theorem IsMultiplicativeWith.isUnit_iff (hF : F.IsMultiplicativeWith f) :
    IsUnit F ↔ IsUnit (f 1) := by
  simp only [Pi.isUnit_iff, IncidenceAlgebra.isUnit_iff_forall_isUnit_apply_self, hF.apply_self]
  refine ⟨fun h ↦ ?_, fun h _ _ ↦ h.pow _⟩
  simpa using h 1 ⊥

/-- The values of the function of a right inverse of a sequence multiplicative with `f`, given a
right inverse `v` of `f(1)`: `g(n) = vⁿ ([n = 1] - ∑ g(#π) ∏_{B ∈ π} f(#B))`, the sum over the
partitions `π` of `Fin n` with fewer than `n` parts, that is, other than `⊥`. -/
private def invFun (f : ℕ → R) (v : R) (n : ℕ) : R :=
  v ^ n * ((if n = 1 then 1 else 0) -
    ∑ π ∈ ({π : Finpartition (univ : Finset (Fin n)) | #π.parts < n} : Finset _).attach,
      have : #π.val.parts < n := (mem_filter.1 π.property).2
      invFun f v #π.val.parts * ∏ B ∈ π.val.parts, f #B)
termination_by n

private theorem invFun_eq (f : ℕ → R) (v : R) (n : ℕ) :
    invFun f v n = v ^ n * ((if n = 1 then 1 else 0) -
      ∑ π : Finpartition (univ : Finset (Fin n)) with #π.parts < n,
        invFun f v #π.parts * ∏ B ∈ π.parts, f #B) := by
  rw [invFun, sum_attach _ fun π : Finpartition (univ : Finset (Fin n)) ↦
    invFun f v #π.parts * ∏ B ∈ π.parts, f #B]

/-- The function `invFun f v` solves the composition law for the identity: the convolution of a
sequence multiplicative with `f` and the sequence multiplicative with `invFun f v` is the
identity. -/
private theorem sum_invFun {v : R} (hv : f 1 * v = 1) (n : ℕ) :
    ∑ π : Finpartition (univ : Finset (Fin n)), invFun f v #π.parts * ∏ B ∈ π.parts, f #B =
      if n = 1 then 1 else 0 := by
  have hbot : ({π : Finpartition (univ : Finset (Fin n)) | ¬#π.parts < n} : Finset _) = {⊥} := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_singleton, not_lt]
    refine ⟨fun h ↦ (Finpartition.eq_of_le_of_card_parts_le bot_le ?_).symm, fun h ↦ by simp [h]⟩
    simpa [Finpartition.card_bot] using h
  have hprod : ∏ B ∈ (⊥ : Finpartition (univ : Finset (Fin n))).parts, f #B = f 1 ^ n := by simp
  have hpow : (v * f 1) ^ n = 1 := by rw [mul_comm, hv, one_pow]
  rw [← sum_filter_add_sum_filter_not _ fun π ↦ #π.parts < n, hbot, sum_singleton,
    invFun_eq f v #(⊥ : Finpartition (univ : Finset (Fin n))).parts, Finpartition.card_bot,
    card_fin, hprod]
  linear_combination ((if n = 1 then 1 else 0) -
    ∑ π : Finpartition (univ : Finset (Fin n)) with #π.parts < n,
      invFun f v #π.parts * ∏ B ∈ π.parts, f #B) * hpow

/-- **Inverses** (Stanley, EC2, Proposition 5.1.12). A right inverse of a multiplicative sequence is
multiplicative. -/
theorem IsMultiplicative.of_mul_eq_one (hF : F.IsMultiplicative) (h : F * G = 1) :
    G.IsMultiplicative := by
  obtain ⟨f, hf⟩ := hF
  have hdiag : f 1 * G 1 ⊥ ⊥ = 1 := by
    have := (IncidenceAlgebra.mul_eq_one_iff.1 (congrFun h 1)).1 ⊥
    rwa [hf.apply_self, Finpartition.card_bot, card_fin, pow_one] at this
  obtain ⟨G', hG'⟩ := (existsUnique_isMultiplicativeWith (invFun f (G 1 ⊥ ⊥))).exists
  have hFG' : F * G' = 1 := (hf.mul_eq_one_iff hG').2 fun n _ ↦ sum_invFun hdiag n
  have hu : IsUnit F := hf.isUnit_iff.2 (IsUnit.of_mul_eq_one _ hdiag)
  exact hu.mul_left_cancel (h.trans hFG'.symm) ▸ hG'.isMultiplicative

/-- If `F * G = 1`, then `F` is multiplicative exactly when `G` is. -/
theorem isMultiplicative_iff_of_mul_eq_one (h : F * G = 1) :
    F.IsMultiplicative ↔ G.IsMultiplicative :=
  ⟨fun hF ↦ hF.of_mul_eq_one h, fun hG ↦ hG.of_mul_eq_one <|
    funext fun n ↦ mul_eq_one_symm (congrFun h n)⟩

/-- The Möbius functions of the partition lattices form a multiplicative sequence. -/
theorem isMultiplicative_mu :
    IsMultiplicative (fun _ ↦ IncidenceAlgebra.mu R : PartitionIncidence R) :=
  isMultiplicativeWith_zeta.isMultiplicative.of_mul_eq_one <|
    funext fun _ ↦ IncidenceAlgebra.zeta_mul_mu

/-- A multiplicative sequence is a unit among all sequences of incidence functions exactly when it
is a unit in the submonoid of multiplicative sequences. -/
@[simp]
theorem isUnit_coe_multiplicativeSubmonoid_iff {F : multiplicativeSubmonoid R} :
    IsUnit (F : PartitionIncidence R) ↔ IsUnit F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (multiplicativeSubmonoid R).subtype⟩
  obtain ⟨G, hFG, hGF⟩ := isUnit_iff_exists.1 h
  have hG : G.IsMultiplicative := (mem_multiplicativeSubmonoid.1 F.property).of_mul_eq_one hFG
  exact isUnit_iff_exists.2 ⟨⟨G, mem_multiplicativeSubmonoid.2 hG⟩, Subtype.ext hFG,
    Subtype.ext hGF⟩

end CommRing

end PartitionIncidence

end TauCeti
