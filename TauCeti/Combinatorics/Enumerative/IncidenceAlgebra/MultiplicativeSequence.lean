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
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Units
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

If `F` is multiplicative with `f` and `G` with `g`, then the convolution `F * G` is multiplicative
with `n ↦ ∑_π g(#π) ∏_{B ∈ π} f(#B)`, where `π` runs over the set partitions of `Fin n`. This is the
combinatorial form of the composition of exponential generating functions, and it rests on the
interval decomposition `Finpartition.iccOrderIso`, along which the sum over `[σ, π]` that defines
`(F * G)_n(σ, π)` factors over the parts of `π`. So the multiplicative sequences form a monoid under
convolution. Over a commutative ring, the sequence multiplicative with `f` is invertible exactly
when `f(1)` is, and its inverse is again multiplicative; for example, the Möbius functions are
multiplicative.

## Main definitions

* `TauCeti.PartitionIncidence R`: the sequences of incidence functions on the lattices `Π_n`, with
  componentwise operations.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith`: `F` is multiplicative with the function `f`.
* `TauCeti.PartitionIncidence.IsMultiplicative`: `F` is multiplicative with some function.
* `TauCeti.PartitionIncidence.multiplicativeSubmonoid`: the monoid of multiplicative sequences.

## Main results

* `TauCeti.PartitionIncidence.existsUnique_isMultiplicativeWith`: for every `f` there is exactly
  one sequence that is multiplicative with `f`.
* `TauCeti.PartitionIncidence.IsMultiplicative.ext`: a multiplicative sequence is determined by its
  values at `(⊥, ⊤)` for `n ≠ 0`.
* `TauCeti.PartitionIncidence.isMultiplicativeWith_zeta` and
  `TauCeti.PartitionIncidence.isMultiplicativeWith_one`: the zeta functions are multiplicative with
  the constant `1`, and the identity is multiplicative with `n ↦ [n = 1]`.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith.mul`: the convolution of two multiplicative
  sequences is multiplicative, with an explicit function.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith.isUnit_iff`: a sequence that is multiplicative
  with `f` is a unit exactly when `f 1` is.
* `TauCeti.PartitionIncidence.IsMultiplicative.of_mul_eq_one`: a right inverse of a multiplicative
  sequence is multiplicative.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.1, Lemma 5.1.10 and
  Proposition 5.1.12.
* P. Doubilet, G.-C. Rota and R. Stanley, *On the foundations of combinatorial theory VI. The idea
  of generating function*, Section 5.2.
* The definitions and proofs are adapted from
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `PartitionIncidence`, `IsPartitionMultiplicativeWith`
  and `IsPartitionMultiplicative` in `EnumerativeCombinatorics/Definitions.lean`, and
  `IsPartitionMultiplicativeWith.apply_bot`, `IsPartitionMultiplicativeWith.apply_top`,
  `IsPartitionMultiplicativeWith.apply_bot_top`, `IsPartitionMultiplicativeWith.eq`,
  `multiplicativeOfFun`, `isPartitionMultiplicativeWith_zeta`, `isPartitionMultiplicativeWith_one`,
  `mul_apply_bot_top_eq_sum`, `apply_mul_apply_eq_prod_blockWeight`,
  `isPartitionMultiplicativeWith_mul`, `multiplicativeInvFun`, `sum_eq_apply_bot_add` and
  `isPartitionMultiplicative_inv` in
  `EnumerativeCombinatorics/ExponentialFormula/MultiplicativeFunction.lean`.
-/

public section

open Finset
open scoped Ring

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

/-- For `σ ≤ π`, the interval decomposition `T ↦ (T_B)_{B ∈ π}` of `[σ, π]` splits the summand
`F_n(σ, T) G_n(T, π)` of a convolution into factors, one for each part `B` of `π`, that depend only
on the sizes of the parts of `T_B`. -/
private theorem IsMultiplicativeWith.apply_mul_apply_eq_prod (hF : F.IsMultiplicativeWith f)
    (hG : G.IsMultiplicativeWith g) {n : ℕ} {σ π : Finpartition (univ : Finset (Fin n))}
    (h : σ ≤ π) (T : Set.Icc σ π) :
    F n σ T * G n T π =
      ∏ B : π.parts, g #(Finpartition.iccOrderIso h T B).parts *
        ∏ u ∈ (Finpartition.iccOrderIso h T B).parts, f #u := by
  rw [hF.apply_of_le T.property.1, hG.apply_of_le T.property.2,
    ← Finpartition.prod_prod_filter_le T.property.2, mul_comm, ← prod_mul_distrib,
    ← prod_coe_sort π.parts]
  refine prod_congr rfl fun B _ ↦ ?_
  rw [Finpartition.card_parts_iccOrderIso_apply,
    Finpartition.prod_parts_iccOrderIso_apply h T B fun u ↦ f #u]

/-- **Convolution of multiplicative sequences.** If `F` is multiplicative with `f` and `G` with `g`,
then `F * G` is multiplicative with `n ↦ ∑_π g(#π) ∏_{B ∈ π} f(#B)`, where `π` runs over the set
partitions of `Fin n`. -/
theorem IsMultiplicativeWith.mul (hF : F.IsMultiplicativeWith f) (hG : G.IsMultiplicativeWith g) :
    (F * G).IsMultiplicativeWith fun n ↦
      ∑ π : Finpartition (univ : Finset (Fin n)), g #π.parts * ∏ B ∈ π.parts, f #B where
  apply_of_le n σ π h := by
    -- the weight of a partition, as a function of the multiset of its part sizes
    let w (m : Multiset ℕ) : R := g m.card * (m.map f).prod
    have hw {β : Type} [DecidableEq β] {s : Finset β} (ρ : Finpartition s) :
        g #ρ.parts * ∏ u ∈ ρ.parts, f #u = w (ρ.parts.val.map card) := by
      simp only [w, Multiset.card_map, Multiset.map_map, Function.comp_def, prod_map_val, card_val]
    calc (F * G) n σ π
        = ∑ T : Set.Icc σ π, F n σ T * G n T π := by
          rw [Pi.mul_apply, IncidenceAlgebra.mul_apply]
          exact sum_subtype _ (fun _ ↦ by rw [Finset.mem_Icc, Set.mem_Icc]) _
      _ = ∑ T : Set.Icc σ π, ∏ B : π.parts,
            w ((Finpartition.iccOrderIso h T B).parts.val.map card) :=
          sum_congr rfl fun T _ ↦ by simp only [hF.apply_mul_apply_eq_prod hG h, hw]
      _ = ∏ B : π.parts, ∑ ρ : Finpartition {C ∈ σ.parts | C ≤ B.val},
            w (ρ.parts.val.map card) := by
          rw [Fintype.prod_sum]
          exact (Finpartition.iccOrderIso h).toEquiv.sum_comp
            fun S ↦ ∏ B, w ((S B).parts.val.map card)
      _ = ∏ B ∈ π.parts, ∑ ρ : Finpartition (univ : Finset (Fin #{C ∈ σ.parts | C ⊆ B})),
            g #ρ.parts * ∏ u ∈ ρ.parts, f #u := by
          rw [← prod_coe_sort π.parts]
          simp only [hw]
          exact prod_congr rfl fun B _ ↦ sum_finpartition_eq_of_card_eq (card_fin _).symm w

/-- For `n ≠ 0`, the value at `(⊥, ⊤)` of the convolution of two multiplicative sequences, as a sum
over all set partitions of `Fin n`. -/
theorem IsMultiplicativeWith.mul_apply_bot_top_eq_sum {n : ℕ} (hF : F.IsMultiplicativeWith f)
    (hG : G.IsMultiplicativeWith g) (hn : n ≠ 0) :
    (F * G) n ⊥ ⊤ =
      ∑ π : Finpartition (univ : Finset (Fin n)), g #π.parts * ∏ B ∈ π.parts, f #B :=
  (hF.mul hG).apply_bot_top hn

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
  (hF.isMultiplicativeWith.mul hG.isMultiplicativeWith).isMultiplicative

variable (R) in
/-- The multiplicative sequences, as a submonoid of all sequences of incidence functions under
convolution. -/
def multiplicativeSubmonoid : Submonoid (PartitionIncidence R) where
  carrier := {F | F.IsMultiplicative}
  mul_mem' := IsMultiplicative.mul
  one_mem' := isMultiplicativeWith_one.isMultiplicative

/-- The elements of `multiplicativeSubmonoid R` are the multiplicative sequences. -/
@[simp]
theorem mem_multiplicativeSubmonoid : F ∈ multiplicativeSubmonoid R ↔ F.IsMultiplicative :=
  Iff.rfl

end CommSemiring

section CommRing

variable [CommRing R] {F G : PartitionIncidence R} {f : ℕ → R}

/-- A sequence that is multiplicative with `f` is a unit exactly when `f 1` is a unit. -/
theorem IsMultiplicativeWith.isUnit_iff (hF : F.IsMultiplicativeWith f) :
    IsUnit F ↔ IsUnit (f 1) := by
  simp only [Pi.isUnit_iff, IncidenceAlgebra.isUnit_iff_forall_isUnit_apply_self, hF.apply_self]
  exact ⟨fun h ↦ by simpa using h 1 ⊥, fun h _ π ↦ h.pow _⟩

/-- The function `g` with `∑_π g(#π) ∏_{B ∈ π} f(#B) = [n = 1]` for all `n`, when `f 1` is a unit.
The term at `π = ⊥` is `g(n) f(1) ^ n`, and every other `π` has fewer than `n` parts, so this is a
recursion for `g`. -/
private noncomputable def invFun (f : ℕ → R) (n : ℕ) : R :=
  ((if n = 1 then 1 else 0) - ∑ π ∈ ((univ : Finset (Finpartition (univ : Finset (Fin n)))).erase
    ⊥).attach,
      have : #π.val.parts < n := lt_of_not_ge fun h ↦ ne_of_mem_erase π.property
        (Finpartition.eq_of_le_of_card_parts_le bot_le (by simpa using h)).symm
      invFun f #π.val.parts * ∏ B ∈ π.val.parts, f #B) * (f 1)⁻¹ʳ ^ n
termination_by n

private theorem invFun_mul_pow (hf : IsUnit (f 1)) (n : ℕ) :
    invFun f n * f 1 ^ n = (if n = 1 then 1 else 0) -
      ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin n)))).erase ⊥,
        invFun f #π.parts * ∏ B ∈ π.parts, f #B := by
  rw [invFun, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hf, one_pow, mul_one,
    ← sum_attach (univ.erase _)]

private theorem sum_invFun (hf : IsUnit (f 1)) (n : ℕ) :
    ∑ π : Finpartition (univ : Finset (Fin n)), invFun f #π.parts * ∏ B ∈ π.parts, f #B =
      if n = 1 then 1 else 0 := by
  have hbot : invFun f #(⊥ : Finpartition (univ : Finset (Fin n))).parts *
      ∏ B ∈ (⊥ : Finpartition (univ : Finset (Fin n))).parts, f #B = invFun f n * f 1 ^ n := by
    simp [Finpartition.parts_bot]
  rw [← add_sum_erase _ _ (mem_univ ⊥), hbot, invFun_mul_pow hf, sub_add_cancel]

/-- **Inverses of multiplicative sequences.** A right inverse of a multiplicative sequence is
multiplicative. -/
theorem IsMultiplicative.of_mul_eq_one (hF : F.IsMultiplicative) (hFG : F * G = 1) :
    G.IsMultiplicative := by
  obtain ⟨f, hf⟩ := hF
  have hf1 : IsUnit (f 1) := by
    have h := (IncidenceAlgebra.mul_eq_one_iff.1 (congrFun hFG 1)).1 ⊥
    rw [hf.apply_self, Finpartition.card_bot, card_fin, pow_one] at h
    exact .of_mul_eq_one _ h
  obtain ⟨G', hG', -⟩ := existsUnique_isMultiplicativeWith (invFun f)
  have hFG' : F * G' = 1 := (hf.mul_eq_one_iff hG').2 fun n _ ↦ sum_invFun hf1 n
  rw [(hf.isUnit_iff.2 hf1).mul_left_cancel (hFG.trans hFG'.symm)]
  exact hG'.isMultiplicative

/-- If `F * G = 1`, then `F` is multiplicative exactly when `G` is. -/
theorem isMultiplicative_iff_of_mul_eq_one (hFG : F * G = 1) :
    F.IsMultiplicative ↔ G.IsMultiplicative :=
  ⟨fun hF ↦ hF.of_mul_eq_one hFG, fun hG ↦ hG.of_mul_eq_one <|
    funext fun n ↦ mul_eq_one_symm (congrFun hFG n)⟩

/-- The sequence of Möbius functions of the partition lattices is multiplicative. -/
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
