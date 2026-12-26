/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.RelSeries
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.StrictChain
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.ZetaPolynomial
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.GroupWithZero.List

/-!
# Counting chains with prescribed steps in the incidence algebra

Let `P` be a locally finite partial order and `r` a relation on `P` contained in the strict order.
The *indicator* of `r` is the incidence function `κ` with `κ(a, b) = 1` if `r a b`, and
`κ(a, b) = 0` otherwise. Its powers, and the inverse of `1 - κ`, count the chains of `P` with all
steps in `r`:

* `κᵏ(a, b)` is the number of sequences `a = x₀, x₁, …, xₖ = b` with `r xᵢ xᵢ₊₁` for every `i`;
* over a ring, `1 - κ` is a unit, and `(1 - κ)⁻¹(a, b)` is the number of such sequences of all
  lengths `k`, that is, of the `RelSeries` of `r` from `a` to `b`.

The indicator of the strict order is `ζ - 1`, whose powers count all chains from `a` to `b` by their
length (`IncidenceAlgebra.zeta_sub_one_pow_apply`). The indicator of the covering relation is
`λ - 1`, for Mathlib's function `IncidenceAlgebra.lambda`.

## Main definitions

* `IncidenceAlgebra.indicator R r hr`: the indicator of the relation `r`, with values in `R`.

## Main results

* `IncidenceAlgebra.indicator_pow_apply`: the count of sequences with `k` steps.
  `IncidenceAlgebra.indicator_pow_apply_eq_card_filter_strictChains` is the same count in terms of
  the finite sets `TauCeti.strictChains`.
* `IncidenceAlgebra.isUnit_one_sub_indicator`: over a ring, `1 - κ` is a unit.
* `IncidenceAlgebra.inverse_one_sub_indicator_apply`: the count of sequences of all lengths, as a
  sum over the number of steps, and
  `IncidenceAlgebra.inverse_one_sub_indicator_apply_eq_natCard_relSeries`, as a number of series.
* `IncidenceAlgebra.indicator_lt`, `IncidenceAlgebra.indicator_covBy`: the indicators of the strict
  order and of the covering relation.
* `TauCeti.numChains_eq_card_strictChains`: counting the chains of length `k` from `a` to `b` as
  sets (`TauCeti.numChains`) or as lists (`TauCeti.strictChains`) gives the same number.
* `TauCeti.numChains_eq_natCard_strictMono`: the same number counts the strictly increasing maps
  `Fin (k + 1) → P` from `a` to `b`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., §3.6.
-/

public section

open Finset TauCeti
open scoped Ring

variable {P : Type*}

namespace IncidenceAlgebra

section Def

variable (R : Type*) [Zero R] [One R] [Preorder P]

/-- The indicator of a relation `r` contained in the strict order, as an incidence function: its
value at `(a, b)` is `1` if `r a b`, and `0` otherwise. -/
def indicator (r : P → P → Prop) [DecidableRel r] (hr : ∀ a b, r a b → a < b) :
    IncidenceAlgebra R P :=
  ⟨fun a b => if r a b then 1 else 0, fun a b hab => ite_eq_right fun h => hab (hr a b h).le⟩

variable {r : P → P → Prop} [DecidableRel r] (hr : ∀ a b, r a b → a < b)

/-- The value of the indicator of `r` at `(a, b)`. -/
@[simp]
theorem indicator_apply (a b : P) : indicator R r hr a b = if r a b then 1 else 0 := (rfl)

/-- The indicator of a relation contained in the strict order has zero diagonal. -/
@[simp 1100]
theorem indicator_apply_self (a : P) : indicator R r hr a a = 0 := by
  rw [indicator_apply, ite_eq_right fun h => (hr a a h).ne rfl]

end Def

section OrderRelations

variable (R : Type*) [AddGroup R] [One R] [PartialOrder P] [DecidableEq P]

/-- The indicator of the strict order is `ζ - 1`. -/
theorem indicator_lt [DecidableLE P] [DecidableLT P] :
    indicator R (· < · : P → P → Prop) (fun _ _ => id) = zeta R - 1 := by
  ext a b hab
  obtain rfl | hlt := hab.eq_or_lt
  · simp
  · simp [sub_apply, hab, hlt, hlt.ne]

/-- The indicator of the covering relation is `λ - 1`, where `λ(a, b) = 1` if `a = b` or `a ⋖ b`,
and `λ(a, b) = 0` otherwise. -/
theorem indicator_covBy [DecidableRel (α := P) (· ⋖ ·)] [DecidableRel (α := P) (· ⩿ ·)] :
    indicator R (· ⋖ · : P → P → Prop) (fun _ _ => CovBy.lt) = lambda R - 1 := by
  ext a b hab
  obtain rfl | hlt := hab.eq_or_lt
  · simp [sub_apply]
  · simp [sub_apply, wcovBy_iff_covBy_or_eq, hlt.ne]

end OrderRelations

section Count

variable {R : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
  {r : P → P → Prop} [DecidableRel r] (hr : ∀ a b, r a b → a < b)

/-- The `k`th power of the indicator of `r` counts the strict chains with `k` steps from `a` to `b`,
as lists, with all steps in `r`. -/
theorem indicator_pow_apply_eq_card_filter_strictChains [Semiring R] (k : ℕ) (a b : P) :
    (indicator R r hr ^ k) a b = #{l ∈ strictChains a b k | l.IsChain r} := by
  rw [pow_apply_eq_sum_strictChains _ (indicator_apply_self R hr), natCast_card_filter]
  refine sum_congr rfl fun l hl => ?_
  rw [prod_zipWith_congr_of_mem_strictChains (fun x y _ => indicator_apply R hr x y) hl,
    List.prod_zipWith_boole_tail]

/-- **Chains with prescribed steps**: the `k`th power of the indicator of `r` counts the sequences
`a = x₀, x₁, …, xₖ = b` with `r xᵢ xᵢ₊₁` for every `i`. -/
theorem indicator_pow_apply [Semiring R] (k : ℕ) (a b : P) :
    (indicator R r hr ^ k) a b = Nat.card {x : Fin (k + 1) → P //
      x 0 = a ∧ x (Fin.last k) = b ∧ ∀ i : Fin k, r (x i.castSucc) (x i.succ)} := by
  rw [indicator_pow_apply_eq_card_filter_strictChains, card_filter_strictChains_eq_natCard hr]

section Ring

variable [Ring R]

/-- Over a ring, `1 - κ` is a unit for the indicator `κ` of a relation contained in the strict
order. -/
theorem isUnit_one_sub_indicator : IsUnit (1 - indicator R r hr) :=
  isUnit_one_sub _ (indicator_apply_self R hr)

/-- For the indicator `κ` of `r`, the value at `(a, b)` of the inverse of `1 - κ` is the sum over
`k < N` of the numbers of sequences `a = x₀, x₁, …, xₖ = b` with `r xᵢ xᵢ₊₁` for every `i`, for any
`N ≥ #[a, b]`. -/
theorem inverse_one_sub_indicator_apply {a b : P} {N : ℕ} (hN : #(Icc a b) ≤ N) :
    (1 - indicator R r hr)⁻¹ʳ a b = ∑ k ∈ range N, (Nat.card {x : Fin (k + 1) → P //
      x 0 = a ∧ x (Fin.last k) = b ∧ ∀ i : Fin k, r (x i.castSucc) (x i.succ)} : R) := by
  rw [inverse_one_sub_apply _ (indicator_apply_self R hr) hN]
  exact sum_congr rfl fun k _ => indicator_pow_apply hr k a b

/-- For the indicator `κ` of `r`, the value at `(a, b)` of the inverse of `1 - κ` is the number of
series `a = x₀, x₁, …, xₖ = b` with `r xᵢ xᵢ₊₁` for every `i`, of all lengths `k`. -/
theorem inverse_one_sub_indicator_apply_eq_natCard_relSeries (a b : P) :
    (1 - indicator R r hr)⁻¹ʳ a b =
      Nat.card ({p : RelSeries {(x, y) : P × P | r x y} | p.head = a ∧ p.last = b} : Set _) := by
  let T (k : ℕ) := {x : Fin (k + 1) → P //
    x 0 = a ∧ x (Fin.last k) = b ∧ ∀ i : Fin k, r (x i.castSucc) (x i.succ)}
  have hmono {k : ℕ} (x : T k) : StrictMono x.val :=
    Fin.strictMono_iff_lt_succ.2 fun i => hr _ _ (x.property.2.2 i)
  -- the sequences with `k` steps are among the finitely many multichains from `a` to `b`
  have hfin (k : ℕ) : Finite (T k) :=
    Finite.of_injective (fun x => (⟨x.val, (hmono x).monotone, x.property.1, x.property.2.1⟩ :
      {t : Fin (k + 1) → P // Monotone t ∧ t 0 = a ∧ t (Fin.last k) = b})) fun _ _ hxy =>
        Subtype.ext (congrArg Subtype.val hxy :)
  -- their entries are distinct and lie in `[a, b]`, so they have fewer than `#[a, b]` steps
  have hlt {k : ℕ} (x : T k) : k < #(Icc a b) := by
    simpa using card_le_card_of_injOn (s := univ) (t := Icc a b) x.val (fun i _ => mem_coe.2 <|
      mem_Icc.2 ⟨x.property.1.ge.trans ((hmono x).monotone (Fin.zero_le i)),
        ((hmono x).monotone (Fin.le_last i)).trans x.property.2.1.le⟩) (hmono x).injective.injOn
  rw [inverse_one_sub_indicator_apply hr le_rfl, ← Nat.cast_sum, Finset.sum_range,
    ← Nat.card_sigma]
  refine congrArg _ <| Nat.card_congr
    { toFun x := ⟨⟨x.1, x.2.val, x.2.property.2.2⟩, x.2.property.1, x.2.property.2.1⟩
      invFun p := ⟨⟨p.val.length, hlt ⟨p.val.toFun, p.property.1, p.property.2, p.val.step⟩⟩,
        p.val.toFun, p.property.1, p.property.2, p.val.step⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end Ring

end Count

end IncidenceAlgebra

namespace TauCeti

/-- The number `TauCeti.numChains k a b` of chains of length `k` from `a` to `b`, counted as sets,
is the number of elements of `TauCeti.strictChains a b k`, where they are lists. -/
theorem numChains_eq_card_strictChains [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] (k : ℕ) (a b : P) : numChains k a b = #(strictChains a b k) := by
  classical
  have h := IncidenceAlgebra.zeta_sub_one_pow_apply (R := ℤ) k a b
  rw [← IncidenceAlgebra.indicator_lt,
    IncidenceAlgebra.indicator_pow_apply_eq_card_filter_strictChains,
    filter_true_of_mem fun l hl => (mem_strictChains.1 hl).2.2.2] at h
  exact_mod_cast h.symm

/-- The number `TauCeti.numChains k a b` of chains of length `k` from `a` to `b` is the number of
strictly increasing maps `t : Fin (k + 1) → P` with `t 0 = a` and `t k = b`. The weakly increasing
ones are counted by `TauCeti.numMultichains`. -/
theorem numChains_eq_natCard_strictMono [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] (k : ℕ) (a b : P) : numChains k a b =
      Nat.card {t : Fin (k + 1) → P // StrictMono t ∧ t 0 = a ∧ t (Fin.last k) = b} := by
  classical
  have h := IncidenceAlgebra.zeta_sub_one_pow_apply (R := ℤ) k a b
  rw [← IncidenceAlgebra.indicator_lt, IncidenceAlgebra.indicator_pow_apply, Nat.cast_inj] at h
  rw [← h]
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun t => by
    rw [Fin.strictMono_iff_lt_succ]
    exact and_rotate.symm

end TauCeti
