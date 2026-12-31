/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Finsupp
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sets of multi-indices bounded coordinatewise

A finite set of multi-indices `m : σ →₀ ℕ` with `mᵢ ≤ rᵢ` for every `i` lies in the box
`Iic r`, so it has at most `∏ᵢ (rᵢ + 1)` elements. A sum over such a set of terms bounded by
`C ≥ 0` is therefore at most `∏ᵢ (rᵢ + 1) C`. This is how the monomials of a polynomial with
partial degrees `degreeOf i P ≤ r i` are counted.

In finitely many variables, a sum over the antidiagonal of `m`, the pairs `(a, b)` with
`a + b = m`, is a sum over the box `Iic m` of the corresponding functions `σ → ℕ`. This
translates Cauchy products of formal power series into multi-index sums over boxes.

A product of finite sums `∏_i ∑_{a ∈ t i} f i a` expands into a sum over the choices of one index
`a` for each `i`. Mathlib's `Finset.prod_sum` indexes the choices by dependent functions on the
finite index set. Here they are indexed by a box of finitely supported functions, which is the form
needed when the choices are exponent vectors, such as those of the divisors of an element of a
unique factorization monoid.

## Main results

* `Finsupp.card_le_prod_of_forall_le`: `#s ≤ ∏ᵢ (rᵢ + 1)`.
* `Finsupp.sum_le_prod_mul_of_forall_le`: `∑ m ∈ s, f m ≤ ∏ᵢ (rᵢ + 1) C` when `f ≤ C` on `s`.
* `Finsupp.sum_antidiagonal_eq_sum_Iic_coe`: a sum over the antidiagonal of `m` is the sum over
  `Iic ⇑m` of the corresponding pairs of functions.
* `Finsupp.boundedEquivPiFin`: in finitely many variables, the multi-indices `c` with `cᵢ < nᵢ`
  for every `i` correspond to the tuples in `∀ i, Fin (n i)`.
* `Finsupp.forall_lt_iff_mem_finsupp_range`: when `nᵢ = 1` outside a finite set `s`, the
  multi-indices `c` with `cᵢ < nᵢ` for every `i` are the members of a finite box over `s`.
* `Finset.prod_sum_eq_sum_finsupp`: the expansion of a product of sums over `Finset.finsupp`.
* `Finsupp.sum_Iic_prod`: `∑_{t ≤ s} ∏_i c i (t i) = ∏_i ∑_{a ≤ s i} c i a` when `c i 0 = 1`.
-/

public section

open Finset

namespace Finsupp

variable {σ : Type*} [Fintype σ]

/-- A finite set of multi-indices bounded coordinatewise by `r` has at most `∏ᵢ (rᵢ + 1)`
elements. -/
theorem card_le_prod_of_forall_le {s : Finset (σ →₀ ℕ)} {r : σ → ℕ}
    (h : ∀ m ∈ s, ∀ i, m i ≤ r i) : #s ≤ ∏ i, (r i + 1) := by
  classical
  calc #s ≤ #(Iic r) := card_le_card_of_injOn (⇑) (fun m hm ↦ mem_Iic.2 fun i ↦ h m hm i)
        DFunLike.coe_injective.injOn
    _ = ∏ i, (r i + 1) := by simp [Pi.card_Iic]

/-- A sum of terms bounded by `C ≥ 0` over a set of multi-indices bounded coordinatewise by `r`
is at most `∏ᵢ (rᵢ + 1) C`. -/
theorem sum_le_prod_mul_of_forall_le {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {s : Finset (σ →₀ ℕ)} {r : σ → ℕ} (hs : ∀ m ∈ s, ∀ i, m i ≤ r i)
    {f : (σ →₀ ℕ) → R} {C : R} (hf : ∀ m ∈ s, f m ≤ C) (hC : 0 ≤ C) :
    ∑ m ∈ s, f m ≤ (∏ i, ((r i : R) + 1)) * C := by
  refine (sum_le_card_nsmul s f C hf).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  simpa using Nat.mono_cast (α := R) (card_le_prod_of_forall_le hs)

/-- In finitely many variables, a sum over the antidiagonal of a multi-index `m` is the sum over
the box `Iic ⇑m` of functions `σ → ℕ`, the second index being `⇑m - b`. -/
theorem sum_antidiagonal_eq_sum_Iic_coe {M : Type*} [AddCommMonoid M] [DecidableEq σ]
    (F : (σ → ℕ) → (σ → ℕ) → M) (m : σ →₀ ℕ) :
    ∑ p ∈ antidiagonal m, F p.1 p.2 = ∑ b ∈ Iic (m : σ → ℕ), F b (m - b) := by
  refine sum_nbij' (·.1) (fun b ↦ (equivFunOnFinite.symm b, m - equivFunOnFinite.symm b)) ?_
    (fun b hb ↦ mem_antidiagonal.2 <| add_tsub_cancel_of_le fun i ↦ by simpa using mem_Iic.1 hb i)
    ?_ (fun b _ ↦ by simp) ?_
  -- The remaining goals concern a pair `(a, b)` in the antidiagonal, so `m = a + b`.
  all_goals
    rintro ⟨a, b⟩ h
    rw [mem_antidiagonal] at h
    subst h
  · simp
  · simp
  · rw [← coe_tsub, add_tsub_cancel_left]

end Finsupp

namespace Finsupp

variable {σ : Type*} [Finite σ]

/-- In finitely many variables, the multi-indices `c` with `cᵢ < nᵢ` for every `i` correspond to
the tuples in `∀ i, Fin (n i)`. -/
noncomputable def boundedEquivPiFin (n : σ → ℕ) :
    {c : σ →₀ ℕ // ∀ i, c i < n i} ≃ ∀ i, Fin (n i) :=
  (equivFunOnFinite.subtypeEquiv fun _ ↦ Iff.rfl).trans
    (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun _ ↦ Fin.equivSubtype.symm))

@[simp]
theorem boundedEquivPiFin_apply (n : σ → ℕ) (c : {c : σ →₀ ℕ // ∀ i, c i < n i}) (i : σ) :
    boundedEquivPiFin n c i = ⟨c.val i, c.property i⟩ := by
  rfl

@[simp]
theorem boundedEquivPiFin_symm_apply_coe (n : σ → ℕ) (x : ∀ i, Fin (n i)) (i : σ) :
    ((boundedEquivPiFin n).symm x : σ →₀ ℕ) i = x i := by
  rfl

end Finsupp

namespace Finsupp

/-- If `n i = 1` outside a finite set `s`, the multi-indices `c` with `c i < n i` for every `i` are
the members of a finite box over `s`. -/
theorem forall_lt_iff_mem_finsupp_range {σ : Type*} {n : σ → ℕ} {s : Finset σ}
    (hs : ∀ i ∉ s, n i = 1) (c : σ →₀ ℕ) :
    (∀ i, c i < n i) ↔ c ∈ s.finsupp fun i ↦ range (n i) := by
  simp only [mem_finsupp_iff, mem_range, subset_iff, mem_support_iff]
  grind

end Finsupp

section ProdSum

variable {ι α R : Type*} [CommSemiring R]

/-- A product over `i ∈ s` of sums over `t i` is the sum, over the finitely supported functions `g`
on `s` with `g i ∈ t i`, of the products over `s`. -/
theorem Finset.prod_sum_eq_sum_finsupp [Zero α] (s : Finset ι) (t : ι → Finset α)
    (f : ι → α → R) :
    ∏ i ∈ s, ∑ a ∈ t i, f i a = ∑ g ∈ s.finsupp t, ∏ i ∈ s, f i (g i) := by
  classical
  rw [prod_sum, Finset.finsupp, sum_map]
  refine sum_congr (by congr!) fun g _ ↦ ?_
  rw [← prod_attach s fun i ↦ f i _]
  exact prod_congr rfl fun i _ ↦ by simp [Finsupp.indicator_of_mem i.property]

/-- **Sums of products over the functions below `s`.** If `c i 0 = 1` for all `i`, the sum over the
finitely supported functions `t ≤ s` of the products `∏_i c i (t i)` is `∏_i ∑_{a ≤ s i} c i a`. -/
theorem Finsupp.sum_Iic_prod [AddCommMonoid α] [PartialOrder α] [IsBotZeroClass α]
    [OrderBot α] [LocallyFiniteOrder α] [DecidableEq ι] [DecidableEq α] (s : ι →₀ α)
    {c : ι → α → R} (hc : ∀ i, c i 0 = 1) :
    ∑ t ∈ Finset.Iic s, t.prod c = s.prod fun i a ↦ ∑ b ∈ Finset.Iic a, c i b := by
  have hbox : Finset.Iic s = s.support.finsupp fun i ↦ Finset.Iic (s i) := by
    rw [← Finset.Icc_bot, Finsupp.Icc_eq, bot_eq_zero, Finsupp.support_zero, Finset.empty_union]
    congr 1
    ext1 i
    rw [Finsupp.coe_rangeIcc, zero_apply, ← bot_eq_zero, Finset.Icc_bot]
  rw [Finsupp.prod, Finset.prod_sum_eq_sum_finsupp, hbox]
  exact Finset.sum_congr rfl fun t ht ↦
    Finsupp.prod_of_support_subset _ (Finset.mem_finsupp_iff.mp ht).1 _ fun i _ ↦ hc i

end ProdSum
