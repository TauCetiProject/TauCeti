/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DrinfeldModules.PowerSum
import TauCeti.FieldTheory.RatFunc.Valuation

/-!
# Multiple power sums of Thakur and Carlitz type

Let `F` be a finite field, `A = F[θ]` and `K = F(θ)`. For an array `(ε; s)` of depth `r`, made
of exponents `s = (s₁, …, s_r)` and characters `ε = (ε₁, …, ε_r)`, and an integer `d`, the two
multiple power sums are

* `S_d(ε; s) = ∑ ε₁ ^ deg a₁ ⋯ ε_r ^ deg a_r / (a₁ ^ s₁ ⋯ a_r ^ s_r)`, over monic `a₁, …, a_r` in
  `A` with `d = deg a₁ > ⋯ > deg a_r ≥ 0`;
* `Si_d(ε; s) = ∑ ε₁ ^ d₁ ⋯ ε_r ^ d_r / (ℓ_{d₁} ^ s₁ ⋯ ℓ_{d_r} ^ s_r)`, over integers
  `d = d₁ > ⋯ > d_r ≥ 0`, where `ℓ_n` is the Carlitz product `TauCeti.carlitzDenominator`,

together with their truncations `S_{<d}` and `Si_{<d}`, summed over tuples whose largest degree
is below `d`. Summing `S_d(s)` over all `d ≥ 0` gives Thakur's multiple zeta value `ζ_A(s)`, and
summing `Si_d(s)` gives the Carlitz multiple polylogarithm value `Li(s)`; these finite sums are
the terms of both series and the objects on which their product formulas are proved.

The sums are indexed by the finite sets `TauCeti.DrinfeldModules.degreeTuples r d` and
`TauCeti.DrinfeldModules.degreeTuplesLT r d` of strictly decreasing degree tuples, with largest
entry `d`, respectively with every entry below `d`. With these conventions the empty array has
`S_d(∅) = Si_d(∅) = 1` for `d = 0` and `0` otherwise, while `S_{<d}(∅) = Si_{<d}(∅) = 1` for every
integer `d`. The definition of `S_d` groups the monic tuples by their degrees, and
`TauCeti.DrinfeldModules.multiplePowerSum_eq_sum_monicTuples` recovers the sum over monic tuples.

Both realisations are instances of `TauCeti.DrinfeldModules.degreeTupleSum f d`, the sum of
`f₁(n₁) ⋯ f_r(n_r)` over degree tuples for arbitrary factors `f_i`, and their structural lemmas
are proved once at that generality.

## Main statements

* `TauCeti.DrinfeldModules.multiplePowerSum_cons`: the factorisation
  `S_d(ε; s) = S_d(ε₁; s₁) S_{<d}(ε₋; s₋)` by the first summation variable, and
  `TauCeti.DrinfeldModules.polylogPowerSum_cons` for `Si`.
* `TauCeti.DrinfeldModules.multiplePowerSumLT_eq_sum` and
  `TauCeti.DrinfeldModules.polylogPowerSumLT_eq_sum`: `S_{<d} = ∑_{0 ≤ j < d} S_j` for nonempty
  arrays, and likewise for `Si`.
* `TauCeti.DrinfeldModules.multiplePowerSum_eq_zero_of_lt` and
  `TauCeti.DrinfeldModules.polylogPowerSum_eq_zero_of_lt`: the sums vanish for `d < r - 1`.
* `TauCeti.DrinfeldModules.multiplePowerSum_fin_one` and
  `TauCeti.DrinfeldModules.polylogPowerSum_fin_one`: in depth one and degree `d ≥ 0`,
  `S_d(ε; s) = ε ^ d S_d(s)` and `Si_d(ε; s) = ε ^ d ℓ_d⁻ˢ`.
* `TauCeti.DrinfeldModules.multiplePowerSum_eq_polylogPowerSum`: by Carlitz's identity, the two
  sums agree when every exponent lies between `1` and `q`.
* `TauCeti.DrinfeldModules.inftyValuation_multiplePowerSum_le` and
  `TauCeti.DrinfeldModules.inftyValuation_multiplePowerSumLT_le_one`: at infinity,
  `|S_d(ε; s)|∞ ≤ q ^ (-s₁ d)` for nonempty arrays and `|S_{<d}(ε; s)|∞ ≤ 1`.
* `TauCeti.DrinfeldModules.inftyValuation_multiplePowerSum_le_exp_neg`: `|S_d(ε; s)|∞ ≤ q ^ (-d)`
  for every array and every `d ≥ 0`, including `s₁ = 0` and the empty array. This bound makes the
  zeta series `∑_d S_d(ε; s)` converge in the completion at infinity.

## References

* T. Ngo Dac, *On Zagier–Hoffman's conjectures in positive characteristic*, Ann. of Math. 194
  (2021), §2.1.
* B.-H. Im, H. Kim, K. N. Le, T. Ngo Dac, L. H. Pham, *Zagier–Hoffman's conjectures in positive
  characteristic*, arXiv:2205.07165, §§1.1.3–1.1.4.
* C.-Y. Chang, Y.-T. Chen, Y. Mishiba, *On Thakur's basis conjecture for multiple zeta values
  in positive characteristic*, Forum Math. Pi 11 (2023), e26, Definition 2.2.2.
-/

public section

noncomputable section

namespace TauCeti.DrinfeldModules

open _root_.Polynomial Finset
open TauCeti.Polynomial

/-! ### Strictly decreasing degree tuples -/

section DegreeTuples

variable {r : ℕ} {d : ℤ} {n : Fin r → ℕ}

variable (r d) in
/-- The strictly decreasing tuples `n₁ > ⋯ > n_r ≥ 0` of natural numbers all of whose entries
are less than `d`. The empty tuple belongs to it for every integer `d`. -/
def degreeTuplesLT : Finset (Fin r → ℕ) :=
  {n ∈ Fintype.piFinset fun _ ↦ range d.toNat | StrictAnti n}

variable (r d) in
/-- The strictly decreasing tuples `d = n₁ > ⋯ > n_r ≥ 0` of natural numbers whose largest
entry is `d`. The empty tuple, whose largest entry counts as zero, belongs to it exactly when
`d = 0`. -/
def degreeTuples : Finset (Fin r → ℕ) :=
  {n ∈ degreeTuplesLT r (d + 1) | ((univ.sup n : ℕ) : ℤ) = d}

@[simp]
theorem mem_degreeTuplesLT : n ∈ degreeTuplesLT r d ↔ StrictAnti n ∧ ∀ i, (n i : ℤ) < d := by
  simp only [degreeTuplesLT, mem_filter, Fintype.mem_piFinset, mem_range]
  refine ⟨fun ⟨h, hn⟩ ↦ ⟨hn, fun i ↦ ?_⟩, fun ⟨hn, h⟩ ↦ ⟨fun i ↦ ?_, hn⟩⟩
  · have := h i
    omega
  · have := h i
    omega

@[simp]
theorem mem_degreeTuples : n ∈ degreeTuples r d ↔ StrictAnti n ∧ ((univ.sup n : ℕ) : ℤ) = d := by
  simp only [degreeTuples, mem_filter, mem_degreeTuplesLT]
  refine ⟨fun ⟨⟨hn, _⟩, h⟩ ↦ ⟨hn, h⟩, fun ⟨hn, h⟩ ↦ ⟨⟨hn, fun i ↦ ?_⟩, h⟩⟩
  have : n i ≤ univ.sup n := le_sup (mem_univ i)
  omega

/-- A nonempty strictly decreasing tuple has largest entry `d` exactly when its first entry is
`d`. -/
theorem mem_degreeTuples_succ {n : Fin (r + 1) → ℕ} :
    n ∈ degreeTuples (r + 1) d ↔ StrictAnti n ∧ (n 0 : ℤ) = d := by
  rw [mem_degreeTuples]
  refine and_congr_right fun hn ↦ ?_
  rw [le_antisymm (Finset.sup_le fun i _ ↦ hn.antitone (Fin.zero_le i)) (le_sup (mem_univ 0))]

theorem degreeTuples_subset_degreeTuplesLT : degreeTuples r d ⊆ degreeTuplesLT r (d + 1) :=
  filter_subset _ _

@[simp]
theorem degreeTuplesLT_zero (d : ℤ) : degreeTuplesLT 0 d = {![]} := by
  ext n
  simp [Subsingleton.elim n ![], Subsingleton.strictAnti]

@[simp]
theorem degreeTuples_zero (d : ℤ) : degreeTuples 0 d = if d = 0 then {![]} else ∅ := by
  ext n
  rw [Subsingleton.elim n ![]]
  split_ifs with h <;> simp [h, Subsingleton.strictAnti, eq_comm]

/-- A strictly decreasing tuple of `r + 1` natural numbers below `d` exists only if
`r + 1 ≤ d`. -/
theorem degreeTuplesLT_succ_eq_empty_of_le (h : d ≤ r) : degreeTuplesLT (r + 1) d = ∅ := by
  refine eq_empty_of_forall_notMem fun n hn ↦ ?_
  obtain ⟨hn, hlt⟩ := mem_degreeTuplesLT.mp hn
  have := card_le_card_of_injOn n (s := univ) (t := range d.toNat)
    (fun i _ ↦ mem_range.mpr (by have := hlt i; omega)) hn.injective.injOn
  simp only [card_univ, Fintype.card_fin, card_range] at this
  omega

/-- A strictly decreasing tuple of `r` natural numbers with largest entry `d` exists only if
`r ≤ d + 1`. -/
theorem degreeTuples_eq_empty_of_lt (h : d + 1 < r) : degreeTuples r d = ∅ := by
  rcases r with _ | r
  · have : d ≠ 0 := by push_cast at h; omega
    simp [this]
  · exact subset_empty.mp (degreeTuplesLT_succ_eq_empty_of_le (d := d + 1) (r := r)
      (by push_cast at h; omega) ▸ degreeTuples_subset_degreeTuplesLT)

/-- No tuple of natural numbers has negative largest entry. -/
theorem degreeTuples_eq_empty_of_neg (hd : d < 0) : degreeTuples r d = ∅ := by
  rcases r with _ | r
  · simp [hd.ne]
  · exact degreeTuples_eq_empty_of_lt (by omega)

/-- Summing over the nonempty tuples with largest entry `m` is summing over their tails, the
tuples with every entry below `m`. -/
theorem sum_degreeTuples_succ {M : Type*} [AddCommMonoid M] (f : (Fin (r + 1) → ℕ) → M)
    (m : ℕ) :
    ∑ n ∈ degreeTuples (r + 1) m, f n =
      ∑ t ∈ degreeTuplesLT r m, f (Fin.cons (α := fun _ ↦ ℕ) m t) := by
  -- `Fin.strictMono_cons` for the reversed order
  have hcons {t : Fin r → ℕ} :
      StrictAnti (Fin.cons m t : Fin (r + 1) → ℕ) ↔ (∀ i, t i < m) ∧ StrictAnti t :=
    Fin.liftFun_cons (· > ·)
  have hhead {n : Fin (r + 1) → ℕ} (hn : n ∈ degreeTuples (r + 1) m) :
      Fin.cons (α := fun _ ↦ ℕ) m (Fin.tail n) = n := by
    rw [mem_degreeTuples_succ] at hn
    rw [← Nat.cast_inj.mp hn.2]
    exact Fin.cons_self_tail n
  refine sum_nbij' Fin.tail (Fin.cons (α := fun _ ↦ ℕ) m) (fun n hn ↦ ?_) (fun t ht ↦ ?_)
    (fun n hn ↦ hhead hn) (fun _ _ ↦ Fin.tail_cons _ _) (fun n hn ↦ by rw [hhead hn])
  · rw [mem_degreeTuplesLT]
    rw [← hhead hn, mem_degreeTuples_succ, hcons] at hn
    exact ⟨hn.1.2, fun i ↦ by exact_mod_cast hn.1.1 i⟩
  · rw [mem_degreeTuplesLT] at ht
    rw [mem_degreeTuples_succ, hcons]
    exact ⟨⟨fun i ↦ by exact_mod_cast ht.2 i, ht.1⟩, by simp⟩

/-- Summing over the nonempty tuples below `d` is summing, for each `0 ≤ j < d`, over the tuples
with largest entry `j`. -/
theorem sum_degreeTuplesLT_succ {M : Type*} [AddCommMonoid M] (f : (Fin (r + 1) → ℕ) → M)
    (d : ℤ) :
    ∑ n ∈ degreeTuplesLT (r + 1) d, f n =
      ∑ j ∈ range d.toNat, ∑ n ∈ degreeTuples (r + 1) j, f n := by
  rw [← sum_fiberwise_of_maps_to (g := fun n ↦ n 0) (t := range d.toNat)]
  · refine sum_congr rfl fun j hj ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [mem_filter, mem_degreeTuplesLT, mem_degreeTuples_succ, mem_range] at hj ⊢
    refine ⟨fun ⟨⟨hn, _⟩, h⟩ ↦ ⟨hn, by simp [h]⟩, fun ⟨hn, h⟩ ↦ ⟨⟨hn, fun i ↦ ?_⟩, ?_⟩⟩
    · have := hn.antitone (Fin.zero_le i)
      omega
    · exact_mod_cast h
  · intro n hn
    have := (mem_degreeTuplesLT.mp hn).2 0
    simp only [mem_range]
    omega

/-- Raising the bound from `d` to `d + 1` adds the nonempty tuples with largest entry `d`. -/
theorem sum_degreeTuplesLT_succ_add_one {M : Type*} [AddCommMonoid M]
    (f : (Fin (r + 1) → ℕ) → M) (d : ℤ) :
    ∑ n ∈ degreeTuplesLT (r + 1) (d + 1), f n =
      ∑ n ∈ degreeTuplesLT (r + 1) d, f n + ∑ n ∈ degreeTuples (r + 1) d, f n := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [degreeTuples_eq_empty_of_neg hd, degreeTuplesLT_succ_eq_empty_of_le (by omega),
      degreeTuplesLT_succ_eq_empty_of_le (by omega), sum_empty, add_zero]
  · lift d to ℕ using hd
    rw [sum_degreeTuplesLT_succ, sum_degreeTuplesLT_succ, ← Nat.cast_add_one, Int.toNat_natCast,
      Int.toNat_natCast, sum_range_succ]

end DegreeTuples

/-! ### Sums over degree tuples

Both realisations below are sums over degree tuples of products `∏ i, f i (n i)`, and differ only
in the factor `f`. -/

section DegreeTupleSum

variable {M : Type*} [CommSemiring M] {r : ℕ}

/-- The sum of `f₁(n₁) ⋯ f_r(n_r)` over the strictly decreasing tuples `d = n₁ > ⋯ > n_r ≥ 0`.
For `r = 0` it is `1` at `d = 0` and `0` otherwise. -/
def degreeTupleSum (f : Fin r → ℕ → M) (d : ℤ) : M :=
  ∑ n ∈ degreeTuples r d, ∏ i, f i (n i)

/-- The sum of `f₁(n₁) ⋯ f_r(n_r)` over the strictly decreasing tuples `d > n₁ > ⋯ > n_r ≥ 0`.
For `r = 0` it is `1` for every integer `d`. -/
def degreeTupleSumLT (f : Fin r → ℕ → M) (d : ℤ) : M :=
  ∑ n ∈ degreeTuplesLT r d, ∏ i, f i (n i)

theorem degreeTupleSum_def (f : Fin r → ℕ → M) (d : ℤ) :
    degreeTupleSum f d = ∑ n ∈ degreeTuples r d, ∏ i, f i (n i) :=
  (rfl)

theorem degreeTupleSumLT_def (f : Fin r → ℕ → M) (d : ℤ) :
    degreeTupleSumLT f d = ∑ n ∈ degreeTuplesLT r d, ∏ i, f i (n i) :=
  (rfl)

@[simp]
theorem degreeTupleSum_fin_zero (f : Fin 0 → ℕ → M) (d : ℤ) :
    degreeTupleSum f d = if d = 0 then 1 else 0 := by
  rw [degreeTupleSum_def, degreeTuples_zero]
  split_ifs <;> simp

@[simp]
theorem degreeTupleSumLT_fin_zero (f : Fin 0 → ℕ → M) (d : ℤ) : degreeTupleSumLT f d = 1 := by
  simp [degreeTupleSumLT_def]

/-- The sum over tuples of depth `r` with largest entry `d` vanishes for `d < r - 1`. -/
theorem degreeTupleSum_eq_zero_of_lt (f : Fin r → ℕ → M) {d : ℤ} (h : d + 1 < r) :
    degreeTupleSum f d = 0 := by
  rw [degreeTupleSum_def, degreeTuples_eq_empty_of_lt h, sum_empty]

/-- The sum over tuples of depth `r + 1` with entries below `d` vanishes for `d ≤ r`. -/
theorem degreeTupleSumLT_succ_eq_zero_of_le (f : Fin (r + 1) → ℕ → M) {d : ℤ} (h : d ≤ r) :
    degreeTupleSumLT f d = 0 := by
  rw [degreeTupleSumLT_def, degreeTuplesLT_succ_eq_empty_of_le h, sum_empty]

/-- The sum over tuples with largest entry `d` vanishes for negative `d`. -/
theorem degreeTupleSum_eq_zero_of_neg (f : Fin r → ℕ → M) {d : ℤ} (hd : d < 0) :
    degreeTupleSum f d = 0 := by
  rw [degreeTupleSum_def, degreeTuples_eq_empty_of_neg hd, sum_empty]

/-- For `m ≥ 0`, the sum over nonempty tuples with largest entry `m` splits off its first
factor. -/
theorem degreeTupleSum_succ (f : Fin (r + 1) → ℕ → M) (m : ℕ) :
    degreeTupleSum f m = f 0 m * degreeTupleSumLT (Fin.tail f) m := by
  simp only [degreeTupleSum_def, degreeTupleSumLT_def, sum_degreeTuples_succ,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum, Fin.tail]

/-- In depth one and for `m ≥ 0`, the sum is its only term. -/
theorem degreeTupleSum_fin_one (f : Fin 1 → ℕ → M) (m : ℕ) : degreeTupleSum f m = f 0 m := by
  simp [degreeTupleSum_succ]

/-- The first-variable factorisation of a sum over degree tuples, for every integer `d`. The
first factor is given as a depth-one tuple `g` with the same first entry as `f`. -/
theorem degreeTupleSum_eq_mul_degreeTupleSumLT (f : Fin (r + 1) → ℕ → M) {g : Fin 1 → ℕ → M}
    (h : g 0 = f 0) (d : ℤ) :
    degreeTupleSum f d = degreeTupleSum g d * degreeTupleSumLT (Fin.tail f) d := by
  rcases lt_or_ge d 0 with hd | hd
  · simp [degreeTupleSum_eq_zero_of_neg _ hd]
  · lift d to ℕ using hd
    rw [degreeTupleSum_succ, degreeTupleSum_fin_one, h]

/-- The first-variable factorisation of a sum over degree tuples, for factors given by
`Fin.cons`. -/
theorem degreeTupleSum_cons (g : ℕ → M) (f : Fin r → ℕ → M) (d : ℤ) :
    degreeTupleSum (Fin.cons g f) d = degreeTupleSum ![g] d * degreeTupleSumLT f d :=
  degreeTupleSum_eq_mul_degreeTupleSumLT _ (by rfl) d

/-- For nonempty tuples, the sum over entries below `d` is the sum over `0 ≤ j < d` of the sums
over tuples with largest entry `j`. -/
theorem degreeTupleSumLT_eq_sum (f : Fin (r + 1) → ℕ → M) (d : ℤ) :
    degreeTupleSumLT f d = ∑ j ∈ range d.toNat, degreeTupleSum f j :=
  sum_degreeTuplesLT_succ _ d

/-- For nonempty tuples, raising the bound from `d` to `d + 1` adds the sum over tuples with
largest entry `d`. -/
theorem degreeTupleSumLT_add_one (f : Fin (r + 1) → ℕ → M) (d : ℤ) :
    degreeTupleSumLT f (d + 1) = degreeTupleSumLT f d + degreeTupleSum f d :=
  sum_degreeTuplesLT_succ_add_one _ d

end DegreeTupleSum

/-! ### Valuations of sums over degree tuples -/

section Valuation

variable {M Γ₀ : Type*} [CommRing M] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation M Γ₀)
  {r : ℕ}

/-- If every factor has valuation at most `1`, so has every truncated sum over degree tuples. -/
theorem valuation_degreeTupleSumLT_le_one {f : Fin r → ℕ → M} (hf : ∀ i n, v (f i n) ≤ 1)
    (d : ℤ) : v (degreeTupleSumLT f d) ≤ 1 :=
  v.map_sum_le fun n _ ↦ (map_prod v _ _).trans_le (prod_le_one fun i _ ↦ hf i (n i))

/-- If every factor after the first has valuation at most `1`, a sum over nonempty degree tuples
with largest entry `m` has valuation at most that of its first factor at `m`. -/
theorem valuation_degreeTupleSum_le {f : Fin (r + 1) → ℕ → M}
    (hf : ∀ i n, v (f (Fin.succ i) n) ≤ 1) (m : ℕ) :
    v (degreeTupleSum f m) ≤ v (f 0 m) := by
  rw [degreeTupleSum_succ, map_mul]
  exact mul_le_of_le_one_right' (valuation_degreeTupleSumLT_le_one v (fun i n ↦ hf i n) m)

end Valuation

/-! ### Monic tuples -/

section MonicTuples

variable (R : Type*) [Semiring R] [Finite R] {r : ℕ} {d : ℤ}

/-- Monic tuples with different degree tuples are different. -/
private theorem pairwiseDisjoint_piFinset_monicsOfDegree (D : Set (Fin r → ℕ)) :
    D.PairwiseDisjoint fun n ↦ Fintype.piFinset fun i ↦ monicsOfDegree R (n i) := by
  intro n _ n' _ hne
  refine disjoint_left.mpr fun a ha ha' ↦ hne (funext fun i ↦ ?_)
  simp only [Fintype.mem_piFinset, mem_monicsOfDegree] at ha ha'
  rw [← (ha i).2, (ha' i).2]

variable (r d) in
/-- The tuples `(a₁, …, a_r)` of monic polynomials in `R[θ]` with strictly decreasing degrees,
the largest of them equal to `d`. These are the summation variables of `S_d`. -/
def monicTuples : Finset (Fin r → R[X]) :=
  (degreeTuples r d).disjiUnion (fun n ↦ Fintype.piFinset fun i ↦ monicsOfDegree R (n i))
    (pairwiseDisjoint_piFinset_monicsOfDegree R _)

variable (r d) in
/-- The tuples `(a₁, …, a_r)` of monic polynomials in `R[θ]` with strictly decreasing degrees,
all of them less than `d`. These are the summation variables of `S_{<d}`. -/
def monicTuplesLT : Finset (Fin r → R[X]) :=
  (degreeTuplesLT r d).disjiUnion (fun n ↦ Fintype.piFinset fun i ↦ monicsOfDegree R (n i))
    (pairwiseDisjoint_piFinset_monicsOfDegree R _)

private theorem mem_disjiUnion_piFinset_monicsOfDegree {D : Finset (Fin r → ℕ)}
    {a : Fin r → R[X]} :
    a ∈ D.disjiUnion (fun n ↦ Fintype.piFinset fun i ↦ monicsOfDegree R (n i))
        (pairwiseDisjoint_piFinset_monicsOfDegree R _) ↔
      (∀ i, (a i).Monic) ∧ (fun i ↦ (a i).natDegree) ∈ D := by
  simp only [mem_disjiUnion, Fintype.mem_piFinset, mem_monicsOfDegree]
  refine ⟨fun ⟨n, hn, h⟩ ↦ ⟨fun i ↦ (h i).1, ?_⟩, fun ⟨hm, h⟩ ↦ ⟨_, h, fun i ↦ ⟨hm i, rfl⟩⟩⟩
  convert hn using 1
  exact funext fun i ↦ (h i).2

@[simp]
theorem mem_monicTuples {a : Fin r → R[X]} :
    a ∈ monicTuples R r d ↔ (∀ i, (a i).Monic) ∧ StrictAnti (fun i ↦ (a i).natDegree) ∧
      ((univ.sup fun i ↦ (a i).natDegree : ℕ) : ℤ) = d := by
  rw [monicTuples, mem_disjiUnion_piFinset_monicsOfDegree, mem_degreeTuples]

@[simp]
theorem mem_monicTuplesLT {a : Fin r → R[X]} :
    a ∈ monicTuplesLT R r d ↔ (∀ i, (a i).Monic) ∧ StrictAnti (fun i ↦ (a i).natDegree) ∧
      ∀ i, ((a i).natDegree : ℤ) < d := by
  rw [monicTuplesLT, mem_disjiUnion_piFinset_monicsOfDegree, mem_degreeTuplesLT]

/-- A nonempty tuple of monic polynomials with strictly decreasing degrees lies in
`monicTuples R (r + 1) d` exactly when its first entry has degree `d`. -/
theorem mem_monicTuples_succ {a : Fin (r + 1) → R[X]} :
    a ∈ monicTuples R (r + 1) d ↔ (∀ i, (a i).Monic) ∧ StrictAnti (fun i ↦ (a i).natDegree) ∧
      ((a 0).natDegree : ℤ) = d := by
  rw [monicTuples, mem_disjiUnion_piFinset_monicsOfDegree, mem_degreeTuples_succ]

/-- Grouping the monic tuples with degrees in a set `D` of degree tuples by their degrees. -/
private theorem sum_disjiUnion_piFinset_monicsOfDegree {S : Type*} [CommSemiring S]
    (D : Finset (Fin r → ℕ)) (f : Fin r → R[X] → S) :
    ∑ a ∈ D.disjiUnion (fun n ↦ Fintype.piFinset fun i ↦ monicsOfDegree R (n i))
        (pairwiseDisjoint_piFinset_monicsOfDegree R _), ∏ i, f i (a i) =
      ∑ n ∈ D, ∏ i, ∑ a ∈ monicsOfDegree R (n i), f i a := by
  rw [sum_disjiUnion]
  exact sum_congr rfl fun n _ ↦ (prod_univ_sum _ _).symm

end MonicTuples

/-! ### The multiple power sums `S_d` and `S_{<d}` -/

section MultiplePowerSum

variable (F : Type*) [Field F] [Finite F] {r : ℕ}

/-- The multiple power sum `S_d(ε; s)` of the array `(ε; s)` of depth `r`: the sum of
`ε₁ ^ deg a₁ ⋯ ε_r ^ deg a_r / (a₁ ^ s₁ ⋯ a_r ^ s_r)` over the monic `a₁, …, a_r` in `F[θ]` with
`d = deg a₁ > ⋯ > deg a_r ≥ 0`, computed in `F(θ)` by grouping the monic tuples by their
degrees. For the empty array it is `1` at `d = 0` and `0` otherwise. -/
def multiplePowerSum (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) : RatFunc F :=
  degreeTupleSum (fun i n ↦ RatFunc.C (ε i) ^ n * powerSum F n (s i)) d

/-- The truncated multiple power sum `S_{<d}(ε; s)`: the sum of
`ε₁ ^ deg a₁ ⋯ ε_r ^ deg a_r / (a₁ ^ s₁ ⋯ a_r ^ s_r)` over the monic `a₁, …, a_r` in `F[θ]` with
`d > deg a₁ > ⋯ > deg a_r ≥ 0`. For the empty array it is `1` for every integer `d`. -/
def multiplePowerSumLT (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) : RatFunc F :=
  degreeTupleSumLT (fun i n ↦ RatFunc.C (ε i) ^ n * powerSum F n (s i)) d

theorem multiplePowerSum_def (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) :
    multiplePowerSum F ε s d =
      ∑ n ∈ degreeTuples r d, ∏ i, RatFunc.C (ε i) ^ n i * powerSum F (n i) (s i) :=
  (rfl)

theorem multiplePowerSumLT_def (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) :
    multiplePowerSumLT F ε s d =
      ∑ n ∈ degreeTuplesLT r d, ∏ i, RatFunc.C (ε i) ^ n i * powerSum F (n i) (s i) :=
  (rfl)

/-- The degree factor of a summand of `S_d`: the sum over the monic polynomials of degree `n` of
`ε ^ n / a ^ k`. -/
private theorem C_pow_mul_powerSum (e : F) (n k : ℕ) :
    RatFunc.C e ^ n * powerSum F n k =
      ∑ a ∈ monicsOfDegree F n,
        RatFunc.C (e ^ a.natDegree) * (algebraMap F[X] (RatFunc F) a)⁻¹ ^ k := by
  rw [powerSum_def, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [(mem_monicsOfDegree.mp ha).2, map_pow]

/-- `S_d(ε; s)` as the sum over the monic tuples `(a₁, …, a_r)` with
`d = deg a₁ > ⋯ > deg a_r ≥ 0`. -/
theorem multiplePowerSum_eq_sum_monicTuples (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) :
    multiplePowerSum F ε s d = ∑ a ∈ monicTuples F r d,
      ∏ i, RatFunc.C (ε i ^ (a i).natDegree) * (algebraMap F[X] (RatFunc F) (a i))⁻¹ ^ s i := by
  rw [monicTuples, sum_disjiUnion_piFinset_monicsOfDegree F _
    fun i a ↦ RatFunc.C (ε i ^ a.natDegree) * (algebraMap F[X] (RatFunc F) a)⁻¹ ^ s i]
  simp only [multiplePowerSum_def, C_pow_mul_powerSum]

/-- `S_{<d}(ε; s)` as the sum over the monic tuples `(a₁, …, a_r)` with
`d > deg a₁ > ⋯ > deg a_r ≥ 0`. -/
theorem multiplePowerSumLT_eq_sum_monicTuplesLT (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) :
    multiplePowerSumLT F ε s d = ∑ a ∈ monicTuplesLT F r d,
      ∏ i, RatFunc.C (ε i ^ (a i).natDegree) * (algebraMap F[X] (RatFunc F) (a i))⁻¹ ^ s i := by
  rw [monicTuplesLT, sum_disjiUnion_piFinset_monicsOfDegree F _
    fun i a ↦ RatFunc.C (ε i ^ a.natDegree) * (algebraMap F[X] (RatFunc F) a)⁻¹ ^ s i]
  simp only [multiplePowerSumLT_def, C_pow_mul_powerSum]

/-- The empty array has `S_d(∅) = 1` for `d = 0` and `S_d(∅) = 0` otherwise. -/
@[simp]
theorem multiplePowerSum_fin_zero (ε : Fin 0 → F) (s : Fin 0 → ℕ) (d : ℤ) :
    multiplePowerSum F ε s d = if d = 0 then 1 else 0 :=
  degreeTupleSum_fin_zero _ d

/-- The empty array has `S_{<d}(∅) = 1` for every integer `d`. -/
@[simp]
theorem multiplePowerSumLT_fin_zero (ε : Fin 0 → F) (s : Fin 0 → ℕ) (d : ℤ) :
    multiplePowerSumLT F ε s d = 1 :=
  degreeTupleSumLT_fin_zero _ d

/-- `S_d(ε; s) = 0` whenever `d < r - 1`, as no `r` monic polynomials of strictly decreasing
degrees have largest degree `d`. -/
theorem multiplePowerSum_eq_zero_of_lt (ε : Fin r → F) (s : Fin r → ℕ) {d : ℤ} (h : d + 1 < r) :
    multiplePowerSum F ε s d = 0 :=
  degreeTupleSum_eq_zero_of_lt _ h

/-- `S_{<d}(ε; s) = 0` for a nonempty array of depth `r + 1` whenever `d ≤ r`. -/
theorem multiplePowerSumLT_succ_eq_zero_of_le (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ) {d : ℤ}
    (h : d ≤ r) : multiplePowerSumLT F ε s d = 0 :=
  degreeTupleSumLT_succ_eq_zero_of_le _ h

/-- `S_d(ε; s) = 0` in negative degrees `d`. -/
theorem multiplePowerSum_eq_zero_of_neg (ε : Fin r → F) (s : Fin r → ℕ) {d : ℤ} (hd : d < 0) :
    multiplePowerSum F ε s d = 0 :=
  degreeTupleSum_eq_zero_of_neg _ hd

/-- In degree `m ≥ 0`, the sum `S_m(ε; s)` of a nonempty array splits off its first variable:
`S_m(ε; s) = ε₁ ^ m S_m(s₁) S_{<m}(ε₋; s₋)`. -/
theorem multiplePowerSum_succ (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ) (m : ℕ) :
    multiplePowerSum F ε s m = RatFunc.C (ε 0) ^ m * powerSum F m (s 0) *
      multiplePowerSumLT F (Fin.tail ε) (Fin.tail s) m :=
  degreeTupleSum_succ _ m

/-- In depth one and degree `m ≥ 0`, the character contributes the factor `ε ^ m`:
`S_m(ε; s) = ε ^ m S_m(s)`. -/
theorem multiplePowerSum_fin_one (ε : Fin 1 → F) (s : Fin 1 → ℕ) (m : ℕ) :
    multiplePowerSum F ε s m = RatFunc.C (ε 0) ^ m * powerSum F m (s 0) :=
  degreeTupleSum_fin_one _ m

/-- **The first-variable factorisation** `S_d(ε; s) = S_d(ε₁; s₁) S_{<d}(ε₋; s₋)`, for every
integer `d`. -/
theorem multiplePowerSum_cons (e : F) (ε : Fin r → F) (k : ℕ) (s : Fin r → ℕ) (d : ℤ) :
    multiplePowerSum F (Fin.cons e ε) (Fin.cons k s) d =
      multiplePowerSum F ![e] ![k] d * multiplePowerSumLT F ε s d :=
  degreeTupleSum_eq_mul_degreeTupleSumLT _ (by rfl) d

/-- For a nonempty array, `S_{<d}(ε; s) = ∑_{0 ≤ j < d} S_j(ε; s)`. -/
theorem multiplePowerSumLT_eq_sum (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ) (d : ℤ) :
    multiplePowerSumLT F ε s d = ∑ j ∈ range d.toNat, multiplePowerSum F ε s j :=
  degreeTupleSumLT_eq_sum _ d

/-- For a nonempty array, `S_{<d+1}(ε; s) = S_{<d}(ε; s) + S_d(ε; s)` for every integer `d`. -/
theorem multiplePowerSumLT_add_one (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ) (d : ℤ) :
    multiplePowerSumLT F ε s (d + 1) = multiplePowerSumLT F ε s d + multiplePowerSum F ε s d :=
  degreeTupleSumLT_add_one _ d

/-- Each factor `ε ^ n S_n(k)` of a multiple power sum has valuation at most `1` at infinity. -/
private theorem inftyValuation_C_pow_mul_powerSum_le_one [DecidableEq (RatFunc F)] (e : F)
    (n k : ℕ) : RatFunc.inftyValuation F (RatFunc.C e ^ n * powerSum F n k) ≤ 1 := by
  rw [map_mul, map_pow]
  exact mul_le_one (pow_le_one (RatFunc.inftyValuation_C_le_one e) n)
    ((inftyValuation_powerSum_le F n k).trans
      (WithZero.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

/-- The truncated multiple power sums are bounded at infinity: `|S_{<d}(ε; s)|∞ ≤ 1`. -/
theorem inftyValuation_multiplePowerSumLT_le_one [DecidableEq (RatFunc F)] (ε : Fin r → F)
    (s : Fin r → ℕ) (d : ℤ) : RatFunc.inftyValuation F (multiplePowerSumLT F ε s d) ≤ 1 :=
  valuation_degreeTupleSumLT_le_one _
    (fun i n ↦ inftyValuation_C_pow_mul_powerSum_le_one F (ε i) n (s i)) d

/-- The bound `|S_d(ε; s)|∞ ≤ q ^ (-s₁ d)` for a nonempty array; for `s₁ ≥ 1` this already makes
the zeta series converge, even when `s₁ = 1`. -/
theorem inftyValuation_multiplePowerSum_le [DecidableEq (RatFunc F)] (ε : Fin (r + 1) → F)
    (s : Fin (r + 1) → ℕ) (d : ℤ) :
    RatFunc.inftyValuation F (multiplePowerSum F ε s d) ≤ WithZero.exp (-(s 0 * d)) := by
  rcases lt_or_ge d 0 with hd | hd
  · simp [multiplePowerSum_eq_zero_of_neg F ε s hd]
  lift d to ℕ using hd
  refine (valuation_degreeTupleSum_le _
    (fun i n ↦ inftyValuation_C_pow_mul_powerSum_le_one F (ε i.succ) n (s i.succ)) d).trans ?_
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_left' (pow_le_one (RatFunc.inftyValuation_C_le_one (ε 0)) d)
    |>.trans (inftyValuation_powerSum_le F d (s 0))

/-- Every multiple power sum, including those of the empty array and of arrays with `s₁ = 0`,
satisfies `|S_d(ε; s)|∞ ≤ q ^ (-d)` in degrees `d ≥ 0`. -/
theorem inftyValuation_multiplePowerSum_le_exp_neg [DecidableEq (RatFunc F)] (ε : Fin r → F)
    (s : Fin r → ℕ) (d : ℕ) :
    RatFunc.inftyValuation F (multiplePowerSum F ε s d) ≤ WithZero.exp (-(d : ℤ)) := by
  rcases r with _ | r
  · rw [multiplePowerSum_fin_zero]
    split_ifs with h
    · simp [show d = 0 by omega]
    · simp
  rcases Nat.eq_zero_or_pos (s 0) with hs | hs
  · rcases d with _ | d
    · simpa using inftyValuation_multiplePowerSum_le F ε s 0
    · rw [multiplePowerSum_succ, hs, powerSum_zero_right]
      simp
  · refine (inftyValuation_multiplePowerSum_le F ε s d).trans (WithZero.exp_le_exp.mpr ?_)
    have : (d : ℤ) ≤ s 0 * d := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hs)
    omega

end MultiplePowerSum

/-! ### The polylogarithm power sums `Si_d` and `Si_{<d}` -/

section PolylogPowerSum

variable (F : Type*) [CommRing F] [IsDomain F] {r : ℕ}

/-- The polylogarithm power sum `Si_d(ε; s)` of the array `(ε; s)` of depth `r`: the sum of
`ε₁ ^ d₁ ⋯ ε_r ^ d_r / (ℓ_{d₁} ^ s₁ ⋯ ℓ_{d_r} ^ s_r)` over the integers
`d = d₁ > ⋯ > d_r ≥ 0`, where `ℓ_n` is the Carlitz product `TauCeti.carlitzDenominator`. For the
empty array it is `1` at `d = 0` and `0` otherwise. -/
def polylogPowerSum (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) : RatFunc F :=
  degreeTupleSum (fun i n ↦ RatFunc.C (ε i) ^ n *
    (algebraMap F[X] (RatFunc F) (carlitzDenominator F n))⁻¹ ^ s i) d

/-- The truncated polylogarithm power sum `Si_{<d}(ε; s)`: the sum of
`ε₁ ^ d₁ ⋯ ε_r ^ d_r / (ℓ_{d₁} ^ s₁ ⋯ ℓ_{d_r} ^ s_r)` over the integers
`d > d₁ > ⋯ > d_r ≥ 0`. For the empty array it is `1` for every integer `d`. -/
def polylogPowerSumLT (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) : RatFunc F :=
  degreeTupleSumLT (fun i n ↦ RatFunc.C (ε i) ^ n *
    (algebraMap F[X] (RatFunc F) (carlitzDenominator F n))⁻¹ ^ s i) d

theorem polylogPowerSum_def (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) :
    polylogPowerSum F ε s d = ∑ n ∈ degreeTuples r d,
      ∏ i, RatFunc.C (ε i) ^ n i *
        (algebraMap F[X] (RatFunc F) (carlitzDenominator F (n i)))⁻¹ ^ s i :=
  (rfl)

theorem polylogPowerSumLT_def (ε : Fin r → F) (s : Fin r → ℕ) (d : ℤ) :
    polylogPowerSumLT F ε s d = ∑ n ∈ degreeTuplesLT r d,
      ∏ i, RatFunc.C (ε i) ^ n i *
        (algebraMap F[X] (RatFunc F) (carlitzDenominator F (n i)))⁻¹ ^ s i :=
  (rfl)

/-- The empty array has `Si_d(∅) = 1` for `d = 0` and `Si_d(∅) = 0` otherwise. -/
@[simp]
theorem polylogPowerSum_fin_zero (ε : Fin 0 → F) (s : Fin 0 → ℕ) (d : ℤ) :
    polylogPowerSum F ε s d = if d = 0 then 1 else 0 :=
  degreeTupleSum_fin_zero _ d

/-- The empty array has `Si_{<d}(∅) = 1` for every integer `d`. -/
@[simp]
theorem polylogPowerSumLT_fin_zero (ε : Fin 0 → F) (s : Fin 0 → ℕ) (d : ℤ) :
    polylogPowerSumLT F ε s d = 1 :=
  degreeTupleSumLT_fin_zero _ d

/-- `Si_d(ε; s) = 0` whenever `d < r - 1`. -/
theorem polylogPowerSum_eq_zero_of_lt (ε : Fin r → F) (s : Fin r → ℕ) {d : ℤ} (h : d + 1 < r) :
    polylogPowerSum F ε s d = 0 :=
  degreeTupleSum_eq_zero_of_lt _ h

/-- `Si_{<d}(ε; s) = 0` for a nonempty array of depth `r + 1` whenever `d ≤ r`. -/
theorem polylogPowerSumLT_succ_eq_zero_of_le (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ) {d : ℤ}
    (h : d ≤ r) : polylogPowerSumLT F ε s d = 0 :=
  degreeTupleSumLT_succ_eq_zero_of_le _ h

/-- `Si_d(ε; s) = 0` in negative degrees `d`. -/
theorem polylogPowerSum_eq_zero_of_neg (ε : Fin r → F) (s : Fin r → ℕ) {d : ℤ} (hd : d < 0) :
    polylogPowerSum F ε s d = 0 :=
  degreeTupleSum_eq_zero_of_neg _ hd

/-- In degree `m ≥ 0`, the sum `Si_m(ε; s)` of a nonempty array splits off its first variable:
`Si_m(ε; s) = ε₁ ^ m ℓ_m⁻ˢ¹ Si_{<m}(ε₋; s₋)`. -/
theorem polylogPowerSum_succ (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ) (m : ℕ) :
    polylogPowerSum F ε s m = RatFunc.C (ε 0) ^ m *
      (algebraMap F[X] (RatFunc F) (carlitzDenominator F m))⁻¹ ^ s 0 *
        polylogPowerSumLT F (Fin.tail ε) (Fin.tail s) m :=
  degreeTupleSum_succ _ m

/-- In depth one and degree `m ≥ 0`, `Si_m(ε; s) = ε ^ m ℓ_m⁻ˢ`. -/
theorem polylogPowerSum_fin_one (ε : Fin 1 → F) (s : Fin 1 → ℕ) (m : ℕ) :
    polylogPowerSum F ε s m = RatFunc.C (ε 0) ^ m *
      (algebraMap F[X] (RatFunc F) (carlitzDenominator F m))⁻¹ ^ s 0 :=
  degreeTupleSum_fin_one _ m

/-- **The first-variable factorisation** `Si_d(ε; s) = Si_d(ε₁; s₁) Si_{<d}(ε₋; s₋)`, for every
integer `d`. -/
theorem polylogPowerSum_cons (e : F) (ε : Fin r → F) (k : ℕ) (s : Fin r → ℕ) (d : ℤ) :
    polylogPowerSum F (Fin.cons e ε) (Fin.cons k s) d =
      polylogPowerSum F ![e] ![k] d * polylogPowerSumLT F ε s d :=
  degreeTupleSum_eq_mul_degreeTupleSumLT _ (by rfl) d

/-- For a nonempty array, `Si_{<d}(ε; s) = ∑_{0 ≤ j < d} Si_j(ε; s)`. -/
theorem polylogPowerSumLT_eq_sum (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ) (d : ℤ) :
    polylogPowerSumLT F ε s d = ∑ j ∈ range d.toNat, polylogPowerSum F ε s j :=
  degreeTupleSumLT_eq_sum _ d

/-- For a nonempty array, `Si_{<d+1}(ε; s) = Si_{<d}(ε; s) + Si_d(ε; s)` for every integer
`d`. -/
theorem polylogPowerSumLT_add_one (ε : Fin (r + 1) → F) (s : Fin (r + 1) → ℕ) (d : ℤ) :
    polylogPowerSumLT F ε s (d + 1) = polylogPowerSumLT F ε s d + polylogPowerSum F ε s d :=
  degreeTupleSumLT_add_one _ d

end PolylogPowerSum

/-! ### Comparison of the two realisations -/

section Comparison

variable (F : Type*) [Field F] [Finite F] {r : ℕ}

/-- **Carlitz's identity for arrays**: when every exponent `s_i` satisfies `1 ≤ s_i ≤ q`, the
multiple power sums of Thakur and Carlitz type agree, `S_d(ε; s) = Si_d(ε; s)`. -/
theorem multiplePowerSum_eq_polylogPowerSum (ε : Fin r → F) {s : Fin r → ℕ}
    (hs : ∀ i, 0 < s i ∧ s i ≤ Nat.card F) (d : ℤ) :
    multiplePowerSum F ε s d = polylogPowerSum F ε s d := by
  simp only [multiplePowerSum_def, polylogPowerSum_def,
    powerSum_eq_inv_carlitzDenominator_pow F _ (hs _).1 (hs _).2]

/-- **Carlitz's identity for truncated arrays**: when every exponent `s_i` satisfies
`1 ≤ s_i ≤ q`, `S_{<d}(ε; s) = Si_{<d}(ε; s)`. -/
theorem multiplePowerSumLT_eq_polylogPowerSumLT (ε : Fin r → F) {s : Fin r → ℕ}
    (hs : ∀ i, 0 < s i ∧ s i ≤ Nat.card F) (d : ℤ) :
    multiplePowerSumLT F ε s d = polylogPowerSumLT F ε s d := by
  simp only [multiplePowerSumLT_def, polylogPowerSumLT_def,
    powerSum_eq_inv_carlitzDenominator_pow F _ (hs _).1 (hs _).2]

end Comparison

end TauCeti.DrinfeldModules
