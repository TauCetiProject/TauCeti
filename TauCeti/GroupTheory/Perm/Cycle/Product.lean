/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import TauCeti.GroupTheory.Perm.ComputedCycleType
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Products along the cycles of a permutation

For a permutation `σ` of `Fin n` and a tuple `x : Fin n → R` in a monoid, the cycle product
`σ.cycleProduct x i` is the product `x_i x_{σ i} ⋯` along the cycle of `σ` through `i`, read
starting at `i`. For a function `T : R → A` to a commutative monoid, the cycle term
`T^σ(x) = ∏ T(x_{j₁} ⋯ x_{jₛ})` is the product over the cycles `(j₁ … jₛ)` of `σ`, fixed points
included, each cycle read from its least element `i` in the order `i, σ i, σ² i, …`.

When `T(ab) = T(ba)`, `T` of a cycle product does not depend on where the cycle is read from, so
the cycle term is unchanged by relabelling the entries.

## Main declarations

* `Equiv.Perm.exists_minimalPeriod_eq_succ`,
  `Equiv.Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod`: under a permutation of a finite
  type every point has positive minimal period, and does not return to itself before it.
* `Equiv.Perm.cycleProduct σ x i`: the product `x_i x_{σ i} ⋯ x_{σ^(k-1) i}` along the cycle of
  `i`, where `k` is the minimal period of `i`.
* `Equiv.Perm.map_cycleProduct_eq_of_sameCycle`: for `T(ab) = T(ba)`, `T` of the cycle product
  is the same at all points of a cycle.
* `TauCeti.cycleTerm T σ x`: the product of `T (σ.cycleProduct x i)` over the least elements `i`
  of the cycles of `σ`.
* `TauCeti.cycleTerm_conj`: for `T(ab) = T(ba)`, relabelling the entries does not change the
  cycle term.
* `Equiv.Perm.cycleProduct_comp`, `TauCeti.cycleTerm_comp`: cycle products and cycle terms are
  compatible with monoid homomorphisms applied to the entries.
* `TauCeti.cycleTerm_snoc_eq_mul_cycleTerm`, `TauCeti.cycleTerm_snoc_eq_cycleTerm_update`: the
  cycle term of a permutation of `Fin (n + 1)` in terms of the permutation of `Fin n` obtained by
  deleting the last point from its cycle. If the last point is fixed, its entry `y` contributes
  the factor `T y`; if it sits just before `k`, it multiplies the entry at `k` by `y` on the left.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.10](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open Equiv Function

namespace Equiv.Perm

variable {R : Type*} [Monoid R] {n : ℕ}

/-- The minimal period of a point under a permutation of a finite type is a successor. -/
theorem exists_minimalPeriod_eq_succ {α : Type*} [Finite α] (σ : Perm α) (i : α) :
    ∃ p, minimalPeriod σ i = p + 1 :=
  Nat.exists_eq_add_one_of_ne_zero
    (minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)).ne'

/-- Under a permutation, a point does not return to itself before its minimal period. -/
theorem pow_apply_ne_self_of_pos_of_lt_minimalPeriod {α : Type*} {σ : Perm α} {i : α}
    {j : ℕ} (hj : j ≠ 0) (hjp : j < minimalPeriod σ i) : (σ ^ j) i ≠ i := fun h ↦
  not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj hjp <| by
    rwa [IsPeriodicPt, IsFixedPt, iterate_eq_pow]

/-- The product `x_i x_{σ i} ⋯ x_{σ^(k-1) i}` of the entries of `x` along the cycle of `σ`
through `i`, read starting at `i`, where `k` is the minimal period of `i` under `σ`. -/
def cycleProduct (σ : Perm (Fin n)) (x : Fin n → R) (i : Fin n) : R :=
  (List.ofFn fun k : Fin (minimalPeriod σ i) ↦ x ((σ ^ (k : ℕ)) i)).prod

theorem cycleProduct_def (σ : Perm (Fin n)) (x : Fin n → R) (i : Fin n) :
    σ.cycleProduct x i =
      (List.ofFn fun k : Fin (minimalPeriod σ i) ↦ x ((σ ^ (k : ℕ)) i)).prod :=
  (rfl)

/-- At a fixed point `i` of `σ` the cycle product is the entry `x i`. -/
theorem cycleProduct_of_isFixedPt {σ : Perm (Fin n)} (x : Fin n → R) {i : Fin n}
    (hi : IsFixedPt σ i) : σ.cycleProduct x i = x i := by
  have h : minimalPeriod σ i = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hi
  rw [cycleProduct_def, List.ofFn_congr h]
  simp

/-- For the identity permutation the cycle product at `i` is `x i`. -/
@[simp]
theorem cycleProduct_one (x : Fin n → R) (i : Fin n) : (1 : Perm (Fin n)).cycleProduct x i = x i :=
  cycleProduct_of_isFixedPt x (by simp [IsFixedPt])

/-- For the transposition of `i ≠ j`, the cycle product starting at `i` is `x i * x j`. -/
theorem cycleProduct_swap_left (x : Fin n → R) {i j : Fin n} (hij : i ≠ j) :
    (swap i j).cycleProduct x i = x i * x j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : minimalPeriod (swap i j) i = 2 :=
    minimalPeriod_eq_prime (p := 2) (by simp [IsPeriodicPt, IsFixedPt])
      (by simpa [IsFixedPt, swap_apply_left] using hij.symm)
  rw [cycleProduct_def, List.ofFn_congr h]
  simp [List.ofFn_succ, pow_succ]

/-- For the transposition of `i ≠ j`, the cycle product starting at `j` is `x j * x i`. -/
theorem cycleProduct_swap_right (x : Fin n → R) {i j : Fin n} (hij : i ≠ j) :
    (swap i j).cycleProduct x j = x j * x i := by
  rw [swap_comm, cycleProduct_swap_left x hij.symm]

/-- Relabelling the entries along `τ` relabels the cycle products. -/
theorem cycleProduct_conj (σ τ : Perm (Fin n)) (x : Fin n → R) (i : Fin n) :
    (τ * σ * τ⁻¹).cycleProduct (x ∘ ⇑τ⁻¹) (τ i) = σ.cycleProduct x i := by
  have h : minimalPeriod (τ * σ * τ⁻¹) (τ i) = minimalPeriod σ i :=
    minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ by
      simp only [IsPeriodicPt, IsFixedPt, iterate_eq_pow, conj_pow, mul_apply, coe_inv,
        symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [cycleProduct_def, cycleProduct_def, List.ofFn_congr h]
  simp only [conj_pow, mul_apply, coe_inv, symm_apply_apply, comp_apply, Fin.val_cast]

/-- If `T(ab) = T(ba)`, then `T` of the cycle product does not depend on the starting point:
reading the cycle from `σ i` instead of `i` rotates the product. -/
theorem map_cycleProduct_apply {β : Type*} {T : R → β} (hT : ∀ a b, T (a * b) = T (b * a))
    (σ : Perm (Fin n)) (x : Fin n → R) (i : Fin n) :
    T (σ.cycleProduct x (σ i)) = T (σ.cycleProduct x i) := by
  have hi : i ∈ periodicPts σ := σ.injective.mem_periodicPts i
  obtain ⟨m, hm⟩ := σ.exists_minimalPeriod_eq_succ i
  have hm' : minimalPeriod σ (σ i) = m + 1 := (minimalPeriod_apply hi).trans hm
  have hper : (σ ^ (m + 1)) i = i := by
    rw [← hm, ← iterate_eq_pow]
    exact isPeriodicPt_minimalPeriod σ i
  rw [cycleProduct_def, cycleProduct_def, List.ofFn_congr hm', List.ofFn_congr hm,
    List.ofFn_succ', List.ofFn_succ, List.prod_concat, List.prod_cons, hT]
  simp [← mul_apply, ← pow_succ, hper]

/-- If `T(ab) = T(ba)`, then `T` of the cycle product is the same at all points of a cycle. -/
theorem map_cycleProduct_eq_of_sameCycle {β : Type*} {T : R → β}
    (hT : ∀ a b, T (a * b) = T (b * a)) {σ : Perm (Fin n)} (x : Fin n → R) {i j : Fin n}
    (hij : σ.SameCycle i j) : T (σ.cycleProduct x i) = T (σ.cycleProduct x j) := by
  obtain ⟨k, -, rfl⟩ := hij.exists_pow_eq'
  clear hij
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, map_cycleProduct_apply hT, ih]

/-- A monoid homomorphism applied entrywise maps cycle products to cycle products. -/
theorem cycleProduct_comp {R' F : Type*} [Monoid R'] [FunLike F R R'] [MonoidHomClass F R R']
    (f : F) (σ : Perm (Fin n)) (x : Fin n → R) (i : Fin n) :
    σ.cycleProduct (f ∘ x) i = f (σ.cycleProduct x i) := by
  simp [cycleProduct_def, map_list_prod, List.map_ofFn, Function.comp_def]

/-- Changing the entries off the orbit of `i` does not change the cycle product at `i`. -/
theorem cycleProduct_congr {σ : Perm (Fin n)} {x x' : Fin n → R} {i : Fin n}
    (h : ∀ j : ℕ, x ((σ ^ j) i) = x' ((σ ^ j) i)) : σ.cycleProduct x i = σ.cycleProduct x' i := by
  simp only [cycleProduct_def, h]

/-- Multiplying the entry at `i` by `a` on the left multiplies the cycle product read from `i` by
`a` on the left. -/
theorem cycleProduct_update_mul_self (σ : Perm (Fin n)) (x : Fin n → R) (a : R) (i : Fin n) :
    σ.cycleProduct (update x i (a * x i)) i = a * σ.cycleProduct x i := by
  obtain ⟨p, hp⟩ := σ.exists_minimalPeriod_eq_succ i
  have htail (j : Fin p) :
      update x i (a * x i) ((σ ^ (j + 1 : ℕ)) i) = x ((σ ^ (j + 1 : ℕ)) i) :=
    update_of_ne (pow_apply_ne_self_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero _)
      (by rw [hp]; omega)) _ _
  rw [cycleProduct_def, cycleProduct_def, List.ofFn_congr hp, List.ofFn_congr hp,
    List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc]
  simp only [Fin.val_cast, Fin.val_succ, htail, Fin.coe_ofNat_eq_mod, Nat.zero_mod]
  rw [pow_zero, one_apply, update_self]

end Equiv.Perm

namespace TauCeti

variable {R : Type*} [Monoid R] {A : Type*} [CommMonoid A] {n : ℕ}

/-- The cycle term `T^σ(x) = ∏ T(x_{j₁} ⋯ x_{jₛ})` over the cycles `(j₁ … jₛ)` of `σ`, fixed
points included, each cycle read from its least element (`Equiv.Perm.cycleProduct`). -/
def cycleTerm (T : R → A) (σ : Perm (Fin n)) (x : Fin n → R) : A :=
  ∏ i ∈ Finset.univ.filter σ.IsCycleMin, T (σ.cycleProduct x i)

theorem cycleTerm_def (T : R → A) (σ : Perm (Fin n)) (x : Fin n → R) :
    cycleTerm T σ x = ∏ i ∈ Finset.univ.filter σ.IsCycleMin, T (σ.cycleProduct x i) :=
  (rfl)

/-- The cycle term of the empty tuple is `1`. -/
@[simp]
theorem cycleTerm_fin_zero (T : R → A) (σ : Perm (Fin 0)) (x : Fin 0 → R) :
    cycleTerm T σ x = 1 := by
  simp [cycleTerm_def]

/-- The cycle term of the identity is `∏ᵢ T(xᵢ)`: every point is its own cycle. -/
@[simp]
theorem cycleTerm_one (T : R → A) (x : Fin n → R) :
    cycleTerm T 1 x = ∏ i, T (x i) := by
  rw [cycleTerm_def, Finset.filter_true_of_mem fun i _ j hij ↦ by
    rw [Perm.sameCycle_one] at hij
    exact hij.le]
  simp

/-- The cycle term of the transposition of two entries is `T(x₀x₁)`: one cycle factor. -/
theorem cycleTerm_swap_fin_two (T : R → A) (x : Fin 2 → R) :
    cycleTerm T (swap 0 1) x = T (x 0 * x 1) := by
  have h : Finset.univ.filter (swap 0 1 : Perm (Fin 2)).IsCycleMin = {0} := by
    ext i
    fin_cases i
    · simp [Perm.IsCycleMin]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine iff_of_false (fun h ↦ ?_) (by decide)
      exact absurd (h 0 ⟨1, by simp⟩) (by decide)
  rw [cycleTerm_def, h, Finset.prod_singleton, Perm.cycleProduct_swap_left x (by decide)]

/-- If `T(ab) = T(ba)`, relabelling the entries along `τ` does not change the cycle term. -/
theorem cycleTerm_conj {T : R → A} (hT : ∀ a b, T (a * b) = T (b * a))
    (σ τ : Perm (Fin n)) (x : Fin n → R) :
    cycleTerm T (τ * σ * τ⁻¹) (x ∘ ⇑τ⁻¹) = cycleTerm T σ x := by
  rw [cycleTerm_def, cycleTerm_def]
  refine Finset.prod_nbij' (fun i ↦ σ.cycleMin (τ⁻¹ i)) (fun i ↦ (τ * σ * τ⁻¹).cycleMin (τ i))
    (by simp) (by simp) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i _ ↦ ?_)
  · refine Perm.cycleMin_eq_of_sameCycle_of_isCycleMin ?_ (Finset.mem_filter.mp hi).2
    rw [Perm.sameCycle_conj]
    simpa only [Perm.coe_inv, symm_apply_apply] using (σ.sameCycle_cycleMin (τ⁻¹ i)).symm
  · refine Perm.cycleMin_eq_of_sameCycle_of_isCycleMin ?_ (Finset.mem_filter.mp hi).2
    have h := ((τ * σ * τ⁻¹).sameCycle_cycleMin (τ i)).symm
    rw [Perm.sameCycle_conj] at h
    simpa only [Perm.coe_inv, symm_apply_apply] using h
  · obtain ⟨j, rfl⟩ := τ.surjective i
    have hj : τ⁻¹ (τ j) = j := by simp
    rw [Perm.cycleProduct_conj, hj]
    exact Perm.map_cycleProduct_eq_of_sameCycle hT x (σ.sameCycle_cycleMin j)

/-- Applying a monoid homomorphism `f` to the entries before taking the cycle term of `T` is
taking the cycle term of `T ∘ f`. -/
theorem cycleTerm_comp {R' F : Type*} [Monoid R'] [FunLike F R R'] [MonoidHomClass F R R']
    (T : R' → A) (f : F) (σ : Perm (Fin n)) (x : Fin n → R) :
    cycleTerm T σ (f ∘ x) = cycleTerm (T ∘ f) σ x := by
  simp [cycleTerm_def, Perm.cycleProduct_comp]

section Insert

/-! ### Adding a last point to a permutation

A permutation `τ` of `Fin (n + 1)` restricts to a permutation `σ` of `Fin n` by deleting the last
point `Fin.last n` from its cycle. Either that point is fixed by `τ`, or it sits in the cycle of
`σ` just before some `k`. In the second case the cycles of `τ` are those of `σ` with the last point
inserted, and their least elements are the same. -/

variable {σ : Perm (Fin n)} {τ : Perm (Fin (n + 1))} {k : Fin n}

/-- If `τ` follows `σ` along the orbit of `i`, read through `Fin.castSucc`, then so do its
powers. -/
private theorem pow_apply_castSucc_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) (j : ℕ) :
    (τ ^ j) i.castSucc = ((σ ^ j) i).castSucc := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Perm.mul_apply, ih, h]

private theorem minimalPeriod_castSucc_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) :
    minimalPeriod τ i.castSucc = minimalPeriod σ i :=
  minimalPeriod_eq_minimalPeriod_iff.mpr fun j ↦ by
    simp only [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow, pow_apply_castSucc_of_forall h,
      Fin.castSucc_inj]

private theorem cycleProduct_castSucc_of_forall (x : Fin (n + 1) → R)
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) :
    τ.cycleProduct x i.castSucc = σ.cycleProduct (x ∘ Fin.castSucc) i := by
  rw [Perm.cycleProduct_def, Perm.cycleProduct_def,
    List.ofFn_congr (minimalPeriod_castSucc_of_forall h)]
  simp [pow_apply_castSucc_of_forall h]

private theorem sameCycle_castSucc_iff_of_forall
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc)
    (u : Fin (n + 1)) : τ.SameCycle i.castSucc u ↔ ∃ j : ℕ, ((σ ^ j) i).castSucc = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨j, by simp [pow_apply_castSucc_of_forall h, hj]⟩⟩
  obtain ⟨j, hj⟩ := hu.exists_nat_pow_eq
  exact ⟨j, by rw [← hj, pow_apply_castSucc_of_forall h]⟩

private theorem pow_succ_apply_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) {j : ℕ} (hj : j < minimalPeriod σ k) :
    (τ ^ (j + 1)) (Fin.last n) = ((σ ^ j) k).castSucc := by
  induction j with
  | zero => simp [hl]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), hc, ← Perm.mul_apply, ← pow_succ',
      ite_eq_right (Perm.pow_apply_ne_self_of_pos_of_lt_minimalPeriod j.succ_ne_zero hj)]

private theorem pow_minimalPeriod_add_one_apply_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    (τ ^ (minimalPeriod σ k + 1)) (Fin.last n) = Fin.last n := by
  obtain ⟨p, hp⟩ := σ.exists_minimalPeriod_eq_succ k
  have h : (σ ^ (p + 1)) k = k := by
    rw [← hp, ← Perm.iterate_eq_pow]
    exact isPeriodicPt_minimalPeriod σ k
  rw [hp, pow_succ', Perm.mul_apply, pow_succ_apply_last_of_insert hc hl (by omega), hc,
    ← Perm.mul_apply, ← pow_succ', h]
  simp

private theorem minimalPeriod_last_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    minimalPeriod τ (Fin.last n) = minimalPeriod σ k + 1 := by
  have hper : IsPeriodicPt τ (minimalPeriod σ k + 1) (Fin.last n) := by
    rw [IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow]
    exact pow_minimalPeriod_add_one_apply_last_of_insert hc hl
  refine le_antisymm (hper.minimalPeriod_le (Nat.succ_pos _)) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := τ.exists_minimalPeriod_eq_succ (Fin.last n)
  have h := isPeriodicPt_minimalPeriod τ (Fin.last n)
  rw [hj, IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow,
    pow_succ_apply_last_of_insert hc hl (by omega)] at h
  exact Fin.castSucc_ne_last _ h

private theorem cycleProduct_last_of_insert (x : Fin (n + 1) → R)
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    τ.cycleProduct x (Fin.last n) = x (Fin.last n) * σ.cycleProduct (x ∘ Fin.castSucc) k := by
  rw [Perm.cycleProduct_def, Perm.cycleProduct_def,
    List.ofFn_congr (minimalPeriod_last_of_insert hc hl), List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun j ↦ by simp [pow_succ_apply_last_of_insert hc hl j.isLt])

private theorem sameCycle_last_castSucc_iff_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) (i : Fin n) :
    τ.SameCycle (Fin.last n) i.castSucc ↔ σ.SameCycle k i := by
  have hp := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts k)
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    have hm' : (τ ^ (m % (minimalPeriod σ k + 1))) (Fin.last n) = i.castSucc := by
      rw [← minimalPeriod_last_of_insert hc hl, ← Perm.iterate_eq_pow,
        iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow, hm]
    obtain ⟨j, hj⟩ : ∃ j, m % (minimalPeriod σ k + 1) = j + 1 := by
      refine Nat.exists_eq_add_one_of_ne_zero fun h0 ↦ ?_
      rw [h0, pow_zero, Perm.one_apply] at hm'
      exact Fin.castSucc_ne_last i hm'.symm
    have hjlt : j < minimalPeriod σ k := by
      have := Nat.mod_lt m (Nat.succ_pos (minimalPeriod σ k))
      rw [hj] at this
      omega
    rw [hj, pow_succ_apply_last_of_insert hc hl hjlt, Fin.castSucc_inj] at hm'
    exact ⟨j, by simpa using hm'⟩
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    refine ⟨((m % minimalPeriod σ k + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ_apply_last_of_insert hc hl (Nat.mod_lt _ hp),
      ← Perm.iterate_eq_pow, iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow, hm]

private theorem forall_of_not_sameCycle_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    {i : Fin n} (hi : ¬ σ.SameCycle k i) (j : ℕ) :
    τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc := by
  rw [hc, ite_eq_right fun h ↦ hi (Perm.SameCycle.symm ⟨((j + 1 : ℕ) : ℤ), by
    rw [zpow_natCast, pow_succ', Perm.mul_apply, h]⟩), pow_succ', Perm.mul_apply]

private theorem sameCycle_castSucc_castSucc_iff_of_forall {i : Fin n}
    (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) (j : Fin n) :
    τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j := by
  rw [sameCycle_castSucc_iff_of_forall h]
  simp only [Fin.castSucc_inj]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by simp [hm]⟩, fun h ↦ h.exists_nat_pow_eq⟩

private theorem sameCycle_castSucc_castSucc_iff_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) (i j : Fin n) :
    τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j := by
  by_cases hki : σ.SameCycle k i
  · have h := (sameCycle_last_castSucc_iff_of_insert hc hl i).mpr hki
    refine Iff.trans ⟨fun hij ↦ h.trans hij, fun hj ↦ h.symm.trans hj⟩ ?_
    rw [sameCycle_last_castSucc_iff_of_insert hc hl j]
    exact ⟨fun hj ↦ hki.symm.trans hj, fun hij ↦ hki.trans hij⟩
  · exact sameCycle_castSucc_castSucc_iff_of_forall
      (forall_of_not_sameCycle_of_insert hc hki) j

private theorem isCycleMin_castSucc_iff
    (h : ∀ i j : Fin n, τ.SameCycle i.castSucc j.castSucc ↔ σ.SameCycle i j) (i : Fin n) :
    τ.IsCycleMin i.castSucc ↔ σ.IsCycleMin i := by
  refine ⟨fun hi j hij ↦ ?_, fun hi u hu ↦ ?_⟩
  · exact Fin.castSucc_le_castSucc_iff.mp (hi _ ((h i j).mpr hij))
  · induction u using Fin.lastCases with
    | last => exact (Fin.castSucc_lt_last i).le
    | cast j => exact Fin.castSucc_le_castSucc_iff.mpr (hi j ((h i j).mp hu))

private theorem filter_isCycleMin_of_insert
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    Finset.univ.filter τ.IsCycleMin =
      (Finset.univ.filter σ.IsCycleMin).map Fin.castSuccEmb := by
  ext u
  induction u using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
    exact fun h ↦ (Fin.castSucc_lt_last k).not_ge (h _ ⟨1, by simp [hl]⟩)
  | cast i =>
    simp [isCycleMin_castSucc_iff (sameCycle_castSucc_castSucc_iff_of_insert hc hl)]

private theorem forall_of_fix (hc : ∀ i, τ i.castSucc = (σ i).castSucc) (i : Fin n) (j : ℕ) :
    τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc := by
  rw [hc, pow_succ', Perm.mul_apply]

private theorem filter_isCycleMin_of_fix
    (hc : ∀ i, τ i.castSucc = (σ i).castSucc) (hl : τ (Fin.last n) = Fin.last n) :
    Finset.univ.filter τ.IsCycleMin =
      insert (Fin.last n) ((Finset.univ.filter σ.IsCycleMin).map Fin.castSuccEmb) := by
  ext u
  induction u using Fin.lastCases with
  | last =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or,
      iff_true]
    intro u hu
    rw [← hu.eq_of_left hl]
  | cast i =>
    simp [isCycleMin_castSucc_iff fun i j ↦
      sameCycle_castSucc_castSucc_iff_of_forall (forall_of_fix hc i) j, (Fin.castSucc_ne_last i)]

/-- Inserting a new last point into `σ` just before `k`: the cycle term at `Fin.snoc x y`
is the cycle term of `σ` at the tuple in which `x k` is replaced by `y * x k`. -/
theorem cycleTerm_snoc_eq_cycleTerm_update {T : R → A} (hT : ∀ a b, T (a * b) = T (b * a))
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) (x : Fin n → R) (y : R) :
    cycleTerm T τ (Fin.snoc x y) = cycleTerm T σ (update x k (y * x k)) := by
  rw [cycleTerm_def, filter_isCycleMin_of_insert hc hl, Finset.prod_map, cycleTerm_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fin.coe_castSuccEmb]
  by_cases hki : σ.SameCycle k i
  · rw [Perm.map_cycleProduct_eq_of_sameCycle hT _
      ((sameCycle_last_castSucc_iff_of_insert hc hl i).mpr hki).symm,
      cycleProduct_last_of_insert _ hc hl, Perm.map_cycleProduct_eq_of_sameCycle hT _ hki.symm,
      Perm.cycleProduct_update_mul_self, Fin.snoc_last, Fin.snoc_comp_castSucc]
  · rw [cycleProduct_castSucc_of_forall _ (forall_of_not_sameCycle_of_insert hc hki),
      Fin.snoc_comp_castSucc]
    refine congrArg T (Perm.cycleProduct_congr fun j ↦ (update_of_ne (fun h ↦ hki ?_) _ _).symm)
    exact Perm.SameCycle.symm ⟨(j : ℤ), by simpa using h⟩

/-- Adding a new fixed last point to `σ`: the cycle term at `Fin.snoc x y` is `T y` times the
cycle term of `σ` at `x`. -/
theorem cycleTerm_snoc_eq_mul_cycleTerm (T : R → A)
    (hc : ∀ i, τ i.castSucc = (σ i).castSucc) (hl : τ (Fin.last n) = Fin.last n)
    (x : Fin n → R) (y : R) :
    cycleTerm T τ (Fin.snoc x y) = T y * cycleTerm T σ x := by
  rw [cycleTerm_def, filter_isCycleMin_of_fix hc hl, Finset.prod_insert (by simp),
    Finset.prod_map, Perm.cycleProduct_of_isFixedPt _ hl, Fin.snoc_last, cycleTerm_def]
  simp [cycleProduct_castSucc_of_forall _ (forall_of_fix hc _)]

end Insert

end TauCeti
