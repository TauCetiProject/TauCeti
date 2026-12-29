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
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.GroupTheory.Perm.Cycle.Insert.Last
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit

/-!
# Products along the cycles of a permutation

For a permutation `σ` of `α` and a family `x : α → R` in a monoid, the cycle product
`σ.cycleProduct x i` is the product `x_i x_{σ i} ⋯` along the cycle of `σ` through `i`, read
starting at `i`. For `α = Fin n` and a function `T : R → A` to a commutative monoid, the cycle term
`T^σ(x) = ∏ T(x_{j₁} ⋯ x_{jₛ})` is the product over the cycles `(j₁ … jₛ)` of `σ`, fixed points
included, each cycle read from its least element `i` in the order `i, σ i, σ² i, …`.

When `T(ab) = T(ba)`, `T` of a cycle product does not depend on where the cycle is read from, so
the cycle term is unchanged by relabelling the entries.

For a permutation of a finite set and entries in a finite group, the cycle products read from points
on different cycles are equidistributed: every tuple of values is attained by the same number of
families of entries.

## Main declarations

* `Equiv.Perm.cycleProduct σ x i`: the product `x_i x_{σ i} ⋯ x_{σ^(k-1) i}` along the cycle of
  `i`, where `k` is the minimal period of `i`.
* `Equiv.Perm.map_cycleProduct_eq_of_sameCycle`: for `T(ab) = T(ba)`, `T` of the cycle product
  is the same at all points of a cycle.
* `Equiv.Perm.card_filter_cycleProduct_eq`, `Equiv.Perm.sum_comp_cycleProduct`: the number of
  families of entries in a finite group with prescribed cycle products at points on different
  cycles, and the sum over all families of a function of these cycle products.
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

variable {R : Type*} [Monoid R] {α : Type*}

/-- The product `x_i x_{σ i} ⋯ x_{σ^(k-1) i}` of the entries of `x` along the cycle of `σ`
through `i`, read starting at `i`, where `k` is the minimal period of `i` under `σ`. If that cycle
is infinite, then `k = 0` and the product is `1`. -/
def cycleProduct (σ : Perm α) (x : α → R) (i : α) : R :=
  (List.ofFn fun k : Fin (minimalPeriod σ i) ↦ x ((σ ^ (k : ℕ)) i)).prod

theorem cycleProduct_def (σ : Perm α) (x : α → R) (i : α) :
    σ.cycleProduct x i =
      (List.ofFn fun k : Fin (minimalPeriod σ i) ↦ x ((σ ^ (k : ℕ)) i)).prod :=
  (rfl)

/-- At a fixed point `i` of `σ` the cycle product is the entry `x i`. -/
theorem cycleProduct_of_isFixedPt {σ : Perm α} (x : α → R) {i : α}
    (hi : IsFixedPt σ i) : σ.cycleProduct x i = x i := by
  have h : minimalPeriod σ i = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hi
  rw [cycleProduct_def, List.ofFn_congr h]
  simp

/-- For the identity permutation the cycle product at `i` is `x i`. -/
@[simp]
theorem cycleProduct_one (x : α → R) (i : α) : (1 : Perm α).cycleProduct x i = x i :=
  cycleProduct_of_isFixedPt x (by simp [IsFixedPt])

/-- For the transposition of `i ≠ j`, the cycle product starting at `i` is `x i * x j`. -/
theorem cycleProduct_swap_left [DecidableEq α] (x : α → R) {i j : α} (hij : i ≠ j) :
    (swap i j).cycleProduct x i = x i * x j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : minimalPeriod (swap i j) i = 2 :=
    minimalPeriod_eq_prime (p := 2) (by simp [IsPeriodicPt, IsFixedPt])
      (by simpa [IsFixedPt, swap_apply_left] using hij.symm)
  rw [cycleProduct_def, List.ofFn_congr h]
  simp [List.ofFn_succ, pow_succ]

/-- For the transposition of `i ≠ j`, the cycle product starting at `j` is `x j * x i`. -/
theorem cycleProduct_swap_right [DecidableEq α] (x : α → R) {i j : α} (hij : i ≠ j) :
    (swap i j).cycleProduct x j = x j * x i := by
  rw [swap_comm, cycleProduct_swap_left x hij.symm]

/-- Relabelling the entries along `τ` relabels the cycle products. -/
theorem cycleProduct_conj (σ τ : Perm α) (x : α → R) (i : α) :
    (τ * σ * τ⁻¹).cycleProduct (x ∘ ⇑τ⁻¹) (τ i) = σ.cycleProduct x i := by
  have h : minimalPeriod (τ * σ * τ⁻¹) (τ i) = minimalPeriod σ i :=
    Semiconj.minimalPeriod_eq_of_injective (fun x ↦ by simp) τ.injective i
  rw [cycleProduct_def, cycleProduct_def, List.ofFn_congr h]
  simp only [conj_pow, mul_apply, coe_inv, symm_apply_apply, comp_apply, Fin.val_cast]

/-- If `T(ab) = T(ba)`, then `T` of the cycle product does not depend on the starting point:
reading the cycle from `σ i` instead of `i` rotates the product. -/
theorem map_cycleProduct_apply {β : Type*} {T : R → β}
    (hT : ∀ a b, T (a * b) = T (b * a))
    (σ : Perm α) (x : α → R) (i : α) :
    T (σ.cycleProduct x (σ i)) = T (σ.cycleProduct x i) := by
  have hσi : minimalPeriod σ (σ i) = minimalPeriod σ i :=
    (sameCycle_apply_left.mpr (SameCycle.refl σ i)).minimalPeriod_eq
  rcases hm : minimalPeriod σ i with _ | m
  · rw [cycleProduct_def, cycleProduct_def, List.ofFn_congr (hσi.trans hm), List.ofFn_congr hm,
      List.ofFn_zero, List.ofFn_zero]
  have hm' : minimalPeriod σ (σ i) = m + 1 := hσi.trans hm
  have hper : (σ ^ (m + 1)) i = i := by
    rw [← hm, ← iterate_eq_pow]
    exact isPeriodicPt_minimalPeriod σ i
  rw [cycleProduct_def, cycleProduct_def, List.ofFn_congr hm', List.ofFn_congr hm,
    List.ofFn_succ', List.ofFn_succ, List.prod_concat, List.prod_cons, hT]
  simp [← mul_apply, ← pow_succ, hper]

/-- If `T(ab) = T(ba)`, then `T` of the cycle product is the same at all points of a cycle. -/
theorem map_cycleProduct_eq_of_sameCycle {β : Type*} {T : R → β}
    (hT : ∀ a b, T (a * b) = T (b * a)) {σ : Perm α} (x : α → R) {i j : α}
    (hij : σ.SameCycle i j) : T (σ.cycleProduct x i) = T (σ.cycleProduct x j) := by
  obtain ⟨k, rfl⟩ := hij
  induction k with
  | zero => simp
  | succ k ih => rw [add_comm, zpow_add, zpow_one, mul_apply, map_cycleProduct_apply hT, ih]
  | pred k ih =>
    rw [ih, ← map_cycleProduct_apply hT σ x ((σ ^ (-(k : ℤ) - 1)) i), ← mul_apply, mul_self_zpow,
      sub_add_cancel]

/-- A monoid homomorphism applied entrywise maps cycle products to cycle products. -/
theorem cycleProduct_comp {R' F : Type*} [Monoid R'] [FunLike F R R'] [MonoidHomClass F R R']
    (f : F) (σ : Perm α) (x : α → R) (i : α) :
    σ.cycleProduct (f ∘ x) i = f (σ.cycleProduct x i) := by
  simp [cycleProduct_def, map_list_prod, List.map_ofFn, Function.comp_def]

/-- Changing the entries off the orbit of `i` does not change the cycle product at `i`. -/
theorem cycleProduct_congr {σ : Perm α} {x x' : α → R} {i : α}
    (h : ∀ j : ℕ, x ((σ ^ j) i) = x' ((σ ^ j) i)) : σ.cycleProduct x i = σ.cycleProduct x' i := by
  simp only [cycleProduct_def, h]

/-- If `u` is `1` at every point of the cycle of `i` other than `i`, then multiplying the entries by
those of `u` on the left multiplies the cycle product read from `i` by `u i` on the left. -/
theorem cycleProduct_mul_of_forall_ne_eq_one [Finite α] (σ : Perm α) {u : α → R} (x : α → R)
    {i : α} (hu : ∀ j, σ.SameCycle i j → j ≠ i → u j = 1) :
    σ.cycleProduct (u * x) i = u i * σ.cycleProduct x i := by
  obtain ⟨p, hp⟩ := σ.exists_minimalPeriod_eq_succ i
  have htail (j : Fin p) : u ((σ ^ (j + 1 : ℕ)) i) = 1 :=
    hu _ (SameCycle.refl σ i).pow_right (pow_apply_ne_self_of_pos_of_lt_minimalPeriod
      (Nat.succ_ne_zero _) (by rw [hp]; omega))
  simp [cycleProduct_def, List.ofFn_congr hp, List.ofFn_succ, htail, mul_assoc]

/-- Multiplying the entry at `i` by `a` on the left multiplies the cycle product read from `i` by
`a` on the left. -/
theorem cycleProduct_update_mul_self [Finite α] [DecidableEq α] (σ : Perm α) (x : α → R) (a : R)
    (i : α) :
    σ.cycleProduct (update x i (a * x i)) i = a * σ.cycleProduct x i := by
  have h : update x i (a * x i) = Pi.mulSingle i a * x := by
    ext j
    obtain rfl | hj := eq_or_ne j i <;> simp [*]
  rw [h, cycleProduct_mul_of_forall_ne_eq_one σ x fun j _ hj ↦ Pi.mulSingle_eq_of_ne hj _,
    Pi.mulSingle_eq_same]

section Equidistribution

/-! ### Equidistribution of cycle products

Fix points `r k` on different cycles of a permutation `σ` of a finite set `α`. When the entries
range over all families `α → D` in a finite group, the cycle products read from the points `r k`
take every value in `κ → D` equally often. -/

variable {D κ : Type*} [Group D] [Fintype D] [Fintype α] [DecidableEq α] [Fintype κ]

/-- For points `r k` on different cycles of `σ`, the number of families `x : α → D` with prescribed
cycle products at the points `r k` is `|D| ^ (|α| - |κ|)`. -/
theorem card_filter_cycleProduct_eq [DecidableEq D] (σ : Perm α) {r : κ → α}
    (hr : Pairwise fun k l ↦ ¬σ.SameCycle (r k) (r l)) (g : κ → D) :
    Finset.card {x : α → D | ∀ k, σ.cycleProduct x (r k) = g k} =
      Fintype.card D ^ (Fintype.card α - Fintype.card κ) := by
  classical
  have hinj : Injective r := fun k l h ↦ by_contra fun hkl ↦ hr hkl (h ▸ SameCycle.refl σ (r k))
  let N (g : κ → D) : ℕ := Finset.card {x : α → D | (fun k ↦ σ.cycleProduct x (r k)) = g}
  -- Multiplying the entry at each `r k` by `g k` on the left maps the fibre over `1` to the one
  -- over `g`.
  have hN (g : κ → D) : N 1 = N g := by
    refine Finset.card_equiv (Equiv.mulLeft (extend r g 1)) fun x ↦ ?_
    have hx (k : κ) : σ.cycleProduct (extend r g 1 * x) (r k) = g k * σ.cycleProduct x (r k) := by
      rw [cycleProduct_mul_of_forall_ne_eq_one, hinj.extend_apply]
      refine fun j hj hjk ↦ extend_apply' _ _ _ ?_
      rintro ⟨l, rfl⟩
      exact hr (fun hkl ↦ hjk (congrArg r hkl.symm)) hj
    simp [funext_iff, hx]
  have hsum : Fintype.card D ^ Fintype.card κ * N g = Fintype.card D ^ Fintype.card α := by
    have h := (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := fun (x : α → D) k ↦ σ.cycleProduct x (r k)) (by simp)).trans
        (Finset.sum_const_nat fun b _ ↦ (hN b).symm.trans (hN g))
    simpa using h.symm
  rw [← pow_mul_pow_sub _ (Fintype.card_le_of_injective r hinj)] at hsum
  simpa [N, funext_iff] using Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) hsum

/-- For points `r k` on different cycles of `σ`, summing a function of the cycle products at the
points `r k` over all families of entries `α → D` is summing it over `κ → D`, up to the factor
`|D| ^ (|α| - |κ|)`. -/
theorem sum_comp_cycleProduct [DecidableEq κ] {S : Type*} [AddCommMonoid S] (σ : Perm α)
    {r : κ → α} (hr : Pairwise fun k l ↦ ¬σ.SameCycle (r k) (r l)) (G : (κ → D) → S) :
    ∑ x : α → D, G (fun k ↦ σ.cycleProduct x (r k)) =
      Fintype.card D ^ (Fintype.card α - Fintype.card κ) • ∑ g, G g := by
  classical
  rw [← Finset.sum_fiberwise' _ (fun x k ↦ σ.cycleProduct x (r k)) G, ← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_const, ← card_filter_cycleProduct_eq σ hr g]
  simp only [funext_iff]

end Equidistribution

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
inserted, and their least elements are the same (`TauCeti.GroupTheory.Perm.Cycle.Insert.Last`). -/

variable {σ : Perm (Fin n)} {τ : Perm (Fin (n + 1))} {k : Fin n}

private theorem cycleProduct_castSucc_of_forall (x : Fin (n + 1) → R)
    {i : Fin n} (h : ∀ j : ℕ, τ ((σ ^ j) i).castSucc = ((σ ^ (j + 1)) i).castSucc) :
    τ.cycleProduct x i.castSucc = σ.cycleProduct (x ∘ Fin.castSucc) i := by
  rw [Perm.cycleProduct_def, Perm.cycleProduct_def,
    List.ofFn_congr (Perm.minimalPeriod_castSucc_of_forall h)]
  simp [Perm.pow_apply_castSucc_of_forall h]

private theorem cycleProduct_last_of_insert (x : Fin (n + 1) → R)
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) :
    τ.cycleProduct x (Fin.last n) = x (Fin.last n) * σ.cycleProduct (x ∘ Fin.castSucc) k := by
  rw [Perm.cycleProduct_def, Perm.cycleProduct_def,
    List.ofFn_congr (Perm.minimalPeriod_last_of_insert hc hl), List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun j ↦ by simp [Perm.pow_succ_apply_last_of_insert hc hl j.isLt])

/-- Inserting a new last point into `σ` just before `k`: the cycle term at `Fin.snoc x y`
is the cycle term of `σ` at the tuple in which `x k` is replaced by `y * x k`. -/
theorem cycleTerm_snoc_eq_cycleTerm_update {T : R → A} (hT : ∀ a b, T (a * b) = T (b * a))
    (hc : ∀ i, τ i.castSucc = if σ i = k then Fin.last n else (σ i).castSucc)
    (hl : τ (Fin.last n) = k.castSucc) (x : Fin n → R) (y : R) :
    cycleTerm T τ (Fin.snoc x y) = cycleTerm T σ (update x k (y * x k)) := by
  rw [cycleTerm_def, Perm.filter_isCycleMin_of_insert hc hl, Finset.prod_map, cycleTerm_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fin.coe_castSuccEmb]
  by_cases hki : σ.SameCycle k i
  · rw [Perm.map_cycleProduct_eq_of_sameCycle hT _
      ((Perm.sameCycle_last_castSucc_iff_of_insert hc hl i).mpr hki).symm,
      cycleProduct_last_of_insert _ hc hl, Perm.map_cycleProduct_eq_of_sameCycle hT _ hki.symm,
      Perm.cycleProduct_update_mul_self, Fin.snoc_last, Fin.snoc_comp_castSucc]
  · rw [cycleProduct_castSucc_of_forall _ (Perm.apply_castSucc_pow_apply_of_insert hc hki),
      Fin.snoc_comp_castSucc]
    refine congrArg T (Perm.cycleProduct_congr fun j ↦ (update_of_ne (fun h ↦ hki ?_) _ _).symm)
    exact Perm.SameCycle.symm ⟨(j : ℤ), by simpa using h⟩

/-- Adding a new fixed last point to `σ`: the cycle term at `Fin.snoc x y` is `T y` times the
cycle term of `σ` at `x`. -/
theorem cycleTerm_snoc_eq_mul_cycleTerm (T : R → A)
    (hc : ∀ i, τ i.castSucc = (σ i).castSucc) (hl : τ (Fin.last n) = Fin.last n)
    (x : Fin n → R) (y : R) :
    cycleTerm T τ (Fin.snoc x y) = T y * cycleTerm T σ x := by
  rw [cycleTerm_def, Perm.filter_isCycleMin_of_fix hc hl, Finset.prod_insert (by simp),
    Finset.prod_map, Perm.cycleProduct_of_isFixedPt _ hl, Fin.snoc_last, cycleTerm_def]
  simp [cycleProduct_castSucc_of_forall _ (Perm.apply_castSucc_pow_apply_of_fix hc _)]

end Insert

end TauCeti
