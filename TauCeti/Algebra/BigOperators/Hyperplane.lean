/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Sums over the parallel hyperplanes of a finite ring

Let `F` be a finite ring with `q` elements, for instance a finite field, and `a : ι → F`. The level
sets of the linear form `u ↦ ∑ᵢ aᵢ uᵢ` partition `F ^ ι` into `q` parallel hyperplanes when some
`aⱼ` is a unit. Translation of the `j`-th coordinate then permutes them transitively, and each of
them is a graph over the hyperplane `uⱼ = 0`. So a function invariant under that translation has the
same sum over each of them as over `uⱼ = 0`, and its sum over all of `F ^ ι` is `q` times its sum
over any one of them.

## Main results

* `IsUnit.sum_filter_sum_mul_eq_sum_filter_apply_eq_zero`: if `aⱼ` is a unit and `g` is invariant
  under translation of the `j`-th coordinate, then `∑_{∑ᵢ aᵢ uᵢ = b} g(u) = ∑_{uⱼ = 0} g(u)`.
* `IsUnit.card_smul_sum_filter_sum_mul_eq`: if `aⱼ` is a unit and `g` is invariant under
  translation of the `j`-th coordinate, then `q • ∑_{∑ᵢ aᵢ uᵢ = b} g(u) = ∑_u g(u)`.
* `TauCeti.sum_filter_sum_mul_eq_pow_mul_prod`: if `aⱼ` is a unit for some `j ∉ T`, then the product
  `∏_{i ∈ T} fᵢ(uᵢ)` sums to `q ^ (r - 1 - #T) ∏_{i ∈ T} ∑_y fᵢ(y)` over `∑ᵢ aᵢ uᵢ = b`, where
  `r` is the number of coordinates.
-/

public section

open Finset

namespace TauCeti

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Ring F] [Fintype F] [DecidableEq F]

/-- If `aⱼ` is a unit and `g` is invariant under translation of the `j`-th coordinate, then `g` has
the same sum over the hyperplane `∑ᵢ aᵢ uᵢ = b` as over the coordinate hyperplane `uⱼ = 0`. -/
theorem _root_.IsUnit.sum_filter_sum_mul_eq_sum_filter_apply_eq_zero
    {M : Type*} [AddCommMonoid M] {a : ι → F} {j : ι}
    (hj : IsUnit (a j)) {g : (ι → F) → M} (hg : ∀ u c, g (u + Pi.single j c) = g u)
    (b : F) : ∑ u : ι → F with ∑ i, a i * u i = b, g u = ∑ u : ι → F with u j = 0, g u := by
  obtain ⟨v, hv⟩ := hj
  have hsum (u : ι → F) (c : F) : ∑ i, a i * (u i + Pi.single (M := fun _ ↦ F) j c i) =
      ∑ i, a i * u i + v * c := by
    simp [mul_add, sum_add_distrib, Pi.single_apply, hv]
  refine sum_nbij' (fun u ↦ u + Pi.single j (-u j))
    (fun u ↦ u + Pi.single j (↑v⁻¹ * (b - ∑ i, a i * u i))) (by simp) (fun u _ ↦ ?_)
    (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun u _ ↦ (hg _ _).symm)
  · simp [hsum]
  · have hc : ↑v⁻¹ * (b - ∑ i, a i * (u i + Pi.single (M := fun _ ↦ F) j (-u j) i)) = u j := by
      rw [hsum, (mem_filter.mp hu).2]
      simp
    simp only [Pi.add_apply]
    simp [hc, add_assoc, ← Pi.single_add]
  · simp [(mem_filter.mp hu).2, add_assoc, ← Pi.single_add]

/-- If `aⱼ` is a unit and `g` is invariant under translation of the `j`-th coordinate, then summing
`g` over all tuples is summing it over the `q` parallel hyperplanes `∑ᵢ aᵢ uᵢ = c`, on each of
which it has the same sum. -/
theorem _root_.IsUnit.card_smul_sum_filter_sum_mul_eq
    {M : Type*} [AddCommMonoid M] {a : ι → F} {j : ι}
    (hj : IsUnit (a j)) {g : (ι → F) → M} (hg : ∀ u c, g (u + Pi.single j c) = g u) (b : F) :
    Fintype.card F • ∑ u : ι → F with ∑ i, a i * u i = b, g u = ∑ u, g u := by
  rw [← sum_fiberwise univ (fun u : ι → F ↦ ∑ i, a i * u i) g]
  simp [hj.sum_filter_sum_mul_eq_sum_filter_apply_eq_zero hg, card_univ]

/-- Over a hyperplane `∑ᵢ aᵢ uᵢ = b` in `r` coordinates with `aⱼ` a unit for some `j ∉ T`, a product
`∏_{i ∈ T} fᵢ(uᵢ)` sums to `q ^ (r - 1 - #T) ∏_{i ∈ T} ∑_y fᵢ(y)`: the coordinates in `T` vary
freely, and so do the others except the `j`-th, which the equation determines. -/
theorem sum_filter_sum_mul_eq_pow_mul_prod {R : Type*} [CommSemiring R] {a : ι → F} {T : Finset ι}
    {j : ι} (hj : j ∉ T) (haj : IsUnit (a j)) (f : ι → F → R) (b : F) :
    ∑ u : ι → F with ∑ i, a i * u i = b, ∏ i ∈ T, f i (u i) =
      (Fintype.card F : R) ^ (Fintype.card ι - 1 - #T) * ∏ i ∈ T, ∑ y, f i y := by
  rw [haj.sum_filter_sum_mul_eq_sum_filter_apply_eq_zero (g := fun u ↦ ∏ i ∈ T, f i (u i))
    (fun u c ↦ prod_congr rfl fun i hi ↦ by
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj), add_zero]) b]
  -- The hyperplane `uⱼ = 0` is a product of sets, so the sum is a product over the coordinates.
  have hprod : ∑ u : ι → F with u j = 0, ∏ i ∈ T, f i (u i) =
      ∏ i, ∑ y ∈ Function.update (fun _ ↦ univ) j {0} i, if i ∈ T then f i y else 1 := by
    rw [prod_univ_sum, Fintype.piFinset_update_singleton_eq_filter_piFinset_eq (fun _ ↦ univ) j
      (mem_univ 0), Fintype.piFinset_univ]
    exact sum_congr rfl fun u _ ↦ by rw [prod_ite_mem, univ_inter]
  have hjT : T ⊆ univ.erase j := fun i hi ↦ mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hj, mem_univ i⟩
  -- The `j`-th factor is `1`, a factor in `T` is `∑ y, f i y`, and every other factor is `q`.
  have hfac_j : ∑ y ∈ Function.update (fun _ ↦ univ) j {0} j, (if j ∈ T then f j y else 1) = 1 := by
    simp [hj]
  have hfac_mem : ∀ i ∈ T, ∑ y ∈ Function.update (fun _ ↦ univ) j {0} i,
      (if i ∈ T then f i y else 1) = ∑ y, f i y := fun i hi ↦ by
    simp [ne_of_mem_of_not_mem hi hj, hi]
  have hfac_not_mem : ∀ i ∈ univ.erase j \ T, ∑ y ∈ Function.update (fun _ ↦ univ) j {0} i,
      (if i ∈ T then f i y else 1) = (Fintype.card F : R) := fun i hi ↦ by
    obtain ⟨hij, hiT⟩ := mem_sdiff.mp hi
    simp [ne_of_mem_erase hij, hiT, card_univ]
  rw [hprod, ← mul_prod_erase univ _ (mem_univ j), hfac_j, one_mul, ← prod_sdiff hjT,
    prod_congr rfl hfac_not_mem, prod_congr rfl hfac_mem, prod_const, card_sdiff_of_subset hjT,
    card_erase_of_mem (mem_univ j), card_univ]

end TauCeti
