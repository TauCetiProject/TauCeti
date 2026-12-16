/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Cover
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.PiLex
import TauCeti.Order.Extension.Linear

/-!
# Sorting permutations by adjacent swaps

Let `ι` be a finite partial order, `α` a linear order, `f : ι → α`, and `P : Equiv.Perm ι → Prop`
a nonempty predicate on permutations. If `P` is preserved whenever two covering elements `i ⋖ j`
out of antitone order (`f (σ i) < f (σ j)`) are swapped via `σ * Equiv.swap i j`, then `P` holds
for some permutation `σ` with `f ∘ σ` antitone (`TauCeti.exists_antitone_of_covBy_swap`).

The proof maximizes `f ∘ σ` in the lexicographic order on `LinearExtension ι → α`: any covering
inversion `i ⋖ j` with `f (σ i) < f (σ j)` satisfies `toLinearExtension i < toLinearExtension j`
and hence strictly increases `f ∘ σ` lexicographically upon swapping. Passing to `αᵒᵈ` yields the
monotone dual, and injectivity of `f` upgrades these to `StrictAnti` and `StrictMono`.

## Main results

* `TauCeti.exists_antitone_of_covBy_swap`: sorting a predicate on `Equiv.Perm ι` to an antitone
  composition `f ∘ σ` by covering (`i ⋖ j`) swaps.
* `TauCeti.exists_monotone_of_covBy_swap`: monotone dual via `αᵒᵈ`.
* `TauCeti.exists_strictAnti_of_covBy_swap` and `TauCeti.exists_strictMono_of_covBy_swap`:
  strictly antitone / monotone forms when `f` is injective.
* `TauCeti.exists_antitone_of_lt_swap` and `TauCeti.exists_monotone_of_lt_swap`: corollaries
  when `P` is closed under swapping arbitrary inversions `i < j`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/General/LinearAlgebra/Eigenvalues.lean`
(`New.exists_antitone_of_swap`, used for `New.IsExponent.exists_sorted` in
`grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean`), generalized from `Fin N` to arbitrary finite
partial orders `ι` and complemented with monotone and strict-order variants.
-/

public section

namespace TauCeti

variable {ι α : Type*} [PartialOrder ι] [DecidableEq ι] [Finite ι] [LinearOrder α]

/-- **Sorting by adjacent swaps (antitone).** If `P : Equiv.Perm ι → Prop` is nonempty and closed
under right-multiplying by `Equiv.swap i j` whenever `i ⋖ j` and `f (σ i) < f (σ j)`, then `P σ`
holds for some `σ` with `f ∘ σ` antitone. -/
theorem exists_antitone_of_covBy_swap (f : ι → α) (P : Equiv.Perm ι → Prop)
    (h_exists : ∃ σ : Equiv.Perm ι, P σ)
    (h_swap : ∀ (σ : Equiv.Perm ι) (i j : ι), i ⋖ j → f (σ i) < f (σ j) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm ι, P σ ∧ Antitone (f ∘ σ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : LocallyFiniteOrder ι := Fintype.toLocallyFiniteOrder
  -- `e` is the identification of `ι` with its linear extension.
  let e : ι ≃ LinearExtension ι := linearExtensionEquiv
  have he (i : ι) : e i = toLinearExtension i := by rw [coe_linearExtensionEquiv]
  let key (σ : Equiv.Perm ι) : Lex (LinearExtension ι → α) := toLex fun x ↦ f (σ (e.symm x))
  obtain ⟨τ, hτ_mem, τ_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter P) key
      (let ⟨σ, hσ⟩ := h_exists; ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ σ, hσ⟩⟩)
  have hτ : P τ := (Finset.mem_filter.1 hτ_mem).2
  refine ⟨τ, hτ, (antitone_iff_forall_covBy (f ∘ τ)).2 fun i j hij ↦ le_of_not_gt fun hlt ↦ ?_⟩
  have hlt_ext : e i < e j := by
    refine lt_of_le_of_ne ?_ (e.injective.ne hij.ne)
    simpa only [he] using toLinearExtension.monotone hij.le
  have hlarger : key τ < key (τ * Equiv.swap i j) := by
    have hswap (x : LinearExtension ι) :
        e.symm (Equiv.swap (e i) (e j) x) = Equiv.swap i j (e.symm x) := by
      rw [← Equiv.symm_trans_swap_trans]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    simpa [key, Function.comp_def, hswap] using
      Pi.lex_desc (f := fun x ↦ f ((τ * Equiv.swap i j) (e.symm x))) hlt_ext.le (by simpa using hlt)
  exact (τ_max _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_swap τ i j hij hlt hτ⟩)).not_gt hlarger

/-- **Sorting by adjacent swaps (monotone).** If `P : Equiv.Perm ι → Prop` is nonempty and closed
under right-multiplying by `Equiv.swap i j` whenever `i ⋖ j` and `f (σ j) < f (σ i)`, then `P σ`
holds for some `σ` with `f ∘ σ` monotone. -/
theorem exists_monotone_of_covBy_swap (f : ι → α) (P : Equiv.Perm ι → Prop)
    (h_exists : ∃ σ : Equiv.Perm ι, P σ)
    (h_swap : ∀ (σ : Equiv.Perm ι) (i j : ι), i ⋖ j → f (σ j) < f (σ i) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm ι, P σ ∧ Monotone (f ∘ σ) :=
  exists_antitone_of_covBy_swap (OrderDual.toDual ∘ f) P h_exists h_swap

/-- Strict antitone variant of `TauCeti.exists_antitone_of_covBy_swap` when `f` is injective. -/
theorem exists_strictAnti_of_covBy_swap {f : ι → α} (hf : Function.Injective f)
    (P : Equiv.Perm ι → Prop) (h_exists : ∃ σ : Equiv.Perm ι, P σ)
    (h_swap : ∀ (σ : Equiv.Perm ι) (i j : ι), i ⋖ j → f (σ i) < f (σ j) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm ι, P σ ∧ StrictAnti (f ∘ σ) := by
  obtain ⟨σ, hP, hanti⟩ := exists_antitone_of_covBy_swap f P h_exists h_swap
  exact ⟨σ, hP, hanti.strictAnti_of_injective (hf.comp σ.injective)⟩

/-- Strict monotone variant of `TauCeti.exists_monotone_of_covBy_swap` when `f` is injective. -/
theorem exists_strictMono_of_covBy_swap {f : ι → α} (hf : Function.Injective f)
    (P : Equiv.Perm ι → Prop) (h_exists : ∃ σ : Equiv.Perm ι, P σ)
    (h_swap : ∀ (σ : Equiv.Perm ι) (i j : ι), i ⋖ j → f (σ j) < f (σ i) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm ι, P σ ∧ StrictMono (f ∘ σ) := by
  obtain ⟨σ, hP, hmono⟩ := exists_monotone_of_covBy_swap f P h_exists h_swap
  exact ⟨σ, hP, hmono.strictMono_of_injective (hf.comp σ.injective)⟩

/-- Corollary of `TauCeti.exists_antitone_of_covBy_swap` when `P` is closed under swapping any
inversion `i < j` with `f (σ i) < f (σ j)`. -/
theorem exists_antitone_of_lt_swap (f : ι → α) (P : Equiv.Perm ι → Prop)
    (h_exists : ∃ σ : Equiv.Perm ι, P σ)
    (h_swap : ∀ (σ : Equiv.Perm ι) (i j : ι), i < j → f (σ i) < f (σ j) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm ι, P σ ∧ Antitone (f ∘ σ) :=
  exists_antitone_of_covBy_swap f P h_exists fun σ i j hij ↦ h_swap σ i j hij.lt

/-- Corollary of `TauCeti.exists_monotone_of_covBy_swap` when `P` is closed under swapping any
inversion `i < j` with `f (σ j) < f (σ i)`. -/
theorem exists_monotone_of_lt_swap (f : ι → α) (P : Equiv.Perm ι → Prop)
    (h_exists : ∃ σ : Equiv.Perm ι, P σ)
    (h_swap : ∀ (σ : Equiv.Perm ι) (i j : ι), i < j → f (σ j) < f (σ i) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm ι, P σ ∧ Monotone (f ∘ σ) :=
  exists_monotone_of_covBy_swap f P h_exists fun σ i j hij ↦ h_swap σ i j hij.lt

end TauCeti
