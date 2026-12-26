/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.Lattice

/-!
# Inclusion-exclusion for surjections

Summing a function `F` of the maps `g : κ → ι` over the maps into the complement `Sᶜ`, with
the sign `(-1)^{#S}`, and then over all subsets `S ⊆ ι`, leaves exactly the sum of `F` over the
surjections `κ → ι`: a map `g` is counted with the weight
`∑_{S ⊆ (range g)ᶜ} (-1)^{#S}`, which is `1` if `g` is onto and `0` otherwise.
When `κ = ι` the surjections are the permutations of `ι`, which is the combinatorial step
behind the polarization identity for multilinear maps.

## Main results

* `TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective`: the signed sum of a
  function `F` over the maps `κ → ι` into the complements `Sᶜ` of the subsets `S ⊆ ι`
  reduces to its sum over the surjections.
* `TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl`: for `κ = ι` these are the permutations
  of `ι`.
-/

public section

open scoped Finset

universe w

namespace TauCeti

variable {ι : Type w} [DecidableEq ι]

/-- **Inclusion-exclusion for surjections.** Summing a function `F` of the maps `g : κ → ι`
over the maps into `Sᶜ`, with the sign `(-1)^{#S}`, and then over all `S ⊆ ι`, leaves exactly
the sum of `F` over the surjections: a map `g` is counted with the weight
`∑_{S ⊆ (range g)ᶜ} (-1)^{#S}`, which is `1` if `g` is onto and `0` otherwise. In particular
the signed sum vanishes when `κ` has fewer elements than `ι`. -/
theorem sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective {R N κ : Type*} [Ring R]
    [AddCommMonoid N] [Module R N] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : (κ → ι) → N) :
    ∑ S : Finset ι, (-1 : R) ^ #S • ∑ g ∈ Fintype.piFinset (fun _ : κ => Sᶜ), F g =
      ∑ g : κ → ι with Function.Surjective g, F g := by
  -- This is Mathlib's inclusion-exclusion for the sets of maps avoiding a point `i`; `N` is a group
  -- because `-1` acts on it.
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  let avoiding (i : ι) : Finset (κ → ι) := {g | ∀ k, g k ≠ i}
  have hsurj : (Finset.univ.inf fun i => (avoiding i)ᶜ) =
      Finset.univ.filter Function.Surjective := by
    ext g
    simp [avoiding, Finset.mem_inf, Function.Surjective]
  have havoid (S : Finset ι) : S.inf avoiding = Fintype.piFinset fun _ => Sᶜ := by
    ext g
    simp only [avoiding, Finset.mem_inf, Finset.mem_filter_univ, Fintype.mem_piFinset,
      Finset.mem_compl]
    grind
  rw [← hsurj, Finset.inclusion_exclusion_sum_inf_compl, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [havoid, ← Int.cast_smul_eq_zsmul R]
  simp

/-- **The combinatorial core of polarization.** For maps from `ι` to itself, the signed sum of
`TauCeti.sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective` leaves exactly the sum of
`F` over the permutations of `ι`. -/
theorem sum_neg_one_pow_card_smul_sum_piFinset_compl {R N : Type*} [Ring R] [AddCommMonoid N]
    [Module R N] [Fintype ι] (F : (ι → ι) → N) :
    ∑ S : Finset ι, (-1 : R) ^ #S • ∑ g ∈ Fintype.piFinset (fun _ : ι => Sᶜ), F g =
      ∑ σ : Equiv.Perm ι, F σ := by
  rw [sum_neg_one_pow_card_smul_sum_piFinset_compl_eq_sum_surjective]
  refine (Finset.sum_bij (fun (σ : Equiv.Perm ι) _ => (σ : ι → ι))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩)
    (fun σ _ τ _ h => Equiv.coe_fn_injective h) (fun g hg => ?_) fun σ _ => rfl).symm
  exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp (Finset.mem_filter.mp hg).2),
    Finset.mem_univ _, rfl⟩

end TauCeti
