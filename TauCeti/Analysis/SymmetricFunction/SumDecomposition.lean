/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SymmetricFunction.LatentDimension
public import TauCeti.Analysis.SymmetricFunction.PowerSum
import TauCeti.Topology.Order.Lattice

/-!
# The least latent dimension of continuous sum decompositions

A *sum decomposition* of a function `f` of a finite family of reals indexed by `ι` through a latent
space `F` is a pair of maps `φ : ℝ → F` and `ρ : F → Y` with `f x = ρ (∑ i, φ (x i))` for every
`x : ι → ℝ`. This file shows that, among finite-dimensional real normed spaces `F`, continuous sum
decompositions of every continuous permutation-invariant function exist exactly when
`Fintype.card ι ≤ finrank ℝ F`, and that the maximum of the family already needs that many
dimensions.

The two directions come from two earlier results. Write `M` for the cardinality of `ι`. If
`M ≤ finrank ℝ F`, an injective linear map `L : ℝ^M → F` with a linear left inverse `P` turns the
decomposition through the power sums, `f = ρ ∘ powerSum M`
(`TauCeti.invariant_iff_exists_continuous_comp_powerSum`), into one through `F`: take
`φ t = L (t, t ^ 2, …, t ^ M)` and `ρ ∘ P`. Conversely, the maximum is continuous and invariant, and
its sum decompositions with `φ` continuous need `M ≤ finrank ℝ F` whatever `ρ` is
(`Continuous.le_finrank_of_iSup_eq`).

## Main results

* `TauCeti.exists_continuous_sum_decomposition_of_le`: if `Fintype.card ι ≤ finrank ℝ F`, every
  continuous permutation-invariant `f : (ι → ℝ) → Y` is `ρ (∑ i, φ (x i))` with `φ : ℝ → F` and
  `ρ : F → Y` continuous. Here `F` can be any finite-dimensional Hausdorff real topological vector
  space.
* `TauCeti.exists_continuous_sum_decomposition_iSup_iff`: the maximum of a family of reals indexed
  by `ι` has a continuous sum decomposition through `F` if and only if
  `Fintype.card ι ≤ finrank ℝ F`.
* `TauCeti.forall_exists_continuous_sum_decomposition_iff`: every continuous
  permutation-invariant real function on `ι → ℝ` has a continuous sum decomposition through `F`
  if and only if `Fintype.card ι ≤ finrank ℝ F`. So the number of points is the least latent
  dimension that works for all of them.

## References

* E. Wagstaff, F. B. Fuchs, M. Engelcke, I. Posner, M. A. Osborne, *On the limitations of
  representing functions on sets*, ICML 2019,
  [arXiv:1901.09006v2](https://arxiv.org/abs/1901.09006v2), Theorems 4.1 and 4.3.
-/

public section

open Module

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Continuous sum decompositions through a large enough latent space.** Let `F` be a
finite-dimensional Hausdorff real topological vector space with `Fintype.card ι ≤ finrank ℝ F`.
Every continuous function `f` of a family of reals indexed by `ι`, with values in any topological
space `Y`, that is invariant under permutations of the coordinates is `f x = ρ (∑ i, φ (x i))`
for continuous maps `φ : ℝ → F` and `ρ : F → Y`. -/
theorem exists_continuous_sum_decomposition_of_le {F Y : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    [FiniteDimensional ℝ F] [TopologicalSpace Y] (hι : Fintype.card ι ≤ finrank ℝ F)
    {f : (ι → ℝ) → Y} (hf : Continuous f)
    (hinv : ∀ (σ : Equiv.Perm ι) (x : ι → ℝ), f (x ∘ σ) = f x) :
    ∃ (φ : ℝ → F) (ρ : F → Y), Continuous φ ∧ Continuous ρ ∧
      ∀ x : ι → ℝ, f x = ρ (∑ i, φ (x i)) := by
  -- Enumerate `ι` and decompose the reindexed function through the power sums.
  let e := Fintype.equivFin ι
  obtain ⟨ρ, hρ, hfρ⟩ := (invariant_iff_exists_continuous_comp_powerSum
    (f := fun y ↦ f (y ∘ e)) (by fun_prop)).1 fun σ y ↦ by
      simpa [Function.comp_def] using hinv ((e.trans σ).trans e.symm) (y ∘ e)
  -- Embed the space of power sums linearly in `F`, with a linear left inverse `P`.
  obtain ⟨L, hL⟩ := finrank_le_iff_exists_linearMap.1
    (show finrank ℝ (Fin (Fintype.card ι) → ℝ) ≤ finrank ℝ F by simpa using hι)
  obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  refine ⟨fun t ↦ L fun q ↦ t ^ ((q : ℕ) + 1), ρ ∘ P,
    L.continuous_of_finiteDimensional.comp (continuous_pi fun q ↦ continuous_pow _),
    hρ.comp P.continuous_of_finiteDimensional, fun x ↦ ?_⟩
  -- `P` maps the latent sum to the power sums of `x`.
  have hPL (v : Fin (Fintype.card ι) → ℝ) : P (L v) = v := LinearMap.congr_fun hP v
  have hx : f x = ρ (powerSum _ (x ∘ e.symm)) := by
    simpa [Function.comp_def] using congrFun hfρ (x ∘ e.symm)
  rw [hx, Function.comp_apply, ← map_sum, hPL]
  congr 1
  funext q
  simpa [Finset.sum_apply] using e.symm.sum_comp fun i ↦ x i ^ ((q : ℕ) + 1)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The least latent dimension for the maximum.** The maximum of a family of reals indexed by
`ι` is `ρ (∑ i, φ (x i))` for continuous maps `φ : ℝ → F` and `ρ : F → ℝ` if and only if
`Fintype.card ι ≤ finrank ℝ F`. By `Continuous.le_finrank_of_iSup_eq`, the bound is necessary even
when `ρ` is not required to be continuous. -/
theorem exists_continuous_sum_decomposition_iSup_iff :
    (∃ (φ : ℝ → F) (ρ : F → ℝ), Continuous φ ∧ Continuous ρ ∧
      ∀ x : ι → ℝ, ⨆ i, x i = ρ (∑ i, φ (x i))) ↔ Fintype.card ι ≤ finrank ℝ F := by
  refine ⟨fun ⟨φ, ρ, hφ, _, h⟩ ↦ hφ.le_finrank_of_iSup_eq h, fun hι ↦ ?_⟩
  exact exists_continuous_sum_decomposition_of_le hι
    (continuous_ciSup_of_finite fun i ↦ continuous_apply i) fun σ x ↦ σ.iSup_comp

/-- **The least latent dimension for all continuous invariant functions.** Every continuous
real function of a family of reals indexed by `ι` that is invariant under permutations of the
coordinates is `ρ (∑ i, φ (x i))` for continuous maps `φ : ℝ → F` and `ρ : F → ℝ` if and only if
`Fintype.card ι ≤ finrank ℝ F`. -/
theorem forall_exists_continuous_sum_decomposition_iff :
    (∀ f : (ι → ℝ) → ℝ, Continuous f →
      (∀ (σ : Equiv.Perm ι) (x : ι → ℝ), f (x ∘ σ) = f x) →
        ∃ (φ : ℝ → F) (ρ : F → ℝ), Continuous φ ∧ Continuous ρ ∧
          ∀ x : ι → ℝ, f x = ρ (∑ i, φ (x i))) ↔ Fintype.card ι ≤ finrank ℝ F := by
  refine ⟨fun h ↦ exists_continuous_sum_decomposition_iSup_iff.1 <|
    h _ (continuous_ciSup_of_finite fun i ↦ continuous_apply i) fun σ x ↦ σ.iSup_comp,
    fun hι f hf hinv ↦ exists_continuous_sum_decomposition_of_le hι hf hinv⟩

end TauCeti
