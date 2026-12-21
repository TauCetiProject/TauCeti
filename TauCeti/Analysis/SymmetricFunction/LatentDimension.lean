/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# The latent dimension of a sum decomposition of the maximum

A *sum decomposition* of a function `f` of `M` real numbers is a pair of maps `φ : ℝ → F` and
`ρ : F → ℝ` with `f x = ρ (∑ i, φ (x i))` for every `x : Fin M → ℝ`; the space `F` is the
*latent space*. By `TauCeti.invariant_iff_exists_continuous_comp_powerSum`, every continuous
permutation-invariant function of `M` reals has such a decomposition with latent space `ℝ^M` and
both maps continuous. This file shows that `M` latent dimensions are also necessary: if the
maximum of `M` reals is `ρ (∑ i, φ (x i))` with `φ` continuous and `F` a finite-dimensional real
normed space, then `M ≤ finrank ℝ F`, whatever the map `ρ` is.

The latent sum `x ↦ ∑ i, φ (x i)` must then be injective on nondecreasing tuples
(`TauCeti.injOn_sum_of_iSup_eq`), for any `φ`. If two nondecreasing tuples have the same latent
sum and agree after position `j`, replacing all their entries after `j` by one common value at
most `x j` and `y j` keeps the latent sums equal, and turns `x j` and `y j` into the two maxima.
The strictly increasing tuples form a nonempty open subset of `ℝ^M`, so invariance of dimension
(`IsOpen.finrank_le_of_continuousOn_of_injOn`) bounds `M` once `φ` is continuous.

The continuity of `φ` cannot be dropped: an injection of `ℝ` into a Hamel basis of `ℝ` over `ℚ`
is a map `φ : ℝ → ℝ` whose sums over `M` points determine the multiset of points, so the maximum
factors through them.

## Main results

* `TauCeti.injOn_sum_of_iSup_eq`: if the maximum factors through the latent sum, the latent sum
  is injective on nondecreasing tuples.
* `TauCeti.le_finrank_of_iSup_eq`: if the maximum of `M` reals factors through the latent sum of
  a continuous `φ : ℝ → F`, then `M ≤ finrank ℝ F`.
* `TauCeti.not_exists_sum_decomposition_iSup`: if `N < M`, the maximum of `M` reals is not
  `ρ (∑ i, φ (x i))` for any continuous `φ : ℝ → ℝ^N` and any `ρ`.

## References

* E. Wagstaff, F. B. Fuchs, M. Engelcke, I. Posner, M. A. Osborne, *On the limitations of
  representing functions on sets*, ICML 2019,
  [arXiv:1901.09006v2](https://arxiv.org/abs/1901.09006v2), Theorem 4.1 and Lemma 4.2. There
  `ρ` is continuous and the decomposition is assumed on sets of every size; here `ρ` is
  arbitrary and only `M` points are used.
-/

public section

open Module

namespace TauCeti

section Injective

variable {M : ℕ}

/-- Replacing the entries of a nondecreasing tuple after position `j` by a value at most its
`j`-th entry leaves the `j`-th entry as the maximum. -/
private theorem iSup_ite_le_eq {z : Fin M → ℝ} (hz : Monotone z) {j : Fin M} {t : ℝ}
    (ht : t ≤ z j) : ⨆ i, (if i ≤ j then z i else t) = z j := by
  have : Nonempty (Fin M) := ⟨j⟩
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le j ?_)
  · split_ifs with hi
    exacts [hz hi, ht]
  · simp

/-- If the maximum of `M` reals is `ρ (∑ i, φ (x i))` for every tuple `x`, then the latent sum
`x ↦ ∑ i, φ (x i)` is injective on the nondecreasing tuples. Neither `φ` nor `ρ` need be
continuous. -/
theorem injOn_sum_of_iSup_eq {E : Type*} [AddCommMonoid E] [IsRightCancelAdd E] {φ : ℝ → E}
    {ρ : E → ℝ} (h : ∀ x : Fin M → ℝ, ⨆ i, x i = ρ (∑ i, φ (x i))) :
    {x : Fin M → ℝ | Monotone x}.InjOn fun x ↦ ∑ i, φ (x i) := by
  intro x hx y hy hxy
  replace hxy : ∑ i, φ (x i) = ∑ i, φ (y i) := hxy
  funext j
  -- Downward induction on `j`: the tuples already agree at every position after `j`.
  induction j using WellFoundedGT.induction with | _ j ih
  obtain ⟨t, htx, hty⟩ : ∃ t, t ≤ x j ∧ t ≤ y j := ⟨_, min_le_left _ _, min_le_right _ _⟩
  -- Replacing the entries after `j` by `t` trades their terms for copies of `φ t`; the traded
  -- terms are the same for `x` and for `y`, since `x` and `y` agree there.
  have hsum (z : Fin M → ℝ) : ∑ i, φ (if i ≤ j then z i else t) +
      ∑ i, (if i ≤ j then 0 else φ (z i)) = ∑ i, φ (z i) + ∑ i, (if i ≤ j then 0 else φ t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    exacts [rfl, add_comm _ _]
  have htail : ∑ i, (if i ≤ j then 0 else φ (x i)) = ∑ i, (if i ≤ j then 0 else φ (y i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · rw [ih i (not_le.1 hi)]
  have hx' := hsum x
  rw [htail, hxy, ← hsum y] at hx'
  calc x j = ⨆ i, (if i ≤ j then x i else t) := (iSup_ite_le_eq hx htx).symm
    _ = ⨆ i, (if i ≤ j then y i else t) := by rw [h, h, add_right_cancel hx']
    _ = y j := iSup_ite_le_eq hy hty

end Injective

section Dimension

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {M : ℕ}

/-- **The latent dimension is at least the number of points.** If the maximum of `M` reals is
`ρ (∑ i, φ (x i))` for every tuple `x`, with `φ : ℝ → F` continuous into a finite-dimensional real
normed space and `ρ : F → ℝ` arbitrary, then `M ≤ finrank ℝ F`. -/
theorem le_finrank_of_iSup_eq {φ : ℝ → F} (hφ : Continuous φ) {ρ : F → ℝ}
    (h : ∀ x : Fin M → ℝ, ⨆ i, x i = ρ (∑ i, φ (x i))) : M ≤ finrank ℝ F := by
  have hU : IsOpen {x : Fin M → ℝ | StrictMono x} := by
    simp only [StrictMono, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j)
  simpa using hU.finrank_le_of_continuousOn_of_injOn
    ⟨fun i ↦ (i : ℝ), Nat.strictMono_cast.comp Fin.val_strictMono⟩
    (by fun_prop : Continuous fun x : Fin M → ℝ ↦ ∑ i, φ (x i)).continuousOn
    ((injOn_sum_of_iSup_eq h).mono fun _ hx ↦ hx.monotone)

/-- **Wagstaff–Fuchs–Engelcke–Posner–Osborne, Theorem 4.1.** If `N < M`, the maximum of `M` reals
is not `ρ (∑ i, φ (x i))` for any continuous `φ : ℝ → ℝ^N` and any map `ρ : ℝ^N → ℝ`, continuous
or not. -/
theorem not_exists_sum_decomposition_iSup {N : ℕ} (hNM : N < M) :
    ¬∃ (φ : ℝ → Fin N → ℝ) (ρ : (Fin N → ℝ) → ℝ), Continuous φ ∧
      ∀ x : Fin M → ℝ, ⨆ i, x i = ρ (∑ i, φ (x i)) := by
  rintro ⟨φ, ρ, hφ, h⟩
  have := le_finrank_of_iSup_eq hφ h
  rw [finrank_fin_fun] at this
  omega

end Dimension

end TauCeti
