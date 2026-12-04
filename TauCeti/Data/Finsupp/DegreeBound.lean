/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Ideal
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Order.Filter.Finite

/-!
# Degree bounds for monomial ideals

A monomial ideal in finitely many variables `σ` is a semigroup ideal `M` of exponents
`σ →₀ ℕ` (an `AddSemigroupIdeal`), and the monomials of a given degree that it omits are
called standard. Fix degrees `e j` and counts `c j` for `j ∈ ℕ`. A number `d` is a *degree bound*
for them if every monomial ideal that omits at most `c j` monomials of degree `e j` for each
`j ≤ d` does so for every `j`. So the conditions in finitely many degrees control all of them.

In finitely many variables every large enough `d` is a degree bound, because monomial ideals
satisfy the ascending chain condition (Dickson's lemma).

With the degrees `e j = r ^ j`, this is the bound on the degrees at which the ideals of theta
vectors are read in the construction of PEL data and the flat closure of theta points.

## Main definitions

* `TauCeti.IsMonomialDegreeBound σ e c d`: `d` is a degree bound for monomial ideals in the
  variables `σ` with degrees `e` and counts `c`.

## Main results

* `TauCeti.IsMonomialDegreeBound.mono`: a number above a degree bound is a degree bound.
* `TauCeti.eventually_isMonomialDegreeBound`: in finitely many variables, every large enough
  number is a degree bound.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/Shimura/ThetaModuli/FlatClosure.lean`
  (`New.Variety.ThetaNull.IsCutDegree`, `New.Variety.ThetaNull.eventually_isCutDegree`); Apache
  2.0, Copyright 2026 Anthropic, PBC. The definition and the proof follow those declarations, with
  the degrees `r ^ j` replaced by any degrees `e j`.
-/

public section

open Filter Finsupp Set

namespace TauCeti

variable (σ : Type*) (e c : ℕ → ℕ)

/-- `d` is a **degree bound** for monomial ideals in the variables `σ`, with degrees `e` and counts
`c`: every monomial ideal `M` that omits at most `c j` monomials of degree `e j` for each `j ≤ d`
does so for every `j`. Here a monomial ideal is a semigroup ideal of exponents `σ →₀ ℕ`. -/
def IsMonomialDegreeBound (d : ℕ) : Prop :=
  ∀ M : AddSemigroupIdeal (σ →₀ ℕ),
    (∀ j ≤ d, ({f | f.degree = e j} \ M : Set (σ →₀ ℕ)).ncard ≤ c j) →
      ∀ j, ({f | f.degree = e j} \ M : Set (σ →₀ ℕ)).ncard ≤ c j

variable {σ e c}

theorem isMonomialDegreeBound_iff {d : ℕ} :
    IsMonomialDegreeBound σ e c d ↔ ∀ M : AddSemigroupIdeal (σ →₀ ℕ),
      (∀ j ≤ d, ({f | f.degree = e j} \ M : Set (σ →₀ ℕ)).ncard ≤ c j) →
        ∀ j, ({f | f.degree = e j} \ M : Set (σ →₀ ℕ)).ncard ≤ c j :=
  Iff.rfl

/-- A number above a degree bound is a degree bound. -/
theorem IsMonomialDegreeBound.mono {d d' : ℕ} (h : IsMonomialDegreeBound σ e c d) (hd : d ≤ d') :
    IsMonomialDegreeBound σ e c d' :=
  fun M hM ↦ h M fun j hj ↦ hM j (hj.trans hd)

variable (σ e c)

/-- **Existence of degree bounds.** In finitely many variables `σ`, every large enough `d` is a
degree bound for monomial ideals with degrees `e` and counts `c`. -/
theorem eventually_isMonomialDegreeBound [Finite σ] :
    ∀ᶠ d in atTop, IsMonomialDegreeBound σ e c d := by
  -- `Few M j`: the ideal `M` omits at most `c j` monomials of degree `e j`.
  let Few (M : AddSemigroupIdeal (σ →₀ ℕ)) (j : ℕ) : Prop :=
    ({f | f.degree = e j} \ M : Set (σ →₀ ℕ)).ncard ≤ c j
  -- Noetherian induction on a monomial ideal `N` below the ideal `M` of the statement.
  suffices h : ∀ N : AddSemigroupIdeal (σ →₀ ℕ), ∀ᶠ d in atTop,
      ∀ M ≥ N, (∀ j ≤ d, Few M j) → ∀ j, Few M j from
    (h ⊥).mono fun d hd M ↦ hd M bot_le
  intro N
  induction N using WellFoundedGT.induction with | ind N ih => ?_
  by_cases hN : ∀ j, Few N j
  · -- a larger ideal omits fewer monomials
    exact .of_forall fun d M hNM _ j ↦
      (ncard_le_ncard (sdiff_subset_sdiff_right hNM) ((finite_of_degree_eq _).sdiff)).trans (hN j)
  obtain ⟨j, hj⟩ := not_forall.mp hN
  -- adding to `N` a monomial of degree `e j` that it omits gives a strictly larger ideal
  have hlt (m : σ →₀ ℕ) (hm : m ∈ {f | f.degree = e j} \ (N : Set (σ →₀ ℕ))) :
      N < N ⊔ AddSemigroupIdeal.closure {m} :=
    left_lt_sup.mpr fun hle ↦ hm.2 (AddSemigroupIdeal.closure_le.mp hle (mem_singleton m))
  -- one bound serves for the finitely many ideals so obtained
  have hlarger : ∀ᶠ d in atTop, ∀ m ∈ {f | f.degree = e j} \ (N : Set (σ →₀ ℕ)),
      ∀ M ≥ N ⊔ AddSemigroupIdeal.closure {m}, (∀ j ≤ d, Few M j) → ∀ j, Few M j :=
    (finite_of_degree_eq _).sdiff.eventually_all.mpr fun m hm ↦ ih _ (hlt m hm)
  filter_upwards [hlarger, eventually_ge_atTop j] with d hd hjd M hNM hM
  -- `M` omits fewer monomials of degree `e j` than `N`, so it contains one that `N` omits
  obtain ⟨m, hm, hmM⟩ : ∃ m ∈ {f | f.degree = e j} \ (N : Set (σ →₀ ℕ)),
      m ∉ {f | f.degree = e j} \ (M : Set (σ →₀ ℕ)) :=
    not_subset.mp fun hsub ↦ hj ((ncard_le_ncard hsub ((finite_of_degree_eq _).sdiff)).trans
      (hM j hjd))
  have hmM' : m ∈ M := by_contra fun h ↦ hmM ⟨hm.1, h⟩
  exact hd m hm M (sup_le hNM (AddSemigroupIdeal.closure_le.mpr (singleton_subset_iff.mpr hmM'))) hM

end TauCeti
