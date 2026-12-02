/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Families of iterated weak partial derivatives

A family indexed by multi-indices `α : Fin n → ℕ` lists the iterated weak partial derivatives of
a function on `EuclideanSpace ℝ (Fin n)` through a prescribed total order `k`. Its entries of
total order at most `k` are unique almost everywhere; entries of higher order are unconstrained.
Such families are compatible with lowering the order and with multiplication by a constant.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti

variable {n : ℕ}

/-- Iterated weak partial derivatives on the whole space, indexed by multi-indices.
Only the entries with `∑ j, α j ≤ k` are constrained: `g 0 = u`, and for `∑ j, α j < k` each
`g (α + Pi.single i 1)` is the weak `i`-th partial derivative of `g α`. Entries of higher order
are free. -/
def IsWeakDerivFamily (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  g 0 = u ∧ ∀ (α : Fin n → ℕ) (i : Fin n), ∑ j, α j < k →
    HasWeakLineDerivOn volume ⊤ (g α) (g (α + Pi.single i 1)) (EuclideanSpace.single i 1)

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Unfolds `TauCeti.IsWeakDerivFamily` into its value at `0` and its derivative relations. -/
theorem isWeakDerivFamily_iff :
    IsWeakDerivFamily k u g ↔ g 0 = u ∧ ∀ (α : Fin n → ℕ) (i : Fin n), ∑ j, α j < k →
      HasWeakLineDerivOn volume ⊤ (g α) (g (α + Pi.single i 1)) (EuclideanSpace.single i 1) :=
  Iff.rfl

/-- Build a weak derivative family from its value at `0` and its derivative relations. -/
theorem IsWeakDerivFamily.intro (h0 : g 0 = u)
    (hd : ∀ (α : Fin n → ℕ) (i : Fin n), ∑ j, α j < k →
      HasWeakLineDerivOn volume ⊤ (g α) (g (α + Pi.single i 1)) (EuclideanSpace.single i 1)) :
    IsWeakDerivFamily k u g :=
  ⟨h0, hd⟩

/-- The entry of a weak derivative family at the zero multi-index is the function itself. -/
theorem IsWeakDerivFamily.zero_eq (hg : IsWeakDerivFamily k u g) : g 0 = u :=
  hg.1

/-- Below the prescribed order, raising the `i`-th index takes a weak `i`-th partial
derivative. -/
theorem IsWeakDerivFamily.hasWeakLineDerivOn (hg : IsWeakDerivFamily k u g)
    (α : Fin n → ℕ) (i : Fin n) (hα : ∑ j, α j < k) :
    HasWeakLineDerivOn volume ⊤ (g α) (g (α + Pi.single i 1)) (EuclideanSpace.single i 1) :=
  hg.2 α i hα

/-- The zero family is a weak derivative family of the zero function at every order. -/
theorem isWeakDerivFamily_zero : IsWeakDerivFamily k (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 :=
  ⟨rfl, fun _ _ _ ↦ hasWeakLineDerivOn_zero⟩

/-- A weak derivative family at order `k` is also a family at every smaller order. -/
theorem IsWeakDerivFamily.mono {l : ℕ} (hg : IsWeakDerivFamily k u g) (hl : l ≤ k) :
    IsWeakDerivFamily l u g :=
  ⟨hg.1, fun α i hα ↦ hg.2 α i (hα.trans_le hl)⟩

/-- Multiplying a function by a constant multiplies its weak derivative family by it. -/
theorem IsWeakDerivFamily.const_mul (hg : IsWeakDerivFamily k u g) (a : ℝ) :
    IsWeakDerivFamily k (fun x ↦ a * u x) (fun α x ↦ a * g α x) :=
  ⟨by simp only [hg.1], fun α i hα ↦ (hg.2 α i hα).const_smul a⟩

/-- A first-order family consists of the function and its weak derivatives in each coordinate. -/
theorem isWeakDerivFamily_one_iff :
    IsWeakDerivFamily 1 u g ↔ g 0 = u ∧
      ∀ i : Fin n, HasWeakLineDerivOn volume ⊤ u (g (Pi.single i 1))
        (EuclideanSpace.single i 1) := by
  constructor
  · intro hg
    refine ⟨hg.1, fun i ↦ ?_⟩
    simpa only [zero_add, hg.1] using hg.2 0 i (by simp)
  · rintro ⟨hg, hd⟩
    refine ⟨hg, fun α i hα ↦ ?_⟩
    have hsum : ∑ j, α j = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hα)
    have hz : α = 0 := funext ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp
      hsum · (Finset.mem_univ _))
    simpa only [hz, zero_add, hg] using hd i

/-- Two iterated weak derivative families agree almost everywhere through the prescribed order. -/
theorem IsWeakDerivFamily.ae_eq {h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakDerivFamily k u g) (hh : IsWeakDerivFamily k u h)
    (α : Fin n → ℕ) (hα : ∑ i, α i ≤ k) : g α =ᵐ[volume] h α := by
  classical
  by_cases hzero : α = 0
  · subst α
    rw [hg.1, hh.1]
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! he
      exact hzero (funext he)
    let β := Function.update α i (α i - 1)
    have hsplit : α = β + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [β, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      · simp [β, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    have hweight : (∑ j, α j) = (∑ j, β j) + 1 := by
      conv_lhs => rw [hsplit]
      simp [Finset.sum_add_distrib]
    have hβ : ∑ j, β j < k := by omega
    have hab := hg.ae_eq hh β hβ.le
    have hab' : g β =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] h β := by
      rwa [Opens.coe_top, Measure.restrict_univ]
    have hd := ((hg.2 β i hβ).congr_ae hab').ae_eq (hh.2 β i hβ)
    rw [Opens.coe_top, Measure.restrict_univ] at hd
    rwa [hsplit]
termination_by ∑ i, α i
decreasing_by
  -- `change` restates the `termination_by` measure of the recursive call at `β`, so that
  -- `omega` can use `hweight`.
  change (∑ j, β j) < (∑ j, α j)
  omega

end TauCeti
