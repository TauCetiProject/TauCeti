/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic

/-!
# Families of iterated weak partial derivatives

A family indexed by multi-indices `α : Fin n → ℕ` lists the iterated weak partial derivatives of
a function on `EuclideanSpace ℝ (Fin n)` through a prescribed total order `k`. Its entries of
total order at most `k` are unique almost everywhere; entries of higher order are unconstrained.
Such families are compatible with lowering the order, sums, multiplication by a constant,
translation, changes on null sets, and passing to the family of a first derivative.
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

/-- The sum of two weak derivative families is a weak derivative family of the sum. -/
theorem IsWeakDerivFamily.add {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily k u g)
    (hh : IsWeakDerivFamily k v h) : IsWeakDerivFamily k (u + v) (g + h) :=
  ⟨by rw [Pi.add_apply, hg.1, hh.1], fun α i hα ↦ (hg.2 α i hα).add (hh.2 α i hα)⟩

/-- Changing a weak derivative family on null sets through order `k` gives a weak derivative family
of its new entry at the zero multi-index. -/
theorem IsWeakDerivFamily.congr_ae {h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakDerivFamily k u g) (hgh : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → g α =ᵐ[volume] h α) :
    IsWeakDerivFamily k (h 0) h := by
  refine ⟨rfl, fun α i hα ↦ ?_⟩
  refine ((hg.2 α i hα).congr_ae (ae_restrict_of_ae (hgh α hα.le))).congr_ae_deriv
    (ae_restrict_of_ae (hgh _ ?_))
  simpa [Finset.sum_add_distrib] using hα

/-- A function almost everywhere equal to one with a weak derivative family has the same family,
with the entry at the zero multi-index replaced by the function. -/
theorem IsWeakDerivFamily.update_zero {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakDerivFamily k u g) (huv : u =ᵐ[volume] v) :
    IsWeakDerivFamily k v (Function.update g 0 v) := by
  have h := hg.congr_ae (h := Function.update g 0 v) fun α _ ↦ by
    rcases eq_or_ne α 0 with rfl | hα
    · simpa [hg.1] using huv
    · simp [hα]
  simpa using h

/-- The translate of a weak derivative family is a weak derivative family of the translate. -/
theorem IsWeakDerivFamily.comp_add_right (hg : IsWeakDerivFamily k u g)
    (a : EuclideanSpace ℝ (Fin n)) :
    IsWeakDerivFamily k (fun x ↦ u (x + a)) (fun α x ↦ g α (x + a)) :=
  ⟨by simp only [hg.1], fun α i hα ↦ (hg.2 α i hα).comp_add_right (Set.mapsTo_univ _ _)⟩

/-- The entries of a weak derivative family of order `k + 1` that contain a derivative in the
direction `i` form a weak derivative family of order `k` of the `i`-th weak derivative. -/
theorem IsWeakDerivFamily.shift (hg : IsWeakDerivFamily (k + 1) u g) (i : Fin n) :
    IsWeakDerivFamily k (g (Pi.single i 1)) (fun α ↦ g (α + Pi.single i 1)) := by
  refine ⟨by simp only [zero_add], fun α j hα ↦ ?_⟩
  beta_reduce
  rw [add_right_comm]
  exact hg.2 _ j (by simpa [Finset.sum_add_distrib] using hα)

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

/-- A nonzero multi-index is obtained by raising one entry of a multi-index of smaller order. -/
private theorem exists_eq_add_single {α : Fin n → ℕ} (hα : α ≠ 0) :
    ∃ (β : Fin n → ℕ) (i : Fin n), α = β + Pi.single i 1 ∧ ∑ j, α j = ∑ j, β j + 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
  have hle : Pi.single i 1 ≤ α := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa [Nat.one_le_iff_ne_zero] using hi
    · simp [hj]
  obtain ⟨β, rfl⟩ := exists_add_of_le hle
  exact ⟨β, i, add_comm _ _, by simp [Finset.sum_add_distrib, add_comm]⟩

/-- The entries of a weak derivative family through the prescribed order are almost everywhere
strongly measurable if the function is. The hypothesis on `u` is only needed at order zero, where
the family condition does not constrain `u`. -/
theorem IsWeakDerivFamily.aestronglyMeasurable (hg : IsWeakDerivFamily k u g)
    (hu : AEStronglyMeasurable u) (α : Fin n → ℕ) (hα : ∑ j, α j ≤ k) :
    AEStronglyMeasurable (g α) := by
  rcases eq_or_ne α 0 with rfl | h0
  · rwa [hg.1]
  · obtain ⟨β, i, rfl, hsum⟩ := exists_eq_add_single h0
    have h := (hg.2 β i (by omega)).locallyIntegrableOn_deriv
    rw [Opens.coe_top, locallyIntegrableOn_univ] at h
    exact h.aestronglyMeasurable

/-- Two iterated weak derivative families agree almost everywhere through the prescribed order. -/
theorem IsWeakDerivFamily.ae_eq {h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakDerivFamily k u g) (hh : IsWeakDerivFamily k u h)
    (α : Fin n → ℕ) (hα : ∑ i, α i ≤ k) : g α =ᵐ[volume] h α := by
  by_cases hzero : α = 0
  · subst α
    rw [hg.1, hh.1]
  · obtain ⟨β, i, hsplit, hweight⟩ := exists_eq_add_single hzero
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
