/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.BigOperators.MultiIndexChoose
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic

/-!
# Families of iterated weak partial derivatives

A family indexed by multi-indices `α : Fin n → ℕ` lists the iterated weak partial derivatives of
a function on `EuclideanSpace ℝ (Fin n)` through a prescribed total order `k`. Its entries of
total order at most `k` are unique almost everywhere; entries of higher order are unconstrained.
Such families are compatible with lowering the order, sums, multiplication by a constant,
translation, changes on null sets, passing to the family of a first derivative, and limits in `L¹`
on compact sets. Conversely, families of the first weak partial derivatives of a function assemble
into a family of the function, of one order more (`TauCeti.IsWeakDerivFamily.exists_succ`): a family
of order `k` exists exactly when every iterated weak partial derivative of order at most `k` does.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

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

/-- In a weak derivative family of positive order, the entry at `Pi.single i 1` is the weak `i`-th
partial derivative of the function. -/
theorem IsWeakDerivFamily.hasWeakLineDerivOn_single (hg : IsWeakDerivFamily (k + 1) u g)
    (i : Fin n) :
    HasWeakLineDerivOn volume ⊤ u (g (Pi.single i 1)) (EuclideanSpace.single i 1) := by
  simpa only [zero_add, hg.zero_eq] using hg.hasWeakLineDerivOn 0 i (by simp)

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

/-- The entries of a weak derivative family through the prescribed order are almost everywhere
strongly measurable if the function is. -/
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

/-- Weak derivative families of almost everywhere equal functions agree almost everywhere through
the prescribed order. -/
theorem IsWeakDerivFamily.ae_eq_of_ae_eq {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily k u g)
    (hh : IsWeakDerivFamily k v h) (huv : u =ᵐ[volume] v) (α : Fin n → ℕ) (hα : ∑ j, α j ≤ k) :
    g α =ᵐ[volume] h α := by
  refine (hg.ae_eq (hh.update_zero huv.symm) α hα).trans ?_
  rcases eq_or_ne α 0 with rfl | h0
  · simpa only [Function.update_self, hh.zero_eq] using huv
  · simp only [ne_eq, h0, not_false_eq_true, Function.update_of_ne, EventuallyEq.rfl]

/-- The weak derivatives of a function that is almost everywhere invariant under a translation are
almost everywhere invariant under it. -/
theorem IsWeakDerivFamily.comp_add_right_ae_eq (hg : IsWeakDerivFamily k u g)
    {a : EuclideanSpace ℝ (Fin n)} (hu : (fun x ↦ u (x + a)) =ᵐ[volume] u) {α : Fin n → ℕ}
    (hα : ∑ j, α j ≤ k) : (fun x ↦ g α (x + a)) =ᵐ[volume] g α :=
  (hg.comp_add_right a).ae_eq_of_ae_eq hg hu α hα

/-- Weak derivative families pass to limits in `L¹` on compact sets: if the entries through order
`k` of weak derivative families `g m` converge along a nontrivial filter, in `L¹` on every compact
set, to locally integrable functions `f α`, then `f` is a weak derivative family of `f 0`. -/
theorem IsWeakDerivFamily.of_tendsto_lintegral_enorm_sub {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → EuclideanSpace ℝ (Fin n) → ℝ} {g : ι → (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ m, IsWeakDerivFamily k (u m) (g m))
    {f : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → LocallyIntegrable (f α))
    (h : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      Tendsto (fun m ↦ ∫⁻ z in K, ‖g m α z - f α z‖ₑ) l (𝓝 0)) :
    IsWeakDerivFamily k (f 0) f := by
  refine .intro rfl fun α i hα ↦ ?_
  have hα' : ∑ j, (α + Pi.single i 1 : Fin n → ℕ) j ≤ k := by
    simpa [Finset.sum_add_distrib] using hα
  refine hasWeakLineDerivOn_iff_forall_isCompact_closure.2 fun V hV _ ↦ ?_
  have hmono (β : Fin n → ℕ) (hβ : ∑ j, β j ≤ k) :
      Tendsto (fun m ↦ ∫⁻ z in (V : Set _), ‖g m β z - f β z‖ₑ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h β hβ _ hV) (fun _ ↦ zero_le)
      fun m ↦ lintegral_mono_set subset_closure
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub ((hf _ hα.le).locallyIntegrableOn _)
    ((hf _ hα').locallyIntegrableOn _) (fun m ↦ ((hg m).hasWeakLineDerivOn α i hα).mono le_top)
    (hmono _ hα.le) (hmono _ hα')

/-- Weak derivative families of the first weak derivatives of a function assemble into a weak
derivative family of the function, of one order more. Up to null sets, its entry at `α + eᵢ` is the
entry at `α` of the family of the `i`-th derivative. -/
theorem IsWeakDerivFamily.exists_succ {d : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin n → (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ∀ i, HasWeakLineDerivOn volume ⊤ u (d i) (EuclideanSpace.single i 1))
    (hh : ∀ i, IsWeakDerivFamily k (d i) (h i)) :
    ∃ g, IsWeakDerivFamily (k + 1) u g ∧
      ∀ (i : Fin n) (α : Fin n → ℕ), ∑ j, α j ≤ k → g (α + Pi.single i 1) =ᵐ[volume] h i α := by
  classical
  -- The mixed derivatives in the two orders of differentiation agree.
  have hcomm (i j : Fin n) (γ : Fin n → ℕ) (hγ : ∑ l, γ l + 1 ≤ k) :
      h j (γ + Pi.single i 1) =ᵐ[volume] h i (γ + Pi.single j 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hsingle : h j (Pi.single i 1) =ᵐ[volume] h i (Pi.single j 1) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        ((hh j).hasWeakLineDerivOn_single i).ae_eq
          ((hd i).comm ((hh i).hasWeakLineDerivOn_single j) (hd j))
    exact ((hh j).shift i).ae_eq_of_ae_eq ((hh i).shift j) hsingle γ (by omega)
  -- For `α ≠ 0`, differentiate first in some direction in which `α` is positive.
  choose β j hβ _ using fun α : {α : Fin n → ℕ // α ≠ 0} ↦ exists_eq_add_single α.property
  let g (α : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
    if hα : α = 0 then u else h (j ⟨α, hα⟩) (β ⟨α, hα⟩)
  have hg0 : g 0 = u := dite_eq_left rfl
  have hg (i : Fin n) (α : Fin n → ℕ) (hα : ∑ j, α j ≤ k) :
      g (α + Pi.single i 1) =ᵐ[volume] h i α := by
    have hne : α + Pi.single i 1 ≠ 0 := fun h0 ↦ by simpa using congrFun h0 i
    have hspec : α + Pi.single i 1 = β ⟨_, hne⟩ + Pi.single (j ⟨_, hne⟩) 1 := hβ ⟨_, hne⟩
    rw [show g (α + Pi.single i 1) = h (j ⟨_, hne⟩) (β ⟨_, hne⟩) from dite_eq_right hne]
    generalize β ⟨_, hne⟩ = β, j ⟨_, hne⟩ = j at hspec ⊢
    rcases eq_or_ne i j with rfl | hij
    · rw [add_right_cancel hspec]
    · have hj : 0 < α j := by
        have h1 := congrFun hspec j
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at h1
        omega
      obtain ⟨γ, rfl⟩ := Pi.exists_eq_add_single_one hj
      have hβ : β = γ + Pi.single i 1 := by
        refine add_right_cancel (b := (Pi.single j 1 : Fin n → ℕ)) ?_
        rw [← hspec, add_right_comm]
      rw [hβ]
      exact hcomm i j γ (by simpa [Finset.sum_add_distrib] using hα)
  refine ⟨g, .intro hg0 fun α i hα ↦ ?_, hg⟩
  rcases eq_or_ne α 0 with rfl | h0
  · rw [hg0]
    have h1 := hg i 0 (by simp)
    rw [(hh i).zero_eq] at h1
    exact (hd i).congr_ae_deriv (ae_restrict_of_ae h1.symm)
  · obtain ⟨β, j, rfl, hsum⟩ := exists_eq_add_single h0
    have hβ : ∑ l, β l < k := by omega
    refine (((hh j).hasWeakLineDerivOn β i hβ).congr_ae
      (ae_restrict_of_ae (hg j β hβ.le).symm)).congr_ae_deriv (ae_restrict_of_ae ?_)
    rw [add_right_comm]
    exact (hg j (β + Pi.single i 1) (by simpa [Finset.sum_add_distrib] using hβ)).symm

/-- **Weak derivative families, one derivative at a time.** A function has a weak derivative family
of order `k + 1` exactly when it has a weak partial derivative in each coordinate direction and each
of these has a weak derivative family of order `k`. By induction, a family of order `k` exists
exactly when every iterated weak partial derivative of order at most `k` exists. -/
theorem exists_isWeakDerivFamily_succ_iff :
    (∃ g, IsWeakDerivFamily (k + 1) u g) ↔ ∀ i : Fin n, ∃ d : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakLineDerivOn volume ⊤ u d (EuclideanSpace.single i 1) ∧
        ∃ h, IsWeakDerivFamily k d h := by
  refine ⟨fun ⟨g, hg⟩ i ↦ ⟨_, hg.hasWeakLineDerivOn_single i, _, hg.shift i⟩, fun H ↦ ?_⟩
  choose d hd h hh using H
  obtain ⟨g, hg, -⟩ := IsWeakDerivFamily.exists_succ hd hh
  exact ⟨g, hg⟩

end TauCeti
