/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Mixed Sobolev norms on partially periodic domains

A family of weak partial derivatives is defined on the whole Euclidean covering space.
Integrating the squared derivatives over a measurable fundamental domain gives the mixed
Sobolev norm of a periodic function. The derivative condition across the boundary of that
domain is part of the definition.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ}

/-- Iterated weak partial derivatives on the Euclidean cover, indexed by multi-indices. -/
@[expose] def IsWeakDerivFamily (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  g 0 = u ∧ ∀ (α : Fin n → ℕ) (i : Fin n), ∑ j, α j < k →
    HasWeakLineDerivOn volume ⊤ (g α) (g (α + Pi.single i 1)) (EuclideanSpace.single i 1)

/-- A weak derivative family at order `k` is also a family at every smaller order. -/
theorem IsWeakDerivFamily.mono {k l : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakDerivFamily k u g) (hl : l ≤ k) : IsWeakDerivFamily l u g :=
  ⟨hg.1, fun α i hα ↦ hg.2 α i (hα.trans_le hl)⟩

/-- A first-order family consists of the function and its weak derivatives in each coordinate. -/
theorem isWeakDerivFamily_one_iff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} :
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
theorem IsWeakDerivFamily.ae_eq {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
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
      simpa using hab
    rw [hsplit]
    simpa using ((hg.2 β i hβ).congr_ae hab').ae_eq (hh.2 β i hβ)
termination_by ∑ i, α i
decreasing_by
  change (∑ j, β j) < (∑ j, α j)
  omega

/-- The sum of squared `L²` norms of the derivatives over the chosen set. -/
@[expose] noncomputable def derivativeFamilyNormSq (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (k + 1), ∑ α ∈ Finset.Nat.antidiagonalTuple n m,
    ∫⁻ x in F, ‖g α x‖ₑ ^ 2

/-- The squared mixed Sobolev norm over `F`. It is infinite if there is no family of weak
derivatives through order `k` on the whole cover. -/
noncomputable def sobolevNormSq (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨅ (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ) (_ : IsWeakDerivFamily k u g),
    derivativeFamilyNormSq F k g

/-- Each weak derivative family computes the same mixed Sobolev norm. -/
theorem IsWeakDerivFamily.sobolevNormSq_eq {F : Set (EuclideanSpace ℝ (Fin n))}
    {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily k u g) :
    sobolevNormSq F k u = derivativeFamilyNormSq F k g := by
  apply le_antisymm
  · exact (iInf_le _ g).trans (iInf_le _ hg)
  · refine le_iInf fun h ↦ le_iInf fun hh ↦ ?_
    simp only [derivativeFamilyNormSq]
    refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun α hα ↦ ?_
    apply le_of_eq
    apply lintegral_congr_ae
    have hm' : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hweight := Finset.Nat.mem_antidiagonalTuple.mp hα
    filter_upwards [ae_restrict_of_ae (hg.ae_eq hh α (hweight.le.trans hm'))] with x hx
    rw [hx]

/-- At order zero the mixed norm is just the squared `L²` norm on the designated set. -/
theorem sobolevNormSq_zero (F : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    sobolevNormSq F 0 u = ∫⁻ x in F, ‖u x‖ₑ ^ 2 := by
  have hu : IsWeakDerivFamily 0 u (fun _ ↦ u) := ⟨rfl, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  rw [hu.sobolevNormSq_eq]
  simp [derivativeFamilyNormSq, Finset.Nat.antidiagonalTuple_zero_right]

/-- Finite mixed Sobolev norm is equivalent to a global weak derivative family of finite norm. -/
theorem sobolevNormSq_lt_top_iff {F : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    sobolevNormSq F k u < ⊤ ↔
      ∃ g, IsWeakDerivFamily k u g ∧ derivativeFamilyNormSq F k g < ⊤ := by
  constructor
  · intro hn
    by_cases h : ∃ g, IsWeakDerivFamily k u g
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, hg, hg.sobolevNormSq_eq ▸ hn⟩
    · have heq : sobolevNormSq F k u = ⊤ := by
        apply top_unique
        refine le_iInf fun g ↦ le_iInf fun hg ↦ ?_
        exact (h ⟨g, hg⟩).elim
      exact (not_lt_of_ge heq.ge hn).elim
  · rintro ⟨g, hg, hn⟩
    rwa [hg.sobolevNormSq_eq]

/-- The squared mixed Sobolev norm for a finite-dimensional real vector field. -/
noncomputable def sobolevNormSqVec {N : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) : ℝ≥0∞ :=
  ∑ j, sobolevNormSq F k (fun x ↦ u x j)

/-- The squared mixed Sobolev norm of a fluid field, summed over density, velocity and entropy. -/
noncomputable def stateSobolevNormSq (F : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : ℝ≥0∞ :=
  sobolevNormSq F k (fun x ↦ (u x).1) + sobolevNormSqVec F k (fun x i ↦ (u x).2.1 i) +
    sobolevNormSq F k (fun x ↦ (u x).2.2)

/-- A mixed Sobolev field is periodic, locally square integrable on the covering space,
and has finite mixed Sobolev norm on its designated fundamental domain. -/
@[expose] def MemSobolev {V : Type*} [NormedAddCommGroup V]
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
    (ν : (EuclideanSpace ℝ (Fin n) → V) → ℝ≥0∞) (u : EuclideanSpace ℝ (Fin n) → V) : Prop :=
  (∀ a ∈ Λ, Function.Periodic u a) ∧
    MemLpLoc 2 univ u (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ ν u < ⊤

/-- Mixed Sobolev membership implies almost-everywhere strong measurability on the cover,
also at order zero. -/
theorem MemSobolev.aestronglyMeasurable {V : Type*} [NormedAddCommGroup V]
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    {ν : (EuclideanSpace ℝ (Fin n) → V) → ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → V}
    (h : MemSobolev Λ ν u) : AEStronglyMeasurable u volume := by
  simpa only [Measure.restrict_univ] using
    h.2.1.aestronglyMeasurable_restrict isOpen_univ.isLocallyClosed

/-- Continuity of a time-dependent field relative to a constant state in a mixed Sobolev norm. -/
@[expose] def IsContinuousIn {V : Type*} [AddCommGroup V]
    (ν : (EuclideanSpace ℝ (Fin n) → V) → ℝ≥0∞) (I : Set ℝ) (base : V)
    (U : ℝ × EuclideanSpace ℝ (Fin n) → V) : Prop :=
  (∀ t ∈ I, ν (fun x ↦ U (t, x) - base) < ⊤) ∧
    ∀ t ∈ I, Tendsto (fun t' ↦ ν (fun x ↦ U (t', x) - U (t, x))) (𝓝[I] t) (𝓝 0)

end TauCeti.PartiallyPeriodicSobolev
