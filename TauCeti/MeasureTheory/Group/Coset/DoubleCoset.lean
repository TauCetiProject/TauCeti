/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration over finitely many double cosets

A bi-invariant function supported on finitely many double cosets integrates against an arbitrary
measure to a weighted sum over chosen representatives. The weights are the masses of the double
cosets; neither Haar invariance nor a quotient measure construction is needed.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

open DoubleCoset

/-- A function invariant under `H` on the left and `J` on the right, and vanishing off the
double cosets indexed by `T`, integrates to the sum of its values at the chosen representatives
weighted by their double-coset masses. Only cosets with a nonzero value must be null measurable
and have finite mass. -/
theorem integral_eq_sum_doubleCosets {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace G] (σ : Measure G) (H J : Subgroup G)
    (T : Finset (DoubleCoset.Quotient (H : Set G) J)) (r : DoubleCoset.Quotient (H : Set G) J → G)
    (hr : ∀ t ∈ T, DoubleCoset.mk H J (r t) = t) {f : G → E}
    (hleft : ∀ (h : H) x, f ((h : G) * x) = f x)
    (hright : ∀ x (j : J), f (x * (j : G)) = f x)
    (hsupp : ∀ x, f x ≠ 0 → DoubleCoset.mk H J x ∈ T)
    (hMeas : ∀ t ∈ T, f (r t) ≠ 0 → NullMeasurableSet (quotToDoubleCoset H J t) σ)
    (hfinite : ∀ t ∈ T, f (r t) ≠ 0 → σ (quotToDoubleCoset H J t) < ∞) :
    ∫ x, f x ∂σ = ∑ t ∈ T, σ.real (quotToDoubleCoset H J t) • f (r t) := by
  classical
  let D := quotToDoubleCoset H J
  let S := T.filter fun t ↦ f (r t) ≠ 0
  have hf (t) (ht : t ∈ T) : EqOn f (fun _ ↦ f (r t)) (D t) := by
    intro x hx
    have htx := (mem_quotToDoubleCoset_iff t x).mp hx
    obtain ⟨h, hh, j, hj, rfl⟩ := DoubleCoset.eq.mp ((hr t ht).trans htx.symm)
    rw [hright _ ⟨j, hj⟩, hleft ⟨h, hh⟩ (r t)]
  have hS (t : S) : (t : DoubleCoset.Quotient (H : Set G) J) ∈ T ∧ f (r t) ≠ 0 :=
    Finset.mem_filter.mp t.property
  have hm (t : S) : NullMeasurableSet (D t) σ := hMeas t (hS t).1 (hS t).2
  have hint : IntegrableOn f (⋃ t : S, D t) σ := integrableOn_finite_iUnion.mpr fun t ↦
    (integrableOn_const (hfinite t (hS t).1 (hS t).2).ne).congr_fun_ae
      ((ae_restrict_iff'₀ (hm t)).2 (Filter.Eventually.of_forall (hf t (hS t).1).symm))
  calc
    _ = ∫ x in ⋃ t : S, D t, f x ∂σ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      by_contra hne
      have hxD := (mem_quotToDoubleCoset_iff (DoubleCoset.mk H J x) x).mpr rfl
      have ht := hsupp x hne
      have htS : DoubleCoset.mk H J x ∈ S :=
        Finset.mem_filter.mpr ⟨ht, fun h ↦ hne ((hf _ ht hxD).trans h)⟩
      exact hx (mem_iUnion.mpr ⟨⟨_, htS⟩, hxD⟩)
    _ = ∑ t : S, ∫ x in D t, f x ∂σ := by
      rw [integral_iUnion_ae hm (fun a b hab ↦ ?_) hint, tsum_fintype]
      have hd := disjoint_out (Subtype.coe_ne_coe.mpr hab)
      simpa only [Function.onFun, D, quotToDoubleCoset] using hd.aedisjoint (μ := σ)
    _ = ∑ t : S, σ.real (D t) • f (r t) := by
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [setIntegral_congr_fun₀ (hm t) (hf t (hS t).1), setIntegral_const]
    _ = _ := by
      rw [Finset.sum_coe_sort S (fun t ↦ σ.real (D t) • f (r t))]
      exact Finset.sum_filter_of_ne fun t _ h ↦ fun ht ↦ h (by simp [ht])

end MeasureTheory.Measure
