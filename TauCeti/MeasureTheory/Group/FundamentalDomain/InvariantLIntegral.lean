/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Integrals of invariant functions over compact sets

Let a countable group `G` act properly discontinuously on `X`, preserving a measure `μ`, with
fundamental domain `s`. A compact set `K` meets only finitely many of its translates, so at most
`N` translates of `K` contain any given point. Hence the integral over `K` of an invariant function
`f : X → ℝ≥0∞` is at most `N` times its integral over `s`, with `N` independent of `f`. In terms of
the quotient `G \ X`, a bound for the integral of `f` over the quotient bounds the integral of its
lift over every compact set of `X`; for instance, convergence in `Lᵖ` of the quotient implies
convergence of the lifts in `Lᵖ` of every compact set.

## Main results

* `MulAction.exists_forall_encard_smul_mem_le`: at most `N` elements of `G` carry a given point
  into the compact set `K`, with `N` independent of the point.
* `MeasureTheory.IsFundamentalDomain.exists_forall_setLIntegral_le`: the bound
  `∫⁻ x in K, f x ∂μ ≤ N * ∫⁻ x in s, f x ∂μ` for all invariant `f`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [ProperlyDiscontinuousSMul G X] {K : Set X}

/-- Under a properly discontinuous action, at most `N` group elements carry a given point into a
compact set `K`, where `N` does not depend on the point. -/
theorem MulAction.exists_forall_encard_smul_mem_le (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x : X, {g : G | g • x ∈ K}.encard ≤ N := by
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hK hK
  refine ⟨hfin.toFinset.card, fun x ↦ ?_⟩
  rw [← encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
  rcases {g : G | g • x ∈ K}.eq_empty_or_nonempty with h | ⟨g₀, hg₀⟩
  · simp [h]
  -- `g ↦ g * g₀⁻¹` maps the set injectively into the elements moving `K` to meet itself.
  · refine encard_le_encard_of_injOn (f := fun g ↦ g * g₀⁻¹) (fun g hg ↦ ?_)
      (mul_left_injective _).injOn
    exact ⟨g • x, ⟨g₀ • x, hg₀, by simp [mul_smul]⟩, hg⟩

/-- **Invariant functions on compact sets.** For a countable group acting properly discontinuously
and preserving `μ`, with fundamental domain `s`, the integral over a compact set `K` of an
invariant function `f` is at most `N` times its integral over `s`, with `N` independent of `f`. -/
theorem MeasureTheory.IsFundamentalDomain.exists_forall_setLIntegral_le [Countable G]
    [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]
    {s : Set X} (hs : IsFundamentalDomain G s μ) (hK : IsCompact K) (hKm : MeasurableSet K) :
    ∃ N : ℕ, ∀ f : X → ℝ≥0∞, AEMeasurable f μ → (∀ (g : G) (x : X), f (g • x) = f x) →
      ∫⁻ x in K, f x ∂μ ≤ N * ∫⁻ x in s, f x ∂μ := by
  obtain ⟨N, hN⟩ := MulAction.exists_forall_encard_smul_mem_le (G := G) hK
  refine ⟨N, fun f hf hinv ↦ ?_⟩
  have hmeas (g : G) : AEMeasurable (fun x ↦ K.indicator f (g • x)) (μ.restrict s) :=
    ((hf.indicator hKm).comp_quasiMeasurePreserving
      (measurePreserving_smul g μ).quasiMeasurePreserving).restrict
  rw [← lintegral_indicator hKm, hs.lintegral_eq_tsum'', ← lintegral_tsum hmeas,
    ← lintegral_const_mul'' _ hf.restrict]
  refine lintegral_mono fun x ↦ ?_
  have hterm (g : G) : K.indicator f (g • x) = {g : G | g • x ∈ K}.indicator (fun _ ↦ f x) g := by
    simp [indicator, hinv]
  simp_rw [hterm]
  rw [← tsum_subtype, ENNReal.tsum_const, ENat.card_coe_set_eq]
  gcongr
  exact_mod_cast ENat.toENNReal_le.2 (hN x)
