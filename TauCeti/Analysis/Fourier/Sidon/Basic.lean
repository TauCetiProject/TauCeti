/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Data.Finsupp.Indicator
import TauCeti.Analysis.Normed.Ring.CompactMonoid

/-!
# Sidon bounds for continuous families

A continuous scalar family has a Sidon bound when the sum of the absolute values of its
coefficients is controlled by the uniform norm of each finite linear combination.
This file defines the bound, its finite-subset characterization, finite-tuple estimates, and
monotonicity in the selected index set and the constant. On a compact group, every continuous
multiplicative member of a Sidon family takes values in the unit circle. `SidonBound`
specializes to the integer characters of the period-one circle.

This is the harmonic-analysis notion of a Sidon family, distinct from the additive-combinatorial
Sidon property. Coefficients are finitely supported on the selected index set, which may be
uncountable. The bound includes the empty family and bound zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Definition 6.5.2.
-/

public section

open scoped NNReal

namespace TauCeti

variable {K ι : Type*} [TopologicalSpace K] [CompactSpace K]

/-- A Sidon bound for a continuous family on the index set `Λ`: the coefficient `ℓ¹` norm
of every finite linear combination is at most `C` times its uniform norm. -/
def FamilySidonBound (φ : ι → C(K, ℂ)) (Λ : Set ι) (C : ℝ≥0) : Prop :=
  ∀ a : Λ →₀ ℂ, a.sum (fun _ z ↦ ‖z‖) ≤
    (C : ℝ) * ‖Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a‖

/-- A Sidon bound controls the coefficient norm of every finitely supported sum. -/
theorem familySidonBound_iff (φ : ι → C(K, ℂ)) (Λ : Set ι) (C : ℝ≥0) :
    FamilySidonBound φ Λ C ↔ ∀ a : Λ →₀ ℂ, a.sum (fun _ z ↦ ‖z‖) ≤
      (C : ℝ) * ‖Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a‖ := Iff.rfl

/-- Equivalently, a Sidon bound can be tested on arbitrary finite subsets of the selected
indices, without specifying the support of the coefficients. -/
theorem familySidonBound_iff_forall_finset (φ : ι → C(K, ℂ)) (Λ : Set ι) (C : ℝ≥0) :
    FamilySidonBound φ Λ C ↔ ∀ (s : Finset Λ) (a : Λ → ℂ),
      ∑ i ∈ s, ‖a i‖ ≤ (C : ℝ) * ‖∑ i ∈ s, a i • φ i‖ := by
  classical
  constructor
  · intro h s a
    let b := Finsupp.indicator s (fun i _ ↦ a i)
    simpa only [b, Finsupp.linearCombination_apply,
      Finsupp.sum_indicator_index (h := fun _ z ↦ ‖z‖) a (by simp),
      Finsupp.sum_indicator_index (h := fun i z ↦ z • φ i) a (by simp)] using h b
  · intro h a
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h a.support a

/-- Equivalently, a Sidon bound can be tested on finite sets of indices contained in the
selected index set, with coefficients given on all indices. -/
theorem familySidonBound_iff_forall_finset_subset (φ : ι → C(K, ℂ)) (Λ : Set ι) (C : ℝ≥0) :
    FamilySidonBound φ Λ C ↔ ∀ s : Finset ι, ↑s ⊆ Λ → ∀ a : ι → ℂ,
      ∑ i ∈ s, ‖a i‖ ≤ (C : ℝ) * ‖∑ i ∈ s, a i • φ i‖ := by
  classical
  rw [familySidonBound_iff_forall_finset]
  constructor
  · intro h s hs a
    simpa only [Finset.sum_subtype_of_mem (fun i ↦ ‖a i‖) hs,
      Finset.sum_subtype_of_mem (fun i ↦ a i • φ i) hs] using h (s.subtype (· ∈ Λ)) (a ·)
  · intro h s a
    simpa using h (s.map (Function.Embedding.subtype _)) (by simp)
      fun i ↦ if hi : i ∈ Λ then a ⟨i, hi⟩ else 0

/-- Restricting the index set preserves any Sidon bound. -/
theorem FamilySidonBound.mono {φ : ι → C(K, ℂ)} {Λ Γ : Set ι} {C : ℝ≥0}
    (h : FamilySidonBound φ Γ C) (hΛ : Λ ⊆ Γ) : FamilySidonBound φ Λ C := by
  classical
  intro a
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum_embDomain,
    Set.embeddingOfSubset_apply_coe] using h (a.embDomain (Set.embeddingOfSubset Λ Γ hΛ))

/-- Increasing the constant preserves a Sidon bound. -/
theorem FamilySidonBound.mono_const {φ : ι → C(K, ℂ)} {Λ : Set ι} {C D : ℝ≥0}
    (h : FamilySidonBound φ Λ C) (hCD : C ≤ D) : FamilySidonBound φ Λ D := by
  intro a
  exact (h a).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hCD) (norm_nonneg _))

/-- A Sidon bound controls every finite tuple of distinct selected indices. -/
theorem FamilySidonBound.sum_norm_le {φ : ι → C(K, ℂ)} {Λ : Set ι} {C : ℝ≥0}
    (h : FamilySidonBound φ Λ C) {κ : Type*} [Fintype κ] (k : κ → ι)
    (hk : Function.Injective k) (hΛ : ∀ i, k i ∈ Λ) (a : κ → ℂ) :
    ∑ i, ‖a i‖ ≤ (C : ℝ) * ‖∑ i, a i • φ (k i)‖ := by
  classical
  let e : κ ↪ Λ := ⟨fun i ↦ ⟨k i, hΛ i⟩, fun i j hij ↦ hk (congrArg Subtype.val hij)⟩
  have he (i : κ) : ((e i : Λ) : ι) = k i := rfl
  simpa [Finsupp.linearCombination_apply, Finsupp.sum_embDomain, Finsupp.sum_fintype, he]
    using h ((Finsupp.equivFunOnFinite.symm a).embDomain e)

/-- A continuous multiplicative function belonging to a Sidon family on a compact group takes
values in the unit circle. -/
theorem FamilySidonBound.norm_apply_eq_one [AddGroup K] {φ : ι → C(K, ℂ)} {Λ : Set ι} {C : ℝ≥0}
    (h : FamilySidonBound φ Λ C) {i : ι} (hi : i ∈ Λ)
    (hφ : ∀ s t, φ i (s + t) = φ i s * φ i t) (t : K) : ‖φ i t‖ = 1 := by
  -- A Sidon family has no zero member, so `φ i` does not vanish identically.
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, φ i t₀ ≠ 0 := by
    by_contra! h0
    have h1 := h.sum_norm_le (κ := Unit) (fun _ ↦ i) (fun _ _ _ ↦ rfl) (fun _ ↦ hi) fun _ ↦ 1
    have hφ0 : φ i = 0 := ContinuousMap.ext h0
    norm_num [hφ0] at h1
  have h0 : φ i 0 = 1 := (mul_eq_right₀ ht₀).1 (by rw [← hφ, zero_add])
  let f : Multiplicative K →* ℂ :=
    { toFun := fun s ↦ φ i (Multiplicative.toAdd s)
      map_one' := h0
      map_mul' := hφ }
  -- Bundle `φ i` as a continuous hom into `ℂˣ`; `hf` and `hF` record its values, which hold
  -- by unfolding the anonymous constructors.
  have hf (s : Multiplicative K) : ((f.toHomUnits s : ℂˣ) : ℂ) = φ i s.toAdd :=
    MonoidHom.coe_toHomUnits f s
  have hcont : Continuous f.toHomUnits := Units.isEmbedding_val₀.continuous_iff.2 <| by
    simpa only [Function.comp_def, hf] using (φ i).continuous.comp continuous_toAdd
  let F : Multiplicative K →ₜ* ℂˣ := ⟨f.toHomUnits, hcont⟩
  have hF (s : Multiplicative K) : ((F s : ℂˣ) : ℂ) = φ i s.toAdd := hf s
  simpa only [hF, toAdd_ofAdd] using
    ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace F (Multiplicative.ofAdd t)

/-- The harmonic Sidon bound for the integer characters of the period-one circle. -/
abbrev SidonBound (Λ : Set ℤ) (C : ℝ≥0) : Prop :=
  FamilySidonBound (AddCircle.fourier (T := 1)) Λ C

end TauCeti
