/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Algebra.Group.Subgroup.Pointwise.Set
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Translates of a function over a fundamental domain

Let `s` be a fundamental domain for the action of a countable group `G` on a measure space.

* `MeasureTheory.IsFundamentalDomain.setIntegral_comp_smul_of_comm`: the integral over `s` of an
  almost everywhere `G`-invariant function does not change when the function is moved by a
  measure-preserving action that commutes with `G`.

Let `Γ` be a countable subgroup of a commutative group `T` with an invariant measure, and `s` a
fundamental domain of `Γ`. Translation by any `b : T`, not only by an element of `Γ`, maps `s` to
another fundamental domain. So if `f` is almost everywhere invariant under `Γ`, then `x ↦ f (x * b)`
and `f` are integrable over `s` together, and have the same integral.

* `MeasureTheory.IsFundamentalDomain.integrableOn_comp_mul_right_iff`
* `MeasureTheory.IsFundamentalDomain.setIntegral_comp_mul_right`

For a countable group `Λ` of translations of a topological group `E` and a compact set `K ⊆ E`,
functions supported in the translates `Λ + K` are integrated over a fundamental domain `F` of `Λ`;
the quotient `E/Λ` need not be compact.

* `MeasureTheory.IsAddFundamentalDomain.integrableOn_of_support_subset`: a bounded measurable
  function supported in `Λ + K` is integrable over `F`.
* `MeasureTheory.IsAddFundamentalDomain.exists_lipschitzOnWith_setIntegral`: the integral over `F`
  of a Lipschitz function on a time slab, supported in `Λ + K` at each time, is Lipschitz in time.
-/

public section

open Function Set
open scoped NNReal Pointwise

namespace MeasureTheory

namespace IsFundamentalDomain

variable {G α : Type*} [Group G] [Countable G] [MulAction G α] [MeasurableSpace α] {μ : Measure α}
  {s : Set α} [MeasurableConstSMul G α] [SMulInvariantMeasure G α μ]

/-- The integral of an almost everywhere invariant function over a fundamental domain does not
change when the function is moved by an element of a group that acts by measure-preserving maps
commuting with the action. -/
@[to_additive /-- The integral of an almost everywhere invariant function over a fundamental domain
does not change when the function is moved by an element of an additive group that acts by
measure-preserving maps commuting with the action. -/]
theorem setIntegral_comp_smul_of_comm {G' V : Type*} [Group G'] [MulAction G' α]
    [MeasurableConstSMul G' α] [SMulInvariantMeasure G' α μ] [SMulCommClass G' G α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hs : IsFundamentalDomain G s μ) {f : α → V}
    (hf : ∀ g : G, (fun x ↦ f (g • x)) =ᵐ[μ] f) (a : G') :
    ∫ x in s, f (a • x) ∂μ = ∫ x in s, f x ∂μ := by
  rw [hs.setIntegral_eq_of_ae (hs.smul_of_comm a) hf, ← image_smul]
  exact ((measurePreserving_smul a μ).setIntegral_image_emb
    (measurableEmbedding_const_smul a) f s).symm

section Translation

variable {T β : Type*} [CommGroup T] [MeasurableSpace T] [MeasurableMul T] {μ : Measure T}
  [μ.IsMulLeftInvariant] [NormedAddCommGroup β] {Γ : Subgroup T} [Countable Γ] {s : Set T}
  {f : T → β}

/-- A translate of an almost everywhere invariant function is integrable over a fundamental domain
exactly when the function is. -/
@[to_additive /-- A translate of an almost everywhere periodic function is integrable over a
fundamental domain exactly when the function is. -/]
theorem integrableOn_comp_mul_right_iff (hs : IsFundamentalDomain Γ s μ)
    (hf : ∀ g : Γ, (fun x ↦ f (g • x)) =ᵐ[μ] f) (b : T) :
    IntegrableOn (fun x ↦ f (x * b)) s μ ↔ IntegrableOn f s μ := by
  obtain ⟨f', hinv, hf'⟩ := hs.exists_invariant_ae_eq hf
  have hcongr (t : Set T) : IntegrableOn f' t μ ↔ IntegrableOn f t μ :=
    integrable_congr (ae_restrict_of_ae hf')
  simp only [mul_comm _ b]
  exact ((measurePreserving_mul_left μ b).integrableOn_image
    (measurableEmbedding_mulLeft b)).symm.trans <| (hcongr _).symm.trans <|
      ((hs.smul_of_comm b).integrableOn_iff hs hinv).trans (hcongr s)

/-- An almost everywhere invariant function and its translates have the same integral over a
fundamental domain. -/
@[to_additive /-- An almost everywhere periodic function and its translates have the same integral
over a fundamental domain. -/]
theorem setIntegral_comp_mul_right [NormedSpace ℝ β] (hs : IsFundamentalDomain Γ s μ)
    (hf : ∀ g : Γ, (fun x ↦ f (g • x)) =ᵐ[μ] f) (b : T) :
    ∫ x in s, f (x * b) ∂μ = ∫ x in s, f x ∂μ := by
  simpa only [smul_eq_mul, mul_comm b] using hs.setIntegral_comp_smul_of_comm hf b

end Translation

end IsFundamentalDomain

/-! ### Functions supported in the translates of a compact set -/

namespace IsAddFundamentalDomain

section Topological

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [MeasurableSpace E] [MeasurableAdd E]
  {μ : Measure E} {Λ : AddSubgroup E} [Countable Λ] {F K : Set E}

/-- The part of a fundamental domain in the translates `Λ + K` of a compact set has finite
measure. -/
theorem measure_inter_coe_add_lt_top [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K) : μ (F ∩ ((Λ : Set E) + K)) < ⊤ := by
  rw [inter_comm, Λ.coe_add_eq_iUnion_vadd]
  exact (hF.measure_iUnion_vadd_inter_le K).trans_lt hK.measure_lt_top

/-- A bounded measurable function supported in the translates `Λ + K` of a compact set is
integrable over a fundamental domain of `Λ`. -/
theorem integrableOn_of_support_subset {V : Type*} [NormedAddCommGroup V]
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K) {f : E → V}
    (hf : AEStronglyMeasurable f (μ.restrict F)) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (hsupp : support f ⊆ (Λ : Set E) + K) : IntegrableOn f F μ := by
  have hfin := hF.measure_inter_coe_add_lt_top hK
  have h : IntegrableOn f (F ∩ ((Λ : Set E) + K)) μ :=
    .of_bound hfin (hf.mono_set inter_subset_left) M (.of_forall hM)
  refine h.of_ae_sdiff_eq_zero hF.nullMeasurableSet (.of_forall fun x hx ↦ ?_)
  by_contra hne
  exact hx.2 ⟨hx.1, hsupp hne⟩

/-- A continuous `Λ`-periodic function supported in the translates `Λ + K` of a compact set is
integrable over a fundamental domain of `Λ`. -/
theorem integrableOn_of_continuous_of_support_subset {V : Type*} [NormedAddCommGroup V]
    [OpensMeasurableSpace E] [SecondCountableTopologyEither E V] [μ.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K)
    {f : E → V} (hf : Continuous f)
    (hper : ∀ ℓ ∈ Λ, Periodic f ℓ) (hsupp : support f ⊆ (Λ : Set E) + K) : IntegrableOn f F μ := by
  obtain ⟨M, -, hM⟩ := hK.exists_norm_le_of_periodic hf.continuousOn hper hsupp
  exact hF.integrableOn_of_support_subset hK hf.aestronglyMeasurable hM hsupp

end Topological

/-- On a slab `[a, b] × E` let `f` be Lipschitz and supported in the translates `Λ + K` of a compact
set. Then the integral of `f` over a fundamental domain of `Λ` is a Lipschitz function of time. -/
theorem exists_lipschitzOnWith_setIntegral {E V : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E} {Λ : AddSubgroup E} [Countable Λ]
    {F K : Set E} [NormedAddCommGroup V] [NormedSpace ℝ V] [μ.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts μ]
    (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K)
    {a b : ℝ} {f : ℝ × E → V} {C : ℝ≥0} (hf : LipschitzOnWith C f (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K)
    (hint : ∀ t ∈ Icc a b, IntegrableOn (fun x ↦ f (t, x)) F μ) :
    ∃ D, LipschitzOnWith D (fun t ↦ ∫ x in F, f (t, x) ∂μ) (Icc a b) := by
  set A := F ∩ ((Λ : Set E) + K)
  refine ⟨C * (μ A).toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  have h : ∫ x in F, (f (s, x) - f (t, x)) ∂μ = ∫ x in A, (f (s, x) - f (t, x)) ∂μ := by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := μ) (s := A)
      (f := fun x ↦ f (s, x) - f (t, x)) hF.nullMeasurableSet
      inter_subset_left (.of_forall fun x hx ↦ ?_))
    have h0 (r : ℝ) (hr : r ∈ Icc a b) : f (r, x) = 0 :=
      by_contra fun hne ↦ hx.2 ⟨hx.1, hsupp r hr hne⟩
    rw [h0 s hs, h0 t ht, sub_zero]
  rw [dist_eq_norm, ← integral_sub (hint s hs) (hint t ht), h]
  refine (norm_setIntegral_le_of_norm_le_const (hF.measure_inter_coe_add_lt_top hK)
    (C := C * dist s t) fun x _ ↦ ?_).trans_eq ?_
  · simpa [← dist_eq_norm, Prod.dist_eq] using
      hf.dist_le_mul (s, x) ⟨hs, mem_univ x⟩ (t, x) ⟨ht, mem_univ x⟩
  · rw [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
    ring

end IsAddFundamentalDomain

end MeasureTheory
