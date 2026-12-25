/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Pointwise
import TauCeti.Algebra.Group.Subgroup.Pointwise.Set
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Translates of a set and of a function over a fundamental domain

Let `s` be a fundamental domain for the action of a countable group `G` on a measure space.

* `MeasureTheory.IsFundamentalDomain.measure_iUnion_smul_inter_le`: the part of `s` covered by the
  `G`-translates of a set `t` has measure at most that of `t`. In particular an invariant function
  supported in the translates of a set of finite measure is, on `s`, supported in a set of finite
  measure.
* `MeasureTheory.IsFundamentalDomain.setIntegral_comp_smul_of_comm`: the integral over `s` of a
  `G`-invariant function does not change when the function is moved by a measure-preserving action
  that commutes with `G`. For a subgroup `Λ` of a commutative group this is the translation
  invariance of the integral of a `Λ`-periodic function over a fundamental domain
  (`MeasureTheory.IsAddFundamentalDomain.setIntegral_comp_add_right`).

For a countable group `Λ` of translations of a normed group `E` and a compact set `K ⊆ E`, functions
supported in the translates `Λ + K` are integrated over a fundamental domain `F` of `Λ`; the
quotient `E/Λ` need not be compact.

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

/-- The part of a fundamental domain covered by the translates of a set `t` has measure at most
that of `t`. -/
@[to_additive /-- The part of a fundamental domain covered by the translates of a set `t` has
measure at most that of `t`. -/]
theorem measure_iUnion_smul_inter_le (hs : IsFundamentalDomain G s μ) (t : Set α) :
    μ ((⋃ g : G, g • t) ∩ s) ≤ μ t := by
  rw [iUnion_inter, hs.measure_eq_tsum t]
  exact measure_iUnion_le _

/-- The integral of an invariant function over a fundamental domain does not change when the
function is moved by an element of a group that acts by measure-preserving maps commuting with the
action. -/
@[to_additive /-- The integral of an invariant function over a fundamental domain does not change
when the function is moved by an element of an additive group that acts by measure-preserving maps
commuting with the action. -/]
theorem setIntegral_comp_smul_of_comm {G' V : Type*} [Group G'] [MulAction G' α]
    [MeasurableConstSMul G' α] [SMulInvariantMeasure G' α μ] [SMulCommClass G' G α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hs : IsFundamentalDomain G s μ) {f : α → V}
    (hf : ∀ (g : G) (x : α), f (g • x) = f x) (a : G') :
    ∫ x in s, f (a • x) ∂μ = ∫ x in s, f x ∂μ := by
  rw [hs.setIntegral_eq (hs.smul_of_comm a) hf, ← image_smul]
  exact ((measurePreserving_smul a μ).setIntegral_image_emb
    (measurableEmbedding_const_smul a) f s).symm

end IsFundamentalDomain

/-- The integral of a `Λ`-periodic function over a fundamental domain of `Λ` is translation
invariant. -/
theorem IsAddFundamentalDomain.setIntegral_comp_add_right {T V : Type*} [AddCommGroup T]
    [MeasurableSpace T] [MeasurableAdd T] {μ : Measure T} [μ.IsAddLeftInvariant]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : AddSubgroup T} [Countable Λ] {s : Set T}
    (hs : IsAddFundamentalDomain Λ s μ) {f : T → V} (hf : ∀ ℓ ∈ Λ, Function.Periodic f ℓ) (a : T) :
    ∫ x in s, f (x + a) ∂μ = ∫ x in s, f x ∂μ := by
  simpa only [vadd_eq_add, add_comm a] using hs.setIntegral_comp_vadd_of_comm
    (fun ℓ x ↦ by rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]; exact hf ℓ ℓ.property x) a

/-! ### Functions supported in the translates of a compact set -/

/-- The product of a countable subgroup and a measurable set is measurable. -/
@[to_additive /-- The sum of a countable additive subgroup and a measurable set is measurable. -/]
theorem _root_.Subgroup.measurableSet_coe_mul {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (H : Subgroup G) [Countable H] {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet ((H : Set G) * s) := by
  rw [H.coe_mul_eq_iUnion_smul]
  exact .iUnion fun h ↦ hs.const_smul h

namespace IsAddFundamentalDomain

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {Λ : AddSubgroup E} [Countable Λ] {F K : Set E}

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
    [SecondCountableTopologyEither E V] [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K) {f : E → V} (hf : Continuous f)
    (hper : ∀ ℓ ∈ Λ, Periodic f ℓ) (hsupp : support f ⊆ (Λ : Set E) + K) : IntegrableOn f F μ := by
  obtain ⟨M, -, hM⟩ := hK.exists_norm_le_of_periodic hf.continuousOn hper hsupp
  exact hF.integrableOn_of_support_subset hK hf.aestronglyMeasurable hM hsupp

/-- On a slab `[a, b] × E` let `f` be Lipschitz and supported in the translates `Λ + K` of a compact
set. Then the integral of `f` over a fundamental domain of `Λ` is a Lipschitz function of time. -/
theorem exists_lipschitzOnWith_setIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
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
