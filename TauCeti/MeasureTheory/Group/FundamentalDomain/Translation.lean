/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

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
-/

public section

open Set
open scoped Pointwise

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

end MeasureTheory
