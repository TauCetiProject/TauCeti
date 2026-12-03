/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.NumberTheory.ArithmeticStatistics.LocalConditions

/-!
# Congruence weights

A `CongruenceWeight` supplies one unit-interval-valued factor at each place. Its `weight`
is the Euler product along the localization maps. The predicates `ConvergesTo`,
`IsLocallyConstantAE`, and `IsAcceptable` express pointwise convergence, local constancy
off closed null sets, and eventual triviality off prescribed bad loci, respectively.

The construction `LocalConditions.indicatorWeight` turns allowed local subsets into local
factors. The conventions follow Bhargava and Shankar, *Binary quartic forms having bounded
invariants, and the boundedness of the average rank of elliptic curves*, §2.7
(arXiv:1006.1002v3).
-/

public section

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace TauCeti

/-- A presentation by unit-interval-valued local factors for the localization maps `loc`. -/
structure CongruenceWeight {ι P : Type*} {X : P → Type*} (loc : (p : P) → ι → X p) where
  /-- The factor on the local space at each place. -/
  factor : (p : P) → X p → I

variable {ι P : Type*} {X : P → Type*} {loc : (p : P) → ι → X p}

namespace CongruenceWeight

variable (w : CongruenceWeight loc)

/-- The Euler product of the evaluated local factors, with Mathlib's `tprod` convention. -/
noncomputable def weight (i : ι) : ℝ := ∏' p, (w.factor p (loc p i) : ℝ)

/-- The products of the local factors converge pointwise to `φ`. -/
def ConvergesTo (φ : ι → ℝ) : Prop :=
  ∀ i, HasProd (fun p ↦ (w.factor p (loc p i) : ℝ)) (φ i)

/-- Each local factor is locally constant off a closed null set for its supplied measure. -/
def IsLocallyConstantAE [∀ p, TopologicalSpace (X p)] [∀ p, MeasurableSpace (X p)]
    (μ : (p : P) → Measure (X p)) : Prop :=
  ∀ p, ∃ S : Set (X p), IsClosed S ∧ μ p S = 0 ∧
    ∀ x ∉ S, ∀ᶠ y in 𝓝 x, w.factor p y = w.factor p x

/-- At all but finitely many places, the factor is one outside the supplied bad locus. -/
def IsAcceptable (B : (p : P) → Set (X p)) : Prop :=
  ∀ᶠ p in cofinite, ∀ x ∉ B p, w.factor p x = 1

/-- Compute the weight as the product of the factors evaluated at the localized point. -/
@[simp] theorem weight_apply (i : ι) :
    w.weight i = ∏' p, (w.factor p (loc p i) : ℝ) := (rfl)

/-- Pointwise convergence is equivalent to a `HasProd` at each global point. -/
@[simp] theorem ConvergesTo_iff (φ : ι → ℝ) :
    w.ConvergesTo φ ↔ ∀ i, HasProd (fun p ↦ (w.factor p (loc p i) : ℝ)) (φ i) :=
  (Iff.rfl)

/-- A convergent Euler product equals its stated limit. -/
theorem weight_eq_of_convergesTo {φ : ι → ℝ} (h : w.ConvergesTo φ) (i : ι) :
    w.weight i = φ i := by
  rw [weight_apply]
  exact (h i).tprod_eq

/-- Local constancy is tested on neighborhoods away from closed null sets. -/
@[simp] theorem IsLocallyConstantAE_iff [∀ p, TopologicalSpace (X p)]
    [∀ p, MeasurableSpace (X p)] (μ : (p : P) → Measure (X p)) :
    w.IsLocallyConstantAE μ ↔ ∀ p, ∃ S : Set (X p), IsClosed S ∧ μ p S = 0 ∧
      ∀ x ∉ S, ∀ᶠ y in 𝓝 x, w.factor p y = w.factor p x :=
  (Iff.rfl)

/-- Acceptability is tested outside each bad locus for cofinitely many places. -/
@[simp] theorem IsAcceptable_iff (B : (p : P) → Set (X p)) :
    w.IsAcceptable B ↔ ∀ᶠ p in cofinite, ∀ x ∉ B p, w.factor p x = 1 :=
  (Iff.rfl)

/-- The Euler-product weight is in `[0, 1]`, including under the fallback value of `tprod`. -/
theorem weight_mem_Icc (i : ι) : w.weight i ∈ I := by
  have hClosed : IsClosed (unitInterval.submonoid : Set ℝ) := isClosed_Icc
  rw [weight_apply]
  exact tprod_mem hClosed fun p ↦ (w.factor p (loc p i)).property

/-- A convergent weight has its limit in the unit interval. -/
theorem convergesTo_mem_Icc {φ : ι → ℝ} (h : w.ConvergesTo φ) (i : ι) : φ i ∈ I := by
  rw [← w.weight_eq_of_convergesTo h i]
  exact w.weight_mem_Icc i

end CongruenceWeight

namespace LocalConditions

variable (C : LocalConditions loc)

/-- The weight whose local factors are the indicators of the allowed subsets. -/
noncomputable def indicatorWeight : CongruenceWeight loc where
  factor p := (C.cond p).indicator 1

/-- Evaluate the local factor of the indicator presentation. -/
@[simp] theorem indicatorWeight_factor (p : P) (x : X p) :
    C.indicatorWeight.factor p x = (C.cond p).indicator 1 x := (rfl)

/-- The local indicators multiply to the indicator of the global family. -/
theorem convergesTo_indicatorWeight : C.indicatorWeight.ConvergesTo (C.family.indicator 1) := by
  classical
  rw [CongruenceWeight.ConvergesTo_iff]
  intro i
  by_cases hi : i ∈ C.family
  · rw [indicator_of_mem hi]
    refine hasProd_one.congr_fun fun p ↦ ?_
    have hp : loc p i ∈ C.cond p := (C.mem_family.mp hi) p
    rw [indicatorWeight_factor]
    exact congrArg Subtype.val (indicator_of_mem hp (1 : X p → I))
  · rw [indicator_of_notMem hi]
    have h : ¬ ∀ p, loc p i ∈ C.cond p := fun hp ↦ hi (C.mem_family.mpr hp)
    obtain ⟨p, hp⟩ := not_forall.mp h
    refine hasProd_zero_of_exists_eq_zero ⟨p, ?_⟩
    rw [indicatorWeight_factor]
    exact congrArg Subtype.val (indicator_of_notMem hp (1 : X p → I))

/-- A set containing a point outside its frontier is a neighborhood of that point. -/
private theorem mem_nhds_of_not_mem_frontier {α : Type*} [TopologicalSpace α]
    {s : Set α} {x : α} (hx : x ∈ s) (hfront : x ∉ frontier s) : s ∈ 𝓝 x := by
  exact mem_interior_iff_mem_nhds.mp
    (not_not.mp (hfront ∘ (mem_frontier_iff_notMem_interior hx).2))

/-- Null frontiers suffice for the local constancy of the indicator factors. -/
theorem indicatorWeight_isLocallyConstantAE_of_null_frontier [∀ p, TopologicalSpace (X p)]
    [∀ p, MeasurableSpace (X p)] {μ : (p : P) → Measure (X p)}
    (h : ∀ p, μ p (frontier (C.cond p)) = 0) : C.indicatorWeight.IsLocallyConstantAE μ := by
  rw [CongruenceWeight.IsLocallyConstantAE_iff]
  intro p
  refine ⟨frontier (C.cond p), isClosed_frontier, h p, ?_⟩
  intro x hx
  by_cases hm : x ∈ C.cond p
  · filter_upwards [mem_nhds_of_not_mem_frontier hm hx] with y hy
    simp only [indicatorWeight_factor, indicator_of_mem hm, indicator_of_mem hy, Pi.one_apply]
  · have hc : x ∈ (C.cond p)ᶜ := hm
    have hf : x ∉ frontier (C.cond p)ᶜ := by rwa [frontier_compl]
    filter_upwards [mem_nhds_of_not_mem_frontier hc hf] with y hy
    have hny : y ∉ C.cond p := hy
    simp only [indicatorWeight_factor, indicator_of_notMem hm, indicator_of_notMem hny]

/-- The indicator presentation is acceptable exactly when the allowed subsets eventually contain
the complements of the bad loci. This specialized characterization is not a simp rule:
`CongruenceWeight.IsAcceptable_iff` already provides the general simp normal form. -/
theorem indicatorWeight_isAcceptable_iff (B : (p : P) → Set (X p)) :
    C.indicatorWeight.IsAcceptable B ↔ ∀ᶠ p in cofinite, (B p)ᶜ ⊆ C.cond p := by
  simp only [CongruenceWeight.IsAcceptable_iff, indicatorWeight_factor, indicator_eq_one_iff_mem,
    subset_def, mem_compl_iff]

end LocalConditions

end TauCeti
