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
Congruence weights form a commutative monoid by pointwise multiplication of their factors.
`CongruenceWeight.ConvergesTo.mul` multiplies the limits of convergent weights, and
`CongruenceWeight.weight_one` computes the Euler product of the unit weight.
`CongruenceWeight.IsAcceptable.mul` and `CongruenceWeight.isAcceptable_one` give closure
of acceptability under these operations. The same holds for local constancy off closed null
sets by `CongruenceWeight.IsLocallyConstantAE.mul` and `CongruenceWeight.isLocallyConstantAE_one`.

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
@[ext] structure CongruenceWeight {ι P : Type*} {X : P → Type*} (loc : (p : P) → ι → X p) where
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

/-- Pointwise convergence is equivalent to a `HasProd` at each global point.
This is not a simp lemma so that convergence remains packaged as `ConvergesTo`. -/
theorem convergesTo_iff (φ : ι → ℝ) :
    w.ConvergesTo φ ↔ ∀ i, HasProd (fun p ↦ (w.factor p (loc p i) : ℝ)) (φ i) :=
  (Iff.rfl)

/-- A convergent Euler product equals its stated limit. -/
theorem weight_eq_of_convergesTo {φ : ι → ℝ} (h : w.ConvergesTo φ) (i : ι) : w.weight i = φ i := by
  rw [weight_apply]
  exact (h i).tprod_eq

/-- Local constancy is tested on neighborhoods away from closed null sets.
This is not a simp lemma so that local constancy remains packaged as `IsLocallyConstantAE`. -/
theorem isLocallyConstantAE_iff [∀ p, TopologicalSpace (X p)]
    [∀ p, MeasurableSpace (X p)] (μ : (p : P) → Measure (X p)) :
    w.IsLocallyConstantAE μ ↔ ∀ p, ∃ S : Set (X p), IsClosed S ∧ μ p S = 0 ∧
      ∀ x ∉ S, ∀ᶠ y in 𝓝 x, w.factor p y = w.factor p x :=
  (Iff.rfl)

/-- Acceptability is tested outside each bad locus for cofinitely many places.
This is not a simp lemma so that `LocalConditions.indicatorWeight_isAcceptable_iff` can apply. -/
theorem isAcceptable_iff (B : (p : P) → Set (X p)) :
    w.IsAcceptable B ↔ ∀ᶠ p in cofinite, ∀ x ∉ B p, w.factor p x = 1 :=
  (Iff.rfl)

/-- The Euler-product weight is in `[0, 1]`, including under the fallback value of `tprod`. -/
theorem weight_mem_Icc (i : ι) : w.weight i ∈ I := by
  have hClosed : IsClosed (unitInterval.submonoid : Set ℝ) := by
    rw [unitInterval.coe_unitIntervalSubmonoid]
    exact isClosed_Icc
  rw [weight_apply, ← unitInterval.mem_unitIntervalSubmonoid]
  exact tprod_mem hClosed fun p ↦
    unitInterval.mem_unitIntervalSubmonoid.mpr (w.factor p (loc p i)).property

/-- A convergent weight has its limit in the unit interval. -/
theorem convergesTo_mem_Icc {φ : ι → ℝ} (h : w.ConvergesTo φ) (i : ι) : φ i ∈ I := by
  rw [← w.weight_eq_of_convergesTo h i]
  exact w.weight_mem_Icc i

/-- Multiplication of congruence weights is pointwise on the local factors. -/
noncomputable instance : Mul (CongruenceWeight loc) :=
  ⟨fun w v ↦ ⟨w.factor * v.factor⟩⟩

/-- The factor of a product is the product of the factors. -/
@[simp] theorem factor_mul (v : CongruenceWeight loc) (p : P) (x : X p) :
    (w * v).factor p x = w.factor p x * v.factor p x := (rfl)

/-- The unit weight has all local factors equal to `1`. -/
noncomputable instance : One (CongruenceWeight loc) :=
  ⟨⟨1⟩⟩

/-- The factor of the unit weight at each local point is `1`. -/
@[simp] theorem factor_one (p : P) (x : X p) :
    (1 : CongruenceWeight loc).factor p x = 1 := (rfl)

/-- Congruence weights form a commutative monoid under pointwise multiplication of factors. -/
noncomputable instance : CommMonoid (CongruenceWeight loc) :=
  letI : Pow (CongruenceWeight loc) ℕ := ⟨fun w n ↦ ⟨w.factor ^ n⟩⟩
  Function.Injective.commMonoid factor (fun _ _ h ↦ CongruenceWeight.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The product of two convergent weights converges to the pointwise product of their limits. -/
theorem ConvergesTo.mul {w v : CongruenceWeight loc} {φ ψ : ι → ℝ}
    (hw : w.ConvergesTo φ) (hv : v.ConvergesTo ψ) : (w * v).ConvergesTo (φ * ψ) := by
  intro i
  simpa only [factor_mul, Set.Icc.coe_mul, Pi.mul_apply] using (hw i).mul (hv i)

/-- The unit weight converges to the constant function `1`. -/
theorem convergesTo_one : (1 : CongruenceWeight loc).ConvergesTo 1 := by
  intro i
  simpa only [factor_one, Set.Icc.coe_one, Pi.one_apply] using
    (hasProd_one : HasProd (fun _ : P ↦ (1 : ℝ)) 1)

/-- The Euler product of the unit weight is the constant function `1`. -/
@[simp] theorem weight_one : (1 : CongruenceWeight loc).weight = 1 :=
  funext fun i ↦ (1 : CongruenceWeight loc).weight_eq_of_convergesTo convergesTo_one i

/-- A product of weights is locally constant off the union of the two closed null sets
at each place. -/
theorem IsLocallyConstantAE.mul [∀ p, TopologicalSpace (X p)] [∀ p, MeasurableSpace (X p)]
    {μ : (p : P) → Measure (X p)} {w v : CongruenceWeight loc}
    (hw : w.IsLocallyConstantAE μ) (hv : v.IsLocallyConstantAE μ) :
    (w * v).IsLocallyConstantAE μ := by
  intro p
  obtain ⟨S, hS, hμS, hs⟩ := hw p
  obtain ⟨T, hT, hμT, ht⟩ := hv p
  refine ⟨S ∪ T, hS.union hT, measure_union_null hμS hμT, fun x hx ↦ ?_⟩
  exact ((hs x fun h ↦ hx (.inl h)).and (ht x fun h ↦ hx (.inr h))).mono fun y hy ↦ by
    rw [factor_mul, factor_mul, hy.1, hy.2]

/-- The unit weight is locally constant everywhere. -/
@[simp] theorem isLocallyConstantAE_one [∀ p, TopologicalSpace (X p)]
    [∀ p, MeasurableSpace (X p)] (μ : (p : P) → Measure (X p)) :
    (1 : CongruenceWeight loc).IsLocallyConstantAE μ :=
  fun _ ↦ ⟨∅, isClosed_empty, measure_empty, fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl⟩

/-- Products of weights acceptable relative to the same bad loci are acceptable. -/
theorem IsAcceptable.mul {w v : CongruenceWeight loc} {B : (p : P) → Set (X p)}
    (hw : w.IsAcceptable B) (hv : v.IsAcceptable B) : (w * v).IsAcceptable B :=
  (hw.and hv).mono fun p hp x hx ↦ by rw [factor_mul, hp.1 x hx, hp.2 x hx, one_mul]

/-- The unit weight is acceptable relative to any bad loci. -/
@[simp] theorem isAcceptable_one (B : (p : P) → Set (X p)) :
    (1 : CongruenceWeight loc).IsAcceptable B :=
  Eventually.of_forall fun p x _ ↦ factor_one p x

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
  rw [CongruenceWeight.convergesTo_iff]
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

/-- The Euler-product weight of the local indicators is the indicator of the global family. -/
@[simp] theorem weight_indicatorWeight : C.indicatorWeight.weight = C.family.indicator 1 :=
  funext (C.indicatorWeight.weight_eq_of_convergesTo C.convergesTo_indicatorWeight)

/-- Evaluating the indicator weight detects membership in the global family.
Use this before the general product formula `CongruenceWeight.weight_apply` in simp. -/
@[simp high] theorem weight_indicatorWeight_apply (i : ι) :
    C.indicatorWeight.weight i = C.family.indicator (1 : ι → ℝ) i :=
  congrFun C.weight_indicatorWeight i

/-- Null frontiers suffice for the local constancy of the indicator factors. -/
theorem indicatorWeight_isLocallyConstantAE_of_null_frontier [∀ p, TopologicalSpace (X p)]
    [∀ p, MeasurableSpace (X p)] {μ : (p : P) → Measure (X p)}
    (h : ∀ p, μ p (frontier (C.cond p)) = 0) : C.indicatorWeight.IsLocallyConstantAE μ := by
  rw [CongruenceWeight.isLocallyConstantAE_iff]
  intro p
  refine ⟨frontier (C.cond p), isClosed_frontier, h p, ?_⟩
  intro x hx
  by_cases hm : x ∈ C.cond p
  · have hnhds : C.cond p ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier hm).2 hx)
    filter_upwards [hnhds] with y hy
    simp only [indicatorWeight_factor, indicator_of_mem hm, indicator_of_mem hy, Pi.one_apply]
  · have hc : x ∈ (C.cond p)ᶜ := hm
    have hf : x ∉ frontier (C.cond p)ᶜ := by rwa [frontier_compl]
    have hnhds : (C.cond p)ᶜ ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier hc).2 hf)
    filter_upwards [hnhds] with y hy
    have hny : y ∉ C.cond p := hy
    simp only [indicatorWeight_factor, indicator_of_notMem hm, indicator_of_notMem hny]

/-- Regular local conditions have locally constant indicator factors off closed null sets. -/
theorem IsRegular.indicatorWeight_isLocallyConstantAE [∀ p, TopologicalSpace (X p)]
    [∀ p, MeasurableSpace (X p)] {C : LocalConditions loc} {μ : (p : P) → Measure (X p)}
    (h : C.IsRegular μ) : C.indicatorWeight.IsLocallyConstantAE μ :=
  C.indicatorWeight_isLocallyConstantAE_of_null_frontier fun p ↦ ((C.isRegular_iff μ).mp h p).2

/-- The indicator presentation is acceptable exactly when the allowed subsets eventually contain
the complements of the bad loci. -/
@[simp] theorem indicatorWeight_isAcceptable_iff (B : (p : P) → Set (X p)) :
    C.indicatorWeight.IsAcceptable B ↔ ∀ᶠ p in cofinite, (B p)ᶜ ⊆ C.cond p := by
  simp only [CongruenceWeight.isAcceptable_iff, indicatorWeight_factor, indicator_eq_one_iff_mem,
    subset_def, mem_compl_iff]

end LocalConditions

end TauCeti
