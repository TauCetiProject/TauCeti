/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.NumberTheory.ArithmeticStatistics.LocalConditions

/-!
# Congruence weights

A `CongruenceWeight` supplies one unit-interval-valued factor at each place. Its `weight`
is the Euler product along the localization maps. The predicates `ConvergesTo`,
`IsLocallyConstantAE`, and `IsAcceptable` express pointwise convergence, local constancy
off closed null sets, and eventual triviality off prescribed bad loci, respectively.
Convergence of the Euler product (`ConvergesTo`) holds for every congruence weight: an Euler
product of factors in `[0, 1]` always converges, possibly to zero
(`CongruenceWeight.convergesTo_weight`).
Congruence weights form a commutative monoid by pointwise multiplication of their factors.
`CongruenceWeight.ConvergesTo.mul` multiplies the limits of convergent weights, and
`CongruenceWeight.weight_one` computes the Euler product of the unit weight.
`CongruenceWeight.IsAcceptable.mul`, `CongruenceWeight.IsLocallyConstantAE.mul` and their unit
cases give closure of acceptability and local constancy under these operations.

The local mass `CongruenceWeight.localMass` of a factor is its integral against the local
measure. It lies in `[0, 1]` for a probability measure, and for an acceptable weight with
measurable factors `1 - localMass` is eventually bounded by the measure of the bad locus
(`CongruenceWeight.IsAcceptable.eventually_one_sub_localMass_le`). This is the tail estimate
that makes the Euler product of the local masses converge in the sieves of Bhargava and Shankar.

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

/-- **Euler products of unit-interval factors converge.** The finite partial products decrease
as the set of places grows and are bounded below by `0`, so they converge to their infimum.
Thus every congruence weight converges (`ConvergesTo`), with limit its `weight`. -/
theorem convergesTo_weight : w.ConvergesTo w.weight := by
  intro i
  let coe : I →* ℝ := { toFun := (↑), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have h : HasProd (fun p ↦ w.factor p (loc p i)) (⨅ s : Finset P, ∏ p ∈ s, w.factor p (loc p i)) :=
    hasProd_of_isGLB_of_le_one _ (fun p ↦ unitInterval.le_one _) (isGLB_iInf ..)
  rw [weight_apply]
  exact (h.map coe continuous_subtypeVal).multipliable.hasProd

/-- A weight converges to `φ` exactly when its Euler product is `φ`. -/
theorem convergesTo_iff_weight_eq {φ : ι → ℝ} : w.ConvergesTo φ ↔ w.weight = φ :=
  ⟨fun h ↦ funext (w.weight_eq_of_convergesTo h), fun h ↦ h ▸ w.convergesTo_weight⟩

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

/-- Products of weights acceptable relative to the same bad loci are acceptable. -/
theorem IsAcceptable.mul {w v : CongruenceWeight loc} {B : (p : P) → Set (X p)}
    (hw : w.IsAcceptable B) (hv : v.IsAcceptable B) : (w * v).IsAcceptable B :=
  (hw.and hv).mono fun p hp x hx ↦ by rw [factor_mul, hp.1 x hx, hp.2 x hx, one_mul]

/-- The unit weight is acceptable relative to any bad loci. -/
@[simp] theorem isAcceptable_one (B : (p : P) → Set (X p)) :
    (1 : CongruenceWeight loc).IsAcceptable B :=
  Eventually.of_forall fun p x _ ↦ factor_one p x

section LocallyConstant

variable [∀ p, TopologicalSpace (X p)] [∀ p, MeasurableSpace (X p)] {μ : (p : P) → Measure (X p)}

/-- Factors that are locally constant everywhere are locally constant off the empty null set. -/
theorem isLocallyConstantAE_of_isLocallyConstant (w : CongruenceWeight loc)
    (h : ∀ p, IsLocallyConstant (w.factor p)) : w.IsLocallyConstantAE μ :=
  fun p ↦ ⟨∅, isClosed_empty, measure_empty, fun x _ ↦ (h p).eventually_eq x⟩

/-- The unit weight is locally constant for every choice of local measures. -/
@[simp] theorem isLocallyConstantAE_one : (1 : CongruenceWeight loc).IsLocallyConstantAE μ :=
  isLocallyConstantAE_of_isLocallyConstant _ fun _ ↦ IsLocallyConstant.const 1

/-- The product of weights locally constant off closed null sets is locally constant off the
union of those sets. -/
theorem IsLocallyConstantAE.mul {w v : CongruenceWeight loc} (hw : w.IsLocallyConstantAE μ)
    (hv : v.IsLocallyConstantAE μ) : (w * v).IsLocallyConstantAE μ := by
  intro p
  obtain ⟨S, hS, hSμ, hSw⟩ := hw p
  obtain ⟨T, hT, hTμ, hTv⟩ := hv p
  refine ⟨S ∪ T, hS.union hT, measure_union_null hSμ hTμ, fun x hx ↦ ?_⟩
  rw [mem_union, not_or] at hx
  filter_upwards [hSw x hx.1, hTv x hx.2] with y hy₁ hy₂
  rw [factor_mul, factor_mul, hy₁, hy₂]

/-- A factor locally constant off a closed null set is almost everywhere strongly measurable:
it is continuous on the open complement, which has full measure. -/
theorem IsLocallyConstantAE.aestronglyMeasurable [∀ p, OpensMeasurableSpace (X p)]
    {w : CongruenceWeight loc} (h : w.IsLocallyConstantAE μ) (p : P) :
    AEStronglyMeasurable (fun x ↦ (w.factor p x : ℝ)) (μ p) := by
  obtain ⟨S, hS, hSμ, hSw⟩ := h p
  have hcont : ContinuousOn (fun x ↦ (w.factor p x : ℝ)) Sᶜ := fun x hx ↦
    (continuousAt_const.congr ((hSw x hx).mono fun y hy ↦ by rw [hy])).continuousWithinAt
  have hrestrict : (μ p).restrict Sᶜ = μ p :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr hSμ)
  have h := hcont.aestronglyMeasurable (μ := μ p) hS.isOpen_compl.measurableSet
  rwa [hrestrict] at h

end LocallyConstant

section LocalMass

variable (p : P) [MeasurableSpace (X p)] (μ : Measure (X p))

/-- The local mass `∫ φ_p dμ` of the factor at the place `p`, for the local measure `μ`. -/
noncomputable def localMass : ℝ := ∫ x, (w.factor p x : ℝ) ∂μ

/-- The local mass is the integral of the factor. -/
theorem localMass_def : w.localMass p μ = ∫ x, (w.factor p x : ℝ) ∂μ := (rfl)

/-- The local mass is nonnegative. -/
theorem localMass_nonneg : 0 ≤ w.localMass p μ :=
  integral_nonneg fun x ↦ unitInterval.nonneg (w.factor p x)

/-- For a probability measure the local mass is at most one. A factor that is not integrable
has local mass zero, by the convention of the Bochner integral. -/
theorem localMass_le_one [IsProbabilityMeasure μ] : w.localMass p μ ≤ 1 := by
  rw [localMass_def]
  calc ∫ x, (w.factor p x : ℝ) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun x ↦ unitInterval.nonneg (w.factor p x))
          (integrable_const 1) (Eventually.of_forall fun x ↦ unitInterval.le_one (w.factor p x))
    _ = 1 := by simp

/-- For a probability measure the local mass lies in `[0, 1]`. -/
theorem localMass_mem_Icc [IsProbabilityMeasure μ] : w.localMass p μ ∈ I :=
  ⟨w.localMass_nonneg p μ, w.localMass_le_one p μ⟩

/-- The unit weight has local mass one for every probability measure. -/
@[simp] theorem localMass_one [IsProbabilityMeasure μ] :
    (1 : CongruenceWeight loc).localMass p μ = 1 := by
  simp [localMass_def]

end LocalMass

/-- **Local masses of an acceptable weight.** If the factors are eventually one off measurable
bad loci `B p` and are almost everywhere strongly measurable, then for all but finitely many
places, `1 - ∫ φ_p dμ_p ≤ μ_p(B_p)` for the local probability measures `μ_p`. -/
theorem IsAcceptable.eventually_one_sub_localMass_le [∀ p, MeasurableSpace (X p)]
    {w : CongruenceWeight loc} {B : (p : P) → Set (X p)} (hw : w.IsAcceptable B)
    (hB : ∀ p, MeasurableSet (B p)) (μ : (p : P) → Measure (X p))
    [∀ p, IsProbabilityMeasure (μ p)]
    (hm : ∀ p, AEStronglyMeasurable (fun x ↦ (w.factor p x : ℝ)) (μ p)) :
    ∀ᶠ p in cofinite, 1 - w.localMass p (μ p) ≤ (μ p).real (B p) := by
  filter_upwards [(w.isAcceptable_iff B).mp hw] with p hp
  have hint : Integrable (fun x ↦ (w.factor p x : ℝ)) (μ p) :=
    .of_bound (hm p) 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (unitInterval.nonneg (w.factor p x))]
      exact unitInterval.le_one (w.factor p x))
  have hle : (B p)ᶜ.indicator (1 : X p → ℝ) ≤ fun x ↦ (w.factor p x : ℝ) := by
    intro x
    by_cases hx : x ∈ B p
    · simp [indicator_of_notMem (notMem_compl_iff.mpr hx), unitInterval.nonneg (w.factor p x)]
    · simp [indicator_of_mem (mem_compl hx), hp x hx]
  have h : ∫ x, (B p)ᶜ.indicator (1 : X p → ℝ) x ∂μ p ≤ ∫ x, (w.factor p x : ℝ) ∂μ p :=
    integral_mono ((integrable_const 1).indicator (hB p).compl) hint hle
  rw [integral_indicator_one (hB p).compl, probReal_compl_eq_one_sub (hB p)] at h
  rw [localMass_def]
  linarith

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

/-- The local mass of the indicator presentation is the measure of the allowed subset. -/
@[simp] theorem localMass_indicatorWeight (p : P) [MeasurableSpace (X p)] (μ : Measure (X p))
    (hp : MeasurableSet (C.cond p)) : C.indicatorWeight.localMass p μ = μ.real (C.cond p) := by
  rw [CongruenceWeight.localMass_def]
  simp only [indicatorWeight_factor]
  have h : (fun x ↦ (((C.cond p).indicator (1 : X p → I) x : I) : ℝ)) =
      (C.cond p).indicator 1 := by
    ext x
    by_cases hx : x ∈ C.cond p <;> simp [hx]
  rw [h, integral_indicator_one hp]

end LocalConditions

end TauCeti
