/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.GroupTheory.Coset.CoverMultiplicity

/-!
# Integrating the inverse cover multiplicity

Let a group `G` act on `X`, let `S` and `A` be subgroups of `G`, and let `T ⊆ X` be stable under
`S ∩ A`. The cover multiplicity `mult(t) = Subgroup.coverMultiplicity S A T t` counts the classes
`r (S ∩ A)` of the `r ∈ S` with `r⁻¹ • t ∈ T`, and is `0` when there are infinitely many. For a
left invariant measure `η` on `S`, when `mult(t) ≠ 0` the set of `u ∈ S` with `u⁻¹ • t ∈ T` is the
union of these `mult(t)` classes, so its measure is `mult(t) * η (S ∩ A)`. The function
`1_T / mult`, read at `u⁻¹ • t` and integrated over `u ∈ S`, is therefore `η (S ∩ A)` at the
points of nonzero multiplicity and `0` elsewhere: the translates of `T`, weighted by the inverse
multiplicity, cover the points of nonzero multiplicity exactly once on average.

## Main results

* `Subgroup.measurableSet_setOf_inv_smul_mem`, `Subgroup.measure_setOf_inv_smul_mem`: if
  `mult(t) ≠ 0`, the set `{u ∈ S | u⁻¹ • t ∈ T}` is measurable, of measure `mult(t) * η (S ∩ A)`.
* `Subgroup.lintegral_indicator_inv_coverMultiplicity`: the integral of `1_T(u⁻¹ • t) / mult` over
  `u ∈ S` is `η (S ∩ A)` times the indicator of the points of nonzero multiplicity.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61-93: the class set of a
  group compact at infinity, with each class weighted by the inverse order of its stabiliser. The
  weighting of the translates of `T` by inverse cover multiplicities is the general form of this.

Adapted from `New.Seesaw.measure_union_cosets` and
`New.Seesaw.lintegral_indicator_inv_coverMultiplicity` in
`src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). There `X` is
the set of cosets of an open subgroup of a finite adelic unitary group, `T` is finite and `A` is
open; here the action, `T` and `A` are arbitrary, and only `S ∩ A` needs to be measurable in `S`.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal NNReal Pointwise

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X] {S A : Subgroup G} {T : Set X}
  [MeasurableSpace S] [MeasurableMul S] (η : Measure S) [η.IsMulLeftInvariant]

omit [MeasurableSpace S] [MeasurableMul S] in
/-- The set of `u ∈ S` with `u⁻¹ • t ∈ T` is the union of the classes `r (S ∩ A)` of the `r ∈ S`
with `r⁻¹ • t ∈ T`, when `T` is stable under `S ∩ A`. -/
private theorem setOf_inv_smul_mem_eq_biUnion (hT : ∀ g ∈ S ⊓ A, ∀ y ∈ T, g • y ∈ T) (t : X) :
    {u : S | u⁻¹ • t ∈ T} =
      ⋃ c ∈ ((↑) : G → G ⧸ A) '' {r | r ∈ S ∧ r⁻¹ • t ∈ T}, {s : S | ((s : G) : G ⧸ A) = c} := by
  ext u
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro hu
    exact ⟨_, ⟨u, ⟨u.property, by rwa [Subgroup.smul_def, coe_inv] at hu⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, ⟨hr, hrt⟩, rfl⟩, hu⟩
    -- `u` and `r` lie in the same class of `S ∩ A`, which preserves `T`.
    have hmem : (u : G)⁻¹ * r ∈ S ⊓ A :=
      Subgroup.mem_inf.2 ⟨mul_mem (inv_mem u.property) hr, QuotientGroup.eq.1 hu⟩
    have h := hT _ hmem _ hrt
    rwa [smul_smul, mul_assoc, mul_inv_cancel, mul_one, ← coe_inv, ← Subgroup.smul_def] at h

omit [MeasurableSpace S] [MeasurableMul S] in
/-- The class `r (S ∩ A)` of `r ∈ S` is a left translate of `S ∩ A` in `S`. -/
private theorem setOf_mk_eq_preimage {r : G} (hr : r ∈ S) :
    {s : S | ((s : G) : G ⧸ A) = r} =
      (fun s ↦ (⟨r, hr⟩ : S)⁻¹ * s) ⁻¹' (A.subgroupOf S : Set S) := by
  ext s
  simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, mem_subgroupOf, coe_mul, coe_inv]
  rw [eq_comm, QuotientGroup.eq]

/-- Let `T` be stable under `S ∩ A`, with `S ∩ A` measurable in `S`. If the cover multiplicity of
`t` is not zero, then the set of `u ∈ S` with `u⁻¹ • t ∈ T` is measurable: it is a finite union of
translates of `S ∩ A`. -/
theorem measurableSet_setOf_inv_smul_mem (hA : MeasurableSet (A.subgroupOf S : Set S))
    (hT : ∀ g ∈ S ⊓ A, ∀ y ∈ T, g • y ∈ T) {t : X} (ht : S.coverMultiplicity A T t ≠ 0) :
    MeasurableSet {u : S | u⁻¹ • t ∈ T} := by
  have hfin : (((↑) : G → G ⧸ A) '' {r | r ∈ S ∧ r⁻¹ • t ∈ T}).Finite :=
    finite_of_ncard_ne_zero (coverMultiplicity_eq_ncard_image S A T t ▸ ht)
  rw [setOf_inv_smul_mem_eq_biUnion hT]
  refine hfin.measurableSet_biUnion fun c hc ↦ ?_
  obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hc
  rw [setOf_mk_eq_preimage hr]
  exact measurable_const_mul _ hA

/-- **The measure of the elements carrying a point into `T`.** Let `T` be stable under `S ∩ A`,
with `S ∩ A` measurable in `S`, and let `η` be a left invariant measure on `S`. If the cover
multiplicity of `t` is not zero, then the set of `u ∈ S` with `u⁻¹ • t ∈ T` has measure
`mult(t) * η (S ∩ A)`. -/
theorem measure_setOf_inv_smul_mem (hA : MeasurableSet (A.subgroupOf S : Set S))
    (hT : ∀ g ∈ S ⊓ A, ∀ y ∈ T, g • y ∈ T) {t : X} (ht : S.coverMultiplicity A T t ≠ 0) :
    η {u : S | u⁻¹ • t ∈ T} = S.coverMultiplicity A T t * η (A.subgroupOf S) := by
  set F : Set (G ⧸ A) := ((↑) : G → G ⧸ A) '' {r | r ∈ S ∧ r⁻¹ • t ∈ T}
  have hF : S.coverMultiplicity A T t = F.ncard := coverMultiplicity_eq_ncard_image S A T t
  have hFfin : F.Finite := finite_of_ncard_ne_zero (hF ▸ ht)
  -- The set is the disjoint union over `c ∈ F` of the classes `{s ∈ S | s A = c}`, each a
  -- translate of `S ∩ A`.
  let fiber (c : G ⧸ A) : Set S := {s | ((s : G) : G ⧸ A) = c}
  have hunion : {u : S | u⁻¹ • t ∈ T} = ⋃ c ∈ hFfin.toFinset, fiber c := by
    rw [setOf_inv_smul_mem_eq_biUnion hT]
    simp only [Finite.mem_toFinset, fiber, F]
  have hmeas {c : G ⧸ A} (hc : c ∈ F) : MeasurableSet (fiber c) := by
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hc
    simp only [fiber]
    rw [setOf_mk_eq_preimage hr]
    exact measurable_const_mul _ hA
  have hmeasure {c : G ⧸ A} (hc : c ∈ F) : η (fiber c) = η (A.subgroupOf S) := by
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hc
    simp only [fiber]
    rw [setOf_mk_eq_preimage hr, measure_preimage_mul]
  have hdisj : (hFfin.toFinset : Set (G ⧸ A)).PairwiseDisjoint fiber :=
    fun c _ d _ hcd ↦ disjoint_left.2 fun _ hc hd ↦ hcd (hc.symm.trans hd)
  rw [hunion, measure_biUnion_finset hdisj fun c hc ↦ hmeas (hFfin.mem_toFinset.1 hc),
    Finset.sum_congr rfl fun c hc ↦ hmeasure (hFfin.mem_toFinset.1 hc), Finset.sum_const,
    nsmul_eq_mul, hF, ncard_eq_toFinset_card F hFfin]

/-- **The inverse cover multiplicity integrates to the mass of `S ∩ A`.** Let `T` be stable under
`S ∩ A`, and let `η` be a left invariant measure on `S` for which `S ∩ A` is measurable. Then the
function `1_T / mult`, read at `u⁻¹ • t` and integrated over `u ∈ S`, is `η (S ∩ A)` if the cover
multiplicity `mult(t)` is not zero, and `0` if it is. -/
theorem lintegral_indicator_inv_coverMultiplicity (hA : MeasurableSet (A.subgroupOf S : Set S))
    (hT : ∀ g ∈ S ⊓ A, ∀ y ∈ T, g • y ∈ T) (t : X) :
    ∫⁻ u : S, ((T.indicator (fun x ↦ (S.coverMultiplicity A T x : ℝ≥0)⁻¹) (u⁻¹ • t) : ℝ≥0) :
        ℝ≥0∞) ∂η =
      η (A.subgroupOf S) * {x | S.coverMultiplicity A T x ≠ 0}.indicator 1 t := by
  -- The multiplicity is constant on the `S`-orbit of `t`, so the integrand is the constant
  -- `1 / mult(t)` on `{u | u⁻¹ • t ∈ T}` and `0` off it.
  have h (u : S) :
      ((T.indicator (fun x ↦ (S.coverMultiplicity A T x : ℝ≥0)⁻¹) (u⁻¹ • t) : ℝ≥0) : ℝ≥0∞) =
        {u : S | u⁻¹ • t ∈ T}.indicator
          (fun _ ↦ (((S.coverMultiplicity A T t : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) u := by
    by_cases hu : u⁻¹ • t ∈ T
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ {u : S | u⁻¹ • t ∈ T} from hu),
        Subgroup.smul_def, coverMultiplicity_smul (u⁻¹).property]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ {u : S | u⁻¹ • t ∈ T} from hu),
        ENNReal.coe_zero]
  simp_rw [h]
  by_cases ht : S.coverMultiplicity A T t = 0
  · simp [ht]
  rw [lintegral_indicator_const (measurableSet_setOf_inv_smul_mem hA hT ht),
    measure_setOf_inv_smul_mem η hA hT ht, indicator_of_mem ht]
  simp [ENNReal.coe_inv (Nat.cast_ne_zero.2 ht), ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 ht) (ENNReal.natCast_ne_top _)]

end Subgroup
