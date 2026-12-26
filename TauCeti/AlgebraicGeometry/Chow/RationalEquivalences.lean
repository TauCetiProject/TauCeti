/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import TauCeti.AlgebraicGeometry.Chow.TopDimension
public import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Rational equivalences as a direct sum

The group `W_k(X)` records the rational functions witnessing rational equivalence, even when
their principal divisors cancel. It is the direct sum of the multiplicative groups of the
function fields of integral closed subschemes of dimension `k + 1`, indexed by their generic
points. The boundary sends a function to its principal cycle pushed forward to `X`.

On a scheme locally of finite type over a field, every element gives a finite
`RatEquivFamily` with the prescribed boundary. Conversely, on a quasi-compact scheme every
locally finite family is finite. Transporting its rational functions to the reduced closures
of the generic points combines repeated occurrences of the same subscheme by multiplication.
Thus `range_ratEquivBoundary` identifies the image with `RatEquiv X k`, and the cokernel with
the usual Chow group. The transport along the closed immersion uses the reduced closure
identification as in `Chow.principalIntersection_single_apply` and the invariance of principal
cycles under isomorphism as in the divisor class comparison in
`TauCeti.AlgebraicGeometry.Chow.DivisorClass`. No separation or reducedness assumption on
`X` is needed.

## References

* A. Vistoli, *Intersection theory on algebraic stacks and on their moduli spaces*,
  (3.1)–(3.4).
* [The Stacks Project, Section 42.19](https://stacks.math.columbia.edu/tag/02RV).
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped DirectSum

universe u

namespace TauCeti.AlgebraicGeometry.Chow

/-- The group `W_k(X)` of finite sums of nonzero rational functions on integral closed
subschemes of dimension `k + 1`. Addition at a fixed generic point is multiplication. -/
abbrev ratEquivalences (X : Scheme.{u}) (k : ℤ) :=
  ⨁ x : pointsOfDimension X (k + 1),
    Additive (vanishingIdeal ⟨closure {x.val}, isClosed_closure⟩).subscheme.functionFieldˣ

variable (κ : Type u) [Field κ] {X : Scheme.{u}} {k : ℤ}

open Classical in
/-- The finite family indexed by the support of a direct sum element, with one member
for each nonidentity rational function. The index type is exposed so that the dependent
projections can be used directly at points of the support. -/
@[expose] noncomputable def RatEquivFamily.ofDirectSum (r : ratEquivalences X k) :
    RatEquivFamily X k where
  ι := r.support
  W x := (vanishingIdeal ⟨closure {x.val.val}, isClosed_closure⟩).subscheme
  i x := (vanishingIdeal ⟨closure {x.val.val}, isClosed_closure⟩).subschemeι
  genericPoint_mem x :=
    genericPoint_subscheme_vanishingIdeal_closure_mem_pointsOfDimension x.val.property
  r x := (r x.val).toMul
  locallyFinite := locallyFinite_of_finite _

instance (r : ratEquivalences X k) : Finite (RatEquivFamily.ofDirectSum r).ι := by
  unfold RatEquivFamily.ofDirectSum
  infer_instance

open Classical in
/-- The members are indexed by the support of the direct sum element. -/
lemma RatEquivFamily.ofDirectSum_ι (r : ratEquivalences X k) :
    (ofDirectSum r).ι = ↥r.support := rfl

open Classical in
/-- The subscheme at a support point is its reduced closure. -/
@[simp]
lemma RatEquivFamily.ofDirectSum_W (r : ratEquivalences X k) (x : r.support) :
    (ofDirectSum r).W x = (vanishingIdeal ⟨closure {x.val.val}, isClosed_closure⟩).subscheme :=
  rfl

open Classical in
/-- Each reduced closure is included by its canonical closed immersion. -/
@[simp]
lemma RatEquivFamily.ofDirectSum_i (r : ratEquivalences X k) (x : r.support) :
    (ofDirectSum r).i x = (vanishingIdeal ⟨closure {x.val.val}, isClosed_closure⟩).subschemeι :=
  rfl

open Classical in
/-- The rational function on a member is the corresponding coefficient. -/
@[simp]
lemma RatEquivFamily.ofDirectSum_r (r : ratEquivalences X k) (x : r.support) :
    (ofDirectSum r).r x = (r x.val).toMul := rfl

variable [IsLocallyNoetherian X]

/-- For a family with finitely many members, the locally finite sum is the ordinary sum. -/
lemma RatEquivFamily.cycle_eq_sum (F : RatEquivFamily X k) [Fintype F.ι] :
    F.cycle = ∑ j, F.component j := by
  ext x
  simp only [cycle_apply, finsum_eq_sum_of_fintype,
    Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]

variable [X.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))]

open Classical in
variable (X k) in
/-- The boundary `W_k(X) → Z_k(X)` sending each rational function to its principal cycle
pushed forward along the inclusion of its reduced closure. -/
noncomputable def ratEquivBoundary : ratEquivalences X k →+ cyclesOfDimension X k :=
  DirectSum.toAddMonoid fun x ↦ AddMonoidHom.mk'
    (fun r ↦ ⟨AlgebraicCycle.map (vanishingIdeal ⟨closure {x.val}, isClosed_closure⟩).subschemeι
      height height (AlgebraicCycle.div r.toMul), by
        let i := (vanishingIdeal ⟨closure {x.val}, isClosed_closure⟩).subschemeι
        have h := genericPoint_subscheme_vanishingIdeal_closure_mem_pointsOfDimension x.property
        rw [← RatEquivFamily.cycle_single i h]
        exact RatEquivFamily.cycle_mem_cyclesOfDimension κ _⟩)
    fun r s ↦ Subtype.ext (by
      dsimp only [AddSubgroup.coe_add]
      rw [toMul_add, AlgebraicCycle.div_mul, AlgebraicCycle.map_add])

/-- The boundary on a single summand is the pushforward of its principal cycle. -/
@[simp]
lemma coe_ratEquivBoundary_of [dec : DecidableEq (pointsOfDimension X (k + 1))]
    (x : pointsOfDimension X (k + 1))
    (r : Additive (vanishingIdeal ⟨closure {x.val}, isClosed_closure⟩).subscheme.functionFieldˣ) :
    (ratEquivBoundary κ X k (DirectSum.of _ x r) : AlgebraicCycle X ℤ) =
      AlgebraicCycle.map (vanishingIdeal ⟨closure {x.val}, isClosed_closure⟩).subschemeι
        height height (AlgebraicCycle.div r.toMul) := by
  rw [Subsingleton.elim dec (by clear dec; classical exact inferInstance)]
  clear dec
  classical
  rw [ratEquivBoundary, DirectSum.toAddMonoid_of]
  rfl

/-- The family on the support represents the boundary, with no compactness hypothesis. -/
theorem RatEquivFamily.cycle_ofDirectSum (r : ratEquivalences X k) :
    (ofDirectSum r).cycle = (ratEquivBoundary κ X k r : AlgebraicCycle X ℤ) := by
  classical
  let : Fintype (ofDirectSum r).ι := by unfold ofDirectSum; infer_instance
  let b := (cyclesOfDimension X k).subtype.comp (ratEquivBoundary κ X k)
  have h := congrArg b (DirectSum.sum_support_of r)
  rw [map_sum, ← Finset.sum_coe_sort] at h
  refine (cycle_eq_sum _).trans (Eq.trans ?_ h)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  -- The index type and dependent projections here are those of the support family.
  rw [component_def]
  exact (coe_ratEquivBoundary_of κ x.val (r x.val)).symm

/-- Every boundary is rationally equivalent to zero, even on a non-quasi-compact scheme. -/
theorem ratEquivBoundary_mem_ratEquiv (r : ratEquivalences X k) :
    ratEquivBoundary κ X k r ∈ RatEquiv X k :=
  mem_ratEquiv_iff.mpr ⟨.ofDirectSum r, RatEquivFamily.cycle_ofDirectSum κ r⟩

/-- A boundary has zero Chow class. -/
@[simp]
lemma cycleClass_ratEquivBoundary (r : ratEquivalences X k) :
    cycleClass (ratEquivBoundary κ X k r) = 0 :=
  cycleClass_eq_zero_iff.mpr (ratEquivBoundary_mem_ratEquiv κ r)

/-- An integral closed subscheme may be given by any closed immersion. Its principal
cycle comes from the summand indexed by the image of its generic point. -/
theorem exists_ratEquivBoundary_of_isClosedImmersion
    [DecidableEq (pointsOfDimension X (k + 1))] {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (i : W ⟶ X) [IsClosedImmersion i]
    (hW : genericPoint W ∈ pointsOfDimension W (k + 1)) (r : W.functionFieldˣ) :
    ∃ (x : pointsOfDimension X (k + 1))
      (s : Additive (vanishingIdeal ⟨closure {x.val}, isClosed_closure⟩).subscheme.functionFieldˣ),
      x.val = i (genericPoint W) ∧
        (ratEquivBoundary κ X k (DirectSum.of _ x s) : AlgebraicCycle X ℤ) =
          AlgebraicCycle.map i height height (AlgebraicCycle.div r) := by
  classical
  have hx : i (genericPoint W) ∈ pointsOfDimension X (k + 1) := by
    rwa [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height, ← mem_pointsOfDimension]
  let x : pointsOfDimension X (k + 1) := ⟨_, hx⟩
  have hr : Set.range i = (⟨closure {x.val}, isClosed_closure⟩ : Closeds X) := by
    have h := (genericPoint_spec W).image i.continuous
    rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] at h
    exact h.symm
  let j := (vanishingIdeal ⟨closure {x.val}, isClosed_closure⟩).subschemeι
  let e := IsClosedImmersion.lift j i
    (by simpa [j] using vanishingIdeal_le_ker_of_range_subset i hr.le)
  have he : e ≫ j = i := IsClosedImmersion.lift_fac _ _ _
  have : IsIso e := i.isIso_lift_subschemeι_vanishingIdeal hr
  refine ⟨x, Additive.ofMul (Units.map (inv e).functionFieldMap.hom.toMonoidHom r), rfl, ?_⟩
  rw [coe_ratEquivBoundary_of, toMul_ofMul, ← AlgebraicCycle.map_height_div_of_isIso e,
    ← AlgebraicCycle.map_height_comp_of_isClosedImmersion]
  dsimp only [j] at he
  simp only [he]

/-- A finite family has the same cycle as a direct sum element. Repeated occurrences of an
integral closed subscheme contribute to the same summand. -/
theorem RatEquivFamily.exists_ratEquivBoundary (F : RatEquivFamily X k) [Finite F.ι] :
    ∃ r : ratEquivalences X k, (ratEquivBoundary κ X k r : AlgebraicCycle X ℤ) = F.cycle := by
  classical
  let := Fintype.ofFinite F.ι
  choose x s hs using fun j ↦ exists_ratEquivBoundary_of_isClosedImmersion κ (F.i j)
    (F.genericPoint_mem j) (F.r j)
  let r (j : F.ι) : ratEquivalences X k := DirectSum.of _ (x j) (s j)
  refine ⟨∑ j, r j, ?_⟩
  let b := (cyclesOfDimension X k).subtype.comp (ratEquivBoundary κ X k)
  refine (map_sum b r Finset.univ).trans ?_
  rw [cycle_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (hs j).2.trans (F.component_def j).symm

variable (X k) [CompactSpace X]

/-- On a quasi-compact scheme locally of finite type over a field, the image of the
direct sum boundary is exactly the subgroup of cycles rationally equivalent to zero. -/
theorem range_ratEquivBoundary : (ratEquivBoundary κ X k).range = RatEquiv X k := by
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    exact ratEquivBoundary_mem_ratEquiv κ r
  · intro α hα
    obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
    let : Fintype F.ι := F.locallyFinite.fintypeOfCompact fun j ↦ Set.range_nonempty (F.i j)
    obtain ⟨r, hr⟩ := F.exists_ratEquivBoundary κ
    exact ⟨r, Subtype.ext (hr.trans hF)⟩

/-- The direct sum presentation of the Chow group, with the class map on representatives. -/
noncomputable def quotientRangeRatEquivBoundaryEquivChowGroup :
    cyclesOfDimension X k ⧸ (ratEquivBoundary κ X k).range ≃+ ChowGroup X k :=
  (QuotientAddGroup.quotientAddEquivOfEq ((range_ratEquivBoundary κ X k).trans
    (AddSubgroup.ext fun _ ↦ cycleClass_eq_zero_iff.symm))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective cycleClass cycleClass_surjective)

/-- The quotient comparison carries the class of a cycle to its usual Chow class. -/
@[simp]
lemma quotientRangeRatEquivBoundaryEquivChowGroup_mk (α : cyclesOfDimension X k) :
    quotientRangeRatEquivBoundaryEquivChowGroup κ X k (QuotientAddGroup.mk α) = cycleClass α := by
  simp [quotientRangeRatEquivBoundaryEquivChowGroup]

/-- The inverse comparison sends a Chow class to the same cycle modulo boundaries. -/
@[simp]
lemma quotientRangeRatEquivBoundaryEquivChowGroup_symm_cycleClass (α : cyclesOfDimension X k) :
    (quotientRangeRatEquivBoundaryEquivChowGroup κ X k).symm (cycleClass α) =
      QuotientAddGroup.mk α := by
  rw [AddEquiv.symm_apply_eq, quotientRangeRatEquivBoundaryEquivChowGroup_mk]

end TauCeti.AlgebraicGeometry.Chow
