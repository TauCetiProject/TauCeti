/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericalSpace
public import TauCeti.AlgebraicGeometry.Curves.Image.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.Algebra.Group.TypeTags.Hom

/-!
# Nef real classes and their pullbacks

A real combination of line bundles can be nef even when some coefficients are negative.
We test the whole combination on each proper integral closed curve. For a proper scheme
this test factors through the real Picard group and then through numerical equivalence.
The resulting cone in the real numerical space consists exactly of classes nonnegative
on every integral closed curve.

The curve image formula also gives a test on arbitrary maps from proper integral curves.
In particular one can pull a nef real class back along either projection of a graph,
even when the projection contracts curves.

## Main results

* `mem_formalNefCone_iff_of_isCurveOver` and `mapDomain_pullback_mem_formalNefCone`
* `mem_nefCone_iff` and `toRealNumericalClasses_mem_nefCone_iff`

## References

* S. D. Cutkosky, *Teissier's problem on inequalities of nef divisors over an arbitrary
  field*, arXiv:1304.1218v1, §2.2.
* The curve image argument follows `IsNef.intersectionNumber_nonneg_of_isCurveOver`
  in `TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback`, adapted there from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/Nef/Pullback.lean).
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {C X Y : Scheme.{u}}

section Degree

variable [C.Over (Spec (.of k))] (i : C ⟶ X)

/-- The real-linear extension of the degree along `i` to formal combinations. -/
def realCurveDegree : (LineBundleClass X →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun a ↦ (intersectionNumber k i a : ℝ)

/-- Compute the degree by summing over the support. -/
theorem realCurveDegree_apply (ω : LineBundleClass X →₀ ℝ) :
    realCurveDegree k i ω = ω.sum fun a t ↦ t * (intersectionNumber k i a : ℝ) := by
  simp [realCurveDegree, Finsupp.linearCombination_apply]

@[simp]
theorem realCurveDegree_single (a : LineBundleClass X) (t : ℝ) :
    realCurveDegree k i (Finsupp.single a t) = t * (intersectionNumber k i a : ℝ) := by
  simp [realCurveDegree]

/-- Pulling back a combination amounts to composing the test morphism. -/
@[simp]
theorem realCurveDegree_mapDomain_pullback (f : X ⟶ Y) (ω : LineBundleClass Y →₀ ℝ) :
    realCurveDegree k i (ω.mapDomain (pullback f)) = realCurveDegree k (i ≫ f) ω := by
  simp [realCurveDegree, Finsupp.linearCombination_mapDomain, Function.comp_def]

/-- A contracted curve has degree zero for every real combination. -/
theorem realCurveDegree_eq_zero_of_subsingleton_image (hi : Subsingleton i.image)
    (ω : LineBundleClass X →₀ ℝ) : realCurveDegree k i ω = 0 := by
  simp [realCurveDegree_apply, intersectionNumber_eq_zero_of_subsingleton_image k i hi]

/-- For a nonconstant map from a proper integral curve, the degree is the degree on
the image multiplied by the full function-field degree, including inseparability. -/
theorem realCurveDegree_eq_finrank_mul_of_not_subsingleton_image [C.IsCurveOver k]
    [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [i.IsOver (Spec (.of k))]
    (hi : ¬ Subsingleton i.image) (ω : LineBundleClass X →₀ ℝ) :
    realCurveDegree k i ω =
      Module.finrank i.toImage.functionFieldMap.hom.fieldRange C.functionField *
        realCurveDegree k i.imageι ω := by
  simp only [realCurveDegree_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [intersectionNumber_eq_finrank_mul_of_not_subsingleton_image k i hi, Int.cast_mul,
    Int.cast_natCast, mul_left_comm]

end Degree

variable (x : X ⟶ Spec (.of k))

/-- The cone of formal real combinations having nonnegative degree on every proper
integral closed curve over the ground field. -/
def formalNefCone : PointedCone ℝ (LineBundleClass X →₀ ℝ) where
  carrier := {ω | ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
      C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 → 0 ≤ realCurveDegree k i ω}
  zero_mem' := fun _ _ _ _ _ _ _ _ ↦ by simp
  add_mem' := fun ha hb C _ _ _ i _ hi hC ↦ by
    rw [map_add]
    exact add_nonneg (ha C i hi hC) (hb C i hi hC)
  smul_mem' := fun t _ ha C _ _ _ i _ hi hC ↦ by
    rw [LinearMap.map_smul_of_tower]
    exact mul_nonneg t.val_nonneg (ha C i hi hC)

/-- Membership is tested on integral closed curves proper over the field. -/
theorem mem_formalNefCone_iff {ω : LineBundleClass X →₀ ℝ} :
    ω ∈ formalNefCone k x ↔ ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
      [IsProper (C ↘ Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
      C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 → 0 ≤ realCurveDegree k i ω :=
  Iff.rfl

/-- A single line bundle with coefficient one recovers ordinary nefness. -/
@[simp]
theorem single_one_mem_formalNefCone_iff (a : LineBundleClass X) :
    Finsupp.single a (1 : ℝ) ∈ formalNefCone k x ↔ IsNef k x a := by
  simp [mem_formalNefCone_iff, isNef_iff]

/-- On a separated scheme locally of finite type it suffices, equivalently, to test
all morphisms from proper integral curves, including constant maps. -/
theorem mem_formalNefCone_iff_of_isCurveOver [IsSeparated x] [LocallyOfFiniteType x]
    {ω : LineBundleClass X →₀ ℝ} :
    ω ∈ formalNefCone k x ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ X),
        C ↘ Spec (.of k) = i ≫ x → 0 ≤ realCurveDegree k i ω := by
  rw [mem_formalNefCone_iff]
  constructor
  · intro h C _ _ i hi
    let : X.Over (Spec (.of k)) := ⟨x⟩
    have : IsSeparated (X ↘ Spec (.of k)) := ‹IsSeparated x›
    have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType x›
    have : i.IsOver (Spec (.of k)) := ⟨hi.symm⟩
    by_cases hsub : Subsingleton i.image
    · exact (realCurveDegree_eq_zero_of_subsingleton_image k i hsub ω).ge
    have := i.isCurveOver_image_of_not_subsingleton (k := k) hsub
    rw [realCurveDegree_eq_finrank_mul_of_not_subsingleton_image k i hsub]
    exact mul_nonneg (Nat.cast_nonneg _) (h _ i.imageι (comp_over _ _).symm
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k))
  · intro h C _ _ _ i _ hi hC
    have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hC⟩
    exact h C i hi

/-- Pullback preserves nefness of real combinations. The source need not be proper. -/
theorem mapDomain_pullback_mem_formalNefCone [IsSeparated x] [LocallyOfFiniteType x]
    {ω : LineBundleClass X →₀ ℝ} (h : ω ∈ formalNefCone k x) (f : Y ⟶ X) :
    ω.mapDomain (pullback f) ∈ formalNefCone k (f ≫ x) := by
  refine (mem_formalNefCone_iff _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hC⟩
  rw [realCurveDegree_mapDomain_pullback]
  exact (mem_formalNefCone_iff_of_isCurveOver k x).mp h C (i ≫ f)
    (hi.trans (Category.assoc _ _ _).symm)

/-- Send a formal combination to its class in the real Picard group. -/
def toRealPicard (X : Scheme.{u}) :
    (LineBundleClass X →₀ ℝ) →ₗ[ℝ] ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
  Finsupp.linearCombination ℝ fun a ↦ (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul a

@[simp]
theorem toRealPicard_single (a : LineBundleClass X) (t : ℝ) :
    toRealPicard X (Finsupp.single a t) = t ⊗ₜ[ℤ] Additive.ofMul a := by
  rw [toRealPicard, Finsupp.linearCombination_single, ← tmul_eq_smul_one_tmul]

/-- Every real Picard class admits a finite presentation by line bundles. -/
theorem toRealPicard_surjective (X : Scheme.{u}) : Function.Surjective (toRealPicard X) := by
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul t a => exact ⟨_, toRealPicard_single a.toMul t⟩
  | add _ _ h h' =>
    obtain ⟨ω, rfl⟩ := h
    obtain ⟨η, rfl⟩ := h'
    exact ⟨ω + η, map_add _ _ _⟩

/-- Formal pullback represents the scalar extension of Picard pullback. -/
@[simp]
theorem toRealPicard_mapDomain_pullback (f : Y ⟶ X) (ω : LineBundleClass X →₀ ℝ) :
    toRealPicard Y (ω.mapDomain (pullback f)) =
      f.picardPullbackLinearMap.baseChange ℝ (toRealPicard X ω) := by
  simp [toRealPicard, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination,
    Function.comp_def]

variable [IsProper x]

/-- The numerical class of a formal real combination, via the real Picard group. -/
def toRealNumericalClasses : (LineBundleClass X →₀ ℝ) →ₗ[ℝ] RealNumericalClasses k x :=
  (LinearMap.baseChange ℝ
    (QuotientGroup.mk' (numericallyTrivialClasses k x)).toAdditive.toIntLinearMap).comp
      (toRealPicard X)

/-- The numerical class depends only on the real Picard class. -/
theorem toRealNumericalClasses_apply (ω : LineBundleClass X →₀ ℝ) :
    toRealNumericalClasses k x ω =
      LinearMap.baseChange ℝ
        (QuotientGroup.mk' (numericallyTrivialClasses k x)).toAdditive.toIntLinearMap
        (toRealPicard X ω) :=
  (rfl)

@[simp]
theorem toRealNumericalClasses_single (a : LineBundleClass X) (t : ℝ) :
    toRealNumericalClasses k x (Finsupp.single a t) =
      t ⊗ₜ[ℤ] Additive.ofMul (a : LineBundleClass X ⧸ numericallyTrivialClasses k x) := by
  rw [toRealNumericalClasses_apply, toRealPicard_single, LinearMap.baseChange_tmul]
  simp

/-- Every real numerical class has a formal representative. -/
theorem toRealNumericalClasses_surjective : Function.Surjective (toRealNumericalClasses k x) :=
  (LinearMap.baseChange_surjective ℝ
    (MonoidHom.toAdditive_surjective_iff.2 (QuotientGroup.mk'_surjective
      (numericallyTrivialClasses k x)))).comp (toRealPicard_surjective X)

/-- The numerical pairing with an integral closed curve computes the degree of any
formal representative. -/
@[simp]
theorem numericalIntersectionNumberBaseChange_toRealNumericalClasses
    [IsIntegral C] [C.Over (Spec (.of k))] {i : C ⟶ X} [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1)
    (ω : LineBundleClass X →₀ ℝ) :
    numericalIntersectionNumberBaseChange x hi hC ℝ (toRealNumericalClasses k x ω) =
      realCurveDegree k i ω := by
  induction ω using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h h' => simp [h, h']
  | single a t => simp

/-- The nef cone in the real numerical space, as the image of the cone of
formal combinations. -/
def nefCone : PointedCone ℝ (RealNumericalClasses k x) :=
  PointedCone.map (toRealNumericalClasses k x) (formalNefCone k x)

/-- Every nef numerical class has a nef formal representative. -/
theorem mem_nefCone_iff_exists {v : RealNumericalClasses k x} :
    v ∈ nefCone k x ↔ ∃ ω ∈ formalNefCone k x, toRealNumericalClasses k x ω = v :=
  PointedCone.mem_map

/-- The numerical class of a formal combination is nef precisely when the
combination itself is nef. -/
@[simp]
theorem toRealNumericalClasses_mem_nefCone_iff {ω : LineBundleClass X →₀ ℝ} :
    toRealNumericalClasses k x ω ∈ nefCone k x ↔ ω ∈ formalNefCone k x := by
  rw [mem_nefCone_iff_exists]
  refine ⟨?_, fun h ↦ ⟨ω, h, rfl⟩⟩
  rintro ⟨η, hη, he⟩
  refine (mem_formalNefCone_iff _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_
  rw [← numericalIntersectionNumberBaseChange_toRealNumericalClasses k x hi hC, ← he,
    numericalIntersectionNumberBaseChange_toRealNumericalClasses]
  exact (mem_formalNefCone_iff k x).mp hη C i hi hC

/-- The nef cone consists of exactly the numerical classes pairing nonnegatively
with every integral closed curve. -/
theorem mem_nefCone_iff {v : RealNumericalClasses k x} :
    v ∈ nefCone k x ↔ ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
      (i : C ⟶ X) [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x)
      (hC : topologicalKrullDim C = 1), 0 ≤ numericalIntersectionNumberBaseChange x hi hC ℝ v := by
  obtain ⟨ω, rfl⟩ := toRealNumericalClasses_surjective k x v
  rw [toRealNumericalClasses_mem_nefCone_iff, mem_formalNefCone_iff]
  simp only [numericalIntersectionNumberBaseChange_toRealNumericalClasses]
  constructor
  · intro h C _ _ i _ hi hC
    have : IsProper (C ↘ Spec (.of k)) := hi.symm ▸ inferInstanceAs (IsProper (i ≫ x))
    exact h C i hi hC
  · exact fun h C _ _ _ i _ ↦ h C i

/-- The numerical class of a line bundle is nef exactly when the bundle is nef. -/
@[simp]
theorem one_tmul_mk_mem_nefCone_iff (a : LineBundleClass X) :
    (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (a : LineBundleClass X ⧸ numericallyTrivialClasses k x) ∈
      nefCone k x ↔ IsNef k x a := by
  rw [← toRealNumericalClasses_single, toRealNumericalClasses_mem_nefCone_iff,
    single_one_mem_formalNefCone_iff]

end TauCeti.AlgebraicGeometry.LineBundleClass
