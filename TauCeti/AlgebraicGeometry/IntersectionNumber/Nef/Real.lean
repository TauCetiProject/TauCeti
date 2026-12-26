/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Dual
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.RealDegree

/-!
# Nef real classes and their pullbacks

A real combination of line bundles can be nef even when some coefficients are negative.
We test the whole combination on each proper integral closed curve. The test factors
through the real Picard group and, for proper schemes, through numerical equivalence.
The resulting cone in the real numerical space consists exactly of classes nonnegative
on every integral closed curve.

For a separated target locally of finite type over `k`, the curve image formula gives a test
on arbitrary maps from proper integral curves. Thus `mapDomain_pullback_mem_formalNefCone`
lets us pull a nef real combination back along a graph projection to such a target,
even when the projection contracts curves.

## Main results

* `mem_formalNefCone_iff_forall_isCurveOver` and `mapDomain_pullback_mem_formalNefCone`
* `mem_nefCone_iff` and `formalToRealNumericalClasses_mem_nefCone_iff`

## References

* S. D. Cutkosky, *Teissier's problem on inequalities of nef divisors over an arbitrary
  field*, arXiv:1304.1218v1, §2.2.
* The curve image argument is adapted from the proof in
  `IntersectionNumber/Nef/Pullback` of the Apache-2.0 project
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/Nef/Pullback.lean).
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {C X Y : Scheme.{u}}

variable (x : X ⟶ Spec (.of k))

/-- The cone of formal real combinations having nonnegative degree on every proper
integral closed curve over the ground field. -/
def formalNefCone : PointedCone ℝ (LineBundleClass X →₀ ℝ) :=
  PointedCone.dual LinearMap.id {d | ∃ (C : Scheme.{u}) (_ : IsIntegral C)
    (_ : C.Over (Spec (.of k))) (_ : IsProper (C ↘ Spec (.of k))) (i : C ⟶ X),
    IsClosedImmersion i ∧ C ↘ Spec (.of k) = i ≫ x ∧ topologicalKrullDim C = 1 ∧
      formalIntersectionNumber k i = d}

/-- Membership is tested on integral closed curves proper over the field. -/
theorem mem_formalNefCone_iff {ω : LineBundleClass X →₀ ℝ} :
    ω ∈ formalNefCone k x ↔ ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
      [IsProper (C ↘ Spec (.of k))] (i : C ⟶ X) [IsClosedImmersion i],
      C ↘ Spec (.of k) = i ≫ x → topologicalKrullDim C = 1 →
        0 ≤ formalIntersectionNumber k i ω := by
  rw [formalNefCone, PointedCone.mem_dual]
  constructor
  · intro h C _ _ _ i _ hi hC
    exact h ⟨C, ‹_›, ‹_›, ‹_›, i, ‹_›, hi, hC, rfl⟩
  · rintro h _ ⟨C, _, _, _, i, _, hi, hC, rfl⟩
    exact h C i hi hC

/-- Nefness depends only on the real Picard class, even on a nonproper scheme. -/
theorem mem_formalNefCone_iff_of_formalToRealPicard_eq {ω η : LineBundleClass X →₀ ℝ}
    (h : X.formalToRealPicard ω = X.formalToRealPicard η) :
    ω ∈ formalNefCone k x ↔ η ∈ formalNefCone k x := by
  rw [mem_formalNefCone_iff, mem_formalNefCone_iff]
  constructor <;> intro hv C _ _ _ i _ hi hC
  all_goals
    have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
      (relativeDimensionLE_iff_of_field _).mpr hC.le
    specialize hv C i hi hC
    simpa only [formalIntersectionNumber_eq_of_formalToRealPicard_eq k i h] using hv

/-- A single line bundle with coefficient one recovers ordinary nefness. -/
@[simp]
theorem single_one_mem_formalNefCone_iff (a : LineBundleClass X) :
    Finsupp.single a (1 : ℝ) ∈ formalNefCone k x ↔ IsNef k x a := by
  simp [mem_formalNefCone_iff, isNef_iff]

/-- On a separated scheme locally of finite type it suffices, equivalently, to test
all morphisms from proper integral curves, including constant maps. -/
theorem mem_formalNefCone_iff_forall_isCurveOver [IsSeparated x] [LocallyOfFiniteType x]
    {ω : LineBundleClass X →₀ ℝ} :
    ω ∈ formalNefCone k x ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ X),
        C ↘ Spec (.of k) = i ≫ x → 0 ≤ formalIntersectionNumber k i ω := by
  rw [mem_formalNefCone_iff]
  constructor
  · intro h C _ _ i hi
    let : X.Over (Spec (.of k)) := ⟨x⟩
    have : IsSeparated (X ↘ Spec (.of k)) := ‹IsSeparated x›
    have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType x›
    have : i.IsOver (Spec (.of k)) := ⟨hi.symm⟩
    by_cases hsub : Subsingleton i.image
    · exact (formalIntersectionNumber_eq_zero_of_subsingleton_image k i hsub ω).ge
    have := i.isCurveOver_image_of_not_subsingleton (k := k) hsub
    rw [formalIntersectionNumber_eq_finrank_mul_of_not_subsingleton_image k i hsub]
    exact mul_nonneg (Nat.cast_nonneg _) (h _ i.imageι (comp_over _ _).symm
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k))
  · intro h C _ _ _ i _ hi hC
    have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hC⟩
    exact h C i hi

/-- On a separated scheme locally of finite type over `k`, a nef real combination
has nef pullback along any morphism. -/
theorem mapDomain_pullback_mem_formalNefCone [IsSeparated x] [LocallyOfFiniteType x]
    {ω : LineBundleClass X →₀ ℝ} (h : ω ∈ formalNefCone k x) (f : Y ⟶ X) :
    ω.mapDomain (pullback f) ∈ formalNefCone k (f ≫ x) := by
  refine (mem_formalNefCone_iff _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hC⟩
  rw [formalIntersectionNumber_mapDomain_pullback]
  exact (mem_formalNefCone_iff_forall_isCurveOver k x).mp h C (i ≫ f)
    (hi.trans (Category.assoc _ _ _).symm)

variable [IsProper x]

/-- The nef cone in the real numerical space, as the image of the cone of
formal combinations. -/
def nefCone : PointedCone ℝ (RealNumericalClasses k x) :=
  PointedCone.map (formalToRealNumericalClasses k x) (formalNefCone k x)

/-- Every nef numerical class has a nef formal representative. -/
theorem mem_nefCone_iff_exists {v : RealNumericalClasses k x} :
    v ∈ nefCone k x ↔ ∃ ω ∈ formalNefCone k x, formalToRealNumericalClasses k x ω = v :=
  PointedCone.mem_map

/-- The numerical class of a formal combination is nef precisely when the
combination itself is nef. -/
@[simp]
theorem formalToRealNumericalClasses_mem_nefCone_iff {ω : LineBundleClass X →₀ ℝ} :
    formalToRealNumericalClasses k x ω ∈ nefCone k x ↔ ω ∈ formalNefCone k x := by
  rw [mem_nefCone_iff_exists]
  refine ⟨?_, fun h ↦ ⟨ω, h, rfl⟩⟩
  rintro ⟨η, hη, he⟩
  refine (mem_formalNefCone_iff _ _).mpr fun C _ _ _ i _ hi hC ↦ ?_
  rw [← numericalIntersectionNumberBaseChange_formalToRealNumericalClasses k x hi hC, ← he,
    numericalIntersectionNumberBaseChange_formalToRealNumericalClasses]
  exact (mem_formalNefCone_iff k x).mp hη C i hi hC

/-- The nef cone consists of exactly the numerical classes pairing nonnegatively
with every integral closed curve. -/
theorem mem_nefCone_iff {v : RealNumericalClasses k x} :
    v ∈ nefCone k x ↔ ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
      (i : C ⟶ X) [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x)
      (hC : topologicalKrullDim C = 1), 0 ≤ numericalIntersectionNumberBaseChange x hi hC ℝ v := by
  obtain ⟨ω, rfl⟩ := formalToRealNumericalClasses_surjective k x v
  rw [formalToRealNumericalClasses_mem_nefCone_iff, mem_formalNefCone_iff]
  simp only [numericalIntersectionNumberBaseChange_formalToRealNumericalClasses]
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
  rw [← formalToRealNumericalClasses_single, formalToRealNumericalClasses_mem_nefCone_iff,
    single_one_mem_formalNefCone_iff]

end TauCeti.AlgebraicGeometry.LineBundleClass
