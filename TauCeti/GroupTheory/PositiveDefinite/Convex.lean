/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import TauCeti.Analysis.Convex.Extreme
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Convex sets of continuous functions of positive type

The continuous functions of positive type form a real convex cone `TauCeti.positiveType`.
Its value-one slice `TauCeti.positiveTypeOne` and its subunit slice
`TauCeti.positiveTypeSubunit` are convex. Positivity uses the group kernel
`(a, b) ↦ φ (a⁻¹ * b)`, with no commutativity assumption on the group.

The value at the identity is real and nonnegative, and vanishes only for the zero function.
Consequently the value-one slice is an extreme subset of the subunit slice, and
`TauCeti.extremePoints_positiveTypeSubunit` identifies the latter's extreme points as zero
together with the extreme points of the value-one slice. This separates the normalization
argument from the representation-theoretic characterization of pure functions.

The normalization and extreme-point argument follows Bekka, de la Harpe and Valette,
*Kazhdan's Property (T)* (2008), Appendix C, Theorem C.5.5(i).
-/

public section

open Set
open scoped ComplexOrder

namespace TauCeti

variable (𝕜 G : Type*) [RCLike 𝕜] [Group G] [TopologicalSpace G]

/-- The real convex cone of continuous functions of positive type on a group. -/
def positiveType : ConvexCone ℝ C(G, 𝕜) where
  carrier := {φ | Matrix.PosSemidef fun a b : G ↦ φ (a⁻¹ * b)}
  smul_mem' := fun _ hr _ hφ ↦ hφ.smul hr.le
  add_mem' := fun _ hφ _ hψ ↦ hφ.add hψ

/-- Continuous functions of positive type whose value at the identity is one. -/
def positiveTypeOne : Set C(G, 𝕜) := {φ | φ ∈ positiveType 𝕜 G ∧ φ 1 = 1}

/-- Continuous functions of positive type whose value at the identity is at most one. -/
def positiveTypeSubunit : Set C(G, 𝕜) :=
  {φ | φ ∈ positiveType 𝕜 G ∧ RCLike.re (φ 1) ≤ 1}

variable {𝕜 G}

/-- Membership in the continuous positive-type cone is positivity of the group kernel. -/
@[simp]
theorem mem_positiveType {φ : C(G, 𝕜)} :
    φ ∈ positiveType 𝕜 G ↔ Matrix.PosSemidef (fun a b : G ↦ φ (a⁻¹ * b)) :=
  (Iff.rfl)

/-- Membership in the value-one slice. -/
@[simp]
theorem mem_positiveTypeOne {φ : C(G, 𝕜)} :
    φ ∈ positiveTypeOne 𝕜 G ↔ φ ∈ positiveType 𝕜 G ∧ φ 1 = 1 :=
  (Iff.rfl)

/-- Membership in the subunit slice. -/
@[simp]
theorem mem_positiveTypeSubunit {φ : C(G, 𝕜)} :
    φ ∈ positiveTypeSubunit 𝕜 G ↔ φ ∈ positiveType 𝕜 G ∧ RCLike.re (φ 1) ≤ 1 :=
  (Iff.rfl)

/-- A continuous function of positive type is nonnegative at the identity. -/
theorem apply_one_nonneg_of_mem_positiveType {φ : C(G, 𝕜)}
    (hφ : φ ∈ positiveType 𝕜 G) : 0 ≤ φ 1 := by
  simpa using (mem_positiveType.mp hφ).diag_nonneg (i := (1 : G))

/-- For a positive-type function, a prescribed real part at the identity determines its value. -/
theorem apply_one_re_eq_iff_of_mem_positiveType {φ : C(G, 𝕜)}
    (hφ : φ ∈ positiveType 𝕜 G) {r : ℝ} :
    RCLike.re (φ 1) = r ↔ φ 1 = (r : 𝕜) :=
  RCLike.re_eq_ofReal_of_isSelfAdjoint
    (IsSelfAdjoint.of_nonneg (apply_one_nonneg_of_mem_positiveType hφ))

/-- A function of positive type vanishes at the identity exactly when it is identically zero. -/
@[simp]
theorem apply_one_re_eq_zero_iff_of_mem_positiveType {φ : C(G, 𝕜)}
    (hφ : φ ∈ positiveType 𝕜 G) : RCLike.re (φ 1) = 0 ↔ φ = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hzero ↦ by simp [hzero]⟩
  have h₁ : φ 1 = 0 := by
    simpa using (apply_one_re_eq_iff_of_mem_positiveType hφ).mp hzero
  ext g
  simpa using (mem_positiveType.mp hφ).eq_zero_of_apply_self_eq_zero_left
    (a := (1 : G)) (b := g) (by simpa using h₁)

/-- The zero function has positive type. -/
theorem zero_mem_positiveType : (0 : C(G, 𝕜)) ∈ positiveType 𝕜 G :=
  Matrix.PosSemidef.zero

/-- The zero function belongs to the subunit slice. -/
theorem zero_mem_positiveTypeSubunit : (0 : C(G, 𝕜)) ∈ positiveTypeSubunit 𝕜 G := by
  exact ⟨zero_mem_positiveType, by simp⟩

/-- The constant function one belongs to the normalized slice. -/
theorem one_mem_positiveTypeOne : (1 : C(G, 𝕜)) ∈ positiveTypeOne 𝕜 G :=
  ⟨posSemidef_const_one, by simp⟩

/-- Every normalized function of positive type is subunit. -/
theorem positiveTypeOne_subset_positiveTypeSubunit :
    positiveTypeOne 𝕜 G ⊆ positiveTypeSubunit 𝕜 G := by
  rintro φ ⟨hφ, h₁⟩
  exact ⟨hφ, by simp [h₁]⟩

/-- The normalized slice is convex over the real scalars. -/
theorem convex_positiveTypeOne : Convex ℝ (positiveTypeOne 𝕜 G) := by
  rintro φ ⟨hφ, hφ₁⟩ ψ ⟨hψ, hψ₁⟩ a b ha hb hab
  refine ⟨(positiveType 𝕜 G).convex hφ hψ ha hb hab, ?_⟩
  simp [hφ₁, hψ₁, ← add_smul, hab]

/-- The subunit slice is convex over the real scalars. -/
theorem convex_positiveTypeSubunit : Convex ℝ (positiveTypeSubunit 𝕜 G) := by
  rintro φ ⟨hφ, hφ₁⟩ ψ ⟨hψ, hψ₁⟩ a b ha hb hab
  refine ⟨(positiveType 𝕜 G).convex hφ hψ ha hb hab, ?_⟩
  calc RCLike.re ((a • φ + b • ψ) 1) = a * RCLike.re (φ 1) + b * RCLike.re (ψ 1) := by
        simp [RCLike.smul_re]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hφ₁ ha)
      (mul_le_mul_of_nonneg_left hψ₁ hb)
    _ = 1 := by linarith

/-- Normalizing a nonzero function of positive type gives a function in the value-one slice. -/
theorem inv_re_smul_mem_positiveTypeOne {φ : C(G, 𝕜)}
    (hφ : φ ∈ positiveType 𝕜 G) (hne : φ ≠ 0) :
    (RCLike.re (φ 1))⁻¹ • φ ∈ positiveTypeOne 𝕜 G := by
  have hpos : 0 < RCLike.re (φ 1) := lt_of_le_of_ne
    (RCLike.nonneg_iff.mp (apply_one_nonneg_of_mem_positiveType hφ)).1
    (fun h ↦ hne ((apply_one_re_eq_zero_iff_of_mem_positiveType hφ).mp h.symm))
  have hnorm := (positiveType 𝕜 G).smul_mem (inv_pos.mpr hpos) hφ
  refine ⟨hnorm, ?_⟩
  have hreal : RCLike.re (((RCLike.re (φ 1))⁻¹ • φ) 1) = 1 := by
    simp [RCLike.smul_re, hpos.ne']
  simpa using (apply_one_re_eq_iff_of_mem_positiveType hnorm).mp hreal

/-- The value-one slice is an extreme subset of the subunit slice. -/
theorem isExtreme_positiveTypeOne_positiveTypeSubunit :
    IsExtreme ℝ (positiveTypeSubunit 𝕜 G) (positiveTypeOne 𝕜 G) := by
  let f : C(G, 𝕜) →ₗ[ℝ] ℝ := RCLike.reCLM.toLinearMap.comp
    (ContinuousMap.evalCLM ℝ (1 : G)).toLinearMap
  have hface := f.isExtreme_setOf_eq_of_le
    (A := positiveTypeSubunit 𝕜 G) (c := 1) (fun _ h ↦ h.2)
  have heq : {φ ∈ positiveTypeSubunit 𝕜 G | f φ = 1} = positiveTypeOne 𝕜 G := by
    ext φ
    simp only [Set.mem_ofPred_eq, mem_positiveTypeSubunit, mem_positiveTypeOne]
    constructor
    · rintro ⟨⟨hφ, _⟩, h₁⟩
      exact ⟨hφ, by simpa using (apply_one_re_eq_iff_of_mem_positiveType hφ).mp h₁⟩
    · rintro ⟨hφ, h₁⟩
      exact ⟨positiveTypeOne_subset_positiveTypeSubunit ⟨hφ, h₁⟩, by simp [f, h₁]⟩
  exact heq ▸ hface

/-- Zero is an extreme point of the subunit slice. -/
@[simp]
theorem zero_mem_extremePoints_positiveTypeSubunit :
    (0 : C(G, 𝕜)) ∈ (positiveTypeSubunit 𝕜 G).extremePoints ℝ := by
  refine ⟨zero_mem_positiveTypeSubunit, ?_⟩
  rintro φ hφ ψ hψ ⟨a, b, ha, hb, _, hmix⟩
  apply (apply_one_re_eq_zero_iff_of_mem_positiveType hφ.1).mp
  have hm := congrArg (fun η : C(G, 𝕜) ↦ RCLike.re (η 1)) hmix
  have hφ₀ := (RCLike.nonneg_iff.mp (apply_one_nonneg_of_mem_positiveType hφ.1)).1
  have hψ₀ := (RCLike.nonneg_iff.mp (apply_one_nonneg_of_mem_positiveType hψ.1)).1
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, map_add, RCLike.smul_re,
    ContinuousMap.zero_apply, RCLike.zero_re] at hm
  nlinarith

/-- The extreme points of the subunit slice are zero and the extreme normalized functions. -/
theorem extremePoints_positiveTypeSubunit :
    (positiveTypeSubunit 𝕜 G).extremePoints ℝ =
      {0} ∪ (positiveTypeOne 𝕜 G).extremePoints ℝ := by
  ext φ
  constructor
  · intro hφ
    by_cases hzero : φ = 0
    · exact Or.inl hzero
    have hnorm := inv_re_smul_mem_positiveTypeOne hφ.1.1 hzero
    have h₁ : RCLike.re (φ 1) = 1 := by
      by_contra hne
      have hlt := lt_of_le_of_ne hφ.1.2 hne
      have hpos : 0 < RCLike.re (φ 1) := lt_of_le_of_ne
        (RCLike.nonneg_iff.mp (apply_one_nonneg_of_mem_positiveType hφ.1.1)).1
        (fun h ↦ hzero ((apply_one_re_eq_zero_iff_of_mem_positiveType hφ.1.1).mp h.symm))
      have hseg : φ ∈ openSegment ℝ 0 ((RCLike.re (φ 1))⁻¹ • φ) := by
        refine ⟨1 - RCLike.re (φ 1), RCLike.re (φ 1), by linarith, hpos, by ring, ?_⟩
        ext g
        simp [smul_smul, hpos.ne']
      exact hzero (hφ.2 zero_mem_positiveTypeSubunit
        (positiveTypeOne_subset_positiveTypeSubunit hnorm) hseg).symm
    have hmem : φ ∈ positiveTypeOne 𝕜 G :=
      ⟨hφ.1.1, by simpa using (apply_one_re_eq_iff_of_mem_positiveType hφ.1.1).mp h₁⟩
    exact Or.inr ⟨hmem, fun _ hx _ hy hseg ↦ hφ.2
      (positiveTypeOne_subset_positiveTypeSubunit hx)
      (positiveTypeOne_subset_positiveTypeSubunit hy) hseg⟩
  · rintro (rfl | hφ)
    · exact zero_mem_extremePoints_positiveTypeSubunit
    · exact isExtreme_positiveTypeOne_positiveTypeSubunit.extremePoints_subset_extremePoints hφ

end TauCeti
