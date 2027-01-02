/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.GroupTheory.PositiveDefinite.Basic
import TauCeti.Analysis.Convex.Extreme

/-!
# The convex sets `P₁(G)` and `P≤1(G)` of functions of positive type

For a topological group `G`, `TauCeti.positiveTypeOne 𝕜 G` is the convex set `P₁(G)` of continuous
functions `φ : G → 𝕜` of positive type (the kernel `(g, h) ↦ φ (g⁻¹ * h)` is positive
semidefinite) normalized by `φ 1 = 1`, and `TauCeti.positiveTypeLeOne 𝕜 G` is the convex set
`P≤1(G)` of those with `re (φ 1) ≤ 1`. The extreme points of `P₁(G)`, for real convex
combinations, are the *pure* functions of positive type.

`P₁(G)` is the face of `P≤1(G)` on which the real linear functional `φ ↦ re (φ 1)` attains its
upper bound `1`, and `{0}` is the face on which it attains its lower bound `0`. Hence the extreme
points of `P≤1(G)` are `0` and the extreme points of `P₁(G)`.

## Main declarations

* `TauCeti.positiveTypeOne` and `TauCeti.positiveTypeLeOne`: the sets `P₁(G)` and `P≤1(G)`, with
  `TauCeti.convex_positiveTypeOne` and `TauCeti.convex_positiveTypeLeOne`.
* `TauCeti.norm_apply_le_one_of_mem_positiveTypeLeOne` and
  `TauCeti.norm_apply_le_one_of_mem_positiveTypeOne`: functions in `P≤1(G)`, and in particular in
  `P₁(G)`, are bounded by `1`.
* `TauCeti.extremePoints_positiveTypeLeOne`: the extreme points of `P≤1(G)` are `0` and the
  extreme points of `P₁(G)`.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Appendix C.5, Theorem C.5.5.
-/

public section

open scoped ComplexOrder

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]

variable (𝕜 G) in
/-- The set `P₁(G)` of continuous functions `φ : G → 𝕜` of positive type normalized by `φ 1 = 1`:
the kernel `(g, h) ↦ φ (g⁻¹ * h)` is positive semidefinite. -/
def positiveTypeOne : Set (G → 𝕜) :=
  {φ | Continuous φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧ φ 1 = 1}

/-- Membership in `P₁(G)`. -/
@[simp]
theorem mem_positiveTypeOne {φ : G → 𝕜} :
    φ ∈ positiveTypeOne 𝕜 G ↔
      Continuous φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧ φ 1 = 1 :=
  Iff.rfl

/-- `P₁(G)` is convex. -/
theorem convex_positiveTypeOne : Convex ℝ (positiveTypeOne 𝕜 G) := by
  rintro φ ⟨hc, hp, h1⟩ ψ ⟨hc', hp', h1'⟩ a b ha hb hab
  refine ⟨(hc.const_smul a).add (hc'.const_smul b),
    (hp.inv_mul_smul ha).inv_mul_add (hp'.inv_mul_smul hb), ?_⟩
  simp [h1, h1', ← add_smul, hab]

variable (𝕜 G) in
/-- The set `P≤1(G)` of continuous functions `φ : G → 𝕜` of positive type with
`re (φ 1) ≤ 1`. -/
def positiveTypeLeOne : Set (G → 𝕜) :=
  {φ | Continuous φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧ RCLike.re (φ 1) ≤ 1}

/-- Membership in `P≤1(G)`. -/
@[simp]
theorem mem_positiveTypeLeOne {φ : G → 𝕜} :
    φ ∈ positiveTypeLeOne 𝕜 G ↔
      Continuous φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧ RCLike.re (φ 1) ≤ 1 :=
  Iff.rfl

/-- `P≤1(G)` is convex. -/
theorem convex_positiveTypeLeOne : Convex ℝ (positiveTypeLeOne 𝕜 G) := by
  rintro φ ⟨hc, hp, h1⟩ ψ ⟨hc', hp', h1'⟩ a b ha hb hab
  refine ⟨(hc.const_smul a).add (hc'.const_smul b),
    (hp.inv_mul_smul ha).inv_mul_add (hp'.inv_mul_smul hb), ?_⟩
  rw [Pi.add_apply, map_add, Pi.smul_apply, Pi.smul_apply, RCLike.smul_re, RCLike.smul_re]
  nlinarith

/-- `P₁(G)` is contained in `P≤1(G)`. -/
theorem positiveTypeOne_subset_positiveTypeLeOne : positiveTypeOne 𝕜 G ⊆ positiveTypeLeOne 𝕜 G :=
  fun _ ⟨hc, hp, h1⟩ ↦ ⟨hc, hp, by simp [h1]⟩

/-- Functions in `P≤1(G)` are bounded by `1`. -/
theorem norm_apply_le_one_of_mem_positiveTypeLeOne {φ : G → 𝕜} (hφ : φ ∈ positiveTypeLeOne 𝕜 G)
    (g : G) : ‖φ g‖ ≤ 1 :=
  (hφ.2.1.norm_apply_le_re_apply_one g).trans hφ.2.2

/-- Functions in `P₁(G)` are bounded by `1`. -/
theorem norm_apply_le_one_of_mem_positiveTypeOne {φ : G → 𝕜} (hφ : φ ∈ positiveTypeOne 𝕜 G)
    (g : G) : ‖φ g‖ ≤ 1 :=
  norm_apply_le_one_of_mem_positiveTypeLeOne (positiveTypeOne_subset_positiveTypeLeOne hφ) g

/-- The zero function lies in `P≤1(G)`. -/
theorem zero_mem_positiveTypeLeOne : (0 : G → 𝕜) ∈ positiveTypeLeOne 𝕜 G :=
  ⟨continuous_const, Matrix.PosSemidef.zero, by simp⟩

/-- `0` is an extreme point of `P≤1(G)`. -/
theorem zero_mem_extremePoints_positiveTypeLeOne :
    (0 : G → 𝕜) ∈ Set.extremePoints ℝ (positiveTypeLeOne 𝕜 G) := by
  -- `{0}` is the face of `P≤1(G)` on which `φ ↦ -re (φ 1)` attains its upper bound `0`.
  set f : (G → 𝕜) →ₗ[ℝ] ℝ := -(RCLike.reLm ∘ₗ LinearMap.proj 1) with hf
  have hface := f.isExtreme_setOf_eq_of_le (A := positiveTypeLeOne 𝕜 G) (c := 0)
    fun φ hφ ↦ by simpa [hf] using hφ.2.1.re_apply_one_nonneg
  have heq : {φ ∈ positiveTypeLeOne 𝕜 G | f φ = 0} = {0} := by
    refine Set.Subset.antisymm (fun φ ⟨⟨_, hp, _⟩, h⟩ ↦ hp.eq_zero_of_apply_one_eq_zero ?_)
      (Set.singleton_subset_iff.2 ⟨zero_mem_positiveTypeLeOne, by simp [hf]⟩)
    rw [← hp.ofReal_re_apply_one, show RCLike.re (φ 1) = 0 by simpa [hf] using h,
      RCLike.ofReal_zero]
  exact isExtreme_singleton.1 (heq ▸ hface)

/-- The extreme points of `P₁(G)` are extreme points of `P≤1(G)`. -/
theorem extremePoints_positiveTypeOne_subset_extremePoints_positiveTypeLeOne :
    Set.extremePoints ℝ (positiveTypeOne 𝕜 G) ⊆ Set.extremePoints ℝ (positiveTypeLeOne 𝕜 G) := by
  -- `P₁(G)` is the face of `P≤1(G)` on which `φ ↦ re (φ 1)` attains its upper bound `1`.
  set f : (G → 𝕜) →ₗ[ℝ] ℝ := RCLike.reLm ∘ₗ LinearMap.proj 1 with hf
  have hface := f.isExtreme_setOf_eq_of_le (A := positiveTypeLeOne 𝕜 G) (c := 1)
    fun φ hφ ↦ by simpa [hf] using hφ.2.2
  have heq : {φ ∈ positiveTypeLeOne 𝕜 G | f φ = 1} = positiveTypeOne 𝕜 G := by
    refine Set.Subset.antisymm (fun φ ⟨⟨hc, hp, _⟩, h⟩ ↦ ⟨hc, hp, ?_⟩)
      fun φ hφ ↦ ⟨positiveTypeOne_subset_positiveTypeLeOne hφ, by simp [hf, hφ.2.2]⟩
    rw [← hp.ofReal_re_apply_one, show RCLike.re (φ 1) = 1 by simpa [hf] using h,
      RCLike.ofReal_one]
  exact (heq ▸ hface).extremePoints_subset_extremePoints

/-- **Extreme points of `P≤1(G)`.** The extreme points of `P≤1(G)` are `0` and the extreme
points of `P₁(G)`. -/
theorem extremePoints_positiveTypeLeOne :
    Set.extremePoints ℝ (positiveTypeLeOne 𝕜 G) =
      insert 0 (Set.extremePoints ℝ (positiveTypeOne 𝕜 G)) := by
  refine subset_antisymm (fun φ hφ ↦ ?_) (Set.insert_subset zero_mem_extremePoints_positiveTypeLeOne
    extremePoints_positiveTypeOne_subset_extremePoints_positiveTypeLeOne)
  obtain ⟨⟨hc, hp, hle⟩, hext⟩ := mem_extremePoints_iff_left.1 hφ
  have hnn := hp.re_apply_one_nonneg
  rcases hnn.eq_or_lt with h | hpos
  · exact .inl (hp.eq_zero_of_apply_one_eq_zero
      (by rw [← hp.ofReal_re_apply_one, ← h, RCLike.ofReal_zero]))
  -- If `0 < r = re (φ 1) < 1`, then `φ` lies strictly between `r⁻¹ • φ` and `0`.
  have hr : RCLike.re (φ 1) = 1 := by
    by_contra hne
    have hlt : RCLike.re (φ 1) < 1 := lt_of_le_of_ne hle hne
    have hmem : (RCLike.re (φ 1))⁻¹ • φ ∈ positiveTypeLeOne 𝕜 G :=
      ⟨hc.const_smul _, hp.inv_mul_smul (inv_nonneg.2 hnn),
        by rw [Pi.smul_apply, RCLike.smul_re, inv_mul_cancel₀ hpos.ne']⟩
    have := hext _ hmem 0 zero_mem_positiveTypeLeOne
      ⟨RCLike.re (φ 1), 1 - RCLike.re (φ 1), hpos, by linarith, by ring,
        by simp [smul_smul, hpos.ne']⟩
    have := congrArg (fun ψ : G → 𝕜 ↦ RCLike.re (ψ 1)) this
    simp only [Pi.smul_apply, RCLike.smul_re] at this
    exact hne (by rw [← this, inv_mul_cancel₀ hpos.ne'])
  refine .inr (inter_extremePoints_subset_extremePoints_of_subset
    positiveTypeOne_subset_positiveTypeLeOne
    ⟨⟨hc, hp, by rw [← hp.ofReal_re_apply_one, hr, RCLike.ofReal_one]⟩, hφ⟩)

end TauCeti
