/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.Finite
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Families of pointed cones with convex union

A union of pointed cones need not be closed under addition: the union of the rays of `e₁` and `e₂`
does not contain `e₁ + e₂`. If the union of a family of pointed cones is convex, however, it is
closed under addition, since `x + y` is twice the midpoint of `x` and `y` and each cone is closed
under positive scaling. This is the form in which the support of a fan with convex support is
closed under addition.

Over an ordered field, suppose that the union is convex, the family is finite and its members are
finitely generated. Then near a point `x` of the union only the cones containing `x` matter: for
every `y` in the union, one of these cones contains `t • x + y` for some `t ≥ 0`, and so reaches
from `x` in the direction of `y`.

## Main declarations

* `Convex.exists_add_mem_of_biUnion_pointedCone`: over an ordered semifield, if the union of a
  family of pointed cones is convex, then the sum of two points of the union lies in some member of
  the family.
* `Convex.exists_mem_and_smul_add_mem_of_biUnion_pointedCone`: over an ordered field, if the union
  of a finite family of finitely generated pointed cones is convex, then for points `x` and `y` of
  the union some member contains both `x` and `t • x + y`, for some `t ≥ 0`.

## References

* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit `21382f1`, Apache-2.0. The
  choice of a large multiple of `x` is taken from the proof of
  `IsTriangulation.coneDim_eq_of_maximal` in its file
  `EnumerativeCombinatorics/Polyhedral/TriangulationPoset.lean`.
-/

public section

variable {𝕜 V : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommMonoid V]
  [Module 𝕜 V] {C : Set (PointedCone 𝕜 V)}

/-- If the union of a family `C` of pointed cones is convex, then the sum of two points of the
union lies in some member of `C`. -/
theorem Convex.exists_add_mem_of_biUnion_pointedCone (hconv : Convex 𝕜 (⋃ σ ∈ C, (σ : Set V)))
    {x y : V} (hx : ∃ σ ∈ C, x ∈ σ) (hy : ∃ σ ∈ C, y ∈ σ) : ∃ σ ∈ C, x + y ∈ σ := by
  obtain ⟨σx, hσx, hx⟩ := hx
  obtain ⟨σy, hσy, hy⟩ := hy
  have hmid := hconv (Set.mem_iUnion₂.2 ⟨σx, hσx, hx⟩) (Set.mem_iUnion₂.2 ⟨σy, hσy, hy⟩)
    (one_div_nonneg.2 zero_le_two) (one_div_nonneg.2 zero_le_two) (add_halves 1)
  obtain ⟨σ, hσ, hmid⟩ := Set.mem_iUnion₂.1 hmid
  refine ⟨σ, hσ, ?_⟩
  have h2 := σ.smul_mem (zero_le_two : (0 : 𝕜) ≤ 2) hmid
  rwa [smul_add, smul_smul, smul_smul, mul_one_div_cancel two_ne_zero, one_smul, one_smul] at h2

/-- Let `C` be a finite family of finitely generated cones with convex union. For points `x` and `y`
of the union, some member of `C` contains both `x` and `t • x + y` for some scalar `t ≥ 0`. -/
theorem Convex.exists_mem_and_smul_add_mem_of_biUnion_pointedCone {𝕜 V : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {C : Set (PointedCone 𝕜 V)} (hconv : Convex 𝕜 (⋃ σ ∈ C, (σ : Set V)))
    (hC : C.Finite) (hfg : ∀ σ ∈ C, σ.FG) {x y : V} (hx : ∃ σ ∈ C, x ∈ σ) (hy : ∃ σ ∈ C, y ∈ σ) :
    ∃ σ ∈ C, x ∈ σ ∧ ∃ t : 𝕜, 0 ≤ t ∧ t • x + y ∈ σ := by
  -- A functional that separates `x` from a cone `σ` is negative at `t • x + y` for large `t`.
  have hlarge : ∀ σ ∈ C, ∀ᶠ t : 𝕜 in Filter.atTop, t • x + y ∈ σ → x ∈ σ := by
    intro σ hσ
    by_cases hxσ : x ∈ σ
    · exact .of_forall fun _ _ ↦ hxσ
    obtain ⟨f, hf, hfx⟩ := (hfg σ hσ).exists_cone_dual_nonneg_and_lt_zero hxσ
    have hlim := Filter.tendsto_atBot_add_const_right Filter.atTop (f y)
      (Filter.tendsto_id.atTop_mul_const_of_neg hfx)
    filter_upwards [hlim.eventually_lt_atBot 0] with t ht hmem
    exact absurd (hf _ hmem) (not_le.2 (by simpa using ht))
  obtain ⟨t, ht, ht0⟩ :=
    (((Filter.eventually_all_finite hC).2 hlarge).and (Filter.eventually_ge_atTop 0)).exists
  obtain ⟨σx, hσx, hxσ⟩ := hx
  obtain ⟨σ, hσ, hmem⟩ :=
    hconv.exists_add_mem_of_biUnion_pointedCone ⟨σx, hσx, σx.smul_mem ht0 hxσ⟩ hy
  exact ⟨σ, hσ, ht σ hσ hmem, t, ht0, hmem⟩
