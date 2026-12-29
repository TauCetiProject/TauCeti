/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Points of a zonotope with few fractional coefficients

Let `m : κ → E` be a finite family in a real vector space of finite dimension `d`. Every point
`∑ i, v i • m i` of the zonotope `∑ i, [0, m i]`, with all `v i ∈ [0, 1]`, is also of the form
`∑ i, w i • m i` with all `w i ∈ [0, 1]` and at most `d` of the coefficients `w i` strictly
between `0` and `1`.

The coefficient vectors representing the point form a nonempty compact polyhedron (a fibre of
the cube `[0, 1]^κ`), which has an extreme point by the Krein–Milman lemma. If more than `d`
coordinates of that point were fractional, the corresponding vectors `m i` would be linearly
dependent, and a dependence would be a nonzero direction annihilated by every constraint active
at the point, contradicting the vertex criterion `TauCeti.mem_extremePoints_polyhedron_iff`.

This is the finite-dimensional rounding step in the proof of Lyapunov's convexity theorem for
the range of an atomless vector measure: on a fine partition of the space, a simple density with
values in `[0, 1]` can be replaced by one with the same integral that takes values in `{0, 1}`
except on at most `d` pieces.

## Main statements

* `TauCeti.exists_sum_smul_eq_card_fractional_le`: every point of the zonotope `∑ i, [0, m i]` is
  `∑ i, w i • m i` with `w ∈ [0, 1]^κ` having at most `finrank ℝ E` fractional coordinates.

## References

* J. Lindenstrauss, *A short proof of Liapounoff's convexity theorem*, J. Math. Mech. 15 (1966),
  971–972.
-/

public section

open Set Finset Module

namespace TauCeti

variable {κ E : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [Fintype κ] [FiniteDimensional ℝ E] in
/-- For a linear map `L` on `κ → ℝ` and `v ∈ [0, 1]^κ`, some `w ∈ [0, 1]^κ` with `L w = L v` is
rigid: every `y ∈ ker L` vanishing on the coordinates where `w` is `0` or `1` is zero. Such a `w`
is an extreme point of the fibre `{w ∈ [0, 1]^κ | L w = L v}`, a compact polyhedron. -/
private theorem exists_mem_Icc_forall_mem_ker_eq_zero [Finite κ] (L : (κ → ℝ) →ₗ[ℝ] E) (v : κ → ℝ)
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) :
    ∃ w : κ → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ L w = L v ∧
      ∀ y, L y = 0 → (∀ i, w i ∉ Ioo (0 : ℝ) 1 → y i = 0) → y = 0 := by
  -- The cube `[0, 1]^κ` is a compact polyhedron.
  let f : κ ⊕ κ → Module.Dual ℝ (κ → ℝ) := Sum.elim (LinearMap.proj ·) (-LinearMap.proj ·)
  let c : κ ⊕ κ → ℝ := Sum.elim 0 (-1)
  have hcube (w : κ → ℝ) : w ∈ polyhedron f c ↔ ∀ i, w i ∈ Icc (0 : ℝ) 1 := by
    simp [f, c, forall_and]
  have hcubeK : IsCompact (polyhedron f c) := by
    rw [show polyhedron f c = Set.pi univ fun _ ↦ Icc (0 : ℝ) 1 from
      Set.ext fun w ↦ (hcube w).trans Set.mem_univ_pi.symm]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  -- The `x ∈ ker L` with `v + x` in the cube form a compact polyhedron `K` in `ker L`.
  let K : Set (LinearMap.ker L) :=
    polyhedron (fun j ↦ f j ∘ₗ (LinearMap.ker L).subtype) (fun j ↦ c j - f j v)
  have hmemK (x : LinearMap.ker L) : x ∈ K ↔ v + (x : κ → ℝ) ∈ polyhedron f c := by
    simp only [K, mem_polyhedron, LinearMap.comp_apply, Submodule.subtype_apply, map_add,
      sub_le_iff_le_add']
  have hK : IsCompact K := by
    rw [show K = (fun x : LinearMap.ker L ↦ v + (x : κ → ℝ)) ⁻¹' polyhedron f c from
      Set.ext hmemK]
    exact ((Homeomorph.addLeft v).isClosedEmbedding.comp
      (LinearMap.ker L).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
      ).isCompact_preimage hcubeK
  -- An extreme point `x` of `K` gives `w = v + x`, rigid by the vertex criterion.
  obtain ⟨x, hx⟩ := hK.extremePoints_nonempty ⟨0, (hmemK 0).2 (by simpa [hcube] using hv)⟩
  obtain ⟨hxK, hxext⟩ := mem_extremePoints_polyhedron_iff.1 hx
  set w : κ → ℝ := v + (x : κ → ℝ) with hw
  refine ⟨w, (hcube w).1 ((hmemK x).1 hxK), by
    rw [hw, map_add, LinearMap.mem_ker.1 x.property, add_zero], fun y hy hy0 ↦
    congrArg Subtype.val (hxext ⟨y, LinearMap.mem_ker.2 hy⟩ fun j hj ↦ ?_)⟩
  replace hj : f j w = c j := by
    rw [mem_activeSet, LinearMap.comp_apply, Submodule.subtype_apply] at hj
    rw [hw, map_add, hj, add_sub_cancel]
  rcases j with i | i
  · simpa [f] using hy0 i (by simp [show w i = 0 by simpa [f, c] using hj])
  · simpa [f] using hy0 i (by simp [show w i = 1 by simpa [f, c] using hj])

/-- Every point `∑ i, v i • m i` of the zonotope spanned by a finite family `m` in a real vector
space of finite dimension `d`, with coefficients `v i ∈ [0, 1]`, can be written as
`∑ i, w i • m i` with coefficients `w i ∈ [0, 1]` of which at most `d` lie strictly between `0`
and `1`. -/
theorem exists_sum_smul_eq_card_fractional_le (m : κ → E) (v : κ → ℝ)
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) :
    ∃ w : κ → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ ∑ i, w i • m i = ∑ i, v i • m i ∧
      #{i | w i ∈ Ioo (0 : ℝ) 1} ≤ finrank ℝ E := by
  classical
  let L : (κ → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ m
  obtain ⟨w, hw01, hwL, hrigid⟩ := exists_mem_Icc_forall_mem_ker_eq_zero L v hv
  refine ⟨w, hw01, by simpa [L, Fintype.linearCombination_apply] using hwL, ?_⟩
  set J : Finset κ := {i | w i ∈ Ioo (0 : ℝ) 1}
  by_contra! hJ
  -- More than `d` fractional coordinates: the corresponding vectors are dependent.
  have hdep : ¬ LinearIndepOn ℝ m (J : Set κ) := fun h ↦ by
    have := h.fintype_card_le_finrank
    simp only [coe_sort_coe, Fintype.card_coe] at this
    omega
  obtain ⟨l, hlJ, hl0, hl⟩ : ∃ l ∈ Finsupp.supported ℝ ℝ (J : Set κ),
      Finsupp.linearCombination ℝ m l = 0 ∧ l ≠ 0 := by
    simpa [linearIndepOn_iff] using hdep
  have hLl : L l = 0 := by
    simpa [L, Fintype.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype] using hl0
  -- The dependence vanishes off `J`, so it is zero by rigidity of `w`.
  refine hl (FunLike.coe_zero_iff.1 (hrigid _ hLl fun i hi ↦ ?_))
  exact Finsupp.notMem_support_iff.1 fun h ↦ hi (by simpa [J] using hlJ h)

end TauCeti
