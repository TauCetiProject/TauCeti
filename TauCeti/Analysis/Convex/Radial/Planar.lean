/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.Convex.Radial.Projection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Contour.Curve.Circle.Basic

/-!
# The boundary of a planar convex body

Let `K` be a bounded convex set with nonempty interior in a two-dimensional real normed space.

* The frontier of `K` is the trace of a closed Lipschitz curve that is injective on `[0, 2π)`
  (`Convex.exists_lipschitzWith_injOn_image_eq_frontier`): in linear coordinates in `ℂ`, project the
  unit circle about an interior point radially onto the frontier.
* A line that meets the interior of `K` meets the frontier in exactly two points
  (`Convex.encard_frontier_inter_setOf_apply_eq`). Lines are given here as the level sets
  `{x | f x = t}` of the nonzero linear functionals `f`, and for a given `f` those meeting the
  interior are the ones with `t` strictly between the infimum and the supremum of `f` on `K`
  (`Convex.exists_mem_interior_eq`).

Together these say that every linear coordinate runs through each intermediate value exactly
twice along the boundary curve, which computes its variation. This is the geometric input to
Cauchy's perimeter formula.
-/

public section

open Metric Module Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- **Boundary curve of a planar convex body.** In a two-dimensional real normed space, the
frontier of a bounded convex set with nonempty interior is the trace of a `2π`-periodic Lipschitz
curve that is injective on `[0, 2π)`. -/
theorem Convex.exists_lipschitzWith_injOn_image_eq_frontier (hK : Convex ℝ K)
    (hE : finrank ℝ E = 2) (hb : Bornology.IsBounded K) (hint : (interior K).Nonempty) :
    ∃ (γ : ℝ → E) (C : ℝ≥0), LipschitzWith C γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      InjOn γ (Ico 0 (2 * Real.pi)) ∧ γ '' Icc 0 (2 * Real.pi) = frontier K := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  -- Work with the preimage `L` of `K` in linear coordinates in `ℂ`.
  let e : ℂ ≃L[ℝ] E := .ofFinrankEq (Complex.finrank_real_complex.trans hE.symm)
  let L : Set ℂ := e ⁻¹' K
  have hL : Convex ℝ L := hK.linear_preimage e.toLinearMap
  have hLb : Bornology.IsBounded L := e.antilipschitzWith.isBounded_preimage hb
  have hLf : e '' frontier L = frontier K := by
    rw [← e.coe_toHomeomorph, e.toHomeomorph.image_frontier, e.coe_toHomeomorph]
    exact congrArg frontier (e.surjective.image_preimage K)
  obtain ⟨q, hq⟩ := hint
  have hp : L ∈ 𝓝 (e.symm q) := e.continuous.continuousAt.preimage_mem_nhds <| by
    rwa [e.apply_symm_apply, ← mem_interior_iff_mem_nhds]
  set p : ℂ := e.symm q
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hp
  obtain ⟨R, hR⟩ := hLb.subset_closedBall p
  have hbij := TauCeti.bijOn_frontierRadialProjection_sphere hL hp hLb one_pos
  have hcs (θ : ℝ) : circleMap p 1 θ ∈ sphere p 1 := circleMap_mem_sphere p zero_le_one θ
  have hlip := (TauCeti.lipschitzOnWith_frontierRadialProjection hL hρ hball hR one_pos).comp
    ((lipschitzWith_circleMap p 1).lipschitzOnWith (s := univ))
    fun θ _ ↦ by simp [mem_sphere.1 (hcs θ)]
  refine ⟨e ∘ TauCeti.frontierRadialProjection L p ∘ circleMap p 1, _,
    e.lipschitzWith.comp (lipschitzOnWith_univ.1 hlip), fun θ ↦ ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, periodic_circleMap p 1 θ]
  · refine e.injective.comp_injOn (hbij.injOn.comp ?_ fun θ _ ↦ hcs θ)
    exact injOn_circleMap_of_abs_sub_le' one_ne_zero (by simp)
  · rw [image_comp, image_comp, ← uIcc_of_le Real.two_pi_pos.le, Complex.image_circleMap_uIcc,
      abs_one, hbij.image_eq, hLf]

/-- In a two-dimensional real normed space, a line that meets the interior of a bounded convex set
`K` meets the frontier of `K` in exactly two points. The line is given as the level set
`{x | f x = t}` of a nonzero linear functional `f`. -/
theorem Convex.encard_frontier_inter_setOf_apply_eq (hK : Convex ℝ K) (hE : finrank ℝ E = 2)
    (hb : Bornology.IsBounded K) {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) {t : ℝ}
    (ht : ∃ x ∈ interior K, f x = t) : (frontier K ∩ {x | f x = t}).encard = 2 := by
  obtain ⟨p, hp, rfl⟩ := ht
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  -- The line is spanned by `p` and `p + w`, for a nonzero vector `w` in the kernel of `f`.
  have hker : finrank ℝ (LinearMap.ker f) = 1 := by
    have := Dual.finrank_ker_add_one_of_ne_zero hf
    omega
  obtain ⟨w, hw, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hline : {x | f x = f p} = (line[ℝ, p, p + (w : E)] : Set E) := by
    ext x
    rw [mem_ofPred_eq, ← sub_eq_zero, ← map_sub, SetLike.mem_coe,
      mem_affineSpan_pair_iff_exists_lineMap_eq, ← LinearMap.mem_ker]
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := hspan ⟨x - p, hx⟩
      have hs' : s • (w : E) = x - p := by rw [← Submodule.coe_smul, hs]
      exact ⟨s, by simp [AffineMap.lineMap_apply, hs']⟩
    · rintro ⟨s, rfl⟩
      simp [AffineMap.lineMap_apply]
  rw [hline]
  exact hK.encard_frontier_inter_line (mem_interior_iff_mem_nhds.1 hp) hb (by simpa using hw)
