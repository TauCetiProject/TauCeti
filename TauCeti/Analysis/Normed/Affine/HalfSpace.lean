/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Simplex neighbourhoods in a closed half-space

Mathlib's `exists_mem_interior_convexHull_affineBasis` intercalates a full-dimensional simplex
between a point of a finite-dimensional real normed space and any of its neighbourhoods. This file
proves the same inside a closed half-space `H = {y | c ≤ ℓ y}`, for a continuous linear functional
`ℓ`: every point `x ∈ H` has, inside any prescribed neighbourhood, a full-dimensional simplex
which lies in `H` and is a neighbourhood of `x` relative to `H`
(`TauCeti.exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le`).

At a point of the interior of `H` this is Mathlib's lemma. At a point `x` of the boundary
hyperplane `ℓ = c`, the simplex is the cone, with apex `x + δ • v` for a vector `v` with
`ℓ v = 1`, on a small simplex of the hyperplane containing `x` in its relative interior. A point
`y ∈ H` near `x` is then the combination
`y = (1 - t) • (x + w) + t • (x + δ • v)` with `t = (ℓ y - c) / δ` and `w` in the hyperplane
direction, which tends to `0` as `y` tends to `x`.

The half-spaces include the models of manifolds with boundary, Mathlib's `𝓡∂ n`, whose range is
`{y | 0 ≤ y 0}`. Simplices in a chart which are neighbourhoods relative to the range of the model
are the local pieces of a smooth triangulation at a boundary point.

## Main results

* `TauCeti.exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le`: every point of the closed
  half-space `{y | c ≤ ℓ y}` has, inside any neighbourhood, a full-dimensional simplex contained
  in the half-space which is a neighbourhood of the point within the half-space.
-/

public section

open Set Filter Topology Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Let `x` lie on the boundary hyperplane `ℓ = c` of the closed half-space `{y | c ≤ ℓ y}`, and let
`ℓ v = 1` and `0 < δ`. The convex hull of the apex `x + δ • v` and a base `x + B`, for a
neighbourhood `B` of `0` in the hyperplane direction `ker ℓ`, is a neighbourhood of `x` within the
half-space. -/
private theorem convexHull_insert_mem_nhdsWithin {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) {c : ℝ}
    {x : E} (hx : ℓ x = c) {δ : ℝ} (hδ : 0 < δ) {B : Set (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))}
    (hB : B ∈ 𝓝 0) :
    convexHull ℝ (insert (x + δ • v)
      ((fun w : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) => x + (w : E)) '' B)) ∈ 𝓝[{y | c ≤ ℓ y}] x := by
  -- `y = x + P (y - x) + (ℓ y - c) • v`, with `P` the projection onto `ker ℓ` along `v`. The base
  -- point of `y` is `x + F y`, which tends to `x` as `y` tends to `x`.
  let P : E →L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ E - ℓ.smulRight v).codRestrict _ fun u => by simp [hv]
  set F : E → LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := fun y => (1 - (ℓ y - c) / δ)⁻¹ • P (y - x)
  have hF : ContinuousAt F x :=
    (((continuous_const.sub ((ℓ.continuous.sub continuous_const).div_const δ)).continuousAt.inv₀
      (by simp [hx])).smul (P.continuous.comp (continuous_id.sub continuous_const)).continuousAt)
  have hFx : F x = 0 := by simp [F]
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
    ⟨F ⁻¹' B ∩ {y | ℓ y < c + δ}, inter_mem (hF.preimage_mem_nhds (hFx ▸ hB))
      ((isOpen_lt ℓ.continuous continuous_const).mem_nhds (by simp [hx, hδ])), ?_⟩
  rintro y ⟨⟨hyF, hyδ⟩, hyc⟩
  simp only [mem_ofPred_eq] at hyδ hyc
  set t : ℝ := (ℓ y - c) / δ with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ.le
  have ht1 : t < 1 := (div_lt_one hδ).2 (by linarith)
  -- `y` lies on the segment from its base point to the apex.
  have hy : y = (1 - t) • (x + (F y : E)) + t • (x + δ • v) := by
    have h1t : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have htδ : t * δ = ℓ y - c := div_mul_cancel₀ _ hδ.ne'
    have hFy : (F y : E) = (1 - t)⁻¹ • ((y - x) - (ℓ y - c) • v) := by
      rw [show y - x - (ℓ y - c) • v = y - ℓ y • v - (x - c • v) by module]
      simp [F, P, ContinuousLinearMap.coe_codRestrict_apply, hx, ← ht]
    rw [hFy, smul_add (1 - t), smul_smul, h1t, one_smul, smul_add t, smul_smul, htδ]
    module
  have hmem := convex_convexHull ℝ (insert (x + δ • v)
      ((fun w : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) => x + (w : E)) '' B))
    (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_image_of_mem _ hyF)))
    (subset_convexHull ℝ _ (mem_insert _ _)) (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
  rwa [← hy] at hmem

/-- The cone on a translate `x + b₀` of an affine basis `b₀` of the hyperplane direction `ker ℓ`,
with apex `x + δ • v` off the hyperplane, is spanned by an affine basis of `E`. -/
private theorem exists_affineBasis_range_eq_insert {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1)
    (x : E) {δ : ℝ} (hδ : δ ≠ 0)
    (b₀ : AffineBasis (Fin (finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) + 1)) ℝ
      (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ))) :
    ∃ b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E, range b =
      insert (x + δ • v) ((fun w : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) => x + (w : E)) '' range b₀) := by
  have hdim : finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) + 1 + 1 = finrank ℝ E + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] ℝ)
    rw [LinearMap.range_eq_top.2 fun t => ⟨t • v, by simp [hv]⟩, finrank_top,
      finrank_self] at h
    omega
  let W : Submodule ℝ E := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  -- The translation `w ↦ x + w` of the hyperplane direction onto the hyperplane through `x`.
  let f : W →ᵃ[ℝ] E := AffineMap.const ℝ W x + W.subtype.toAffineMap
  have hf (w : W) : f w = x + w := rfl
  set q : Fin (finrank ℝ W + 1 + 1) → E := Fin.cons (x + δ • v) (f ∘ b₀) with hq
  have hind : AffineIndependent ℝ q := by
    refine affineIndependent_fin_cons.2 ⟨?_, fun hspan => ?_⟩
    · exact b₀.ind.map' f fun w w' h => Subtype.ext (by simpa [hf] using h)
    · -- The base lies in the affine hyperplane `x + W`, while the apex does not.
      have hle : affineSpan ℝ (range (f ∘ b₀)) ≤ AffineSubspace.mk' x W := by
        rw [affineSpan_le]
        rintro _ ⟨i, rfl⟩
        simp [AffineSubspace.mem_mk', hf]
      have := hle hspan
      simp [AffineSubspace.mem_mk', W, hv, hδ] at this
  have htot : affineSpan ℝ (range q) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simpa using hdim)
  -- Mathlib has no `AffineBasis.coe_mk`; the coercion of the structure literal is `q`.
  let b : AffineBasis (Fin (finrank ℝ W + 1 + 1)) ℝ E := ⟨q, hind, htot⟩
  have hbq : ⇑b = q := rfl
  refine ⟨b.reindex (finCongr hdim), ?_⟩
  rw [AffineBasis.coe_reindex, EquivLike.range_comp, hbq, hq, Fin.range_cons, range_comp]
  rfl

/-- The boundary case of `TauCeti.exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le`: at a
point of the hyperplane `ℓ = c`, the simplex is the cone on a small simplex of the hyperplane
around the point, with apex on the side of the half-space. -/
private theorem exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le_of_eq {ℓ : E →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) {c : ℝ} {x : E} (hx : ℓ x = c) {s : Set E} (hs : s ∈ 𝓝 x) :
    ∃ b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E,
      convexHull ℝ (range b) ∈ 𝓝[{y | c ≤ ℓ y}] x ∧
        convexHull ℝ (range b) ⊆ s ∩ {y | c ≤ ℓ y} := by
  -- A direction `v` transverse to the hyperplane.
  obtain ⟨v, hv⟩ : ∃ v, ℓ v = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
      by_contra! h
      exact hℓ (ContinuousLinearMap.ext h)
    exact ⟨(ℓ u)⁻¹ • u, by simp [hu]⟩
  set W : Submodule ℝ E := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  -- A small simplex of the hyperplane direction around `0`, and the height `δ` of the apex.
  obtain ⟨b₀, hb₀, hb₀ε⟩ := exists_mem_interior_convexHull_affineBasis
    (Metric.ball_mem_nhds (0 : W) hε)
  set δ : ℝ := ε / (‖v‖ + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hδv : ‖δ • v‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg hδ0.le, hδ, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  obtain ⟨b, hb⟩ := exists_affineBasis_range_eq_insert hv x hδ0.ne' b₀
  refine ⟨b, ?_, ?_⟩
  · -- The cone on the base `x + conv b₀` is a neighbourhood of `x` within the half-space.
    let f : W →ᵃ[ℝ] E := AffineMap.const ℝ W x + W.subtype.toAffineMap
    have hf : (fun w : W => x + (w : E)) = f := rfl
    refine mem_of_superset (convexHull_insert_mem_nhdsWithin hv hx hδ0
      (mem_interior_iff_mem_nhds.1 hb₀)) (convexHull_min (insert_subset_iff.2 ⟨?_, ?_⟩)
        (convex_convexHull ℝ _))
    · exact subset_convexHull ℝ _ (hb ▸ mem_insert _ _)
    · rw [hf, f.image_convexHull, hb]
      exact convexHull_mono (subset_insert _ _)
  · -- The vertices lie in the ball of radius `ε` around `x` and in the half-space.
    refine convexHull_min ?_ ((convex_ball x ε).inter
      (convex_halfSpace_ge (ℓ : E →ₗ[ℝ] ℝ).isLinear c)) |>.trans
      (inter_subset_inter_left _ hεs)
    rw [hb, insert_subset_iff]
    refine ⟨⟨by simpa [dist_eq_norm] using hδv, by simp [hx, hv, hδ0.le]⟩, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hi := hb₀ε (subset_convexHull ℝ _ ⟨i, rfl⟩)
    refine ⟨by simpa [dist_eq_norm] using hi, ?_⟩
    simp [hx]

/-- **Simplex neighbourhoods in a closed half-space.** Let `ℓ` be a continuous linear functional
on a finite-dimensional real normed space and `x` a point of the closed half-space
`{y | c ≤ ℓ y}`. Inside any neighbourhood `s` of `x` there is a full-dimensional simplex, the
convex hull of an affine basis, which lies in the half-space and is a neighbourhood of `x` within
the half-space. This is the half-space form of `exists_mem_interior_convexHull_affineBasis`. -/
theorem exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le {ℓ : E →L[ℝ] ℝ} {c : ℝ} {x : E}
    (hx : c ≤ ℓ x) {s : Set E} (hs : s ∈ 𝓝 x) :
    ∃ b : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E,
      convexHull ℝ (range b) ∈ 𝓝[{y | c ≤ ℓ y}] x ∧
        convexHull ℝ (range b) ⊆ s ∩ {y | c ≤ ℓ y} := by
  by_cases hH : {y | c ≤ ℓ y} ∈ 𝓝 x
  · -- `x` is an interior point of the half-space.
    obtain ⟨b, hbx, hbs⟩ := exists_mem_interior_convexHull_affineBasis (inter_mem hs hH)
    exact ⟨b, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hbx), hbs⟩
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    exact hH (univ_mem' fun _ => by simpa using hx)
  have hxc : ℓ x = c := le_antisymm (not_lt.1 fun hlt => hH <| mem_of_superset
    ((isOpen_lt continuous_const ℓ.continuous).mem_nhds hlt) fun _ => le_of_lt) hx
  exact exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le_of_eq hℓ hxc hs

end TauCeti
