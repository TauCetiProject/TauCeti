/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.Convex
public import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional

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

The file also defines the reflection `TauCeti.hyperplaneReflectionAlong ℓ v c` in the boundary
hyperplane `ℓ = c` along a transverse vector `v` with `ℓ v = 1`, the map
`y ↦ y - (2 * (ℓ y - c)) • v`. It exchanges the two sides of the hyperplane and fixes the
hyperplane pointwise. It needs no inner product: for the reflection in a hyperplane of a real
inner product space orthogonal to its normal vector, see `TauCeti.hyperplaneReflection`. For a
general norm it is not an isometry, but it is Lipschitz with constant `1 + 2 * (‖ℓ‖ * ‖v‖)`.
A map `h` on the closed half-space `{y | c ≤ ℓ y}` extends across the hyperplane to
`TauCeti.reflectedExtension ℓ v c ℓ' v' c' h`, conjugating `h` by the reflections in `ℓ = c` and
in a hyperplane `ℓ' = c'` of the target; it is continuous when `h` maps the one hyperplane to
the other.

## Main results

* `TauCeti.hyperplaneReflectionAlong`: the reflection in the hyperplane `ℓ = c` along `v`, with
  `TauCeti.apply_hyperplaneReflectionAlong` (it reverses `ℓ` about `c`),
  `TauCeti.hyperplaneReflectionAlong_hyperplaneReflectionAlong` (it is an involution),
  `TauCeti.hyperplaneReflectionAlong_of_eq` (it fixes the hyperplane) and
  `TauCeti.norm_hyperplaneReflectionAlong_sub_le` (its Lipschitz bound).
* `TauCeti.reflectedExtension`: the extension of a map across the boundary hyperplane by the
  reflections, with `TauCeti.continuousOn_reflectedExtension` (its continuity),
  `TauCeti.injOn_reflectedExtension` (its injectivity) and
  `TauCeti.apply_reflectedExtension_lt` (it sends the side `ℓ < c` to the side `ℓ' < c'`).
* `TauCeti.exists_convexHull_affineBasis_mem_nhdsWithin_setOf_le`: every point of the closed
  half-space `{y | c ≤ ℓ y}` has, inside any neighbourhood, a full-dimensional simplex contained
  in the half-space which is a neighbourhood of the point within the half-space.
-/

public section

open Set Filter Topology Module

namespace TauCeti

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ℓ : E →L[ℝ] ℝ} {v : E} {c : ℝ}

/-- The reflection `y ↦ y - (2 * (ℓ y - c)) • v` in the hyperplane `ℓ = c` along `v`. When
`ℓ v = 1` it is an involution which fixes the hyperplane pointwise and exchanges the two sides of
the closed half-space `{y | c ≤ ℓ y}`. -/
def hyperplaneReflectionAlong (ℓ : E →L[ℝ] ℝ) (v : E) (c : ℝ) (y : E) : E :=
  y - (2 * (ℓ y - c)) • v

theorem hyperplaneReflectionAlong_apply (ℓ : E →L[ℝ] ℝ) (v : E) (c : ℝ) (y : E) :
    hyperplaneReflectionAlong ℓ v c y = y - (2 * (ℓ y - c)) • v :=
  (rfl)

/-- The reflection in the hyperplane `ℓ = c` along `v` reverses `ℓ` about `c`. -/
@[simp]
theorem apply_hyperplaneReflectionAlong (hv : ℓ v = 1) (y : E) :
    ℓ (hyperplaneReflectionAlong ℓ v c y) = 2 * c - ℓ y := by
  simp only [hyperplaneReflectionAlong_apply, map_sub, map_smul, hv, smul_eq_mul]
  ring

/-- The reflection in the hyperplane `ℓ = c` along `v` is an involution. -/
@[simp]
theorem hyperplaneReflectionAlong_hyperplaneReflectionAlong (hv : ℓ v = 1) (y : E) :
    hyperplaneReflectionAlong ℓ v c (hyperplaneReflectionAlong ℓ v c y) = y := by
  simp only [hyperplaneReflectionAlong_apply, map_sub, map_smul, hv, smul_eq_mul]
  module

theorem continuous_hyperplaneReflectionAlong :
    Continuous (hyperplaneReflectionAlong ℓ v c) :=
  continuous_id.sub ((continuous_const.mul (ℓ.continuous.sub continuous_const)).smul
    continuous_const)

/-- The reflection in the hyperplane `ℓ = c` fixes the points of the hyperplane. -/
theorem hyperplaneReflectionAlong_of_eq {y : E} (hy : ℓ y = c) :
    hyperplaneReflectionAlong ℓ v c y = y := by
  simp [hyperplaneReflectionAlong_apply, hy]

/-- The reflection in the hyperplane `ℓ = c` along `v` is Lipschitz with constant
`1 + 2 * (‖ℓ‖ * ‖v‖)`. -/
theorem norm_hyperplaneReflectionAlong_sub_le (y z : E) :
    ‖hyperplaneReflectionAlong ℓ v c y - hyperplaneReflectionAlong ℓ v c z‖ ≤
      (1 + 2 * (‖ℓ‖ * ‖v‖)) * ‖y - z‖ := by
  have he : hyperplaneReflectionAlong ℓ v c y - hyperplaneReflectionAlong ℓ v c z =
      (y - z) - (2 * ℓ (y - z)) • v := by
    simp only [hyperplaneReflectionAlong_apply, map_sub]
    module
  rw [he]
  calc ‖(y - z) - (2 * ℓ (y - z)) • v‖ ≤ ‖y - z‖ + 2 * ‖ℓ (y - z)‖ * ‖v‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_mul, Real.norm_two]
    _ ≤ ‖y - z‖ + 2 * (‖ℓ‖ * ‖y - z‖) * ‖v‖ := by gcongr; exact ℓ.le_opNorm _
    _ = (1 + 2 * (‖ℓ‖ * ‖v‖)) * ‖y - z‖ := by ring

end Reflection

section ReflectedExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ℓ : E →L[ℝ] ℝ} {v : E} {c : ℝ} {ℓ' : F →L[ℝ] ℝ} {v' : F} {c' : ℝ}
  {h : E → F}

/-- The extension of `h` from the closed half-space `{y | c ≤ ℓ y}` across the hyperplane `ℓ = c`:
`h` on the half-space, and on the other side `h` conjugated by the reflections
`TauCeti.hyperplaneReflectionAlong ℓ v c` and `TauCeti.hyperplaneReflectionAlong ℓ' v' c'`. -/
noncomputable def reflectedExtension (ℓ : E →L[ℝ] ℝ) (v : E) (c : ℝ) (ℓ' : F →L[ℝ] ℝ) (v' : F)
    (c' : ℝ) (h : E → F) (y : E) : F :=
  if c ≤ ℓ y then h y
  else hyperplaneReflectionAlong ℓ' v' c' (h (hyperplaneReflectionAlong ℓ v c y))

/-- On the half-space `c ≤ ℓ`, the reflected extension of `h` is `h`. -/
theorem reflectedExtension_of_le {y : E} (hy : c ≤ ℓ y) :
    reflectedExtension ℓ v c ℓ' v' c' h y = h y :=
  ite_eq_left hy

/-- Off the half-space `c ≤ ℓ`, the reflected extension of `h` is `h` conjugated by the
reflections. -/
theorem reflectedExtension_of_not_le {y : E} (hy : ¬c ≤ ℓ y) :
    reflectedExtension ℓ v c ℓ' v' c' h y =
      hyperplaneReflectionAlong ℓ' v' c' (h (hyperplaneReflectionAlong ℓ v c y)) :=
  ite_eq_right hy

/-- Let `h` be continuous on `W` and send the points of `W` on the hyperplane `ℓ = c` to the
hyperplane `ℓ' = c'`. Its reflected extension is continuous on any set `O` whose points in the
half-space `c ≤ ℓ` lie in `W`, and whose points on the other side are reflected into `W`. -/
theorem continuousOn_reflectedExtension {O W : Set E} (hc : ContinuousOn h W)
    (hOW : ∀ z ∈ O, c ≤ ℓ z → z ∈ W)
    (hρW : ∀ z ∈ O, ℓ z ≤ c → hyperplaneReflectionAlong ℓ v c z ∈ W)
    (hbd : ∀ z ∈ W, ℓ z = c → ℓ' (h z) = c') :
    ContinuousOn (reflectedExtension ℓ v c ℓ' v' c' h) O := by
  unfold reflectedExtension
  refine ContinuousOn.if (fun z hz => ?_) (hc.mono fun z hz => ?_) ?_
  · -- On the hyperplane, `h z` lies on the other hyperplane, which the reflection fixes.
    have hzc : ℓ z = c := (frontier_le_subset_eq continuous_const ℓ.continuous hz.2).symm
    rw [hyperplaneReflectionAlong_of_eq hzc,
      hyperplaneReflectionAlong_of_eq (hbd z (hOW z hz.1 hzc.ge) hzc)]
  · exact hOW z hz.1 ((isClosed_le continuous_const ℓ.continuous).closure_subset hz.2)
  · refine continuous_hyperplaneReflectionAlong.comp_continuousOn
      (hc.comp continuous_hyperplaneReflectionAlong.continuousOn fun z hz => hρW z hz.1 ?_)
    exact closure_lt_subset_le ℓ.continuous continuous_const (by simpa only [not_le] using hz.2)

/-- On the side `ℓ < c`, the reflected extension of `h` takes values strictly on the side
`ℓ' < c'`, provided `h` sends the reflection of the point strictly into the side `c' < ℓ'`. -/
theorem apply_reflectedExtension_lt (hv : ℓ v = 1) (hv' : ℓ' v' = 1) {z : E} (hz : ¬c ≤ ℓ z)
    (hside : c < ℓ (hyperplaneReflectionAlong ℓ v c z) →
      c' < ℓ' (h (hyperplaneReflectionAlong ℓ v c z))) :
    ℓ' (reflectedExtension ℓ v c ℓ' v' c' h z) < c' := by
  have := hside (by rw [apply_hyperplaneReflectionAlong hv]; linarith)
  rw [reflectedExtension_of_not_le hz, apply_hyperplaneReflectionAlong hv']
  linarith

/-- Let `h` be injective on `W`, map `W` into the half-space `c' ≤ ℓ'`, and send a point of `W`
strictly into the side `c' < ℓ'` exactly when it lies strictly on the side `c < ℓ`. Its reflected
extension is injective on any set `O` whose points in the half-space `c ≤ ℓ` lie in `W`, and whose
points on the other side are reflected into `W`. -/
theorem injOn_reflectedExtension {O W : Set E} (hv : ℓ v = 1) (hv' : ℓ' v' = 1) (hinj : InjOn h W)
    (hmaps : MapsTo h W {z | c' ≤ ℓ' z}) (hOW : ∀ z ∈ O, c ≤ ℓ z → z ∈ W)
    (hρW : ∀ z ∈ O, ℓ z ≤ c → hyperplaneReflectionAlong ℓ v c z ∈ W)
    (hside : ∀ z ∈ W, c < ℓ z ↔ c' < ℓ' (h z)) :
    InjOn (reflectedExtension ℓ v c ℓ' v' c' h) O := by
  intro z₁ hz₁ z₂ hz₂ hg
  by_cases h₁ : c ≤ ℓ z₁ <;> by_cases h₂ : c ≤ ℓ z₂
  · rw [reflectedExtension_of_le h₁, reflectedExtension_of_le h₂] at hg
    exact hinj (hOW z₁ hz₁ h₁) (hOW z₂ hz₂ h₂) hg
  · -- One value lies in the half-space `c' ≤ ℓ'`, the other strictly outside.
    have := apply_reflectedExtension_lt hv hv' h₂ (hside _ (hρW z₂ hz₂ (le_of_not_ge h₂))).mp
    have h₁' : c' ≤ ℓ' (h z₁) := hmaps (hOW z₁ hz₁ h₁)
    rw [← hg, reflectedExtension_of_le h₁] at this
    linarith
  · have := apply_reflectedExtension_lt hv hv' h₁ (hside _ (hρW z₁ hz₁ (le_of_not_ge h₁))).mp
    have h₂' : c' ≤ ℓ' (h z₂) := hmaps (hOW z₂ hz₂ h₂)
    rw [hg, reflectedExtension_of_le h₂] at this
    linarith
  · rw [reflectedExtension_of_not_le h₁, reflectedExtension_of_not_le h₂] at hg
    have := congrArg (hyperplaneReflectionAlong ℓ' v' c') hg
    rw [hyperplaneReflectionAlong_hyperplaneReflectionAlong hv',
      hyperplaneReflectionAlong_hyperplaneReflectionAlong hv'] at this
    have := congrArg (hyperplaneReflectionAlong ℓ v c) (hinj (hρW z₁ hz₁ (le_of_not_ge h₁))
      (hρW z₂ hz₂ (le_of_not_ge h₂)) this)
    rwa [hyperplaneReflectionAlong_hyperplaneReflectionAlong hv,
      hyperplaneReflectionAlong_hyperplaneReflectionAlong hv] at this

end ReflectedExtension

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
      simp [F, P, ContinuousLinearMap.coe_codRestrict_apply, hx, ← ht]
      module
    rw [hFy, smul_add (1 - t), smul_smul, h1t, one_smul, smul_add t, smul_smul, htδ]
    module
  have hmem := convex_convexHull ℝ (insert (x + δ • v)
      ((fun w : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) => x + (w : E)) '' B))
    (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_image_of_mem _ hyF)))
    (subset_convexHull ℝ _ (mem_insert _ _)) (a := 1 - t) (b := t) (by linarith) ht0 (by ring)
  rwa [← hy] at hmem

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
