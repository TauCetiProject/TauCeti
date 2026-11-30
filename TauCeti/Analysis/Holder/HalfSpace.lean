/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
public import TauCeti.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Hölder continuity up to a hyperplane

Let `v` be a unit vector of a real inner product space and let `S` be a convex set in the closed
half-space `0 ≤ ⟪x, v⟫`. This file collects two ways of proving that a function is Hölder
continuous on `S` up to the hyperplane `⟪x, v⟫ = 0`, as needed for boundary regularity at a flat
boundary.

* **From weighted derivative bounds**
  (`TauCeti.holderOnWith_of_norm_fderiv_le_mul_rpow`). Let `0 < α ≤ 1`. If `φ` is `α`-Hölder on the
  hyperplane, its values differ from those at the foot `x - ⟪x, v⟫ v` by at most `K ⟪x, v⟫^α`, and
  its derivative is at most `K ⟪x, v⟫^(α - 1)` above the hyperplane, then `φ` is `α`-Hölder on `S`
  with constant `5 K`. The derivative may blow up at the hyperplane, at the rate allowed by the
  exponent. This is the classical criterion behind Hölder estimates up to the boundary for
  functions built from the derivatives of harmonic extensions.
* **Odd reflection**
  (`TauCeti.holderOnWith_ite_neg_comp_hyperplaneReflection`). If `φ` is `α`-Hölder on the part
  of a convex reflection-invariant set `S` in the closed half-space and vanishes on the hyperplane,
  then its odd reflection, `φ` above the hyperplane and `-φ ∘ ρ` below it, is `α`-Hölder on all of
  `S` with constant `2 K`.

Two further results extend Hölder bounds across a hyperplane rather than up to it.

* **Gluing across a level set** (`HolderOnWith.of_inter_le_of_inter_ge`). A function that is
  Hölder on the two parts `{ℓ ≤ 0}` and `{0 ≤ ℓ}` of a convex set, `ℓ` continuous, is Hölder on the
  whole set, with the sum of the two constants: the segment between points on opposite sides
  crosses the level set `ℓ = 0`.
* **Even reflection of a derivative**
  (`TauCeti.HalfSpaceExtension.exists_holderOnWith_fderiv_halfSpaceReflection_two`). The two-term
  higher-order reflection of Hestenes, `TauCeti.HalfSpaceExtension.halfSpaceReflection 2 f`,
  extends a `C¹` function `f` from the closed upper half-space of `ℝ × E` to a `C¹` function on
  `ℝ × E`. Below the hyperplane its derivative is `∑ⱼ cⱼ Df(Tⱼ y) ∘ Tⱼ`, where the `Tⱼ` are time
  dilations by negative factors of size at most one, so a `β`-Hölder derivative of `f` near a point
  of the hyperplane gives a `β`-Hölder derivative of the extension there. Cutting `f` off near that
  point, a function that is `C¹` near a boundary point of the half-space with `β`-Hölder derivative
  agrees there with a `C¹` function on `ℝ × E` with `β`-Hölder derivative near the point
  (`TauCeti.HalfSpaceExtension.exists_local_contDiff_holderOnWith_extension_halfSpace`). This is
  the local step of the extension of `C^{1,β}` functions across a boundary.

## The argument

For the first criterion, let `x, y ∈ S` at distance `d`. If both heights are at most `2 d`, pass
through the feet `x'`, `y'` of `x` and `y`, which are at distance at most `d`, and use the bound at
the feet and the Hölder bound on the hyperplane. Otherwise one of them, say `x`, has height
`⟪x, v⟫ > 2 d`; then the whole segment `[x, y]` lies at height at least `d`, where the derivative
is at most `K d^(α - 1)`, and the mean value theorem gives `K d^α`.

## References

* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. 8 (1941),
  183–192.
-/

public section

noncomputable section

open Set

open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {v : F}

/-- The case of the Hölder criterion in which `x` lies at height above twice its distance to `y`:
the segment `[x, y]` stays at height at least `dist x y`, where the derivative is controlled. -/
private theorem dist_le_of_two_mul_dist_lt {v : F} (hv : ‖v‖ = 1) {α : ℝ≥0} (hα1 : α ≤ 1)
    {S : Set F} (hS : Convex ℝ S) {φ : F → G} {K : ℝ≥0}
    (hd : ∀ x ∈ S, 0 < ⟪x, v⟫ →
      DifferentiableAt ℝ φ x ∧ ‖fderiv ℝ φ x‖ ≤ K * ⟪x, v⟫ ^ ((α : ℝ) - 1))
    {x y : F} (hx : x ∈ S) (hy : y ∈ S) (hxy : 0 < dist x y) (h2 : 2 * dist x y < ⟪x, v⟫) :
    dist (φ x) (φ y) ≤ K * dist x y ^ (α : ℝ) := by
  set d := dist x y
  have hseg : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  -- Points of the segment lie at height at least `d`.
  have hheight : ∀ z ∈ segment ℝ x y, d ≤ ⟪z, v⟫ := by
    intro z hz
    have hzx : dist z x ≤ d := by
      rw [dist_comm]
      linarith [dist_add_dist_of_mem_segment hz, dist_nonneg (x := z) (y := y)]
    have := abs_inner_sub_inner_le hv x z
    rw [abs_le, dist_comm] at this
    linarith
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ φ z‖ ≤ K * d ^ ((α : ℝ) - 1) := by
    intro z hz
    have hz0 : 0 < ⟪z, v⟫ := hxy.trans_le (hheight z hz)
    refine (hd z (hseg hz) hz0).2.trans (mul_le_mul_of_nonneg_left ?_ K.property)
    exact Real.rpow_le_rpow_of_nonpos hxy (hheight z hz) (by linarith [show (α : ℝ) ≤ 1 from hα1])
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hd z (hseg hz) (hxy.trans_le (hheight z hz))).1) hbound (convex_segment x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [dist_eq_norm, norm_sub_rev]
  refine hmvt.trans_eq ?_
  rw [← dist_eq_norm, dist_comm, mul_assoc, ← Real.rpow_add_one hxy.ne', sub_add_cancel]

/-- **Hölder continuity from weighted derivative bounds.** Let `v` be a unit vector, `0 < α ≤ 1`,
and let `S` be a convex set in the closed half-space `0 ≤ ⟪x, v⟫` containing the foot
`x - ⟪x, v⟫ v` of each of its points. Suppose that `φ` is `α`-Hölder with constant `K` on the part
of `S` on the hyperplane, that `‖φ x - φ (x - ⟪x, v⟫ v)‖ ≤ K ⟪x, v⟫^α` on `S`, and that above the
hyperplane `φ` is differentiable with `‖Dφ x‖ ≤ K ⟪x, v⟫^(α - 1)`. Then `φ` is `α`-Hölder on `S`
with constant `5 K`. -/
theorem holderOnWith_of_norm_fderiv_le_mul_rpow (hv : ‖v‖ = 1) {α : ℝ≥0} (hα1 : α ≤ 1)
    {S : Set F} (hS : Convex ℝ S) (hS0 : ∀ x ∈ S, 0 ≤ ⟪x, v⟫)
    (hfoot : ∀ x ∈ S, x - ⟪x, v⟫ • v ∈ S) {φ : F → G} {K : ℝ≥0}
    (hd : ∀ x ∈ S, 0 < ⟪x, v⟫ →
      DifferentiableAt ℝ φ x ∧ ‖fderiv ℝ φ x‖ ≤ K * ⟪x, v⟫ ^ ((α : ℝ) - 1))
    (hb : ∀ x ∈ S, ‖φ x - φ (x - ⟪x, v⟫ • v)‖ ≤ K * ⟪x, v⟫ ^ (α : ℝ))
    (hH : HolderOnWith K α φ {x ∈ S | ⟪x, v⟫ = 0}) :
    HolderOnWith (5 * K) α φ S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  set d := dist x y
  rcases (dist_nonneg : 0 ≤ d).eq_or_lt with hd0 | hd0
  · have hxy : x = y := dist_eq_zero.1 hd0.symm
    subst hxy
    rw [dist_self]
    positivity
  have hK : 0 ≤ (K : ℝ) * d ^ (α : ℝ) := by positivity
  have h5 : (K : ℝ) * d ^ (α : ℝ) ≤ ((5 * K : ℝ≥0) : ℝ) * d ^ (α : ℝ) := by
    push_cast
    nlinarith
  by_cases hx2 : 2 * d < ⟪x, v⟫
  · exact (dist_le_of_two_mul_dist_lt hv hα1 hS hd hx hy hd0 hx2).trans h5
  by_cases hy2 : 2 * d < ⟪y, v⟫
  · have h := dist_le_of_two_mul_dist_lt hv hα1 hS hd hy hx (by rwa [dist_comm])
      (by rwa [dist_comm])
    rw [dist_comm, dist_comm y x] at h
    exact h.trans h5
  push Not at hx2 hy2
  -- Both points are close to the hyperplane: pass through their feet.
  -- The foot `z - ⟪z, v⟫ v` is the orthogonal projection of `z` onto `(ℝ ∙ v)ᗮ`.
  have hproj : ∀ z, z - ⟪z, v⟫ • v = z - (ℝ ∙ v).starProjection z := fun z ↦ by
    rw [Submodule.starProjection_unit_singleton ℝ hv, real_inner_comm]
  have hfoot0 : ∀ z, ⟪z - ⟪z, v⟫ • v, v⟫ = 0 := fun z ↦ by
    rw [hproj, ← Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact Submodule.sub_starProjection_mem_orthogonal z
  set x' := x - ⟪x, v⟫ • v
  set y' := y - ⟪y, v⟫ • v
  have hx'H : x' ∈ {x ∈ S | ⟪x, v⟫ = 0} := ⟨hfoot x hx, hfoot0 x⟩
  have hy'H : y' ∈ {x ∈ S | ⟪x, v⟫ = 0} := ⟨hfoot y hy, hfoot0 y⟩
  have hx'y' : dist x' y' ≤ d := by
    have : x' - y' = (ℝ ∙ v)ᗮ.starProjection (x - y) := by
      rw [Submodule.starProjection_orthogonal_val, ← hproj]
      simp only [x', y', inner_sub_left, sub_smul]
      abel
    rw [dist_eq_norm, this]
    exact (Submodule.norm_starProjection_apply_le _ _).trans_eq (dist_eq_norm x y).symm
  have h2d : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * d → t ^ (α : ℝ) ≤ 2 * d ^ (α : ℝ) := by
    intro t ht0 ht
    calc t ^ (α : ℝ) ≤ (2 * d) ^ (α : ℝ) := Real.rpow_le_rpow ht0 ht α.property
      _ = 2 ^ (α : ℝ) * d ^ (α : ℝ) := Real.mul_rpow (by norm_num) dist_nonneg
      _ ≤ 2 ^ (1 : ℝ) * d ^ (α : ℝ) := by
          gcongr
          · norm_num
          · exact hα1
      _ = 2 * d ^ (α : ℝ) := by rw [Real.rpow_one]
  calc dist (φ x) (φ y) ≤ dist (φ x) (φ x') + dist (φ x') (φ y') + dist (φ y') (φ y) :=
        dist_triangle4 _ _ _ _
    _ ≤ K * ⟪x, v⟫ ^ (α : ℝ) + K * d ^ (α : ℝ) + K * ⟪y, v⟫ ^ (α : ℝ) := by
        gcongr
        · rw [dist_eq_norm]
          exact hb x hx
        · exact (hH.dist_le hx'H hy'H).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hx'y' α.property) K.property)
        · rw [dist_eq_norm, norm_sub_rev]
          exact hb y hy
    _ ≤ K * (2 * d ^ (α : ℝ)) + K * d ^ (α : ℝ) + K * (2 * d ^ (α : ℝ)) := by
        gcongr
        · exact h2d _ (hS0 x hx) hx2
        · exact h2d _ (hS0 y hy) hy2
    _ = ((5 * K : ℝ≥0) : ℝ) * d ^ (α : ℝ) := by
        push_cast
        ring

omit [NormedSpace ℝ G] in
/-- The odd reflection of a function across the hyperplane `⟪x, v⟫ = 0`, in the case of points
on opposite sides: passing through the point of the segment on the hyperplane. -/
private theorem dist_ite_neg_comp_hyperplaneReflection_le {v : F} (hv : v ≠ 0) {α : ℝ≥0}
    {S : Set F} (hS : Convex ℝ S) {φ : F → G} {K : ℝ≥0}
    (hφ : HolderOnWith K α φ (S ∩ {x | 0 ≤ ⟪x, v⟫}))
    (hzero : ∀ x ∈ S, ⟪x, v⟫ = 0 → φ x = 0) (hρS : ∀ x ∈ S, hyperplaneReflection v 0 x ∈ S)
    {x y : F} (hx : x ∈ S) (hy : y ∈ S) (hx0 : 0 ≤ ⟪x, v⟫) (hy0 : ⟪y, v⟫ < 0) :
    dist (φ x) (-φ (hyperplaneReflection v 0 y)) ≤ 2 * K * dist x y ^ (α : ℝ) := by
  set a := ⟪x, v⟫
  set b := -⟪y, v⟫
  have hb : 0 < b := neg_pos.2 hy0
  have hab : 0 < a + b := by positivity
  -- The point `z` of the segment `[x, y]` on the hyperplane.
  set z := (b / (a + b)) • x + (a / (a + b)) • y
  have hsum : b / (a + b) + a / (a + b) = 1 := by
    rw [← add_div, add_comm b a, div_self hab.ne']
  have hzseg : z ∈ segment ℝ x y := ⟨_, _, by positivity, by positivity, hsum, rfl⟩
  have hzS : z ∈ S := hS.segment_subset hx hy hzseg
  have hz0 : ⟪z, v⟫ = 0 := by
    have hy : ⟪y, v⟫ = -b := by simp [b]
    simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real, hy]
    field_simp
    ring
  -- `z` lies on the segment `[x, y]`, so it is within `dist x y` of both endpoints.
  have hxzy := dist_add_dist_of_mem_segment hzseg
  have hxz : dist x z ≤ dist x y := by linarith [dist_nonneg (x := z) (y := y)]
  have hyz : dist y z ≤ dist x y := by
    rw [dist_comm]
    linarith [dist_nonneg (x := x) (y := z)]
  have hρy : hyperplaneReflection v 0 y ∈ S ∩ {x | 0 ≤ ⟪x, v⟫} :=
    ⟨hρS y hy, by rw [mem_ofPred_eq, inner_hyperplaneReflection hv]; linarith⟩
  have hρz : hyperplaneReflection v 0 z = z := hyperplaneReflection_eq_self_of_inner_eq hz0
  have hzS' : z ∈ S ∩ {x | 0 ≤ ⟪x, v⟫} := ⟨hzS, hz0.ge⟩
  have hφz : φ z = 0 := hzero z hzS hz0
  have hdρ : dist (hyperplaneReflection v 0 y) z = dist y z := by
    rw [← hρz, (hyperplaneReflection v 0).dist_map, hρz]
  calc dist (φ x) (-φ (hyperplaneReflection v 0 y))
      = ‖(φ x - φ z) + (φ (hyperplaneReflection v 0 y) - φ z)‖ := by
        rw [dist_eq_norm, hφz]
        simp
    _ ≤ dist (φ x) (φ z) + dist (φ (hyperplaneReflection v 0 y)) (φ z) := by
        rw [dist_eq_norm, dist_eq_norm]
        exact norm_add_le _ _
    _ ≤ K * dist x z ^ (α : ℝ) + K * dist (hyperplaneReflection v 0 y) z ^ (α : ℝ) :=
        add_le_add (hφ.dist_le ⟨hx, hx0⟩ hzS') (hφ.dist_le hρy hzS')
    _ ≤ K * dist x y ^ (α : ℝ) + K * dist x y ^ (α : ℝ) := by
        rw [hdρ]
        gcongr
    _ = 2 * K * dist x y ^ (α : ℝ) := by ring

omit [NormedSpace ℝ G] in
/-- **Hölder continuity of an odd reflection.** Let `v` be a nonzero vector and `ρ` the reflection
in the hyperplane `⟪x, v⟫ = 0`. Let `S` be convex with `ρ S ⊆ S`, and let `φ` be `α`-Hölder with
constant `K` on the part of `S` in the closed half-space `0 ≤ ⟪x, v⟫` and vanish on the
hyperplane. Then the odd reflection of `φ`, equal to `φ` on the closed half-space and to `-φ ∘ ρ`
on the other side, is `α`-Hölder on `S` with constant `2 K`. -/
theorem holderOnWith_ite_neg_comp_hyperplaneReflection (hv : v ≠ 0) {α : ℝ≥0} {S : Set F}
    (hS : Convex ℝ S) (hρS : ∀ x ∈ S, hyperplaneReflection v 0 x ∈ S) {φ : F → G} {K : ℝ≥0}
    (hφ : HolderOnWith K α φ (S ∩ {x | 0 ≤ ⟪x, v⟫}))
    (hzero : ∀ x ∈ S, ⟪x, v⟫ = 0 → φ x = 0) :
    HolderOnWith (2 * K) α
      (fun x ↦ if 0 ≤ ⟪x, v⟫ then φ x else -φ (hyperplaneReflection v 0 x)) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hK : (K : ℝ) * dist x y ^ (α : ℝ) ≤ 2 * K * dist x y ^ (α : ℝ) := by
    have : 0 ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by positivity
    linarith
  push_cast
  by_cases hx0 : 0 ≤ ⟪x, v⟫ <;> by_cases hy0 : 0 ≤ ⟪y, v⟫ <;> simp only [hx0, hy0, ↓reduceIte]
  · exact (hφ.dist_le ⟨hx, hx0⟩ ⟨hy, hy0⟩).trans hK
  · exact dist_ite_neg_comp_hyperplaneReflection_le hv hS hφ hzero hρS hx hy hx0 (not_le.1 hy0)
  · rw [dist_comm, dist_comm x y]
    exact dist_ite_neg_comp_hyperplaneReflection_le hv hS hφ hzero hρS hy hx hy0 (not_le.1 hx0)
  · have hρ : ∀ w ∈ S, ⟪w, v⟫ < 0 → hyperplaneReflection v 0 w ∈ S ∩ {x | 0 ≤ ⟪x, v⟫} :=
      fun w hw hw0 ↦ ⟨hρS w hw, by rw [mem_ofPred_eq, inner_hyperplaneReflection hv]; linarith⟩
    rw [dist_neg_neg]
    refine (hφ.dist_le (hρ x hx (not_le.1 hx0)) (hρ y hy (not_le.1 hy0))).trans ?_
    rw [(hyperplaneReflection v 0).dist_map]
    exact hK

end TauCeti

/-! ### Gluing Hölder bounds across a level set -/

/-- **Hölder bounds glue across a level set.** Let `s` be convex and `ℓ` continuous. If `f` is
`r`-Hölder with constant `C₁` on the part of `s` where `ℓ ≤ 0` and with constant `C₂` on the part
where `0 ≤ ℓ`, then `f` is `r`-Hölder on `s` with constant `C₁ + C₂`. -/
theorem HolderOnWith.of_inter_le_of_inter_ge {E Y : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [PseudoMetricSpace Y] {s : Set E} {ℓ : E → ℝ} {f : E → Y} {C₁ C₂ r : ℝ≥0}
    (hs : Convex ℝ s) (hℓ : Continuous ℓ) (h₁ : HolderOnWith C₁ r f (s ∩ {x | ℓ x ≤ 0}))
    (h₂ : HolderOnWith C₂ r f (s ∩ {x | 0 ≤ ℓ x})) : HolderOnWith (C₁ + C₂) r f s := by
  -- Points `x` and `y` with `ℓ x ≤ 0 ≤ ℓ y` are compared through a point of `[x, y]` on `ℓ = 0`,
  -- whose distances to `x` and to `y` are at most `dist x y`.
  have key : ∀ x ∈ s, ∀ y ∈ s, ℓ x ≤ 0 → 0 ≤ ℓ y →
      dist (f x) (f y) ≤ (C₁ + C₂ : ℝ≥0) * dist x y ^ (r : ℝ) := by
    intro x hx y hy hxl hyl
    obtain ⟨t, ht, hzt⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ℓ (AffineMap.lineMap x y t) = 0 :=
      intermediate_value_Icc zero_le_one (hℓ.comp AffineMap.lineMap_continuous).continuousOn
        ⟨by simpa using hxl, by simpa using hyl⟩
    have hz : AffineMap.lineMap x y t ∈ s := hs.lineMap_mem hx hy ht
    have hxz : dist x (AffineMap.lineMap x y t) ≤ dist x y := by
      rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left dist_nonneg ht.2
    have hzy : dist (AffineMap.lineMap x y t) y ≤ dist x y := by
      rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]
      exact mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])
    calc dist (f x) (f y)
        ≤ dist (f x) (f (AffineMap.lineMap x y t)) + dist (f (AffineMap.lineMap x y t)) (f y) :=
          dist_triangle _ _ _
      _ ≤ C₁ * dist x y ^ (r : ℝ) + C₂ * dist x y ^ (r : ℝ) := by
          gcongr
          · exact (h₁.dist_le ⟨hx, hxl⟩ ⟨hz, hzt.le⟩).trans (by gcongr)
          · exact (h₂.dist_le ⟨hz, hzt.ge⟩ ⟨hy, hyl⟩).trans (by gcongr)
      _ = (C₁ + C₂ : ℝ≥0) * dist x y ^ (r : ℝ) := by push_cast; ring
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rcases le_total (ℓ x) 0 with hxl | hxl <;> rcases le_total (ℓ y) 0 with hyl | hyl
  · exact (h₁.dist_le ⟨hx, hxl⟩ ⟨hy, hyl⟩).trans (by gcongr; exact le_self_add)
  · exact key x hx y hy hxl hyl
  · rw [dist_comm, dist_comm x]
    exact key y hy x hx hyl hxl
  · exact (h₂.dist_le ⟨hx, hxl⟩ ⟨hy, hyl⟩).trans (by gcongr; exact le_add_self)

/-! ### The derivative of the two-term reflection -/

namespace TauCeti.HalfSpaceExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The time dilations of the two-term reflection have operator norm at most one. -/
private theorem norm_timeScale_higherReflectionNode_le (j : Fin 2) :
    ‖(timeScale (higherReflectionNode j) : (ℝ × E) →L[ℝ] ℝ × E)‖ ≤ 1 := by
  refine (norm_timeScale_le _).trans (max_le ?_ le_rfl)
  rw [higherReflectionNode_eq, abs_neg, abs_inv, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp)

/-- The moment identities of the two-term reflection for a linear map: weighting the compositions
of `A` with the two time dilations by the reflection coefficients returns `A`. This is the case
of one-multilinear maps of `sum_higherReflectionCoeff_smul_compContinuousLinearMap_timeScale`. -/
private theorem sum_higherReflectionCoeff_smul_comp_timeScale (A : (ℝ × E) →L[ℝ] F) :
    ∑ j : Fin 2, higherReflectionCoeff 2 j • A.comp (timeScale (higherReflectionNode j)) = A := by
  have h := sum_higherReflectionCoeff_smul_compContinuousLinearMap_timeScale (K := 2)
    ((continuousMultilinearCurryFin1 ℝ (ℝ × E) F).symm A) (by norm_num)
  refine ContinuousLinearMap.ext fun v => ?_
  simpa using congrArg (fun B : (ℝ × E) [×1]→L[ℝ] F => B fun _ => v) h

/-- In the closed upper half-space the derivative of the two-term reflection of `f` is the
derivative of `f` within the half-space. -/
private theorem fderiv_halfSpaceReflection_two_of_nonneg {f : ℝ × E → F}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace E)) {y : ℝ × E} (hy : 0 ≤ y.1)
    {f' : (ℝ × E) →L[ℝ] F} (hfy : HasFDerivWithinAt f f' (upperHalfSpace E) y) :
    fderiv ℝ (halfSpaceReflection 2 f) y = f' :=
  (uniqueDiffOn_upperHalfSpace y (mem_upperHalfSpace.2 hy)).eq
    (((contDiff_halfSpaceReflection (by norm_num) f hf).differentiable one_ne_zero
      y).hasFDerivAt.hasFDerivWithinAt)
    (hfy.congr (fun _ hz => halfSpaceReflection_eqOn_upperHalfSpace 2 f hz)
      (halfSpaceReflection_eqOn_upperHalfSpace 2 f (mem_upperHalfSpace.2 hy)))

/-- In the closed lower half-space the derivative of the two-term reflection of `f` is
`∑ⱼ cⱼ Df(Tⱼ y) ∘ Tⱼ`, with `Tⱼ` the time dilations and `cⱼ` the reflection coefficients. -/
private theorem fderiv_halfSpaceReflection_two_of_nonpos {f : ℝ × E → F}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace E)) {f' : ℝ × E → (ℝ × E) →L[ℝ] F} {y : ℝ × E}
    (hy : y.1 ≤ 0) (hfy : ∀ j : Fin 2, HasFDerivWithinAt f
      (f' (timeScale (higherReflectionNode j) y)) (upperHalfSpace E)
      (timeScale (higherReflectionNode j) y)) :
    fderiv ℝ (halfSpaceReflection 2 f) y = ∑ j : Fin 2, higherReflectionCoeff 2 j •
      (f' (timeScale (higherReflectionNode j) y)).comp (timeScale (higherReflectionNode j)) := by
  rcases hy.lt_or_eq with hy0 | hy0
  · -- Below the hyperplane the reflection is `∑ⱼ cⱼ f ∘ Tⱼ` near `y`, and `Tⱼ y` lies above it.
    have hd : HasFDerivAt (fun z => ∑ j : Fin 2, higherReflectionCoeff 2 j •
        f (timeScale (higherReflectionNode j) z)) (∑ j : Fin 2, higherReflectionCoeff 2 j •
          (f' (timeScale (higherReflectionNode j) y)).comp (timeScale (higherReflectionNode j)))
        y := by
      refine HasFDerivAt.fun_sum fun j _ =>
        (HasFDerivAt.comp y ((hfy j).hasFDerivAt (Filter.mem_of_superset
          (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst |>.mem_nhds ?_)
          fun z hz => mem_upperHalfSpace.2 (le_of_lt hz)))
          (ContinuousLinearMap.hasFDerivAt _)).const_smul _
      simpa using mul_pos_of_neg_of_neg (higherReflectionNode_neg j) hy0
    refine (hd.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [isOpen_lt continuous_fst (continuous_const (y := (0 : ℝ))) |>.mem_nhds hy0]
      with z hz
    exact halfSpaceReflection_of_neg 2 f hz
  · -- On the hyperplane the dilations fix `y`, and the moment identities apply.
    have hTy (j : Fin 2) : timeScale (higherReflectionNode j) y = y := by ext <;> simp [hy0]
    simp only [hTy] at hfy ⊢
    rw [sum_higherReflectionCoeff_smul_comp_timeScale]
    exact fderiv_halfSpaceReflection_two_of_nonneg hf hy0.ge (hfy 0)

/-- The time dilations of the two-term reflection map the part of a ball `B(p, r)` centred on the
hyperplane in the closed lower half-space into its part in the closed upper half-space. -/
private theorem timeScale_higherReflectionNode_mem_inter_ball {p y : ℝ × E} (hp : p.1 = 0)
    {r : ℝ} (j : Fin 2) (hy : y ∈ Metric.ball p r) (hy0 : y.1 ≤ 0) :
    timeScale (higherReflectionNode j) y ∈ upperHalfSpace E ∩ Metric.ball p r := by
  refine ⟨timeScale_higherReflectionNode_mem_upperHalfSpace j hy0, ?_⟩
  have hTp : timeScale (higherReflectionNode j) p = p := by ext <;> simp [hp]
  rw [Metric.mem_ball, dist_eq_norm, ← hTp, ← map_sub]
  exact ((timeScale (E := E) (higherReflectionNode j)).le_opNorm _).trans_lt (by
    nlinarith [norm_timeScale_higherReflectionNode_le (E := E) j, norm_nonneg (y - p),
      Metric.mem_ball.1 hy, dist_eq_norm y p])

/-- **The derivative of the two-term reflection is Hölder near the hyperplane.** Let `f` be `C¹`
on the closed upper half-space `{0 ≤ t}` of `ℝ × E`, let `p` lie on the hyperplane `t = 0`, and
suppose that on the part of the ball `B(p, r)` in the closed upper half-space `f` has derivative
`f' y` within the half-space, with `f'` `β`-Hölder there. Then the derivative of the two-term
reflection `halfSpaceReflection 2 f`, a `C¹` function on all of `ℝ × E`, is `β`-Hölder on the whole
ball `B(p, r)`. -/
theorem exists_holderOnWith_fderiv_halfSpaceReflection_two {f : ℝ × E → F}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace E)) {f' : ℝ × E → (ℝ × E) →L[ℝ] F} {p : ℝ × E}
    (hp : p.1 = 0) {r : ℝ} {C β : ℝ≥0}
    (hf' : ∀ y ∈ upperHalfSpace E ∩ Metric.ball p r,
      HasFDerivWithinAt f (f' y) (upperHalfSpace E) y)
    (hH : HolderOnWith C β f' (upperHalfSpace E ∩ Metric.ball p r)) :
    ∃ K, HolderOnWith K β (fderiv ℝ (halfSpaceReflection 2 f)) (Metric.ball p r) := by
  set T : Fin 2 → (ℝ × E) →L[ℝ] ℝ × E := fun j => timeScale (higherReflectionNode j)
  have hT := fun j {y} => timeScale_higherReflectionNode_mem_inter_ball (E := E) (y := y) hp
    (r := r) j
  -- On the lower half of the ball, the derivative is a sum of terms `cⱼ f'(Tⱼ y) ∘ Tⱼ`, each
  -- Hölder there since `Tⱼ` is `1`-Lipschitz.
  set L : Fin 2 → ((ℝ × E) →L[ℝ] F) →L[ℝ] (ℝ × E) →L[ℝ] F := fun j =>
    higherReflectionCoeff 2 j • (ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) F).flip (T j)
  have hterm (j : Fin 2) : HolderOnWith (‖L j‖₊ * (C * 1 ^ (β : ℝ))) β
      (fun y => higherReflectionCoeff 2 j • (f' (T j y)).comp (T j))
      (Metric.ball p r ∩ {y | y.1 ≤ 0}) := by
    have hlip : LipschitzOnWith 1 (T j) (Metric.ball p r ∩ {y | y.1 ≤ 0}) :=
      ((T j).lipschitzWith.weaken
        (by exact_mod_cast norm_timeScale_higherReflectionNode_le j)).lipschitzOnWith
    exact (L j).lipschitzWith.comp_holderOnWith
      (hH.comp_lipschitzOnWith hlip fun y hy => hT j hy.1 hy.2)
  have hup : HolderOnWith C β (fderiv ℝ (halfSpaceReflection 2 f))
      (upperHalfSpace E ∩ Metric.ball p r) := hH.congr fun y hy =>
    (fderiv_halfSpaceReflection_two_of_nonneg hf (mem_upperHalfSpace.1 hy.1) (hf' y hy)).symm
  refine ⟨_, HolderOnWith.of_inter_le_of_inter_ge (convex_ball p r) continuous_fst
    ((HolderOnWith.sum (s := Finset.univ) fun j _ => hterm j).congr fun y hy => ?_)
    (hup.mono fun y hy => ⟨mem_upperHalfSpace.2 hy.2, hy.1⟩)⟩
  exact (fderiv_halfSpaceReflection_two_of_nonpos hf hy.2 fun j =>
    hf' _ (hT j hy.1 hy.2)).symm

/-- **Local `C^{1,β}` extension across a hyperplane.** Let `f` be `C¹` on the part of an open set
`W` in the closed upper half-space of `ℝ × E`, with derivative `f' y` within the half-space, and let
`p ∈ W` lie on the hyperplane `t = 0`. If `f'` is `β`-Hölder on the part of a ball `B(p, r)` in the
half-space, then near `p` the function `f` agrees on the half-space with a function `g` that is
`C¹` on all of `ℝ × E` and whose derivative is `β`-Hölder on a ball around `p`. -/
theorem exists_local_contDiff_holderOnWith_extension_halfSpace [HasContDiffBump (ℝ × E)]
    {f : ℝ × E → F} {W : Set (ℝ × E)} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f (upperHalfSpace E ∩ W))
    {f' : ℝ × E → (ℝ × E) →L[ℝ] F}
    (hf' : ∀ y ∈ upperHalfSpace E ∩ W, HasFDerivWithinAt f (f' y) (upperHalfSpace E) y)
    {p : ℝ × E} (hp : p.1 = 0) (hpW : p ∈ W) {r : ℝ} (hr : 0 < r) {C β : ℝ≥0}
    (hH : HolderOnWith C β f' (upperHalfSpace E ∩ Metric.ball p r)) :
    ∃ δ > 0, ∃ g : ℝ × E → F, ContDiff ℝ 1 g ∧
      (∃ K, HolderOnWith K β (fderiv ℝ g) (Metric.ball p δ)) ∧
      EqOn g f (upperHalfSpace E ∩ Metric.ball p δ) := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hpW)
  -- Cut `f` off near `p` with a bump equal to one on `B(p, ε)`, `ε = min (δ / 4) r`.
  let b : ContDiffBump p :=
    { rIn := min (δ / 4) r
      rOut := δ / 2
      rIn_pos := lt_min (by positivity) hr
      rIn_lt_rOut := (min_le_left _ _).trans_lt (by linarith) }
  have hbW : tsupport b ⊆ W := by
    rw [b.tsupport_eq]
    exact fun z hz => hδW (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp [b]; linarith))
  set ε := min (δ / 4) r
  have hε : 0 < ε := b.rIn_pos
  have hb1 : ∀ y ∈ Metric.ball p ε, b y = 1 := fun y hy =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  set H : ℝ × E → F := fun y => b y • f y
  have hHc : ContDiffOn ℝ 1 H (upperHalfSpace E) := by
    intro y hy
    by_cases hyb : y ∈ tsupport b
    · exact b.contDiffAt.contDiffWithinAt.smul
        ((contDiffWithinAt_inter (hW.mem_nhds (hbW hyb))).mp (hf y ⟨hy, hbW hyb⟩))
    · refine ((contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hyb] with z hz
      simp only [H, hz, Pi.zero_apply, zero_smul]
  have hHf : EqOn H f (Metric.ball p ε) := fun y hy => by simp only [H, hb1 y hy, one_smul]
  have hεδ : Metric.ball p ε ⊆ W :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))).trans hδW
  -- Near `p`, `H = f`, so it has the derivative `f'` there, and the two-term reflection applies.
  obtain ⟨K, hK⟩ := exists_holderOnWith_fderiv_halfSpaceReflection_two hHc hp
    (fun y hy => (hf' y ⟨hy.1, hεδ hy.2⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hy.2) hHf)) (hHf hy.2))
    (hH.mono (inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_right _ _))))
  exact ⟨ε, hε, halfSpaceReflection 2 H, contDiff_halfSpaceReflection (by norm_num) H hHc, ⟨K, hK⟩,
    fun y hy => (halfSpaceReflection_eqOn_upperHalfSpace 2 H hy.1).trans (hHf hy.2)⟩

end TauCeti.HalfSpaceExtension
