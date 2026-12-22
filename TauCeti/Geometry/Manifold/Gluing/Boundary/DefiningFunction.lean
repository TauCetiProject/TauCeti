/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Basic
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Double
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.SmoothEmbedding
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Defining functions of a glued piece

Let `M` and `N` be smooth manifolds with boundary, glued along a diffeomorphism `e : ∂M ≃ ∂N` with
the help of smooth collars `c` of `M` and `d` of `N`. A **seam defining function**
(`TauCeti.BoundaryPushout.IsSeamDefiningFunction`) is a smooth function `ρ` on the boundaryless
manifold `M ∪_e N` which is positive on the interior of `M`, negative on the interior of `N`, and
equal to the signed depth `t` near the seam, in the coordinates `(q, t) ∈ ∂M × (-1, 1)` of the seam
collar. Then `ρ` vanishes exactly on the seam, `0` is a regular value of `ρ`, and `M` is the
regular superlevel `{ρ ≥ 0}`.

The normalization at the seam is relative to the collars, not to a metric. The sign pattern alone
does not make `0` a regular value: a function vanishing to third order on the seam can have it.

Seam defining functions exist when `M` and `N` are Hausdorff and second countable. With a smooth
cutoff `β` which is `1` near the seam and supported in the image of the seam collar, take
`ρ = β t + (1 - β) s`, where `s` is `1` on the interior of `M` and `-1` on that of `N`. The function
`ρ` is the signed depth where `β = 1`; when `∂M` is compact this can be arranged on
`∂M × [-r, r]`, for any `r < 1`.

A seam defining function exhibits `M` as a regular domain in a manifold without boundary. This
applies to the double of `M`, the case `N = M`, where `ρ` is positive on one copy of the interior
of `M` and negative on the other.

## Main definitions

* `TauCeti.BoundaryPushout.IsSeamDefiningFunction`: seam defining functions.
* `TauCeti.BoundaryPushout.IsSeamDefiningFunction.sublevelDiffeomorph`: the inclusion of `M`, as a
  diffeomorphism onto the regular sublevel `{-ρ ≤ 0}`.

## Main results

* `TauCeti.BoundaryPushout.IsSeamDefiningFunction.pos_iff`, `nonneg_iff`, `eq_zero_iff` and
  `neg_iff`: the signs of a seam defining function.
* `TauCeti.BoundaryPushout.IsSeamDefiningFunction.isRegularValue`: `0` is a regular value.
* `TauCeti.BoundaryPushout.IsSeamDefiningFunction.isBoundaryDefiningFunctionOn`: restricted to
  `M`, a seam defining function is a boundary defining function.
* `TauCeti.BoundaryPushout.exists_isSeamDefiningFunction`,
  `TauCeti.BoundaryPushout.exists_isSeamDefiningFunction_of_compactSpace`: existence.
* `TauCeti.SmoothCollar.exists_isSeamDefiningFunction_double`: the defining function on the double.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.8 and Exercise 3.1.9.
* J. M. Lee, *Introduction to Smooth Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.25
  (collars).
-/

public noncomputable section

open CategoryTheory Limits Function Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

namespace BoundaryPushout

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  (c : SmoothCollar n ∞ M) (d : SmoothCollar n ∞ N)
  (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N))

/-- A **seam defining function** on `M ∪_e N`: a smooth function that is positive on the interior
of `M`, negative on the interior of `N`, and equal to the signed depth near the seam, in the
coordinates of the seam collar. -/
structure IsSeamDefiningFunction (ρ : BoundaryPushout e.toHomeomorph → ℝ) : Prop where
  /-- A seam defining function is smooth. -/
  contMDiff : letI := chartedSpace c d e; ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ ρ
  /-- A seam defining function is positive on the interior of `M`. -/
  pos_inl : ∀ x ∈ (𝓡∂ (n + 1)).interior M, 0 < ρ (pushout.inl (seamInl M) (seamInr _) x)
  /-- A seam defining function is negative on the interior of `N`. -/
  neg_inr : ∀ y ∈ (𝓡∂ (n + 1)).interior N, ρ (pushout.inr (seamInl M) (seamInr _) y) < 0
  /-- Near the seam, a seam defining function is the signed depth. -/
  eventually_seamCollar : ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth, (p.2 : ℝ) = 0 →
    ∀ᶠ q in 𝓝 p, ρ (seamCollar c d e q) = q.2

/-- The signed depth `0`, of the points of the seam. -/
private def depthZero : signedDepth := ⟨0, mem_signedDepth.2 ⟨by norm_num, by norm_num⟩⟩

/-- At depth zero the seam collar is the inclusion of the seam. -/
private theorem seamCollar_depthZero (x : (𝓡∂ (n + 1)).boundary M) :
    seamCollar c d e (x, depthZero) =
      pushout.inl (seamInl M) (seamInr e.toHomeomorph) (x : M) := by
  have h : depthPos depthZero = normalIioOpensZero one_pos :=
    Subtype.ext (by rw [coe_depthPos, coe_normalIioOpensZero]; exact normalRay_zero)
  rw [seamCollar_eq_inl_depthPos c d e (p := (x, depthZero)) le_rfl, h, c.apply_zero]

namespace IsSeamDefiningFunction

variable {c d e} {ρ : BoundaryPushout e.toHomeomorph → ℝ} (hρ : IsSeamDefiningFunction c d e ρ)
include hρ

/-- A seam defining function vanishes on the seam, the boundary of `M`. -/
theorem apply_inl_eq_zero {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    ρ (pushout.inl (seamInl M) (seamInr _) x) = 0 := by
  have h := (hρ.eventually_seamCollar (⟨x, hx⟩, depthZero) rfl).self_of_nhds
  rwa [seamCollar_depthZero] at h

/-- A seam defining function vanishes on the seam, the boundary of `N`. -/
theorem apply_inr_eq_zero {y : N} (hy : y ∈ (𝓡∂ (n + 1)).boundary N) :
    ρ (pushout.inr (seamInl M) (seamInr _) y) = 0 := by
  have h := inl_boundary_eq_inr e.toHomeomorph (e.symm ⟨y, hy⟩)
  rw [Diffeomorph.coe_toHomeomorph, Diffeomorph.apply_symm_apply] at h
  rw [← h]
  exact hρ.apply_inl_eq_zero (Subtype.property _)

/-- A seam defining function is positive exactly at the points of the interior of `M`. -/
theorem pos_iff {z : BoundaryPushout e.toHomeomorph} :
    0 < ρ z ↔ z ∈ pushout.inl (seamInl M) (seamInr _) '' (𝓡∂ (n + 1)).interior M := by
  refine ⟨fun h ↦ ?_, by rintro ⟨x, hx, rfl⟩; exact hρ.pos_inl x hx⟩
  rw [image_inl_interior]
  rintro ⟨y, rfl⟩
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint y with hy | hy
  · exact (hρ.neg_inr y hy).not_gt h
  · exact h.ne' (hρ.apply_inr_eq_zero hy)

/-- A seam defining function is negative exactly at the points of the interior of `N`. -/
theorem neg_iff {z : BoundaryPushout e.toHomeomorph} :
    ρ z < 0 ↔ z ∈ pushout.inr (seamInl M) (seamInr _) '' (𝓡∂ (n + 1)).interior N := by
  refine ⟨fun h ↦ ?_, by rintro ⟨y, hy, rfl⟩; exact hρ.neg_inr y hy⟩
  rw [image_inr_interior]
  rintro ⟨x, rfl⟩
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · exact (hρ.pos_inl x hx).not_gt h
  · exact h.ne (hρ.apply_inl_eq_zero hx)

/-- A seam defining function is nonnegative exactly on `M`. -/
theorem nonneg_iff {z : BoundaryPushout e.toHomeomorph} :
    0 ≤ ρ z ↔ z ∈ range (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) := by
  rw [← not_lt, hρ.neg_iff, image_inr_interior, notMem_compl_iff]

/-- A seam defining function vanishes exactly on the seam. -/
theorem eq_zero_iff {z : BoundaryPushout e.toHomeomorph} :
    ρ z = 0 ↔ z ∈ pushout.inl (seamInl M) (seamInr _) '' (𝓡∂ (n + 1)).boundary M := by
  refine ⟨fun h ↦ ?_, by rintro ⟨x, hx, rfl⟩; exact hρ.apply_inl_eq_zero hx⟩
  obtain ⟨x, rfl⟩ := hρ.nonneg_iff.1 h.ge
  refine ⟨x, ?_, rfl⟩
  rw [← (𝓡∂ (n + 1)).compl_interior]
  exact fun hx ↦ (hρ.pos_inl x hx).ne' h

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ N]

/-- **Zero is a regular value of a seam defining function**: in the coordinates of the seam collar,
the function is the signed depth. -/
theorem isRegularValue :
    letI := chartedSpace c d e
    IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) ρ 0 := by
  let := chartedSpace c d e
  rw [isRegularValue_iff]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hρ.eq_zero_iff.1 hz
  rw [← seamCollar_depthZero c d e ⟨x, hx⟩]
  refine ((isLocalDiffeomorph_seamCollar c d e (⟨x, hx⟩, depthZero)).isRegularPoint_comp_iff
    (by simp)).1 ?_
  -- The composite with the seam collar is, near the seam, the projection to the depth.
  have h : IsRegularPoint ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ)
      ((Subtype.val : signedDepth → ℝ) ∘ Prod.snd)
      ((⟨x, hx⟩, depthZero) : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :=
    IsRegularPoint.comp (isRegularPoint_subtype_val _) (isRegularPoint_snd _)
  exact h.congr_of_eventuallyEq (hρ.eventually_seamCollar (⟨x, hx⟩, depthZero) rfl)

/-- **A seam defining function restricts to a boundary defining function of `M`.** -/
theorem isBoundaryDefiningFunctionOn :
    IsBoundaryDefiningFunctionOn n (ρ ∘ pushout.inl (seamInl M) (seamInr _)) univ := by
  let := chartedSpace c d e
  have hj := contMDiff_inl c d e
  refine ⟨isOpen_univ, (hρ.contMDiff.comp hj).contMDiffOn, fun x _ ↦ hρ.pos_inl x,
    fun x _ ↦ hρ.apply_inl_eq_zero, fun x _ hx h0 ↦ ?_⟩
  exact isRegularPoint_iff_mvfderiv_ne_zero.1
    (hρ.isRegularValue.isRegularPoint (hρ.apply_inl_eq_zero hx))
    ((mvfderiv_comp_eq_zero_iff_of_isInvertible (hρ.contMDiff.mdifferentiableAt (by simp))
      (isInvertible_mfderiv_inl c d e (by simp) x)).1 h0)

/-- Zero is a regular value of the opposite of a seam defining function. -/
theorem isRegularValue_neg :
    letI := chartedSpace c d e
    IsRegularValue (𝓡 (n + 1)) 𝓘(ℝ) (-ρ) 0 := by
  let := chartedSpace c d e
  simpa using hρ.isRegularValue

/-- **`M` is the regular superlevel `{ρ ≥ 0}` of a seam defining function.** The inclusion of `M`
into `M ∪_e N` is a diffeomorphism from `M`, with its own atlas, onto `{ρ ≥ 0}`, written as the
sublevel `{-ρ ≤ 0}`, with the atlas `TauCeti.scalarRegularSublevelChartedSpace` of a sublevel at a
regular value. -/
def sublevelDiffeomorph :
    letI := chartedSpace c d e
    haveI := isManifold c d e
    letI := scalarRegularSublevelChartedSpace (hρ.contMDiff.neg.of_le (by simp))
      hρ.isRegularValue_neg finrank_euclideanSpace_fin
    M ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ {z | -ρ z ≤ 0} :=
  letI := chartedSpace c d e
  haveI := isManifold c d e
  (isSmoothEmbedding_inl c d e (by simp)).scalarRegularSublevelDiffeomorph
    (Set.ext fun _ ↦ by rw [← hρ.nonneg_iff]; exact neg_nonpos.symm)
    hρ.isRegularValue_neg finrank_euclideanSpace_fin (by simp) hρ.contMDiff.neg

/-- The diffeomorphism from `M` onto the superlevel is the inclusion of `M` on points. -/
@[simp]
theorem coe_sublevelDiffeomorph_apply (x : M) :
    letI := chartedSpace c d e
    haveI := isManifold c d e
    letI := scalarRegularSublevelChartedSpace (hρ.contMDiff.neg.of_le (by simp))
      hρ.isRegularValue_neg finrank_euclideanSpace_fin
    (hρ.sublevelDiffeomorph x : BoundaryPushout e.toHomeomorph) =
      pushout.inl (seamInl M) (seamInr _) x := by
  let := chartedSpace c d e
  have := isManifold c d e
  exact (isSmoothEmbedding_inl c d e (by simp)).coe_scalarRegularSublevelDiffeomorph_apply ..

end IsSeamDefiningFunction

/-! ### Existence -/

section Existence

/-- When `M` has no boundary and `N` is empty, the constant `1` is a seam defining function. -/
theorem isSeamDefiningFunction_one [IsEmpty N] : IsSeamDefiningFunction c d e fun _ ↦ 1 where
  contMDiff := by
    let := chartedSpace c d e
    exact contMDiff_const
  pos_inl _ _ := one_pos
  neg_inr y := isEmptyElim y
  eventually_seamCollar p := isEmptyElim (e p.1 : N)

/-- The sign function of `M ∪_e N` off the seam: `1` on `M` and `-1` on the interior of `N`. -/
private def side (z : BoundaryPushout e.toHomeomorph) : ℝ :=
  open Classical in
  if z ∈ range (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) then 1 else -1

private theorem side_inl (x : M) : side e (pushout.inl (seamInl M) (seamInr _) x) = 1 :=
  ite_eq_left (mem_range_self x)

private theorem side_inr {y : N} (hy : y ∈ (𝓡∂ (n + 1)).interior N) :
    side e (pushout.inr (seamInl M) (seamInr _) y) = -1 :=
  ite_eq_right ((image_inr_interior e.toHomeomorph).le (mem_image_of_mem _ hy))

/-- The sign function is locally constant off the seam. -/
private theorem contMDiffAt_side {z : BoundaryPushout e.toHomeomorph}
    (hz : z ∉ pushout.inl (seamInl M) (seamInr _) '' (𝓡∂ (n + 1)).boundary M) :
    letI := chartedSpace c d e
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ) ∞ (side e) z := by
  let := chartedSpace c d e
  rw [image_eq_range] at hz
  rcases (compl_seam_eq_union_interiors e.toHomeomorph).le hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpenEmbedding_inl_interior e.toHomeomorph).isOpen_range.mem_nhds
      ⟨⟨x, hx⟩, rfl⟩]
    rintro _ ⟨x', rfl⟩
    exact side_inl e x'
  · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpenEmbedding_inr_interior e.toHomeomorph).isOpen_range.mem_nhds
      ⟨⟨y, hy⟩, rfl⟩]
    rintro _ ⟨y', rfl⟩
    exact side_inr e y'.property

/-- The signed depth of the points of the seam collar, extended by `0`. -/
private def blendDepth : BoundaryPushout e.toHomeomorph → ℝ :=
  Function.extend (seamCollar c d e) (fun p ↦ (p.2 : ℝ)) 0

private theorem blendDepth_seamCollar (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :
    blendDepth c d e (seamCollar c d e p) = p.2 :=
  (isOpenEmbedding_seamCollar c d e).injective.extend_apply _ _ p

/-- The signed depth and the sign function, blended by a smooth cutoff `β` which is `1` near the
seam and `0` near the complement of the seam collar, form a smooth function. -/
private theorem contMDiff_blend [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ N]
    {β : BoundaryPushout e.toHomeomorph → ℝ}
    (hβ : letI := chartedSpace c d e; ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ β)
    (hβ0 : ∀ᶠ z in 𝓝ˢ (range (seamCollar c d e))ᶜ, β z = 0)
    (hβ1 : ∀ z ∈ pushout.inl (seamInl M) (seamInr e.toHomeomorph) '' (𝓡∂ (n + 1)).boundary M,
      ∀ᶠ w in 𝓝 z, β w = 1) :
    letI := chartedSpace c d e
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) ∞ fun z ↦ β z * blendDepth c d e z + (1 - β z) * side e z := by
  let := chartedSpace c d e
  refine ContMDiff.add (fun z ↦ ?_) (fun z ↦ ?_)
  · by_cases hz : z ∈ range (seamCollar c d e)
    · obtain ⟨p, rfl⟩ := hz
      refine hβ.contMDiffAt.mul ?_
      refine ((isLocalDiffeomorph_seamCollar c d e p).contMDiffAt_comp_iff le_rfl).1 ?_
      exact (contMDiff_subtypeVal.comp contMDiff_snd).congr (blendDepth_seamCollar c d e) |>.contMDiffAt
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hβ0.filter_mono (nhds_le_nhdsSet hz)] with w hw
      simp [hw]
  · by_cases hz : z ∈ pushout.inl (seamInl M) (seamInr e.toHomeomorph) ''
        (𝓡∂ (n + 1)).boundary M
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hβ1 z hz] with w hw
      simp [hw]
    · exact (contMDiffAt_const.sub hβ.contMDiffAt).mul (contMDiffAt_side c d e hz)

/-- A convex combination `b t + (1 - b)` is positive if `t` is, or if `b = 0`. -/
private theorem cutoff_pos {b t : ℝ} (hb : b ∈ Icc 0 1) (h : b = 0 ∨ 0 < t) :
    0 < b * t + (1 - b) := by
  rcases h with rfl | ht
  · simp
  rcases hb.1.eq_or_lt with rfl | h0
  · simp
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 ht) (sub_nonneg.2 hb.2)

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ N]
  [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]

/-- **Existence of seam defining functions.** Let `M` and `N` be Hausdorff second-countable smooth
manifolds with boundary, glued along a diffeomorphism of their boundaries, and let `K` be a closed
subset of `M ∪_e N` contained in the image of the seam collar. There is a seam defining function
which is the signed depth near `K`. -/
theorem exists_isSeamDefiningFunction {K : Set (BoundaryPushout e.toHomeomorph)}
    (hK : IsClosed K) (hKc : K ⊆ range (seamCollar c d e)) :
    ∃ ρ, IsSeamDefiningFunction c d e ρ ∧
      ∀ p, seamCollar c d e p ∈ K → ∀ᶠ q in 𝓝 p, ρ (seamCollar c d e q) = q.2 := by
  let := chartedSpace c d e
  have := isManifold c d e
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡 (n + 1))
    (M := BoundaryPushout e.toHomeomorph)
  set ψ := seamCollar c d e
  have hψ : IsOpenEmbedding ψ := isOpenEmbedding_seamCollar c d e
  set S := pushout.inl (seamInl M) (seamInr e.toHomeomorph) '' (𝓡∂ (n + 1)).boundary M
  have hS : IsClosed S := (isClosedEmbedding_inl e.toHomeomorph).isClosedMap _
    ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M)
  have hSψ : S ⊆ range ψ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, depthZero), seamCollar_depthZero c d e ⟨x, hx⟩⟩
  -- The cutoff `β` is `1` near `K` and the seam, and `0` near the complement of the seam collar.
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 (n + 1)) (n := ⊤)
    hψ.isOpen_range.isClosed_compl (hK.union hS)
    (disjoint_compl_left_iff_subset.2 (union_subset hKc hSψ))
  set D := blendDepth c d e
  have hDψ (p) : D (ψ p) = p.2 := blendDepth_seamCollar c d e p
  let ρ : BoundaryPushout e.toHomeomorph → ℝ := fun z ↦ β z * D z + (1 - β z) * side e z
  have hnear (p) (hp : ψ p ∈ K ∪ S) : ∀ᶠ q in 𝓝 p, ρ (ψ q) = q.2 := by
    filter_upwards [hψ.continuous.continuousAt.eventually
      (hβ1.filter_mono (nhds_le_nhdsSet hp))] with q hq
    simp [ρ, hq, hDψ]
  refine ⟨ρ, ⟨?_, fun x hx ↦ ?_, fun y hy ↦ ?_, fun p hp ↦ hnear p (.inr ?_)⟩,
    fun p hp ↦ hnear p (.inl hp)⟩
  · exact contMDiff_blend c d e β.contMDiff hβ0 fun z hz ↦
      hβ1.filter_mono (nhds_le_nhdsSet (Or.inr hz))
  · refine (cutoff_pos (hβ (pushout.inl (seamInl M) (seamInr _) x))
      (t := D (pushout.inl (seamInl M) (seamInr _) x)) ?_).trans_eq (by
        simp only [ρ]; rw [side_inl e x, mul_one])
    by_cases hz : pushout.inl (seamInl M) (seamInr _) x ∈ range ψ
    · obtain ⟨p, hp⟩ := hz
      exact .inr (by rw [← hp, hDψ]; exact pos_of_seamCollar_eq_inl c d e (x := ⟨x, hx⟩) hp)
    · exact .inl (hβ0.self_of_nhdsSet _ hz)
  · refine neg_pos.1 ((cutoff_pos (hβ (pushout.inr (seamInl M) (seamInr _) y))
      (t := -D (pushout.inr (seamInl M) (seamInr _) y)) ?_).trans_eq
        (by simp only [ρ, side_inr e hy]; ring))
    by_cases hz : pushout.inr (seamInl M) (seamInr _) y ∈ range ψ
    · obtain ⟨p, hp⟩ := hz
      exact .inr (by
        rw [← hp, hDψ, neg_pos]; exact neg_of_seamCollar_eq_inr c d e (y := ⟨y, hy⟩) hp)
    · exact .inl (hβ0.self_of_nhdsSet _ hz)
  · obtain ⟨x, t⟩ := p
    obtain rfl : t = depthZero := Subtype.ext hp
    exact ⟨x, x.property, (seamCollar_depthZero c d e x).symm⟩

/-- **Existence of seam defining functions, for a compact seam.** If `∂M` is compact, then for every
`r < 1` there is a seam defining function which is the signed depth on `∂M × [-r, r]`. -/
theorem exists_isSeamDefiningFunction_of_compactSpace [CompactSpace ((𝓡∂ (n + 1)).boundary M)]
    {r : ℝ} (hr : r < 1) :
    ∃ ρ, IsSeamDefiningFunction c d e ρ ∧
      ∀ p, |(p.2 : ℝ)| ≤ r → ρ (seamCollar c d e p) = p.2 := by
  have hK : IsCompact (univ ×ˢ (Subtype.val ⁻¹' Icc (-r) r) :
      Set (↥((𝓡∂ (n + 1)).boundary M) × signedDepth)) := by
    refine isCompact_univ.prod ((IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 isCompact_Icc)
    rw [Subtype.range_coe]
    exact fun t ht ↦ mem_signedDepth.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ρ, hρ, h⟩ := exists_isSeamDefiningFunction c d e
    (hK.image (isOpenEmbedding_seamCollar c d e).continuous).isClosed (image_subset_range _ _)
  exact ⟨ρ, hρ, fun p hp ↦ (h p (mem_image_of_mem _ ⟨mem_univ _, abs_le.1 hp⟩)).self_of_nhds⟩

end Existence

end BoundaryPushout

/-! ### The double -/

namespace SmoothCollar

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace ((𝓡∂ (n + 1)).boundary M)] (c : SmoothCollar n ∞ M)

/-- **The defining function on the double.** Let `M` be a Hausdorff second-countable smooth
manifold with compact boundary, for instance a compact Hausdorff one, and `r < 1`. There is a seam
defining function on the double `D(M)`: a smooth function with regular value `0` which is positive
on the interior of the first copy of `M`, zero on the seam and negative on the interior of the
second copy. At the point `c (q, t)` of the collar, with `t ≤ r`, it takes the value `t` on the
first copy and `-t` on the second. -/
theorem exists_isSeamDefiningFunction_double {r : ℝ} (hr : r < 1) :
    ∃ ρ : BoundaryDouble n M → ℝ,
      BoundaryPushout.IsSeamDefiningFunction c c (Diffeomorph.refl (𝓡 n) _ ∞) ρ ∧
      ∀ p, (p.2 : EuclideanHalfSpace 1).val 0 ≤ r →
        ρ (.inl (c p)) = (p.2 : EuclideanHalfSpace 1).val 0 ∧
          ρ (.inr (c p)) = -(p.2 : EuclideanHalfSpace 1).val 0 := by
  obtain ⟨ρ, hρ, h⟩ := BoundaryPushout.exists_isSeamDefiningFunction_of_compactSpace c c
    (Diffeomorph.refl (𝓡 n) _ ∞) hr
  refine ⟨ρ, hρ, fun ⟨q, t⟩ ht ↦ ?_⟩
  have h0 : 0 ≤ (t : EuclideanHalfSpace 1).val 0 := (t : EuclideanHalfSpace 1).property
  have h1 : (t : EuclideanHalfSpace 1).val 0 < 1 := mem_normalIioOpens.1 t.property
  let s : BoundaryPushout.signedDepth :=
    ⟨(t : EuclideanHalfSpace 1).val 0, BoundaryPushout.mem_signedDepth.2 ⟨by linarith, h1⟩⟩
  let s' : BoundaryPushout.signedDepth := ⟨-(s : ℝ), BoundaryPushout.neg_mem_signedDepth s⟩
  have hs : BoundaryPushout.depthPos s = t := Subtype.ext <| by
    rw [BoundaryPushout.coe_depthPos]
    exact normalRay_normalCoord _
  have hs' : BoundaryPushout.depthNeg s' = t := Subtype.ext <| by
    rw [BoundaryPushout.coe_depthNeg, neg_neg]
    exact normalRay_normalCoord _
  rw [BoundaryDouble.inl_eq_pushout_inl, BoundaryDouble.inr_eq_pushout_inr]
  constructor
  · have hq := h (q, s) (by rwa [abs_of_nonneg h0])
    rwa [BoundaryPushout.seamCollar_eq_inl_depthPos c c _ (p := (q, s)) h0, hs] at hq
  · have hq := h (q, s') (by rwa [abs_neg, abs_of_nonneg h0])
    rwa [BoundaryPushout.seamCollar_eq_inr_depthNeg c c _ (p := (q, s')) (neg_nonpos.2 h0),
      hs'] at hq

end SmoothCollar

end TauCeti
