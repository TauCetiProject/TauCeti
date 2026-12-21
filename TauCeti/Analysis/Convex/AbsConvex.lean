/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.RCLike.Basic

/-!
# Images and dilates of absolutely convex sets

Linear maps send absolutely convex hulls into absolutely convex hulls of images; continuous
linear maps have the same property for closed absolutely convex hulls.

A translate of a local containment between convex sets gives a containment at zero after
shrinking the neighbourhood and dilating the balanced convex set.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- A dilate of a balanced convex set `A` contains `K ∩ W₁` when `K` is convex, `φ₀ ∈ K`,
`K ∩ (φ₀ +ᵥ W) ⊆ A`, and the balanced set `W₁` satisfies `W₁ + W₁ ⊆ W` and
contains `(t : 𝕜) • (-φ₀)` for some `0 < t ≤ 1`. -/
theorem subset_smul_of_inter_vadd_subset {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {K A W W₁ : Set (E)} {φ₀ : E}
    (hKc : Convex ℝ K) (hφ₀ : φ₀ ∈ K)
    (hAb : Balanced 𝕜 A) (hAc : Convex ℝ A) (hW₁b : Balanced 𝕜 W₁) (hW₁add : W₁ + W₁ ⊆ W)
    (hsub : K ∩ (φ₀ +ᵥ W) ⊆ A) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htφ₀ : (t : 𝕜) • (-φ₀) ∈ W₁) :
    K ∩ W₁ ⊆ ((2 / t : ℝ) : 𝕜) • A := by
  have hsmul (c : ℝ) (x : E) : c • x = (c : 𝕜) • x :=
    (algebraMap_smul 𝕜 c x).symm
  have h0W₁ : (0 : E) ∈ W₁ := by
    simpa using hW₁b.smul_mem (a := 0) (by simp) htφ₀
  have hφ₀A : φ₀ ∈ A := hsub ⟨hφ₀, ⟨0, hW₁add ⟨0, h0W₁, 0, h0W₁, add_zero 0⟩, by simp⟩⟩
  intro φ ⟨hφK, hφW₁⟩
  have hKmem : (1 - t) • φ₀ + t • φ ∈ K := hKc hφ₀ hφK (by linarith) ht0.le (by linarith)
  have hWmem : (t : 𝕜) • φ + (t : 𝕜) • (-φ₀) ∈ W := by
    refine hW₁add ⟨(t : 𝕜) • φ, hW₁b.smul_mem ?_ hφW₁, (t : 𝕜) • (-φ₀), htφ₀, rfl⟩
    simpa only [RCLike.norm_ofReal, abs_of_pos ht0] using ht1
  have hAmem : (1 - t) • φ₀ + t • φ ∈ A := by
    refine hsub ⟨hKmem, ⟨(t : 𝕜) • φ + (t : 𝕜) • (-φ₀), hWmem, ?_⟩⟩
    simp only [vadd_eq_add, ← hsmul, smul_neg]
    module
  have hnegA : (-(1 - t) : 𝕜) • φ₀ ∈ A := by
    refine hAb.smul_mem ?_ hφ₀A
    rw [norm_neg, ← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal,
      abs_of_nonneg (by linarith)]
    linarith
  have hnegA' : (-(1 - t) : ℝ) • φ₀ ∈ A := by
    simpa only [hsmul, RCLike.ofReal_neg, RCLike.ofReal_sub,
      RCLike.ofReal_one] using hnegA
  have hmid : (t / 2 : ℝ) • φ ∈ A := by
    have hconv := hAc hAmem hnegA' (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)
    convert hconv using 1
    simp only [smul_add, smul_smul]
    module
  refine ⟨(t / 2 : ℝ) • φ, hmid, ?_⟩
  dsimp only
  rw [← hsmul, smul_smul, show (2 / t) * (t / 2) = 1 by field_simp,
    one_smul]

end TauCeti

namespace LinearMap

/-- A linear map sends the absolutely convex hull of a set into the absolutely convex hull
of its image. -/
theorem image_absConvexHull_subset {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    (f : E →ₗ[𝕜] F) (s : Set E) :
    f '' absConvexHull 𝕜 s ⊆ absConvexHull 𝕜 (f '' s) := by
  rw [Set.image_subset_iff]
  exact absConvexHull_min (fun x hx ↦ subset_absConvexHull ⟨x, hx, rfl⟩)
    ⟨balanced_absConvexHull.mulActionHom_preimage f.toMulActionHom,
      convex_absConvexHull.linear_preimage f⟩

end LinearMap

namespace ContinuousLinearMap

/-- A continuous linear map sends the closed absolutely convex hull of a set into the
closed absolutely convex hull of its image. -/
theorem image_closedAbsConvexHull_subset {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] (f : E →L[𝕜] F) (s : Set E) :
    f '' closedAbsConvexHull 𝕜 s ⊆ closedAbsConvexHull 𝕜 (f '' s) := by
  rw [Set.image_subset_iff]
  exact closedAbsConvexHull_min (fun x hx ↦ subset_closedAbsConvexHull ⟨x, hx, rfl⟩)
    ⟨absConvex_convexClosedHull.1.mulActionHom_preimage f.toLinearMap.toMulActionHom,
      absConvex_convexClosedHull.2.linear_preimage f.toLinearMap⟩
    (isClosed_closedAbsConvexHull.preimage f.continuous)

end ContinuousLinearMap
