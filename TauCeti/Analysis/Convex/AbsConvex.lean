/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.RCLike.Basic

/-!
# Dilates of absolutely convex sets

Dilates of an absolutely convex set add up: if `x` and `y` lie in the dilates by `c` and `d`, then
`x + y` lies in the dilate by `‖c‖ + ‖d‖` (`AbsConvex.add_mem_smul`).

A translate of a local containment between convex sets gives a containment at zero after
shrinking the neighbourhood and dilating the balanced convex set
(`TauCeti.subset_smul_of_inter_vadd_subset`).
-/

public section

open scoped Pointwise

open scoped ComplexOrder in
/-- If `x` and `y` lie in the dilates of an absolutely convex set by `c` and `d`, then `x + y` lies
in its dilate by `‖c‖ + ‖d‖`. -/
theorem AbsConvex.add_mem_smul {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] {s : Set E}
    (hs : AbsConvex 𝕜 s) {c d : 𝕜} {x y : E} (hx : x ∈ c • s) (hy : y ∈ d • s) :
    x + y ∈ ((‖c‖ + ‖d‖ : ℝ) : 𝕜) • s := by
  let : Module ℝ E := .restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  -- As `s` is balanced, only the norms of the scalars matter, so real dilates suffice.
  have hreal (r : ℝ) : (r : 𝕜) • s = r • s := Set.image_congr fun z _ ↦ algebraMap_smul 𝕜 r z
  rw [hs.1.smul_congr (b := ((‖c‖ : ℝ) : 𝕜)) (by simp), hreal] at hx
  rw [hs.1.smul_congr (b := ((‖d‖ : ℝ) : 𝕜)) (by simp), hreal] at hy
  rw [hreal, (hs.2.lift ℝ).add_smul (norm_nonneg c) (norm_nonneg d)]
  exact Set.add_mem_add hx hy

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
