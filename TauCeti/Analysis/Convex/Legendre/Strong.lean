/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, PDEAtlas Team
-/
module

public import TauCeti.Analysis.Convex.Legendre.Basic
public import TauCeti.Analysis.Convex.Superlinear
public import TauCeti.Analysis.Convex.Subdifferential.Strong
import TauCeti.Analysis.Convex.Cocoercive
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.Young

/-!
# Semiconcavity of the Legendre transform and finite-dimensional gradient estimates

Let `H` be a real-valued `θ`-strongly convex function on a real inner product space, with `θ > 0`.
Its Fenchel conjugate is either finite everywhere or identically `⊤`. In both cases its real
Legendre transform is semiconcave with constant `θ⁻¹` (in the second case the transform is zero).
`StrongConvexOn.strongConcaveOn_legendreTransformToReal` gives the estimate used in Lemma 4
for the Hopf–Lax formula.

In finite dimensions, `H` is continuous and superlinear. Its real Legendre transform has
`θ⁻¹`-Lipschitz gradient and lies below its tangent paraboloids of curvature `θ⁻¹`; its midpoint
gap is at most `‖q₁ - q₂‖² / (8θ)`. No differentiability of `H` is required.

See L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.3, proof of Lemma 4.
The gradient estimates use the inverse-subgradient characterization in
`TauCeti.Analysis.Convex.Superlinear` and the descent lemma in
`TauCeti.Analysis.Convex.Cocoercive`. These gradient estimates do not rely on an external
formalization.

The bound on second differences of the Legendre transform is ported, with its authors'
agreement, from PDEAtlas (https://github.com/lean-dojo/PDEAtlas, Apache-2.0, commit 69b65dd,
`PDE/Hyperbolic/HamiltonJacobi/HopfLax/Semiconcavity/Hamiltonian.lean`), where it is proved at
midpoints for superlinear `H`. Here it is proved for every convex combination, which is strong
concavity, with no hypothesis of superlinearity or finiteness.
-/

public section

noncomputable section

open Set Filter
open scoped InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : E → ℝ} {θ : ℝ}

/-- If the conjugate of a `θ`-strongly convex real function with `θ > 0` is finite at one point,
it is finite everywhere. -/
theorem _root_.StrongConvexOn.fenchelConjugate_coe_ne_top_of_ne_top
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) {q₀ : E}
    (h₀ : fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q₀ ≠ ⊤) (q : E) :
    fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤ := by
  -- Midpoint strong convexity upgrades the affine minorant at q₀ to a quadratic minorant.
  refine fenchelConjugate_coe_ne_top_of_quadratic_minorant (half_pos hθ) (innerSL ℝ q₀)
    (-2 * legendreTransformToReal H q₀ - H 0) (fun p ↦ ?_) q
  have h := hH.2 (mem_univ p) (mem_univ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hy := inner_le_add_legendreTransformToReal h₀ ((1 / 2 : ℝ) • p)
  simp only [smul_zero, add_zero, sub_zero, smul_eq_mul] at h
  rw [real_inner_smul_left] at hy
  rw [innerSL_apply_apply, real_inner_comm]
  linarith

/-- **The Legendre transform of a strongly convex function is semiconcave.** If `H` is
`θ`-strongly convex, `θ > 0`, then its real Legendre transform is semiconcave with constant `θ⁻¹`.
The conjugate is finite everywhere or nowhere, and in the second case the real Legendre transform
vanishes. -/
theorem _root_.StrongConvexOn.strongConcaveOn_legendreTransformToReal
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) :
    StrongConcaveOn univ (-θ⁻¹) (legendreTransformToReal H) := by
  by_cases hfin : ∀ q, fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q ≠ ⊤
  swap
  · obtain ⟨q₀, h₀⟩ := not_forall.1 hfin
    have h0 (q : E) : legendreTransformToReal H q = 0 := by
      rw [legendreTransformToReal_apply,
        not_ne_iff.1 fun hq ↦ h₀ (hH.fenchelConjugate_coe_ne_top_of_ne_top hθ hq q₀),
        EReal.toReal_top]
    rw [funext h0]
    exact convex_univ.strongConcaveOn_zero (neg_nonpos.2 (inv_nonneg.2 hθ.le))
  have happrox (q : E) (ε : ℝ) (hε : 0 < ε) :
      ∃ p, legendreTransformToReal H q - ε < ⟪p, q⟫_ℝ - H p := by
    by_contra! h
    linarith [(legendreTransformToReal_le_iff (hfin q)).2 h]
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨p₁, hp₁⟩ := happrox q₁ ε hε
  obtain ⟨p₂, hp₂⟩ := happrox q₂ ε hε
  have hconv := hH.2 (mem_univ p₁) (mem_univ p₂) ha hb hab
  have hFY := inner_le_add_legendreTransformToReal (hfin (a • q₁ + b • q₂)) (a • p₁ + b • p₂)
  -- The pairing of two convex combinations, expanded around the pairings of their endpoints.
  have hid : ⟪a • p₁ + b • p₂, a • q₁ + b • q₂⟫_ℝ =
      a * ⟪p₁, q₁⟫_ℝ + b * ⟪p₂, q₂⟫_ℝ - a * b * ⟪p₁ - p₂, q₁ - q₂⟫_ℝ := by
    obtain rfl : b = 1 - a := by linarith
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hy : ⟪p₁ - p₂, q₁ - q₂⟫_ℝ - θ / 2 * ‖p₁ - p₂‖ ^ 2 ≤ θ⁻¹ / 2 * ‖q₁ - q₂‖ ^ 2 := by
    have h := two_mul_re_inner_le_add_mul_norm_sq (𝕜 := ℝ) (p₁ - p₂) (q₁ - q₂) hθ
    rw [RCLike.re_to_real] at h
    linarith
  have hε' : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at hconv ⊢
  linarith [mul_le_mul_of_nonneg_left hp₁.le ha, mul_le_mul_of_nonneg_left hp₂.le hb,
    mul_le_mul_of_nonneg_left hy (mul_nonneg ha hb)]

variable [FiniteDimensional ℝ E]

/-- The gradient of the real Legendre transform of a strongly convex Hamiltonian with positive
modulus `θ` is `1 / θ`-Lipschitz, even when the Hamiltonian is not differentiable. -/
theorem _root_.StrongConvexOn.lipschitzWith_gradient_legendreTransformToReal
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) :
    LipschitzWith (Real.toNNReal θ⁻¹) (gradient (legendreTransformToReal H)) := by
  have hs := hH.strictConvexOn hθ
  have hsuper := hH.tendsto_div_norm_cocompact_atTop hθ
  have hsub (q : E) : q ∈ subdifferential (innerₗ E) (fun p ↦ (H p : EReal))
      (gradient (legendreTransformToReal H) q) :=
    (hs.mem_subdifferential_iff_eq_gradient_legendreTransformToReal_of_superlinear
      hsuper _ q).2 rfl
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  simpa only [dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hθ.le), div_eq_mul_inv,
    mul_comm] using hH.norm_sub_le_div_of_mem_subdifferential hθ (hsub p) (hsub q)

/-- The real Legendre transform of a strongly convex Hamiltonian lies below its tangent
paraboloids of curvature `1 / θ`. -/
theorem _root_.StrongConvexOn.legendreTransformToReal_le_add_inner_add
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) (p q : E) :
    legendreTransformToReal H q ≤ legendreTransformToReal H p +
      ⟪gradient (legendreTransformToReal H) p, q - p⟫_ℝ + ‖q - p‖ ^ 2 / (2 * θ) := by
  have hs := hH.strictConvexOn hθ
  have hd := hs.contDiff_legendreTransformToReal_of_superlinear
    (hH.tendsto_div_norm_cocompact_atTop hθ)
  have h := le_add_inner_add_of_lipschitzWith
    (fun x ↦ ((hd.differentiable one_ne_zero) x).hasGradientAt.hasFDerivAt)
    (hH.lipschitzWith_gradient_legendreTransformToReal hθ) p q
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hθ.le)] at h
  convert h using 1
  ring

/-- The midpoint gap of the real Legendre transform of a strongly convex Hamiltonian is at
most `‖p - q‖² / (8θ)`. -/
theorem _root_.StrongConvexOn.add_div_two_legendreTransformToReal_le
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) (p q : E) :
    legendreTransformToReal H p / 2 + legendreTransformToReal H q / 2 ≤
      legendreTransformToReal H ((1 / 2 : ℝ) • (p + q)) + ‖p - q‖ ^ 2 / (8 * θ) := by
  let m := (1 / 2 : ℝ) • (p + q)
  have hp := hH.legendreTransformToReal_le_add_inner_add hθ m p
  have hq := hH.legendreTransformToReal_le_add_inner_add hθ m q
  have hpm : p - m = (1 / 2 : ℝ) • (p - q) := by dsimp [m]; module
  have hqm : q - m = -((1 / 2 : ℝ) • (p - q)) := by dsimp [m]; module
  rw [hpm] at hp
  rw [hqm] at hq
  simp only [inner_neg_right, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num :
    (0 : ℝ) ≤ 1 / 2)] at hp hq
  dsimp only [m] at hp hq
  have hden : ‖p - q‖ ^ 2 / (8 * θ) = ((1 / 2 * ‖p - q‖) ^ 2 / (2 * θ)) := by ring
  rw [hden]
  linarith

end TauCeti
