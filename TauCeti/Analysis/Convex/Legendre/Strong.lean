/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Legendre.Basic
public import TauCeti.Analysis.Convex.Superlinear
public import TauCeti.Analysis.Convex.Subdifferential.Strong.Basic
import TauCeti.Analysis.Convex.Cocoercive

/-!
# Smoothness of the Legendre transform under strong convexity

If a real Hamiltonian `H` on a finite-dimensional real inner product space is strongly convex
with positive modulus `θ`, the gradient of its real Legendre transform is `1 / θ`-Lipschitz.
No differentiability of `H` is required. Positive strong convexity already implies continuity
and superlinear growth, so these need not be assumed separately.

The transform lies below its tangent paraboloids of curvature `1 / θ`. In particular its
midpoint gap is at most `‖q₁ - q₂‖² / (8θ)`. This is the estimate that gives semiconcavity of
the Hopf–Lax formula for a uniformly convex Hamiltonian.

See L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.3, proof of Lemma 4.
The proofs use the inverse-subgradient characterization in
`TauCeti.Analysis.Convex.Superlinear` and the descent lemma in
`TauCeti.Analysis.Convex.Cocoercive`; no external formalization is copied.
-/

public section

noncomputable section

open Set Filter
open scoped InnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : E → ℝ} {θ : ℝ}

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
