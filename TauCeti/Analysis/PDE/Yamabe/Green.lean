/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.TotalScalarCurvature

/-!
# Conformal covariance of the Green identity

For a pole `p`, the equation `L_g G = c δ_p` is tested by integrating `G L_g v` against
Riemannian volume for every compactly supported smooth `v`. The strength `c` can be one
or the geometric normalization `aₙ (n - 2) |Sⁿ⁻¹|` giving leading term `r^(2-n)`.

Under `ĝ = u^(4/(n-2)) g`, the same identity holds for `G(x)/(u(p) u(x))` with unchanged
strength. This permits changing to a convenient conformal representative near the pole
before studying the singularity. The identity alone asserts neither existence nor
uniqueness of a Green function.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987),
  §2 (conformal covariance) and §6 (normalization of the Green function).
-/

public section

open Bundle MeasureTheory Module TauCeti TauCeti.Yamabe
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [LindelofSpace M]
  [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The Green identity for the conformal Laplacian with pole `p` and source strength `c`.
Explicit integrability prevents the default value of the Bochner integral from satisfying
the equation spuriously when a test function vanishes at the pole. -/
structure HasConformalGreenIdentity (p : M) (c : ℝ) (G : M → ℝ) : Prop where
  /-- Pairing with the image of a test function gives its scaled evaluation at the pole. -/
  test : ∀ {v : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ v → HasCompactSupport v →
    Integrable (fun x : WithMetric g ↦ G x.ofWithMetric *
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        conformalLaplacian I v x.ofWithMetric)) (riemannianVolume I (WithMetric g)) ∧
    ∫ x, G x.ofWithMetric *
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        conformalLaplacian I v x.ofWithMetric) ∂riemannianVolume I (WithMetric g) = c * v p

/-- The two reciprocal factors in the conformal transformation of a Green function
preserve the Green identity in both directions, for any source strength. -/
theorem hasConformalGreenIdentity_rescale_iff
    (hn : finrank ℝ E ≠ 2) {u : M → ℝ} (hu : ∀ x, 0 < u x)
    (hu' : ContMDiff I 𝓘(ℝ) ∞ u)
    {p : M} {c : ℝ} {G : M → ℝ} :
    (g.rescale (fun x ↦ u x ^ (4 / ((finrank ℝ E : ℝ) - 2)))
      (hu'.rpow_const_of_ne (fun x ↦ (hu x).ne') _)
      (fun x ↦ Real.rpow_pos_of_pos (hu x) _)).HasConformalGreenIdentity p c
      (fun x ↦ (u p)⁻¹ * (u x)⁻¹ * G x) ↔ g.HasConformalGreenIdentity p c G := by
  let W := fun x ↦ (u p)⁻¹ * (u x)⁻¹ * G x
  have hcancel (x : M) : (u * W) x = (u p)⁻¹ * G x := by
    simp only [W, Pi.mul_apply]
    field_simp [(hu x).ne']
  have hp := (hu p).ne'
  constructor
  · intro h
    constructor
    intro v hv hc
    have hw := (hu'.inv₀ fun x ↦ (hu x).ne').mul hv
    have he : u * ((fun x ↦ (u x)⁻¹) * v) = v := by
      funext x
      simp only [Pi.mul_apply, mul_inv_cancel_left₀ (hu x).ne']
    have ht := h.test hw hc.mul_left
    have hw₂ := hw.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
    rw [integrable_mul_conformalLaplacian_rescale_iff g hn hu hw₂ W,
      integral_mul_conformalLaplacian_rescale g hn hu hw₂ W, he] at ht
    simp only [hcancel, mul_assoc, integral_const_mul, Pi.mul_apply] at ht
    refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hp)) _).mp ht.1, ?_⟩
    exact mul_left_cancel₀ (inv_ne_zero hp) (ht.2.trans (by ring))
  · intro h
    constructor
    intro v hv hc
    have ht := h.test (hu'.mul hv) hc.mul_left
    have hv₂ := hv.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
    rw [integrable_mul_conformalLaplacian_rescale_iff g hn hu hv₂ W,
      integral_mul_conformalLaplacian_rescale g hn hu hv₂ W]
    simp only [hcancel, mul_assoc, integral_const_mul, ht.2, Pi.mul_apply]
    exact ⟨ht.1.const_mul _, by field_simp⟩

end Bundle.ContMDiffRiemannianMetric
