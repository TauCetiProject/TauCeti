/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import TauCeti.MeasureTheory.Group.Circle.Wiener
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Twisted mean ergodic theorem and spectral atoms of a contraction

For a continuous linear map `T` of norm at most `1` on a Hilbert space and a scalar `c` of modulus
`1`, the twisted averages `N⁻¹ ∑_{n < N} c⁻ⁿ Tⁿ x` converge to the orthogonal projection of `x`
onto the eigenspace `ker (T - c)`
(`ContinuousLinearMap.tendsto_twistedAverage_starProjection_eigenspace`). This is Mathlib's von
Neumann mean ergodic theorem `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`
applied to the contraction `c⁻¹ T`, whose fixed points are the eigenvectors of `T` for `c`.

On a complex Hilbert space, let `σ` be a finite measure on the circle whose moments are the
correlations of a vector `f`, `⟪f, Uⁿ f⟫ = ∫ zⁿ dσ(z)` for `n : ℕ`; this is the spectral measure
of `f` when `U` is an isometry. Pairing the twisted averages with `f` and comparing with the
extraction of atoms from twisted Cesàro means of moments
(`MeasureTheory.Measure.tendsto_average_conj_pow_mul_integral_pow`) identifies the mass of `σ` at a
point `a` of the circle with the squared norm of the projection of `f` onto the eigenspace of `U`
for `a` (`ContinuousLinearMap.norm_starProjection_eigenspace_sq_eq_measureReal_singleton`). Hence
`σ` has no atom at `a` exactly when `f` is orthogonal to that eigenspace
(`ContinuousLinearMap.measure_singleton_eq_zero_iff_mem_orthogonal_eigenspace`).

## References

* J. von Neumann, *Proof of the quasi-ergodic hypothesis*, Proc. Natl. Acad. Sci. USA 18 (1932),
  70–82.
* O. Sarig, *Lecture notes on ergodic theory* (2023), §3.2, for the spectral measures of the
  Koopman operator and their atoms.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory Module.End
open scoped InnerProductSpace Topology

namespace ContinuousLinearMap

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- An eigenspace of a continuous linear endomorphism of a Hilbert space is closed, so it admits an
orthogonal projection. -/
instance hasOrthogonalProjection_eigenspace (T : E →L[𝕜] E) (c : 𝕜) :
    (eigenspace (T : E →ₗ[𝕜] E) c).HasOrthogonalProjection :=
  have := (isClosed_eigenspace T c).completeSpace_coe
  inferInstance

/-- **Twisted mean ergodic theorem** for a contraction. For a continuous linear map `T` of norm at
most `1` on a Hilbert space and a scalar `c` of modulus `1`, the twisted averages
`N⁻¹ ∑_{n < N} c⁻ⁿ Tⁿ x` converge to the orthogonal projection of `x` onto the eigenspace of `T`
for `c`. -/
theorem tendsto_twistedAverage_starProjection_eigenspace (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) {c : 𝕜}
    (hc : ‖c‖ = 1) (x : E) :
    Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ • ∑ n ∈ range N, c⁻¹ ^ n • (T ^ n) x) atTop
      (𝓝 ((eigenspace (T : E →ₗ[𝕜] E) c).starProjection x)) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
  -- The fixed points of the contraction `c⁻¹ T` are the eigenvectors of `T` for `c`.
  have hS : ‖c⁻¹ • T‖ ≤ 1 := by
    rw [norm_smul, norm_inv, hc, inv_one, one_mul]
    exact hT
  have hK : (c⁻¹ • T).eqLocus (1 : E →L[𝕜] E) = eigenspace (T : E →ₗ[𝕜] E) c := by
    ext y
    rw [LinearMap.mem_eqLocus, mem_eigenspace_iff]
    simp [inv_smul_eq_iff₀ hc0]
  -- Transport the projection along `hK`; the projection instances are propositions.
  have hproj : ∀ (K₁ K₂ : Submodule 𝕜 E) [K₁.HasOrthogonalProjection]
      [K₂.HasOrthogonalProjection], K₁ = K₂ → K₁.starProjection x = K₂.starProjection x := by
    rintro K₁ K₂ _ _ rfl
    rfl
  have h := (c⁻¹ • T).tendsto_birkhoffAverage_orthogonalProjection hS x
  rw [Submodule.coe_orthogonalProjectionOnto_apply, hproj _ _ hK] at h
  refine h.congr fun N ↦ ?_
  simp only [birkhoffAverage, birkhoffSum, _root_.id, ← pow_apply_eq_iterate, smul_pow, smul_apply]

end RCLike

section Circle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Spectral atoms of a contraction.** Let `U` be a continuous linear map of norm at most `1` on
a complex Hilbert space, `f` a vector and `σ` a finite measure on the circle whose moments are the
correlations of `f`, `⟪f, Uⁿ f⟫ = ∫ zⁿ dσ(z)` for `n : ℕ`. Then the mass of `σ` at a point `a` of
the circle is the squared norm of the orthogonal projection of `f` onto the eigenspace of `U` for
`a`. -/
theorem norm_starProjection_eigenspace_sq_eq_measureReal_singleton (U : H →L[ℂ] H)
    (hU : ‖U‖ ≤ 1) {f : H} {σ : Measure Circle} [IsFiniteMeasure σ]
    (hσ : ∀ n : ℕ, ⟪f, (U ^ n) f⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ n ∂σ) (a : Circle) :
    ‖(eigenspace (U : H →ₗ[ℂ] H) a).starProjection f‖ ^ 2 = σ.real {a} := by
  set P := (eigenspace (U : H →ₗ[ℂ] H) a).starProjection
  -- Pair the twisted averages with `f`: they become the twisted Cesàro means of the moments.
  have hlim := ((innerSL ℂ f).continuous.tendsto _).comp
    (U.tendsto_twistedAverage_starProjection_eigenspace hU (Circle.norm_coe a) f)
  have hfun (N : ℕ) : innerSL ℂ f ((N : ℂ)⁻¹ • ∑ n ∈ range N, (a : ℂ)⁻¹ ^ n • (U ^ n) f) =
      (N : ℂ)⁻¹ * ∑ n ∈ range N, conj (a : ℂ) ^ n * ∫ z : Circle, (z : ℂ) ^ n ∂σ := by
    simp_rw [innerSL_apply_apply, inner_smul_right, inner_sum, inner_smul_right, hσ,
      ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  have heq : innerSL ℂ f (P f) = (σ.real {a} : ℂ) :=
    tendsto_nhds_unique (hlim.congr hfun) (σ.tendsto_average_conj_pow_mul_integral_pow a)
  rw [innerSL_apply_apply] at heq
  have hre := congrArg RCLike.re heq
  simpa [P, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.re_inner_starProjection_eq_normSq] using hre

/-- Let `U` be a continuous linear map of norm at most `1` on a complex Hilbert space, `f` a vector
and `σ` a finite measure on the circle with `⟪f, Uⁿ f⟫ = ∫ zⁿ dσ(z)` for `n : ℕ`. Then `σ` has no
atom at a point `a` of the circle if and only if `f` is orthogonal to the eigenspace of `U` for `a`.
-/
theorem measure_singleton_eq_zero_iff_mem_orthogonal_eigenspace (U : H →L[ℂ] H) (hU : ‖U‖ ≤ 1)
    {f : H} {σ : Measure Circle} [IsFiniteMeasure σ]
    (hσ : ∀ n : ℕ, ⟪f, (U ^ n) f⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ n ∂σ) (a : Circle) :
    σ {a} = 0 ↔ f ∈ (eigenspace (U : H →ₗ[ℂ] H) a)ᗮ := by
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _),
    ← U.norm_starProjection_eigenspace_sq_eq_measureReal_singleton hU hσ a, sq_eq_zero_iff,
    norm_eq_zero, Submodule.starProjection_apply_eq_zero_iff]

end Circle

end ContinuousLinearMap
