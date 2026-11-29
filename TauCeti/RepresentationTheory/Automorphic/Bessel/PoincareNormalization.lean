/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic

/-!
# Normalizing Bessel Poincaré maps

In orthonormal source coordinates, the unfolded Petersson pairing of translated Poincaré
vectors is the corresponding amplitude entry times the finite level volume. Rescaling by
the inverse square root of `vol · ν` cancels the level volume and leaves the factor `ν⁻¹`,
where `ν` is the unipotent covolume. The compression moment can then be bounded by the scaled
sum of squared amplitudes.

The normalization follows `New.Data.hasAmplitudeBlocks_scaledPoincare` and the moment comparison
follows `New.Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le` in
[`New/Spanning/SecondMoment/SpanningTheorem.lean`][short-proof] of lsernau/grh-lean.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean
-/

public section

open LinearMap TauCeti.UnitarilyInvariantSeminorm
open scoped InnerProductSpace

namespace TauCeti

/-- For the Poincaré map in source coordinates, the Petersson pairing at level volume `vol`
is `vol` times the amplitude entry exactly when the pairing for the normalized map is the
entry divided by the unipotent covolume `ν`. The map `liftCoord` takes source coordinates back
to forms; the assertion does not require an inner product on that space of forms. -/
theorem inner_scaledPoincare_eq_div_iff {𝕜 V S T : Type*} [RCLike 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid S] [Module 𝕜 S]
    [SeminormedAddCommGroup T] [InnerProductSpace 𝕜 T]
    (liftCoord : S →ₗ[𝕜] V) (P : V →ₗ[𝕜] T) (U : T →ₗ[𝕜] T) (x y : S)
    {vol ν : ℝ} (h : 0 < vol * ν) (a : 𝕜) :
    let Q := (↑((√(vol * ν))⁻¹) : 𝕜) • (P ∘ₗ liftCoord)
    ⟪U (Q x), Q y⟫_𝕜 = a / (ν : 𝕜) ↔
      ⟪U (P (liftCoord x)), P (liftCoord y)⟫_𝕜 = (vol : 𝕜) * a := by
  have hν : (ν : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (right_ne_zero_of_mul h.ne')
  have hvol : (vol : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (left_ne_zero_of_mul h.ne')
  have hs : ((√(vol * ν))⁻¹ : ℝ) * (√(vol * ν))⁻¹ = (vol * ν)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h.le]
  dsimp only [LinearMap.smul_apply, LinearMap.comp_apply]
  have hfactor : (↑((√(vol * ν))⁻¹) : 𝕜) * (↑((√(vol * ν))⁻¹) : 𝕜) =
      ((vol : 𝕜) * (ν : 𝕜))⁻¹ := by
    rw [← RCLike.ofReal_mul, hs, RCLike.ofReal_inv, RCLike.ofReal_mul]
  simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, hfactor]
  rw [← div_eq_inv_mul, div_eq_div_iff (mul_ne_zero hvol hν) hν, ← mul_assoc, mul_comm a (vol : 𝕜)]
  exact (mul_left_injective₀ hν).eq_iff

/-- The unfolded amplitude bound at `ν` for the *unscaled* Petersson formula gives the
compression bound for the normalized Poincaré map. The geometric bound on the sum of squares
is given before division by `ν²`; in applications `bound` is the main moment times the error
factor. No unitarity or multiplication law on the translating operators is needed. -/
theorem sum_sq_frobenius_scaledPoincare_le {𝕜 V S T Γ ι : Type*} [RCLike 𝕜]
    [AddCommMonoid V] [Module 𝕜 V]
    [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
    [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [FiniteDimensional 𝕜 T]
    [Fintype Γ] [Fintype ι] (liftCoord : S →ₗ[𝕜] V) (P : V →ₗ[𝕜] T)
    (U : Γ → T →ₗ[𝕜] T) (e : OrthonormalBasis ι 𝕜 S) (A : Γ → ι → ι → 𝕜)
    {vol ν bound : ℝ} (h : 0 < vol * ν)
    (hpair : ∀ s i j, ⟪U s (P (liftCoord (e j))), P (liftCoord (e i))⟫_𝕜 = (vol : 𝕜) * A s i j)
    (hgeom : (∑ s, ∑ j, ∑ i, ‖A s i j‖ ^ 2) ≤ ν ^ 2 * bound) :
    let Q := (↑((√(vol * ν))⁻¹) : 𝕜) • (P ∘ₗ liftCoord)
    ∑ s, frobenius 𝕜 S S (Q.adjoint ∘ₗ U s ∘ₗ Q) ^ 2 ≤ bound := by
  intro Q
  have hν : ν ≠ 0 := right_ne_zero_of_mul h.ne'
  have hscale : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
  have hmatrix (s : Γ) (i j : ι) :
      ⟪(Q.adjoint ∘ₗ U s ∘ₗ Q) (e j), e i⟫_𝕜 = A s i j / (ν : 𝕜) := by
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    exact (inner_scaledPoincare_eq_div_iff liftCoord P (U s) (e j) (e i) h (A s i j)).mpr
      (hpair s i j)
  have hnorm (s : Γ) (i j : ι) :
      ‖⟪e i, (Q.adjoint ∘ₗ U s ∘ₗ Q) (e j)⟫_𝕜‖ ^ 2 = ‖A s i j‖ ^ 2 / ν ^ 2 := by
    rw [norm_inner_symm, hmatrix, norm_div, RCLike.norm_ofReal, div_pow, sq_abs]
  simp_rw [sq_frobenius_apply_eq_sum_norm_inner_sq e e, hnorm, ← Finset.sum_div]
  exact (div_le_iff₀ hscale).mpr (by simpa only [mul_comm bound] using hgeom)

end TauCeti
