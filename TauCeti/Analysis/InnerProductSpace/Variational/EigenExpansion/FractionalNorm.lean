/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FractionalNorm
import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion
import TauCeti.Analysis.InnerProductSpace.Variational.MinMax

/-!
# The energy norm is the fractional norm of order one

Let `B` be a bounded, coercive bilinear form on a real Banach space `V` and
`J : V →L[ℝ] H` a continuous linear map into a real Hilbert space `H` with a Hilbert basis `b` of
images `b i = J (u i)` of variational eigenvectors, `B (u i) v = κ i ⟪J (u i), J v⟫` for every `v`.
The range of `J` consists of the vectors with finite fractional norm of order one
(`IsCoercive.mem_range_iff_fractionalENorm_one_ne_top`), and for injective `J` the square of this
norm is the energy, `|J w|₁² = B w w` (`IsCoercive.fractionalENorm_one_sq`).

The model is the Dirichlet form of `-Δ` on `V = H¹₀(Ω)`, for bounded open `Ω`, with `H = L²(Ω)`
and `J` the inclusion: then `|w|₁ = ‖∇w‖`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.1 (the case of the Dirichlet Laplacian).
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace IsCoercive

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] H} {ι : Type*} {b : HilbertBasis ι ℝ H} {κ : ι → ℝ≥0}
  {u : ι → V}

/-- **The range of `J` consists of the vectors with finite fractional norm of order one**, in a
Hilbert basis of images of variational eigenvectors, weighted by the eigenvalues. The form need not
be assumed symmetric. -/
theorem mem_range_iff_fractionalENorm_one_ne_top [CompleteSpace V] (hB : IsCoercive B)
    (hJu : ∀ i, J (u i) = b i) (heq : ∀ i v, B (u i) v = κ i * ⟪J (u i), J v⟫_ℝ) {h : H} :
    h ∈ Set.range J ↔ b.fractionalENorm κ 1 h ≠ ∞ := by
  rw [HilbertBasis.fractionalENorm_ne_top_iff_summable zero_le_one]
  simp only [Real.rpow_one, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, fun hsum ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨C, hC, hle⟩ := id hB
    -- The partial sums `w'` of the expansion of `w` satisfy `B w' w = B w' w' = S`, where `S` is
    -- the partial sum of the series. So `C ‖w'‖² ≤ S ≤ ‖B‖ ‖w'‖ ‖w‖`, which bounds `S`.
    refine summable_of_sum_le (c := (‖B‖ * ‖w‖) ^ 2 / C) (fun i ↦ by positivity) fun F ↦ ?_
    set S := ∑ i ∈ F, (κ i : ℝ) * ⟪b i, J w⟫_ℝ ^ 2
    let w' := ∑ i ∈ F, ⟪b i, J w⟫_ℝ • u i
    have hself : B w' w' = S :=
      TauCeti.apply_sum_smul_sum_smul_eq_sum_mul_sq (B := B.toLinearMap₁₂) b.orthonormal hJu heq _ F
    have hw : B w' w = S :=
      (TauCeti.apply_sum_smul_eq_sum_mul_inner (B := B.toLinearMap₁₂) hJu heq _ F w).trans <|
        Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.coe_coe]; ring
    have h1 : C * ‖w'‖ * ‖w'‖ ≤ S := hself ▸ hle w'
    have h2 : S ≤ ‖B‖ * ‖w'‖ * ‖w‖ := hw ▸ (le_abs_self _).trans (B.le_opNorm₂ w' w)
    rw [le_div_iff₀ hC]
    nlinarith [sq_nonneg (C * ‖w'‖ - ‖B‖ * ‖w‖)]
  · obtain ⟨w, hw, -⟩ := exists_apply_eq_and_hasSum_inner_smul_of_summable hB hJu heq hsum
    exact ⟨w, hw⟩

/-- **The square of the fractional norm of order one is the energy**: `|J w|₁² = B w w` for
injective `J`, in a Hilbert basis of images of variational eigenvectors, weighted by the
eigenvalues. -/
theorem fractionalENorm_one_sq [CompleteSpace V] (hB : IsCoercive B) (hJ : Function.Injective J)
    (hJu : ∀ i, J (u i) = b i) (heq : ∀ i v, B (u i) v = κ i * ⟪J (u i), J v⟫_ℝ) (w : V) :
    b.fractionalENorm κ 1 (J w) ^ 2 = ENNReal.ofReal (B w w) := by
  have hfin := (hB.mem_range_iff_fractionalENorm_one_ne_top hJu heq).1 ⟨w, rfl⟩
  rw [HilbertBasis.fractionalENorm_ne_top_iff_summable zero_le_one] at hfin
  simp only [Real.rpow_one, Real.norm_eq_abs, sq_abs] at hfin
  -- The expansion `∑ i, ⟪b i, J w⟫ • u i` converges to `w`; apply `B · w` termwise.
  obtain ⟨w', hw', hsum⟩ := exists_apply_eq_and_hasSum_inner_smul_of_summable hB hJu heq hfin
  obtain rfl := hJ hw'
  refine HilbertBasis.fractionalENorm_sq_eq_ofReal_of_hasSum zero_le_one ?_
  refine ((hsum.mapL B).mapL (ContinuousLinearMap.apply ℝ ℝ w')).congr_fun fun i ↦ ?_
  simp only [ContinuousLinearMap.apply_apply, map_smul, heq, hJu, smul_eq_mul, Real.rpow_one,
    Real.norm_eq_abs, sq_abs]
  ring

end IsCoercive
