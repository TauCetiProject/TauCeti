/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Normed.Module.Submodule.DistanceGap
public import TauCeti.Analysis.Normed.Operator.Compact.SpectralProjection
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Eigenspace
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# The gap between approximate and exact generalized eigenspaces

Let `T` be a compact operator on a complex Banach space and `μ ≠ 0` the only point of its spectrum
in the closed disc of radius `r > 0` about `μ`, with algebraic eigenspace `G`. An operator `S` near
`T` may have several eigenvalues in the disc. The sum of their algebraic eigenspaces is the
*cluster space* of `S` (`TauCeti.clusterSpace`), and it is the space to be compared with `G`. The
gap between the two is at most a constant times the norm of `T - S` on `G`
(`IsCompactOperator.exists_gap_clusterSpace_le`). For the solution operators of an eigenvalue
problem and its Galerkin approximations, this norm is the error of the approximation for data in
the exact eigenspace.

The cluster space is the range of the Riesz idempotent of `S` for the disc. The bound combines the
first-order bound `TauCeti.exists_eventually_norm_rieszIdempotent_sub_mul_le` for Riesz idempotents
with the bound `ContinuousLinearMap.IsIdempotentElem.eventually_gap_range_le` for the gap between
the ranges of nearby idempotents.

## Main definitions

* `TauCeti.clusterSpace`: the sum of the algebraic eigenspaces for the eigenvalues in a disc.

## Main results

* `TauCeti.range_rieszIdempotent_spectrumBallClopens_eq_clusterSpace`: the cluster space as the
  range of a Riesz idempotent.
* `TauCeti.clusterSpace_eq_maxGenEigenspace`: the cluster space of a disc with one spectral value.
* `IsCompactOperator.exists_gap_clusterSpace_le`: the gap bound.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 9.3, p. 62.
* A. Ern, J.-L. Guermond, *Finite Elements II*, Texts in Applied Mathematics 73, Springer, 2021,
  Theorem 48.1, p. 334.
-/

public section

open Filter Metric Module Set Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace TauCeti

/-- The sum of the generalized eigenspaces of `T` for its spectral values in the open disc of
radius `r` about `μ`. -/
def clusterSpace (T : X →L[ℂ] X) (μ : ℂ) (r : ℝ) : Submodule ℂ X :=
  ⨆ ν ∈ spectrum ℂ T ∩ ball μ r, End.maxGenEigenspace (T : End ℂ X) ν

theorem clusterSpace_def (T : X →L[ℂ] X) (μ : ℂ) (r : ℝ) :
    clusterSpace T μ r = ⨆ ν ∈ spectrum ℂ T ∩ ball μ r, End.maxGenEigenspace (T : End ℂ X) ν :=
  (rfl)

/-- If `μ` is the only spectral value of `T` in the disc, the cluster space is the generalized
eigenspace of `μ`. -/
theorem clusterSpace_eq_maxGenEigenspace {T : X →L[ℂ] X} {μ : ℂ} {r : ℝ}
    (h : spectrum ℂ T ∩ ball μ r = {μ}) :
    clusterSpace T μ r = End.maxGenEigenspace (T : End ℂ X) μ := by
  simp [clusterSpace_def, h]

/-- If the circle `sphere μ r` misses the spectrum and the Riesz idempotent of the part of the
spectrum inside it has finite rank, its range is the cluster space. -/
theorem range_rieszIdempotent_spectrumBallClopens_eq_clusterSpace [CompleteSpace X]
    {T : X →L[ℂ] X} {μ : ℂ} {r : ℝ} (h : Disjoint (sphere μ r) (spectrum ℂ T))
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumBallClopens T μ r)).range] :
    (rieszIdempotent T (spectrumBallClopens T μ r)).range = clusterSpace T μ r := by
  rw [ContinuousLinearMap.range_rieszIdempotent_eq_iSup_maxGenEigenspace,
    image_coe_spectrumBallClopens h, clusterSpace_def]

end TauCeti

open TauCeti

/-- **Gap of generalized eigenspaces** (Boffi, Theorem 9.3; Ern–Guermond II, Theorem 48.1). Let `T`
be a compact operator on a complex Banach space and `μ ≠ 0` the only point of its spectrum in the
closed disc of radius `r > 0` about `μ`, with generalized eigenspace `G`. There is a constant `c`
such that for every operator `S` near `T` in norm, the gap between `G` and the sum of the
generalized eigenspaces of `S` for its eigenvalues in the open disc is at most `c` times the norm of
the restriction of `T - S` to `G`. -/
theorem IsCompactOperator.exists_gap_clusterSpace_le [CompleteSpace X] {T : X →L[ℂ] X}
    (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0) {r : ℝ} (hr : 0 < r)
    (hiso : spectrum ℂ T ∩ closedBall μ r = {μ}) :
    ∃ c : ℝ, ∀ᶠ S : X →L[ℂ] X in 𝓝 T,
      Submodule.gap (End.maxGenEigenspace (T : End ℂ X) μ) (clusterSpace S μ r) ≤
        c * ‖(T - S) ∘L (End.maxGenEigenspace (T : End ℂ X) μ).subtypeL‖ := by
  have h := disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso
  have hG := hT.range_rieszIdempotent_eq_maxGenEigenspace hμ
    fun _ ↦ mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton hr hiso
  have := hT.finiteDimensional_maxGenEigenspace hμ
  rw [← hG] at this ⊢
  set P := rieszIdempotent T (spectrumBallClopens T μ r)
  obtain ⟨c, hc⟩ := exists_eventually_norm_rieszIdempotent_sub_mul_le h
  have hP : IsIdempotentElem P := isIdempotentElem_rieszIdempotent _ _
  refine ⟨2 * (|c| * ‖P‖), ?_⟩
  filter_upwards [hc, spectrum.eventually_disjoint_of_isClosed isClosed_sphere h,
    eventually_nonempty_continuousLinearEquiv_range_rieszIdempotent_spectrumBallClopens h,
    (continuousAt_rieszIdempotent_spectrumBallClopens h).eventually
      (ContinuousLinearMap.IsIdempotentElem.eventually_gap_range_le hP)] with S hcS hS ⟨e⟩ hgap
  have := e.toLinearEquiv.finiteDimensional
  rw [← range_rieszIdempotent_spectrumBallClopens_eq_clusterSpace hS]
  have hrestrict : ‖(T - S) * P‖ ≤ ‖(T - S) ∘L P.range.subtypeL‖ * ‖P‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
      rw [mul_assoc]
      exact (((T - S) ∘L P.range.subtypeL).le_opNorm ⟨P x, P.mem_range_self x⟩).trans
        (by gcongr; exact P.le_opNorm x)
  calc _ ≤ 2 * ‖(P - rieszIdempotent S (spectrumBallClopens S μ r)) * P‖ :=
        hgap (isIdempotentElem_rieszIdempotent _ _)
    _ ≤ 2 * (|c| * (‖(T - S) ∘L P.range.subtypeL‖ * ‖P‖)) := by
      gcongr
      calc _ ≤ c * ‖(T - S) * P‖ := hcS P (commute_rieszIdempotent T _)
        _ ≤ |c| * ‖(T - S) * P‖ := by gcongr; exact le_abs_self c
        _ ≤ _ := by gcongr
    _ = _ := by ring
