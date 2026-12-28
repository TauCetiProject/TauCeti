/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Normed.Operator.Pseudospectrum.Basic
import TauCeti.Analysis.CStarAlgebra.Spectrum.Perturbation
import TauCeti.Analysis.InnerProductSpace.NormalOperator
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Pseudospectra of normal operators

On a complex Hilbert space the `ε`-pseudospectrum of every operator contains the open
`ε`-neighbourhood of its spectrum (`ContinuousLinearMap.iUnion_ball_subset_pseudospectrum`). This
file shows that normality is exactly the case of equality.

* `ContinuousLinearMap.pseudospectrum_eq_iUnion_ball_of_isStarNormal`: the `ε`-pseudospectrum of
  a normal operator on a complex Hilbert space is the open `ε`-neighbourhood of its spectrum. A
  point of the pseudospectrum is in the spectrum of a perturbation `T + Δ` with `‖Δ‖ < ε`, and the
  spectrum of a perturbed normal element moves by at most `‖Δ‖`
  (`TauCeti.exists_mem_spectrum_norm_sub_le_of_isStarNormal`).
* `ContinuousLinearMap.isStarNormal_of_pseudospectrum_subset_iUnion_ball`: conversely, on a
  finite-dimensional complex inner product space, an operator whose `ε`-pseudospectrum lies in the
  `ε`-neighbourhood of its spectrum for every `ε > 0` is normal.
* `ContinuousLinearMap.pseudospectrum_eq_iUnion_ball_iff_isStarNormal` and
  `Matrix.pseudospectrum_toEuclideanCLM_eq_iUnion_ball_iff_isStarNormal`: the resulting
  characterization of normal operators and of normal matrices acting on Euclidean space.

For the converse, choose a disc centred at `z` that touches the spectrum at just one eigenvalue
`μ`. The inclusion excludes `z` from the pseudospectrum of radius `‖z - μ‖`, so the shift
`S = z • 1 - T` satisfies `‖S v‖ ≥ ‖z - μ‖ * ‖v‖` for every `v`. At a `μ`-eigenvector equality
holds. A norm-controlled preimage under the adjoint of `S` and equality in Cauchy–Schwarz then
give the conjugate eigenvector equation for the adjoint of `T`
(`ContinuousLinearMap.adjoint_apply_eq_smul_of_notMem_pseudospectrum`). This local argument
works on real and complex Hilbert spaces. In finite complex dimension the eigenvector equations
imply normality (`ContinuousLinearMap.isStarNormal_of_forall_adjoint_apply_eq_smul`).

The converse needs finite dimension: the unilateral shift `S` on `ℓ²` is not normal, but its
spectrum is the closed unit disc and `‖(z - S)⁻¹‖ = 1 / (‖z‖ - 1)` outside it, so its
pseudospectra are the neighbourhoods of its spectrum.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra: The Behavior of Nonnormal Matrices
  and Operators*, Princeton University Press, 2005, Theorem 2.2, (2.17) and the converse, p. 19.
-/

public section

open scoped ComplexConjugate

namespace ContinuousLinearMap

/-- If the pseudospectrum at radius `‖z - μ‖ > 0` misses `z`, every eigenvector for `μ`
is an eigenvector of the adjoint for `conj μ`. -/
theorem adjoint_apply_eq_smul_of_notMem_pseudospectrum {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    {μ z : 𝕜} {x : E} (hx : T x = μ • x) (hne : z ≠ μ)
    (hz : z ∉ T.pseudospectrum ‖z - μ‖) : adjoint T x = conj μ • x := by
  let S := z • (1 : E →L[𝕜] E) - T
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hS (v : E) : ‖v‖ ≤ ‖z - μ‖⁻¹ * ‖S v‖ := by
    rw [le_inv_mul_iff₀ hp]
    by_cases hv : v = 0
    · simp [hv]
    simp only [S, sub_apply, smul_apply, one_apply_eq_self]
    exact le_of_not_gt fun h ↦ hz (mem_pseudospectrum_iff_exists_ne_zero.mpr (.inr ⟨v, hv, h⟩))
  obtain ⟨y, hy, hnorm⟩ := exists_adjoint_apply_eq_and_norm_le hS (conj (z - μ) • x)
  -- The controlled preimage must be x itself, by equality in Cauchy–Schwarz.
  have hyx : y = x := by
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := 𝕜)
    · simpa only [norm_smul, RCLike.norm_conj, inv_mul_cancel_left₀ hp.ne'] using hnorm
    have hsx : S x = (z - μ) • x := by simp [S, hx, sub_smul]
    have h := adjoint_inner_left S x y
    rw [hy, hsx, inner_smul_left, inner_smul_right, starRingEnd_self_apply] at h
    rw [← mul_left_cancel₀ (sub_ne_zero.mpr hne) h, inner_self_eq_norm_sq]
  rw [hyx, ← star_eq_adjoint] at hy
  simp only [S, star_sub, star_smul, star_one, star_eq_adjoint, sub_apply, smul_apply,
    one_apply_eq_self, map_sub, sub_smul] at hy
  exact sub_right_injective hy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Pseudospectra of normal operators.** The `ε`-pseudospectrum of a normal operator on a
complex Hilbert space is the open `ε`-neighbourhood of its spectrum. -/
theorem pseudospectrum_eq_iUnion_ball_of_isStarNormal [CompleteSpace E] (T : E →L[ℂ] E)
    [IsStarNormal T] (ε : ℝ) :
    T.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (T.iUnion_ball_subset_pseudospectrum ε)
  obtain ⟨Δ, hΔ, hz⟩ := (T.mem_pseudospectrum_iff_exists_mem_spectrum_add ε z).1 hz
  obtain ⟨μ, hμ, hzμ⟩ := TauCeti.exists_mem_spectrum_norm_sub_le_of_isStarNormal hz
  exact Set.mem_biUnion hμ (by rw [Metric.mem_ball, dist_eq_norm]; exact hzμ.trans_lt hΔ)

variable [FiniteDimensional ℂ E]

/-- **Normality from pseudospectra.** On a finite-dimensional complex inner product space, an
operator whose `ε`-pseudospectrum lies in the open `ε`-neighbourhood of its spectrum for every
`ε > 0` is normal. -/
theorem isStarNormal_of_pseudospectrum_subset_iUnion_ball [CompleteSpace E] (T : E →L[ℂ] E)
    (h : ∀ ε > 0, T.pseudospectrum ε ⊆ ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε) : IsStarNormal T := by
  apply isStarNormal_of_forall_adjoint_apply_eq_smul
  intro μ x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    ((T.finite_spectrum ℂ).sdiff (t := {μ})).isClosed.isOpen_compl μ (by simp)
  -- The disc of radius r/2 centred at z touches μ and lies inside the ball of radius r.
  let z := μ + (↑(r / 2) : ℂ)
  have hd : ‖z - μ‖ = r / 2 := by simp [z, hr.le]
  have hp : 0 < ‖z - μ‖ := hd.symm ▸ half_pos hr
  apply adjoint_apply_eq_smul_of_notMem_pseudospectrum hx (sub_ne_zero.mp (norm_pos_iff.mp hp))
  intro hz
  obtain ⟨ν, hν, hlt⟩ := Set.mem_iUnion₂.mp (h _ hp hz)
  rw [Metric.mem_ball, dist_eq_norm] at hlt
  have hne : ν ≠ μ := by
    rintro rfl
    exact lt_irrefl _ hlt
  refine hball ?_ ⟨hν, hne⟩
  rw [Metric.mem_ball]
  calc
    dist ν μ ≤ dist ν z + dist z μ := dist_triangle _ _ _
    _ < ‖z - μ‖ + ‖z - μ‖ := by rw [dist_comm ν z, dist_eq_norm, dist_eq_norm]; gcongr
    _ = r := by rw [hd, add_halves]

/-- **Normality is equality.** On a finite-dimensional complex inner product space, the
`ε`-pseudospectra of an operator are the open `ε`-neighbourhoods of its spectrum for every
`ε > 0` exactly when the operator is normal. -/
theorem pseudospectrum_eq_iUnion_ball_iff_isStarNormal [CompleteSpace E] (T : E →L[ℂ] E) :
    (∀ ε > 0, T.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε) ↔ IsStarNormal T :=
  ⟨fun h ↦ T.isStarNormal_of_pseudospectrum_subset_iUnion_ball fun ε hε ↦ (h ε hε).subset,
    fun _ ε _ ↦ T.pseudospectrum_eq_iUnion_ball_of_isStarNormal ε⟩

end ContinuousLinearMap

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Normality is equality**, for matrices: the `ε`-pseudospectra of a complex square matrix
acting on Euclidean space are the open `ε`-neighbourhoods of its spectrum for every `ε > 0`
exactly when the matrix is normal. -/
theorem pseudospectrum_toEuclideanCLM_eq_iUnion_ball_iff_isStarNormal (A : Matrix ι ι ℂ) :
    (∀ ε > 0, (toEuclideanCLM (𝕜 := ℂ) A).pseudospectrum ε =
      ⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε) ↔ IsStarNormal A := by
  rw [← AlgEquiv.spectrum_eq (toEuclideanCLM (n := ι) (𝕜 := ℂ)) A,
    ContinuousLinearMap.pseudospectrum_eq_iUnion_ball_iff_isStarNormal]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  simpa using IsStarNormal.map (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (toEuclideanCLM (𝕜 := ℂ) A)

end Matrix
