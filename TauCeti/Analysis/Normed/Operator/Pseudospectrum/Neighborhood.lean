/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Pseudospectrum.Basic
public import TauCeti.Analysis.Normed.Ring.StableSequence
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import TauCeti.Analysis.CStarAlgebra.Spectrum.Perturbation
import TauCeti.Analysis.InnerProductSpace.NormalOperator
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.BauerFike
import TauCeti.Analysis.Normed.Operator.Spectrum
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Pseudospectra and neighbourhoods of the spectrum

The open discs of radius `ε` about spectral points lie in the `ε`-pseudospectrum. For a
diagonalizable matrix the Bauer–Fike theorem gives an outer bound by discs enlarged by
the condition number of the eigenvector matrix.

For a normal operator on a complex Hilbert space the inner bound is exact. In finite
dimension exactness for every positive radius characterizes normality. The key observation
for the converse is local. If a disc about `z` misses the spectrum and touches it at `μ`,
exactness gives a sharp lower bound on the shift `z - T`. Every `μ`-eigenvector then belongs
to the conjugate eigenspace of the adjoint.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra*, Princeton University Press,
  2005, Theorems 2.2 and 2.3, pp. 19–20.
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

/-- The pseudospectrum of a normal operator is the union of open discs of the given
radius about its spectral points, also on infinite-dimensional Hilbert spaces. -/
theorem pseudospectrum_eq_iUnion_ball_of_isStarNormal [CompleteSpace E] (T : E →L[ℂ] E)
    [IsStarNormal T] (ε : ℝ) :
    T.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε := by
  refine Set.Subset.antisymm ?_ (T.iUnion_ball_subset_pseudospectrum ε)
  intro z hz
  obtain ⟨Δ, hΔ, hspec⟩ := (T.mem_pseudospectrum_iff_exists_mem_spectrum_add ε z).mp hz
  obtain ⟨μ, hμ, hle⟩ := TauCeti.exists_mem_spectrum_norm_sub_le_of_isStarNormal hspec
  refine Set.mem_iUnion₂.mpr ⟨μ, hμ, Metric.mem_ball.mpr ?_⟩
  rw [dist_eq_norm]
  exact hle.trans_lt hΔ

/-- In finite complex dimension, the pseudospectra are exactly the open neighbourhoods
of the spectrum at all positive radii if and only if the operator is normal. -/
theorem pseudospectrum_eq_iUnion_ball_iff_isStarNormal [FiniteDimensional ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) :
    (∀ ε > 0, T.pseudospectrum ε = ⋃ μ ∈ spectrum ℂ T, Metric.ball μ ε) ↔ IsStarNormal T := by
  refine ⟨fun h ↦ ?_, fun _ ε _ ↦ T.pseudospectrum_eq_iUnion_ball_of_isStarNormal ε⟩
  apply T.isStarNormal_iff_forall_adjoint_apply_eq_smul.mpr
  intro μ x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  have hμ : μ ∈ spectrum ℂ T := T.mem_spectrum_of_apply_eq_algebraMap_smul hx0 hx
  obtain ⟨r, hr, hball⟩ :=
    Metric.exists_ball_inter_eq_singleton_of_mem_discrete (T.finite_spectrum ℂ).isDiscrete hμ
  -- The ball of radius r/2 centred at μ + r/2 is tangent at μ.
  let z := μ + (↑(r / 2) : ℂ)
  have hd : ‖z - μ‖ = r / 2 := by simp [z, hr.le]
  have hp : 0 < ‖z - μ‖ := hd.symm ▸ half_pos hr
  apply adjoint_apply_eq_smul_of_notMem_pseudospectrum hx (sub_ne_zero.mp (norm_pos_iff.mp hp))
  rw [h _ hp]
  intro hz
  obtain ⟨ν, hν, hlt⟩ := Set.mem_iUnion₂.mp hz
  rw [Metric.mem_ball, dist_comm] at hlt
  have hnear : ν ∈ Metric.ball μ r := by
    rw [Metric.mem_ball]
    apply (dist_triangle ν z μ).trans_lt
    rw [dist_eq_norm z μ]
    linarith
  have heq : ν = μ := Set.mem_singleton_iff.mp (hball ▸ ⟨hnear, hν⟩)
  rw [heq, dist_comm, dist_eq_norm] at hlt
  exact lt_irrefl _ hlt

end ContinuousLinearMap

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean pseudospectra coincide with the open neighbourhoods of the spectrum at
all positive radii exactly for normal complex matrices. -/
theorem pseudospectrum_eq_iUnion_ball_iff_isStarNormal (A : Matrix ι ι ℂ) :
    (∀ ε > 0, (toEuclideanCLM (𝕜 := ℂ) A).pseudospectrum ε =
      ⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε) ↔ IsStarNormal A := by
  have hs : spectrum ℂ (toEuclideanCLM (𝕜 := ℂ) A) = spectrum ℂ A :=
    AlgEquiv.spectrum_eq (toEuclideanCLM (𝕜 := ℂ)).toAlgEquiv A
  rw [← hs, ContinuousLinearMap.pseudospectrum_eq_iUnion_ball_iff_isStarNormal]
  simp only [isStarNormal_iff, commute_iff_eq, ← map_star, ← map_mul]
  exact (toEuclideanCLM (𝕜 := ℂ)).injective.eq_iff

open scoped Matrix.Norms.L2Operator in
/-- **Bauer–Fike inclusion.** For a diagonalization by `V`, the Euclidean pseudospectrum
lies in open discs about the diagonal entries with radii scaled by the spectral condition
number of `V`. -/
theorem pseudospectrum_subset_iUnion_ball_conditionNumber {𝕜 : Type*} [RCLike 𝕜]
    {A V : Matrix ι ι 𝕜} {d : ι → 𝕜} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹)
    (ε : ℝ) : (toEuclideanCLM (𝕜 := 𝕜) A).pseudospectrum ε ⊆
      ⋃ i, Metric.ball (d i) (ε * TauCeti.conditionNumber V) := by
  intro z hz
  obtain ⟨Δ, hΔ, hspec⟩ :=
    (ContinuousLinearMap.mem_pseudospectrum_iff_exists_mem_spectrum_add _ _ _).mp hz
  have hdet := V.isUnit_iff_isUnit_det.mp hV
  let e := V.toEuclideanCLE hdet.ne_zero
  have hev (i : ι) : toEuclideanCLM (𝕜 := 𝕜) A (e (PiLp.single 2 i 1)) =
      d i • e (PiLp.single 2 i 1) := by
    have hd : toEuclideanCLM (𝕜 := 𝕜) (diagonal d) (PiLp.single 2 i 1) =
        d i • PiLp.single 2 i 1 := by
      rw [← PiLp.toLp_single, toEuclideanCLM_toLp, diagonal_mulVec_single,
        ← WithLp.toLp_smul, ← Pi.single_smul, smul_eq_mul]
    have hAV : A * V = V * diagonal d := by rw [hA, nonsing_inv_mul_cancel_right _ _ hdet]
    rw [← ContinuousLinearEquiv.coe_coe, coe_toEuclideanCLE, ← mul_apply_eq_comp, ← map_mul]
    rw [hAV, map_mul, mul_apply_eq_comp, hd, map_smul]
  obtain ⟨i, hi⟩ := ContinuousLinearMap.exists_norm_sub_le_cond_mul_norm_of_mem_spectrum
    _ e hev Δ hspec
  have : Nonempty ι := ⟨i⟩
  have he : (e.symm : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) =
      toEuclideanCLM (𝕜 := 𝕜) V⁻¹ := by
    exact ContinuousLinearMap.ext fun x ↦ by simp [e, toEuclideanCLM_apply]
  rw [he, coe_toEuclideanCLE, l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM,
    nonsing_inv_eq_ringInverse, ← TauCeti.conditionNumber_def] at hi
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, mul_comm ε]
  have hpos := zero_lt_one.trans_le (TauCeti.one_le_conditionNumber hV)
  exact hi.trans_lt (mul_lt_mul_of_pos_left hΔ hpos)

end Matrix
