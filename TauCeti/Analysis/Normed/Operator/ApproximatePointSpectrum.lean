/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.ApproximatePointSpectrum
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Approximate-point spectrum of bounded operators

The approximate-point spectrum consists of scalars admitting a sequence of unit vectors
whose eigenvector residuals tend to zero. Equivalently, the shifted operator has no positive
norm lower bound. This distinguishes being bounded below from being surjective, and is useful
for spectral computations on sequence spaces, where approximate eigenvectors need not converge.

We work over either real or complex scalars. No completeness is needed for the definition,
the lower-bound characterization, or the inclusions of eigenvalues and into the spectrum.
Completeness is used for the inclusion of the boundary of the spectrum. The two forms of membership,
with prescribed accuracy and with a lower bound, are the everywhere-defined case of those for
partial linear maps (`LinearPMap.approximatePointSpectrum`).

## References

* J. B. Conway, *A Course in Functional Analysis*, second edition, Chapter VII,
  approximate-point spectrum.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The approximate-point spectrum of a bounded operator: eigenvector residuals tend to zero
along a sequence of unit vectors. In the zero space this set is empty. -/
def approximatePointSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {z | ∃ x : ℕ → E, (∀ n, ‖x n‖ = 1) ∧
    Tendsto (fun n ↦ T (x n) - z • x n) atTop (𝓝 0)}

/-- Membership expressed by a sequence of unit approximate eigenvectors. -/
theorem mem_approximatePointSpectrum_iff (T : E →L[𝕜] E) (z : 𝕜) :
    z ∈ T.approximatePointSpectrum ↔
      ∃ x : ℕ → E, (∀ n, ‖x n‖ = 1) ∧
        Tendsto (fun n ↦ T (x n) - z • x n) atTop (𝓝 0) := Iff.rfl

/-- The approximate-point spectrum of a bounded operator is that of the operator regarded as an
everywhere-defined partial linear map. -/
@[simp]
theorem approximatePointSpectrum_toPMap_top (T : E →L[𝕜] E) :
    ((T : E →ₗ[𝕜] E).toPMap ⊤).approximatePointSpectrum = T.approximatePointSpectrum := by
  ext z
  rw [LinearPMap.mem_approximatePointSpectrum_iff, mem_approximatePointSpectrum_iff]
  exact ⟨fun ⟨x, hx, hlim⟩ ↦ ⟨fun n ↦ x n, hx, by simpa using hlim⟩,
    fun ⟨x, hx, hlim⟩ ↦ ⟨fun n ↦ ⟨x n, by simp⟩, hx, by simpa using hlim⟩⟩

/-- Unit approximate eigenvectors can equivalently be chosen to any prescribed accuracy. -/
theorem mem_approximatePointSpectrum_iff_forall_pos (T : E →L[𝕜] E) (z : 𝕜) :
    z ∈ T.approximatePointSpectrum ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ = 1 ∧ ‖T x - z • x‖ < ε := by
  rw [← approximatePointSpectrum_toPMap_top, LinearPMap.mem_approximatePointSpectrum_iff_forall_pos]
  simp

/-- Outside the approximate-point spectrum, the shifted operator is bounded below.
There is no assertion of surjectivity. -/
theorem notMem_approximatePointSpectrum_iff (T : E →L[𝕜] E) (z : 𝕜) :
    z ∉ T.approximatePointSpectrum ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖T x - z • x‖ := by
  rw [← approximatePointSpectrum_toPMap_top, LinearPMap.notMem_approximatePointSpectrum_iff]
  simp [norm_sub_rev]

/-- Every eigenvalue of `T` lies in its approximate-point spectrum. -/
theorem mem_approximatePointSpectrum_of_hasEigenvalue (T : E →L[𝕜] E) {z : 𝕜}
    (hz : Module.End.HasEigenvalue T.toLinearMap z) : z ∈ T.approximatePointSpectrum := by
  obtain ⟨x, hx, hx0⟩ := hz.exists_hasEigenvector
  have heig : T x = z • x := (Module.End.mem_eigenspace_iff.mp hx)
  rw [mem_approximatePointSpectrum_iff_forall_pos]
  intro ε hε
  refine ⟨(‖x‖⁻¹ : 𝕜) • x, norm_smul_inv_norm hx0, ?_⟩
  have hres : T ((‖x‖⁻¹ : 𝕜) • x) - z • ((‖x‖⁻¹ : 𝕜) • x) = 0 := by
    rw [map_smul, heig, smul_comm z, sub_self]
  simpa only [hres, norm_zero] using hε

/-- Unit approximate eigenvectors obstruct a bounded inverse. -/
theorem approximatePointSpectrum_subset_spectrum (T : E →L[𝕜] E) :
    T.approximatePointSpectrum ⊆ spectrum 𝕜 T := by
  intro z hz
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  obtain ⟨x, hx, hlim⟩ := hz
  have hbound (n : ℕ) : 1 ≤ ‖(↑u⁻¹ : E →L[𝕜] E)‖ * ‖T (x n) - z • x n‖ := by
    have h := (isInvertible_iff_isUnit.mpr u.isUnit).norm_le_norm_inverse_mul_norm (x n)
    rwa [← ringInverse_eq_inverse, Ring.inverse_unit, hu, hx, sub_apply, algebraMap_apply,
      norm_sub_rev] at h
  have hzero : Tendsto (fun n ↦ ‖(↑u⁻¹ : E →L[𝕜] E)‖ *
      ‖T (x n) - z • x n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hlim.norm
  have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto hzero (Eventually.of_forall hbound)
  norm_num at hcontra

/-- The approximate-point spectrum of an operator on the zero space is empty. -/
@[simp]
theorem approximatePointSpectrum_eq_empty_of_subsingleton [Subsingleton E] (T : E →L[𝕜] E) :
    T.approximatePointSpectrum = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨x, hx, -⟩
  have hzero : x 0 = 0 := Subsingleton.elim _ _
  have h := hx 0
  simp only [hzero, norm_zero, zero_ne_one] at h

/-- The approximate-point spectrum is closed, even for an incomplete space. -/
theorem isClosed_approximatePointSpectrum (T : E →L[𝕜] E) :
    IsClosed T.approximatePointSpectrum := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  rw [mem_approximatePointSpectrum_iff_forall_pos]
  intro ε hε
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (by positivity)
  obtain ⟨x, hx, hres⟩ :=
    (mem_approximatePointSpectrum_iff_forall_pos T w).mp hw (ε / 2) (by positivity)
  refine ⟨x, hx, ?_⟩
  have h := norm_sub_le_norm_sub_add_norm_sub (T x) (w • x) (z • x)
  rw [← sub_smul, norm_smul, hx, mul_one, norm_sub_rev w z] at h
  rw [dist_eq_norm] at hzw
  linarith

/-- Every boundary point of the spectrum admits unit approximate eigenvectors. -/
theorem frontier_spectrum_subset_approximatePointSpectrum [CompleteSpace E]
    (T : E →L[𝕜] E) : frontier (spectrum 𝕜 T) ⊆ T.approximatePointSpectrum := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [spectrum.of_subsingleton]
  intro z hz
  by_contra hnot
  obtain ⟨c, hc, hbound⟩ := (T.notMem_approximatePointSpectrum_iff z).mp hnot
  have hzcl : z ∈ closure (spectrum 𝕜 T)ᶜ := by
    rw [closure_compl]
    exact hz.2
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hzcl (c / 4) (by positivity)
  have huw : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) w - T) := by
    have hnotw : w ∉ spectrum 𝕜 T := hw
    simpa only [spectrum.mem_iff, not_not] using hnotw
  have hdist : ‖(algebraMap 𝕜 (E →L[𝕜] E) z - T) -
      (algebraMap 𝕜 (E →L[𝕜] E) w - T)‖ < c / 2 := by
    rw [sub_sub_sub_cancel_right, ← map_sub, norm_algebraMap', ← dist_eq_norm]
    linarith
  have hzunit := isUnit_of_forall_mul_norm_le_of_norm_sub_lt
    (fun x ↦ by simpa only [sub_apply, algebraMap_apply, norm_sub_rev] using hbound x)
    huw hdist
  exact (spectrum.mem_iff.mp ((spectrum.isClosed 𝕜 T).frontier_subset hz)) hzunit

end ContinuousLinearMap
