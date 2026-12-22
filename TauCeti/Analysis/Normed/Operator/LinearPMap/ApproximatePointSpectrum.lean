/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# The approximate point spectrum of a partial linear map

A scalar `z` lies in the approximate point spectrum of a partial linear map `A` on a normed space
when there are unit vectors `x n` in the domain of `A` with `A (x n) - z • x n → 0`. Equivalently,
`z • I - A` is not bounded below on the domain of `A`. For an everywhere-defined bounded operator
this is `ContinuousLinearMap.approximatePointSpectrum`.

Every eigenvalue lies in the approximate point spectrum, which lies in the spectrum. Approximate
eigenvectors do not detect eigenvalues, because they need not converge. If `A` is closed and
approximate eigenvectors for `z` converge to a nonzero vector, then the limit is an eigenvector
(`LinearPMap.IsClosed.apply_eq_smul_of_tendsto`).

## Main results

* `LinearPMap.approximatePointSpectrum`: the approximate point spectrum.
* `LinearPMap.mem_approximatePointSpectrum_iff_forall_pos`,
  `LinearPMap.notMem_approximatePointSpectrum_iff`: the forms with `ε` and with a lower bound.
* `LinearPMap.pointSpectrum_subset_approximatePointSpectrum`,
  `LinearPMap.approximatePointSpectrum_subset_spectrum`: comparison with the other spectra.
* `LinearPMap.IsClosed.mem_pointSpectrum_of_tendsto`: convergent approximate eigenvectors.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Lemma 2.16.
-/

public section

open Filter Topology

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The **approximate point spectrum** of a partial linear map `A`: the scalars `z` for which there
are unit vectors `x n` in the domain of `A` with `A (x n) - z • x n → 0`. -/
def approximatePointSpectrum (A : E →ₗ.[𝕜] E) : Set 𝕜 :=
  {z | ∃ x : ℕ → A.domain, (∀ n, ‖(x n : E)‖ = 1) ∧
    Tendsto (fun n ↦ A (x n) - z • (x n : E)) atTop (𝓝 0)}

variable {A : E →ₗ.[𝕜] E} {z : 𝕜}

/-- Membership expressed by a sequence of unit approximate eigenvectors. -/
theorem mem_approximatePointSpectrum_iff :
    z ∈ A.approximatePointSpectrum ↔ ∃ x : ℕ → A.domain, (∀ n, ‖(x n : E)‖ = 1) ∧
      Tendsto (fun n ↦ A (x n) - z • (x n : E)) atTop (𝓝 0) :=
  Iff.rfl

/-- Unit approximate eigenvectors can equivalently be chosen to any prescribed accuracy. -/
theorem mem_approximatePointSpectrum_iff_forall_pos :
    z ∈ A.approximatePointSpectrum ↔
      ∀ ε > 0, ∃ x : A.domain, ‖(x : E)‖ = 1 ∧ ‖A x - z • (x : E)‖ < ε := by
  refine ⟨fun ⟨x, hx, hlim⟩ ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim.norm).2 ε (by simpa using hε)).exists
    exact ⟨x n, hx n, hn⟩
  · choose x hx hres using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hx, squeeze_zero_norm (fun n ↦ (hres n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- A scalar lies outside the approximate point spectrum exactly when `z • I - A` is bounded below
on the domain. -/
theorem notMem_approximatePointSpectrum_iff :
    z ∉ A.approximatePointSpectrum ↔
      ∃ c > 0, ∀ x : A.domain, c * ‖(x : E)‖ ≤ ‖z • (x : E) - A x‖ := by
  rw [mem_approximatePointSpectrum_iff_forall_pos]
  push Not
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases eq_or_ne (x : E) 0 with hx | hx
    · simp [hx]
    have hle := h ((‖(x : E)‖⁻¹ : 𝕜) • x) (norm_smul_inv_norm hx)
    have hres : A ((‖(x : E)‖⁻¹ : 𝕜) • x) - z • (((‖(x : E)‖⁻¹ : 𝕜) • x : A.domain) : E) =
        (‖(x : E)‖⁻¹ : 𝕜) • (A x - z • (x : E)) := by
      simp only [LinearPMap.map_smul, Submodule.coe_smul, smul_sub, smul_comm z]
    have hnorm : ‖(‖(x : E)‖⁻¹ : 𝕜)‖ = ‖(x : E)‖⁻¹ := by simp
    rw [hres, norm_smul, hnorm, ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.2 hx)] at hle
    rwa [norm_sub_rev]
  · simpa [hx, norm_sub_rev] using h x

/-- Every eigenvalue lies in the approximate point spectrum. -/
theorem pointSpectrum_subset_approximatePointSpectrum :
    A.pointSpectrum ⊆ A.approximatePointSpectrum := by
  intro z hz
  obtain ⟨x, hx, hAx⟩ := mem_pointSpectrum_iff_exists.1 hz
  by_contra h
  obtain ⟨c, hc, hle⟩ := notMem_approximatePointSpectrum_iff.1 h
  have := hle x
  rw [hAx, sub_self, norm_zero] at this
  exact (mul_pos hc (norm_pos_iff.2 hx)).not_ge this

/-- The approximate point spectrum lies in the spectrum: a resolvent of `A` at `z` bounds
`z • I - A` below. -/
theorem approximatePointSpectrum_subset_spectrum : A.approximatePointSpectrum ⊆ A.spectrum := by
  intro z hz
  refine (A.mem_spectrum_iff z).2 fun hr ↦ ?_
  obtain ⟨x, hx, hlim⟩ := hz
  -- The resolvent sends `A (x n) - z • x n → 0` to `-x n`, of norm `1`.
  have h := (((A.resolvent z).continuous.tendsto 0).comp hlim).norm
  have hx' (n : ℕ) : ‖A.resolvent z (A (x n) - z • (x n : E))‖ = 1 := by
    rw [← neg_sub, _root_.map_neg, (isResolventAt_resolvent hr).apply_smul_sub, norm_neg, hx]
  simp only [Function.comp_def, hx', _root_.map_zero, norm_zero, tendsto_const_nhds_iff] at h
  exact one_ne_zero h

/-- **Convergent approximate eigenvectors.** If `A` is closed and vectors `x n` of its domain
converge to `y` with `A (x n) - z • x n → 0`, then `y` lies in the domain and `A y = z • y`. -/
theorem IsClosed.apply_eq_smul_of_tendsto (hA : A.IsClosed) {x : ℕ → A.domain} {y : E}
    (hx : Tendsto (fun n ↦ (x n : E)) atTop (𝓝 y))
    (hlim : Tendsto (fun n ↦ A (x n) - z • (x n : E)) atTop (𝓝 0)) :
    ∃ hy : y ∈ A.domain, A ⟨y, hy⟩ = z • y := by
  have hAx : Tendsto (fun n ↦ A (x n)) atTop (𝓝 (z • y)) := by
    simpa using hlim.add (hx.const_smul z)
  exact hA.mem_domain_of_tendsto (fun n ↦ (x n).property) hx hAx

/-- If `A` is closed and approximate eigenvectors for `z` converge to a nonzero vector, then `z` is
an eigenvalue. -/
theorem IsClosed.mem_pointSpectrum_of_tendsto (hA : A.IsClosed) {x : ℕ → A.domain} {y : E}
    (hy : y ≠ 0) (hx : Tendsto (fun n ↦ (x n : E)) atTop (𝓝 y))
    (hlim : Tendsto (fun n ↦ A (x n) - z • (x n : E)) atTop (𝓝 0)) : z ∈ A.pointSpectrum := by
  obtain ⟨hyA, hAy⟩ := hA.apply_eq_smul_of_tendsto hx hlim
  exact mem_pointSpectrum_iff_exists.2 ⟨⟨y, hyA⟩, hy, hAy⟩

/-- For an everywhere-defined bounded operator, the approximate point spectrum is that of the
operator. -/
@[simp]
theorem _root_.ContinuousLinearMap.approximatePointSpectrum_toPMap_top (T : E →L[𝕜] E) :
    ((T : E →ₗ[𝕜] E).toPMap ⊤).approximatePointSpectrum = T.approximatePointSpectrum := by
  ext z
  rw [mem_approximatePointSpectrum_iff_forall_pos, T.mem_approximatePointSpectrum_iff_forall_pos]
  simp only [Subtype.exists, LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe,
    LinearMap.toPMap_domain, Submodule.mem_top, exists_true_left]

end LinearPMap
