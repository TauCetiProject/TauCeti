/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.TrivialLineBundle
import TauCeti.Geometry.Manifold.ContMDiffMap.L2
import TauCeti.Geometry.Manifold.Sobolev.Smooth
import TauCeti.Topology.Algebra.Module.LinearPMap.CommonDomain

/-!
# The spectrum of an elliptic operator on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), and `P` a classical pseudodifferential operator of
order `m > 0`. Its realization in `L²(M, μ)` (`TauCeti.chartSobolevRealization`) is the unbounded
operator with domain the Sobolev space `H^m(M)` acting by `P`. This file proves that, for a
formally self-adjoint elliptic `P` in positive dimension `n`, this realization has
**compact resolvent**, and that `L²(M, μ)` has a Hilbert basis of **smooth eigenfunctions** of `P`
with real eigenvalues, only finitely many of which lie in any bounded set. This is the
eigenfunction expansion through which functions of such an operator, its powers among them, are
defined by their action on the eigenvalues. The results on the realization and on the eigenbasis
that use formal self-adjointness assume `n ≠ 0`; the others hold in every dimension.

* **Compact resolvent.** The domain `H^m(M)` embeds compactly in `L²(M, μ)` by Rellich's theorem
  (`TauCeti.isCompactOperator_chartSobolevToLp`), so the resolvent `(λ - P)⁻¹`, which maps
  `L²(M, μ)` boundedly onto `H^m(M)`, is compact at every point of the resolvent set. So the
  realization has compact resolvent exactly when its resolvent set is nonempty
  (`TauCeti.hasCompactResolvent_chartSobolevRealization_iff`), and its spectrum then meets every
  bounded set of `ℂ` in finitely many points
  (`TauCeti.finite_inter_spectrum_chartSobolevRealization`), and it consists of eigenvalues
  (`TauCeti.mem_spectrum_chartSobolevRealization_iff`). The resolvent set need not be
  nonempty for a general elliptic operator, but for `n ≠ 0` the realization of a formally
  self-adjoint elliptic operator is self-adjoint
  (`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`), so `i` lies in its
  resolvent set and it has compact resolvent
  (`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`).
* **Eigenfunctions are smooth.** If `P` is elliptic of order `m > 0` and `x ∈ H^s(M)` satisfies
  `P x = z x` in `H^r(M)` for some `z ∈ ℂ`, in any Sobolev orders with `r + m ≤ s`, then `x` is a
  smooth function
  (`TauCeti.IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul`).
  Elliptic regularity on the Sobolev scale
  (`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`) turns `x ∈ H^t(M)` into
  `P x = z x ∈ H^t(M)`, hence `x ∈ H^{t + m}(M)`; starting from `t = s` this puts `x` in every
  `H^{s + k m}(M)`, and an element of every Sobolev space is smooth
  (`TauCeti.mem_range_toChartSobolevSpace_iff`). Classical orders are compared only in integer
  steps (`TauCeti.classicalPseudodifferentialOperators_le`), so for a non-integer `m` the operator
  `P - z` is not a classical operator of order `m` in general, and the regularity of its kernel
  (`TauCeti.IsClassicalElliptic.ker_chartSobolevExtension`) does not apply directly. In particular
  the eigenvectors of the realization in `L²(M, μ)` are the classes of smooth eigenfunctions
  (`TauCeti.IsClassicalElliptic.exists_toLp_eq_of_chartSobolevRealization_eq_smul`).
* **Elliptic regularity in `L²`.** For an elliptic `P` of order `m ≥ 0`, an element `y` of the
  domain of the realization `A` and `t ≥ 0`, `A y ∈ H^t(M)` exactly when `y ∈ H^{t + m}(M)`
  (`TauCeti.IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff`). So the kernel of `A`
  lies in every `H^t(M)`
  (`TauCeti.IsClassicalElliptic.ker_chartSobolevRealization_subset_range_chartSobolevToLp`) and
  consists of smooth functions
  (`TauCeti.IsClassicalElliptic.exists_toLp_eq_of_mem_ker_chartSobolevRealization`).
* **The eigenbasis.** A self-adjoint operator with compact resolvent has a Hilbert basis of
  eigenvectors with real eigenvalues
  (`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`). For `n ≠ 0`
  and a formally self-adjoint elliptic `P` these eigenvectors are smooth eigenfunctions of `P`
  (`TauCeti.IsClassicalElliptic.exists_hilbertBasis_toLp_eq`). If the realization has compact
  resolvent, then for any orthonormal family of smooth eigenfunctions the eigenvalues in a bounded
  set are finitely many (`TauCeti.northcott_norm_of_orthonormal_toLp`), since the compact resolvent
  at a point `ζ` multiplies the eigenfunction for `λ` by `(ζ - λ)⁻¹` and sends an orthonormal
  family to a relatively compact set. So, for `n ≠ 0` and a formally self-adjoint elliptic `P`, each
  eigenvalue has finite multiplicity.
* **The spectrum on smooth functions.** For a formally self-adjoint elliptic `P` of positive order,
  in every dimension, `z - P` is bijective on the smooth functions unless `z` is an eigenvalue
  (`TauCeti.IsClassicalElliptic.hasEigenvalue_iff_mem_spectrum`), and the eigenvalues of `P` form a
  discrete subset of `ℂ` (`TauCeti.IsClassicalElliptic.finite_inter_spectrum`,
  `TauCeti.IsClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul`). They lie in `ℝ`
  (`TauCeti.IsClassicalElliptic.spectrum_subset_range_ofReal`), and in `[0, ∞)` if
  `0 ≤ ∫ ⟪P u, u⟫ dμ` for every smooth `u`
  (`TauCeti.IsClassicalElliptic.spectrum_subset_Ici_zero_of_nonneg`). These are the statements of
  `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum` for the trivial line bundle.

## Main results

* `TauCeti.hasCompactResolvent_chartSobolevRealization_iff`: for `m > 0`, the realization has
  compact resolvent exactly when its resolvent set is nonempty.
* `TauCeti.finite_inter_spectrum_chartSobolevRealization`: if the resolvent set is nonempty, the
  spectrum is discrete.
* `TauCeti.mem_spectrum_chartSobolevRealization_iff`: and it consists of eigenvalues.
* `TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`: for `n ≠ 0`, the
  realization of a formally self-adjoint elliptic operator of positive order has compact resolvent.
* `TauCeti.IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul`,
  `TauCeti.IsClassicalElliptic.exists_toLp_eq_of_chartSobolevRealization_eq_smul`: eigenfunctions
  of an elliptic operator of positive order in any Sobolev space, and in `L²`, are smooth.
* `TauCeti.IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff`: elliptic regularity
  of the realization in `L²`, for an elliptic operator of order `m ≥ 0`.
* `TauCeti.IsClassicalElliptic.exists_toLp_eq_of_mem_ker_chartSobolevRealization`: the kernel of
  the realization of an elliptic operator of order `m ≥ 0` consists of smooth functions.
* `TauCeti.IsClassicalElliptic.exists_hilbertBasis_toLp_eq`: for `n ≠ 0`, `L²(M, μ)` has a Hilbert
  basis of smooth eigenfunctions of a formally self-adjoint elliptic operator of positive order,
  with real eigenvalues.
* `TauCeti.northcott_norm_of_orthonormal_toLp`: if the realization has compact resolvent, the
  eigenvalues of an orthonormal family of smooth eigenfunctions lie in a bounded set only finitely
  often.
* `TauCeti.IsClassicalElliptic.hasEigenvalue_iff_mem_spectrum`,
  `TauCeti.IsClassicalElliptic.spectrum_subset_range_ofReal`,
  `TauCeti.IsClassicalElliptic.finite_inter_spectrum`: the spectrum on the smooth functions of a
  formally self-adjoint elliptic operator of positive order consists of eigenvalues, is real, and
  is discrete.
* `TauCeti.IsClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul`: such an operator has only
  finitely many eigenvalues in a bounded set.
* `TauCeti.IsClassicalElliptic.spectrum_subset_Ici_zero_of_nonneg`: the spectrum on the smooth
  functions of a nonnegative elliptic operator of positive order lies in `[0, ∞)`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (the spectrum of an elliptic operator on a compact manifold, Theorem 8.3, and the
  eigenbasis of a self-adjoint elliptic operator, Theorem 8.4).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, Theorem 5.8 (the spectral decomposition of a self-adjoint elliptic operator).
-/

public section

noncomputable section

open MeasureTheory Set OpenPartialHomeomorph
open scoped ComplexOrder ENNReal NNReal ContDiff Manifold Distributions BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ι : Type*} [Fintype ι]
  {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
  (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {m : ℝ}

/-! ### Compact resolvent -/

/-- **Compact resolvent of a realization of positive order.** For `m > 0`, the realization in
`L²(M, μ)` of an operator `P` with domain `H^m(M)` has compact resolvent exactly when its
resolvent set is nonempty: the domain embeds compactly in `L²(M, μ)`. -/
theorem hasCompactResolvent_chartSobolevRealization_iff (hm : 0 < m) :
    (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent ↔
      (chartSobolevRealization hμ hc ψ hψ P hm.le).continuousResolventSet.Nonempty := by
  refine ⟨LinearPMap.HasCompactResolvent.nonempty_continuousResolventSet, fun ⟨z, hz⟩ ↦ ?_⟩
  rw [chartSobolevRealization_def] at hz ⊢
  exact ContinuousLinearMap.hasCompactResolvent_domainOperator
    (isCompactOperator_chartSobolevToLp hc ψ hμ hψ hm)
    (ContinuousLinearMap.mem_continuousResolventSet_domainOperator_iff.1 hz)

/-- **The spectrum of a realization of positive order is discrete.** For `m > 0`, if the
realization in `L²(M, μ)` of an operator `P` with domain `H^m(M)` has a resolvent point, then its
spectrum meets every bounded set of `ℂ` in finitely many points. -/
theorem finite_inter_spectrum_chartSobolevRealization (hm : 0 < m)
    (h₀ : (chartSobolevRealization hμ hc ψ hψ P hm.le).continuousResolventSet.Nonempty) {s : Set ℂ}
    (hs : Bornology.IsBounded s) :
    (s ∩ (chartSobolevRealization hμ hc ψ hψ P hm.le).spectrum).Finite := by
  rw [chartSobolevRealization_def] at h₀ ⊢
  exact ContinuousLinearMap.finite_inter_spectrum_domainOperator
    (isCompactOperator_chartSobolevToLp hc ψ hμ hψ hm) h₀ hs

/-- **The spectrum of a realization of positive order consists of eigenvalues.** For `m > 0`, if
the realization in `L²(M, μ)` of an operator `P` with domain `H^m(M)` has a resolvent point, then
`z` lies in its spectrum exactly when it is an eigenvalue: the kernel of the shift by `z` is
nonzero. -/
theorem mem_spectrum_chartSobolevRealization_iff (hm : 0 < m)
    (h₀ : (chartSobolevRealization hμ hc ψ hψ P hm.le).continuousResolventSet.Nonempty) {z : ℂ} :
    z ∈ (chartSobolevRealization hμ hc ψ hψ P hm.le).spectrum ↔
      ((chartSobolevRealization hμ hc ψ hψ P hm.le).subScalar z).ker ≠ ⊥ := by
  rw [chartSobolevRealization_def] at h₀ ⊢
  exact ContinuousLinearMap.mem_spectrum_domainOperator_iff
    (isCompactOperator_chartSobolevToLp hc ψ hμ hψ hm) h₀

/-- **Formally self-adjoint elliptic operators have compact resolvent.** On a compact manifold
modelled on `ℝⁿ` with `n ≠ 0`, with a finite measure `μ` that has a smooth positive density, the
realization in `L²(M, μ)` with domain `H^m(M)` of a formally self-adjoint elliptic classical
pseudodifferential operator of order `m > 0` has compact resolvent. -/
theorem IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization [NeZero n] {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent :=
  (hasCompactResolvent_chartSobolevRealization_iff hμ hc ψ hψ P hm).2
    ⟨_,
      (hPe.isSelfAdjoint_chartSobolevRealization hμ hc ψ hψ hm.le hPP).I_mem_continuousResolventSet⟩

/-! ### Smoothness of eigenfunctions -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
include hψ in
/-- **Eigenfunctions of an elliptic operator are smooth.** On a compact manifold, let `P` be an
elliptic classical pseudodifferential operator of order `m > 0`, and let `r + m ≤ s`. If
`x ∈ H^s(M)` satisfies `P x = z x` in `H^r(M)` for some `z ∈ ℂ`, then `x` is a smooth function `u`
with `P u = z u`. -/
theorem IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m) {r s : ℝ} (hrs : r + m ≤ s) {z : ℂ}
    {x : chartSobolevSpace hc ψ s}
    (hx : chartSobolevExtension hc ψ hc ψ P s r x =
      z • chartSobolevInclusion hc ψ (by linarith) x) :
    ∃ u, P u = z • u ∧ toChartSobolevSpace hc ψ s u = x := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one hc ψ hψ
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- The equation `P x = z x` already holds in `H^{s - m}(M)`.
  replace hx : chartSobolevExtension hc ψ hc ψ P s (s - m) x =
      z • chartSobolevInclusion hc ψ (sub_le_self s hm.le) x := by
    have hr : r ≤ s - m := by linarith
    refine chartSobolevInclusion_injective hc ψ hr ?_
    have h := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
        (hc' := hc) (φ := ψ) hP hψ le_rfl hr hr le_rfl) x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, chartSobolevInclusion_self,
      one_apply_eq_self, hx] at h
    rw [← h, map_smul, chartSobolevInclusion_chartSobolevInclusion_apply]
  -- `x` lies in every `H^{s + k m}(M)`.
  have hxk (k : ℕ) : ∃ y : chartSobolevSpace hc ψ (s + k * m),
      chartSobolevInclusion hc ψ
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hm.le)) y = x := by
    induction k with
    | zero =>
      refine ⟨chartSobolevInclusion hc ψ (by simp) x, ?_⟩
      simp
    | succ k ih =>
      -- If `x ∈ H^{s + k m}(M)`, then `P x = z x ∈ H^{s + k m}(M)`, so `x ∈ H^{s + (k + 1) m}(M)`.
      obtain ⟨y, hy⟩ := ih
      have hk : s + (k + 1 : ℕ) * m - m ≤ s + k * m := by push_cast; linarith
      refine hPe.exists_chartSobolevInclusion_eq hψ hψ _
        (y := chartSobolevInclusion hc ψ hk (z • y)) ?_
      rw [hx, ← hy]
      simp
  -- So `x` lies in every Sobolev space, hence is smooth.
  obtain ⟨u, rfl⟩ := (mem_range_toChartSobolevSpace_iff hc ψ hψ x).2 fun t hst ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge ((t - s) / m)
    have hkt : t ≤ s + k * m := by rw [div_le_iff₀ hm] at hk; linarith
    obtain ⟨y, rfl⟩ := hxk k
    exact ⟨chartSobolevInclusion hc ψ hkt y, chartSobolevInclusion_chartSobolevInclusion_apply ..⟩
  refine ⟨u, toChartSobolevSpace_injective hc ψ hψ (s - m) ?_, rfl⟩
  rw [← chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ le_rfl, hx, map_smul]
  simp

/-- **Eigenvectors of the realization are smooth eigenfunctions.** On a compact manifold, let `P`
be an elliptic classical pseudodifferential operator of order `m > 0`. If an element `f` of the
domain of its realization in `L²(M, μ)` satisfies `P f = z f`, then `f` is the class of a smooth
function `u` with `P u = z u`. -/
theorem IsClassicalElliptic.exists_toLp_eq_of_chartSobolevRealization_eq_smul {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m) {z : ℂ}
    {f : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain}
    (hf : chartSobolevRealization hμ hc ψ hψ P hm.le f = z • (f : Lp ℂ 2 μ)) :
    ∃ u, P u = z • u ∧ ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) = f := by
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm.le).1 f.property
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm.le hx, ← hx, chartSobolevToLp_apply,
    ← map_smul] at hf
  obtain ⟨u, hPu, rfl⟩ := hPe.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul hc ψ
    hψ hm (zero_add m).le ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).injective hf)
  exact ⟨u, hPu, by rw [← hx, chartSobolevToLp_toChartSobolevSpace]⟩

/-! ### Elliptic regularity in `L²` -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
include hψ in
/-- Elliptic regularity on the Sobolev scale
(`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`), with the orders `s - m` and
`T - m` written as `r` and `t`. -/
private theorem IsClassicalElliptic.exists_chartSobolevInclusion_eq_of_add_eq {P}
    (hPe : IsClassicalElliptic m P) {r s t T : ℝ} (hrs : r + m = s) (htT : t + m = T)
    (hrt : r ≤ t) {x : chartSobolevSpace hc ψ s} {z : chartSobolevSpace hc ψ t}
    (hxz : chartSobolevExtension hc ψ hc ψ P s r x = chartSobolevInclusion hc ψ hrt z) :
    ∃ x' : chartSobolevSpace hc ψ T, chartSobolevInclusion hc ψ (by linarith) x' = x := by
  obtain rfl : r = s - m := by linarith
  obtain rfl : t = T - m := by linarith
  exact hPe.exists_chartSobolevInclusion_eq hψ hψ _ hxz

/-- **Elliptic regularity in `L²`.** On a compact manifold, let `P` be an elliptic classical
pseudodifferential operator of order `m ≥ 0`, with realization `A` in `L²(M, μ)` of domain
`H^m(M)`. For `y` in the domain of `A` and `t ≥ 0`, `A y ∈ H^t(M)` if and only if
`y ∈ H^{t + m}(M)`. -/
theorem IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t)
    (y : (chartSobolevRealization hμ hc ψ hψ P hm).domain) :
    chartSobolevRealization hμ hc ψ hψ P hm y ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) ↔
      (y : Lp ℂ 2 μ) ∈ range (chartSobolevToLp μ hc ψ hμ hψ (add_nonneg ht hm)) := by
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm).1 y.property
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm hx]
  constructor
  · -- If `P x ∈ H^t(M)`, then `x ∈ H^{t + m}(M)`.
    rintro ⟨z, hz⟩
    rw [chartSobolevToLp_apply] at hz
    obtain ⟨x', rfl⟩ := hPe.exists_chartSobolevInclusion_eq_of_add_eq hc ψ hψ (zero_add m) rfl ht
      ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).injective hz).symm
    exact ⟨x', by rw [← hx, chartSobolevToLp_chartSobolevInclusion]⟩
  · -- If `x ∈ H^{t + m}(M)`, then `P x ∈ H^t(M)`.
    rintro ⟨x', hx'⟩
    have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
    have hxx' : chartSobolevInclusion hc ψ (le_add_of_nonneg_left ht : m ≤ t + m) x' = x :=
      chartSobolevToLp_injective hc ψ hμ hψ hm (by rw [chartSobolevToLp_chartSobolevInclusion,
        hx', hx])
    refine ⟨chartSobolevExtension hc ψ hc ψ P (t + m) t x', ?_⟩
    rw [chartSobolevToLp_apply, ← hxx']
    congr 1
    exact (DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem hP hψ
        (le_add_of_nonneg_left ht) ht (by simp) (by simp)) x').symm

/-- **The kernel of the realization is regular.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m ≥ 0`. The kernel of its realization in
`L²(M, μ)` lies in `H^t(M)` for every `t ≥ 0`. -/
theorem IsClassicalElliptic.ker_chartSobolevRealization_subset_range_chartSobolevToLp {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).ker : Set (Lp ℂ 2 μ)) ⊆
      range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  intro f hf
  obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 hf
  -- `A y = 0` lies in `H^t(M)`, so `y ∈ H^{t + m}(M) ⊆ H^t(M)`.
  refine range_chartSobolevToLp_subset hc ψ hμ hψ ht (le_add_of_nonneg_right hm) ?_
  exact (hPe.chartSobolevRealization_apply_mem_range_iff hμ hc ψ hψ hm ht y).1
    ⟨0, by rw [hy, map_zero]⟩

/-- **The kernel of the realization consists of smooth functions.** On a compact manifold, let `P`
be an elliptic classical pseudodifferential operator of order `m ≥ 0`. Every element of the kernel
of its realization in `L²(M, μ)` is the class of a smooth function. -/
theorem IsClassicalElliptic.exists_toLp_eq_of_mem_ker_chartSobolevRealization {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m) {f : Lp ℂ 2 μ}
    (hf : f ∈ (chartSobolevRealization hμ hc ψ hψ P hm).ker) :
    ∃ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) = f :=
  (exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp hc ψ hμ hψ f).2 fun _ ht ↦
    hPe.ker_chartSobolevRealization_subset_range_chartSobolevToLp hμ hc ψ hψ hm ht hf

/-! ### The eigenbasis -/

/-- **The eigenvalues of orthonormal eigenfunctions are discrete.** If the realization in
`L²(M, μ)` of a classical pseudodifferential operator `P` of order `m ≥ 0` has compact resolvent,
for instance if `P` is formally self-adjoint and elliptic of positive order
(`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`), then for any smooth
functions `uₖ` orthonormal in `L²(M, μ)` with `P uₖ = λₖ uₖ`, only finitely many of the `λₖ` lie
in any bounded set. -/
theorem northcott_norm_of_orthonormal_toLp (hm : 0 ≤ m)
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent) {κ : Type*}
    {u : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hu : Orthonormal ℂ fun k ↦ ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (u k))) {lam : κ →
        ℂ}
    (hPu : ∀ k, P (u k) = lam k • u k) :
    Northcott fun k ↦ ‖lam k‖ :=
  h.northcott_norm_of_orthonormal hu fun k ↦
    ⟨toLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm (u k),
      chartSobolevRealization_toLp_of_eq_smul hμ hc ψ hψ P hm hP (hPu k)⟩

include hμ in
/-- For `n ≠ 0`, a chart partition of `M` in which the realization of a formally self-adjoint
elliptic operator of positive order is self-adjoint with compact resolvent. -/
private theorem IsClassicalElliptic.exists_chartSobolevRealization [NeZero n] {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ) :
    ∃ (N : ℕ) (c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n))
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
      (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1),
      IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm.le) ∧
        (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent := by
  obtain ⟨N, x, ρ, hρ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n) (M := M)
  have hx (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (x i)
  have hρ' (y : M) := hρ y (mem_univ y)
  exact ⟨N, _, hx, ρ, hρ', hPe.isSelfAdjoint_chartSobolevRealization hμ hx ρ hρ' hm.le hPP,
    hPe.hasCompactResolvent_chartSobolevRealization hμ hx ρ hρ' hm hPP⟩

include hμ in
/-- **The eigenfunction basis of a self-adjoint elliptic operator.** On a compact manifold
modelled on `ℝⁿ` with `n ≠ 0`, with a finite measure `μ` that has a smooth positive density, let
`P` be a formally self-adjoint elliptic classical pseudodifferential operator of order `m > 0`.
Then `L²(M, μ)` has a Hilbert basis consisting of the classes of smooth functions `uₖ` with
`P uₖ = λₖ uₖ` for real numbers `λₖ`, and only finitely many of the `λₖ` lie in any bounded set. -/
theorem IsClassicalElliptic.exists_hilbertBasis_toLp_eq [NeZero n] {P}
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
      (u : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (lam : κ → ℝ),
      (∀ k, b k = ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (u k)) ∧ P (u k) = (lam k : ℂ) •
          u k) ∧
        Northcott fun k ↦ |lam k| := by
  -- A chart partition of `M`, defining the realization of `P` in `L²(M, μ)`.
  obtain ⟨N, c, hc, ψ, hψ, hA, hK⟩ := hPe.exists_chartSobolevRealization hμ hm hPP
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- Its eigenbasis consists of smooth eigenfunctions.
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hK
  choose hbk hbP using hb
  choose u hPu hu using fun k ↦
    hPe.exists_toLp_eq_of_chartSobolevRealization_eq_smul hμ hc ψ hψ hm (f := ⟨b k, hbk k⟩)
      (hbP k)
  have hub : (fun k ↦ ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass (u k))) = b := funext hu
  refine ⟨κ, b, u, lam, fun k ↦ ⟨(hu k).symm, hPu k⟩, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    northcott_norm_of_orthonormal_toLp hμ hc ψ hψ P hm.le hP hK (hub ▸ b.orthonormal) hPu

/-! ### The spectrum on smooth functions -/

section SmoothSpectrum

variable {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  (hPe : IsClassicalElliptic m P) (hm : 0 < m)

omit [MeasurableSpace M] [BorelSpace M] in
include hPe in
/-- On a compact manifold, the operator on the trivial line bundle corresponding to an elliptic
operator of order `m` has order `m`. -/
private theorem IsClassicalElliptic.trivialLineBundleAlgEquiv_mem :
    trivialLineBundleAlgEquiv n M P ∈ sectionClassicalPseudodifferentialOperators m :=
  trivialLineBundleAlgEquiv_mem_sectionClassicalPseudodifferentialOperators_iff.2
    (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P))

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [BorelSpace M]
  [IsFiniteMeasure μ] in
/-- The fibre inner product of the trivial line bundle `M × ℂ` is that of `ℂ`, so the `L²` pairing
of the operator on sections corresponding to `P` with a section is the pairing of `P` with the
sections read as functions. -/
private theorem integral_inner_trivialLineBundleAlgEquiv
    (s t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯) :
    ∫ x, inner ℂ (trivialLineBundleAlgEquiv n M P s x) (t x) ∂μ =
      ∫ x, inner ℂ (P (ContMDiffSection.trivialEquiv s) x)
        (ContMDiffSection.trivialEquiv t x) ∂μ := by
  simp only [trivialLineBundleAlgEquiv_apply_apply, ContMDiffSection.trivialEquiv_apply]

section SelfAdjoint

variable (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
  ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P v x) ∂μ)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [BorelSpace M]
  [IsFiniteMeasure μ] in
include hPP in
/-- The operator on sections of the trivial line bundle corresponding to a formally self-adjoint `P`
is formally self-adjoint. -/
private theorem integral_inner_trivialLineBundleAlgEquiv_eq
    (s t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); ℂ, Bundle.Trivial M ℂ⟯) :
    ∫ x, inner ℂ (trivialLineBundleAlgEquiv n M P s x) (t x) ∂μ =
      ∫ x, inner ℂ (s x) (trivialLineBundleAlgEquiv n M P t x) ∂μ := by
  rw [integral_inner_trivialLineBundleAlgEquiv, hPP]
  simp only [trivialLineBundleAlgEquiv_apply_apply, ContMDiffSection.trivialEquiv_apply]

include hμ hPe hm hPP

/-- **The spectrum of a self-adjoint elliptic operator consists of eigenvalues.** On a compact
manifold, let `P` be a formally self-adjoint elliptic classical pseudodifferential operator of order
`m > 0` on functions. If `z` is not an eigenvalue of `P`, then `z - P` is bijective on the smooth
functions. -/
theorem IsClassicalElliptic.hasEigenvalue_iff_mem_spectrum {z : ℂ} :
    P.HasEigenvalue z ↔ z ∈ spectrum ℂ P := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  rw [← hasEigenvalue_trivialLineBundleAlgEquiv_iff,
    ← AlgEquiv.spectrum_eq (trivialLineBundleAlgEquiv n M) P]
  exact (isSectionClassicalElliptic_trivialLineBundleAlgEquiv_iff.2
    hPe).hasEigenvalue_iff_mem_spectrum hμ inferInstance hPe.trivialLineBundleAlgEquiv_mem hm
      (integral_inner_trivialLineBundleAlgEquiv_eq hPP)

/-- **The spectrum of a self-adjoint elliptic operator is real.** On a compact manifold, let `P` be
a formally self-adjoint elliptic classical pseudodifferential operator of order `m > 0` on
functions. Then `z - P` is bijective on the smooth functions for every `z ∉ ℝ`. -/
theorem IsClassicalElliptic.spectrum_subset_range_ofReal :
    spectrum ℂ P ⊆ range Complex.ofReal := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  rw [← AlgEquiv.spectrum_eq (trivialLineBundleAlgEquiv n M) P]
  exact (isSectionClassicalElliptic_trivialLineBundleAlgEquiv_iff.2
    hPe).spectrum_subset_range_ofReal hμ inferInstance hPe.trivialLineBundleAlgEquiv_mem hm
      (integral_inner_trivialLineBundleAlgEquiv_eq hPP)

/-- **The spectrum of a self-adjoint elliptic operator is discrete.** On a compact manifold, let `P`
be a formally self-adjoint elliptic classical pseudodifferential operator of order `m > 0` on
functions. Then `z - P` fails to be bijective on the smooth functions for only finitely many `z` in
any bounded set. -/
theorem IsClassicalElliptic.finite_inter_spectrum {s : Set ℂ} (hs : Bornology.IsBounded s) :
    (s ∩ spectrum ℂ P).Finite := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  rw [← AlgEquiv.spectrum_eq (trivialLineBundleAlgEquiv n M) P]
  exact (isSectionClassicalElliptic_trivialLineBundleAlgEquiv_iff.2
    hPe).finite_inter_spectrum hμ inferInstance hPe.trivialLineBundleAlgEquiv_mem hm
      (integral_inner_trivialLineBundleAlgEquiv_eq hPP) hs

/-- **The eigenvalues of a self-adjoint elliptic operator are discrete.** On a compact manifold
modelled on `ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `P` be a
formally self-adjoint elliptic classical pseudodifferential operator of order `m > 0`. Then a
bounded set `s ⊆ ℂ` contains only finitely many eigenvalues of `P`, the `z` with `P u = z u` for
some nonzero smooth function `u`. -/
theorem IsClassicalElliptic.finite_inter_setOf_exists_ne_zero_eq_smul {s : Set ℂ}
    (hs : Bornology.IsBounded s) :
    (s ∩ {z | ∃ u, u ≠ 0 ∧ P u = z • u}).Finite := by
  refine (hPe.finite_inter_spectrum hμ hm hPP hs).subset
    (inter_subset_inter_right _ fun z ⟨u, hu, hPu⟩ ↦ ?_)
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 hPu, hu⟩).mem_spectrum

end SelfAdjoint

include hμ hPe hm in
/-- **The spectrum of a nonnegative elliptic operator lies in `[0, ∞)`.** On a compact manifold, let
`P` be an elliptic classical pseudodifferential operator of order `m > 0` on functions with
`0 ≤ ∫ ⟪P u, u⟫ dμ` for every smooth `u`. Then `z - P` is bijective on the smooth functions for
every `z ∉ [0, ∞)`. -/
theorem IsClassicalElliptic.spectrum_subset_Ici_zero_of_nonneg
    (hnonneg : ∀ u, 0 ≤ ∫ x, inner ℂ (P u x) (u x) ∂μ) : spectrum ℂ P ⊆ Ici 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  rw [← AlgEquiv.spectrum_eq (trivialLineBundleAlgEquiv n M) P]
  exact (isSectionClassicalElliptic_trivialLineBundleAlgEquiv_iff.2
    hPe).spectrum_subset_Ici_zero_of_nonneg hμ inferInstance hPe.trivialLineBundleAlgEquiv_mem hm
      fun u ↦ by
        rw [integral_inner_trivialLineBundleAlgEquiv]
        exact hnonneg _

end SmoothSpectrum

end TauCeti
