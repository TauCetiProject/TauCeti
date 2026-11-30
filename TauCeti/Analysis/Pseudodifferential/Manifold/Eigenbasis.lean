/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Order.Northcott
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
import TauCeti.Geometry.Manifold.Sobolev.Smooth
import TauCeti.Topology.Algebra.Module.LinearPMap.CommonDomain

/-!
# Smooth eigenbases of self-adjoint elliptic operators on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, `μ` a finite measure on `M` with a smooth
positive density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and `P` an
elliptic classical pseudodifferential operator of positive order `m` on the complex-valued smooth
functions of `M` which is formally self-adjoint for `μ`:
`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P v⟫ dμ` for all smooth `u` and `v`. This file proves that `L²(M, μ)` has a
Hilbert basis of **smooth eigenfunctions** of `P`, with real eigenvalues of which only finitely
many lie in any bounded interval
(`TauCeti.IsClassicalElliptic.exists_hilbertBasis_toLp_eq_and_apply_eq_smul`). For instance, for
`P = -d²/dx²` on the circle `ℝ / 2πℤ` with `μ = dx`, the functions `exp(ikx)`, `k ∈ ℤ`, form such
a basis after normalization, with eigenvalues `k²`.

The realization of `P` in `L²(M, μ)` with domain the Sobolev space `H^m(M)` of a chart partition
(`TauCeti.chartSobolevRealization`) is self-adjoint
(`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`). It has **compact
resolvent** (`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`): at a
resolvent point `z`, the resolvent is the inverse of the bounded bijection
`z - P : H^m(M) → L²(M, μ)`, continuous by the open mapping theorem, followed by the injection
`H^m(M) → L²(M, μ)`, which is compact for `m > 0` by Rellich's theorem
(`TauCeti.isCompactOperator_chartSobolevToLp`). This needs no ellipticity once a resolvent point is
known (`TauCeti.hasCompactResolvent_chartSobolevRealization`); self-adjointness supplies the
resolvent point `i`. A self-adjoint operator with compact resolvent has a Hilbert basis of
eigenvectors with real eigenvalues
(`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`), and only finitely
many of them below any bound (`LinearPMap.HasCompactResolvent.northcott_norm_of_orthonormal`).

**Eigenvectors are smooth.** An element `x` of any Sobolev space `H^s(M)` on which the extension
of `P` acts as a scalar, `P x = a x`, is a smooth function
(`TauCeti.IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul`).
Indeed if `x ∈ H^r(M)`, then `P x = a x ∈ H^r(M)`, so elliptic regularity
(`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`) puts `x` in `H^{r + m}(M)`. As
`m > 0`, iterating puts `x` in every `H^t(M)`, and an element of every `H^t(M)` is smooth
(`TauCeti.mem_range_toChartSobolevSpace_iff`). The operator `P - a` is not used: for `m ∉ ℕ` it is
not a classical pseudodifferential operator of order `m`, since `a` has order `0`.

## Main results

* `TauCeti.IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul`:
  eigenvectors of an elliptic operator of positive order in any Sobolev space are smooth.
* `TauCeti.IsClassicalElliptic.exists_toLp_eq_of_chartSobolevRealization_eq_smul`: eigenvectors
  of its realization in `L²` are smooth.
* `TauCeti.hasCompactResolvent_chartSobolevRealization`: the realization of an operator of positive
  order with a resolvent point has compact resolvent.
* `TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`: so does the
  self-adjoint realization of a formally self-adjoint elliptic operator.
* `TauCeti.IsClassicalElliptic.exists_hilbertBasis_toLp_eq_and_apply_eq_smul`: `L²(M, μ)` has a
  Hilbert basis of smooth eigenfunctions of a formally self-adjoint elliptic operator of positive
  order, with real eigenvalues, finitely many in each bounded interval.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (the spectrum of an elliptic self-adjoint operator on a compact manifold, its
  eigenfunctions and compact resolvent).
* M. E. Taylor, *Partial Differential Equations II*, 2nd ed., Springer, 2011, Chapter 8, §2.
-/

public section

noncomputable section

open MeasureTheory Set OpenPartialHomeomorph
open scoped ENNReal NNReal ContDiff Manifold Distributions BesselPotentialSpace InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

/-! ### Eigenvectors in the Sobolev spaces are smooth -/

section Sobolev

variable {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}

/-- **Eigenvectors of an elliptic operator of positive order are smooth.** On a compact manifold,
let `P` be an elliptic classical pseudodifferential operator of order `m > 0`. If an element `x` of
the Sobolev space `H^s(M)` satisfies `P x = a x` in `H^t(M)` for some `t ≤ s - m`, then `x` is a
smooth function `u` with `P u = a u`. -/
theorem IsClassicalElliptic.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1) {s t : ℝ} (ht : t ≤ s - m)
    {x : chartSobolevSpace hc ψ s} {a : ℂ}
    (hx : chartSobolevExtension hc ψ hc ψ P s t x =
      a • chartSobolevInclusion hc ψ (ht.trans (sub_le_self s hm.le)) x) :
    ∃ u, P u = a • u ∧ toChartSobolevSpace hc ψ s u = x := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- If `x` lies in `H^r(M)`, the eigenvalue equation holds in `H^{r - m}(M)`.
  have heq {r : ℝ} (hsr : s ≤ r) {y : chartSobolevSpace hc ψ r}
      (hy : chartSobolevInclusion hc ψ hsr y = x) :
      chartSobolevExtension hc ψ hc ψ P r (r - m) y =
        a • chartSobolevInclusion hc ψ (sub_le_self r hm.le) y := by
    have htr : t ≤ r - m := by linarith
    refine chartSobolevInclusion_injective hc ψ htr ?_
    have h := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
        (hc' := hc) (φ := ψ) hP hψ hsr htr ht le_rfl) y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hy, hx, ← hy] at h
    rw [← h, map_smul, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      chartSobolevInclusion_comp_chartSobolevInclusion,
      chartSobolevInclusion_comp_chartSobolevInclusion]
  -- By elliptic regularity, `x` lies in `H^{s + k m}(M)` for every `k`.
  have hk (k : ℕ) : ∃ y : chartSobolevSpace hc ψ (s + k * m),
      chartSobolevInclusion hc ψ (le_add_of_nonneg_right (by positivity)) y = x := by
    induction k with
    | zero =>
      refine ⟨chartSobolevInclusion hc ψ (by simp) x, ?_⟩
      rw [← ContinuousLinearMap.comp_apply, chartSobolevInclusion_comp_chartSobolevInclusion,
        chartSobolevInclusion_self, one_apply_eq_self]
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      have hr : s + k * m ≤ s + (k + 1 : ℕ) * m := by push_cast; linarith
      obtain ⟨y', hy'⟩ := hPe.exists_chartSobolevInclusion_eq hP hψ hψ hr
        (y := chartSobolevInclusion hc ψ (by push_cast; linarith) (a • y)) <| by
          rw [heq _ hy, ← map_smul, ← ContinuousLinearMap.comp_apply,
            chartSobolevInclusion_comp_chartSobolevInclusion]
      refine ⟨y', ?_⟩
      rw [← hy, ← hy', ← ContinuousLinearMap.comp_apply,
        chartSobolevInclusion_comp_chartSobolevInclusion]
  -- So `x` lies in every `H^t(M)`, and is smooth.
  have hxt (r : ℝ) (hr : s ≤ r) : x ∈ range (chartSobolevInclusion hc ψ hr) := by
    obtain ⟨k, hk'⟩ := exists_nat_ge ((r - s) / m)
    have hrk : r ≤ s + k * m := by
      rw [div_le_iff₀ hm] at hk'
      linarith
    obtain ⟨y, hy⟩ := hk k
    refine ⟨chartSobolevInclusion hc ψ hrk y, ?_⟩
    rw [← hy, ← ContinuousLinearMap.comp_apply, chartSobolevInclusion_comp_chartSobolevInclusion]
  obtain ⟨u, rfl⟩ := (mem_range_toChartSobolevSpace_iff hc ψ hψ x).2 hxt
  refine ⟨u, toChartSobolevSpace_injective hc ψ hψ t ?_, rfl⟩
  rw [← chartSobolevExtension_toChartSobolevSpace_of_mem hP hψ ht, hx,
    LinearMap.rangeClosureMap_toRangeClosure, map_smul]

end Sobolev

/-! ### The realization in `L²` -/

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) {ι : Type*} [Fintype ι]
  {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

/-- **Eigenvectors of the realization are smooth.** Let `P` be an elliptic classical
pseudodifferential operator of order `m > 0` on a compact manifold. An element `f` of the domain
`H^m(M)` of its realization in `L²(M, μ)` with `P f = a f` is the class of a smooth function `u`
with `P u = a u`. -/
theorem IsClassicalElliptic.exists_toLp_eq_of_chartSobolevRealization_eq_smul
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    {f : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain} {a : ℂ}
    (hf : chartSobolevRealization hμ hc ψ hψ P hm.le f = a • (f : Lp ℂ 2 μ)) :
    ∃ u, P u = a • u ∧ ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) = f := by
  obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm.le).1 f.property
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm.le hx, ← hx, chartSobolevToLp_apply,
    ← map_smul] at hf
  obtain ⟨u, hu, rfl⟩ :=
    hPe.exists_toChartSobolevSpace_eq_of_chartSobolevExtension_eq_smul hm hψ
      (by linarith : (0 : ℝ) ≤ m - m) ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).injective hf)
  exact ⟨u, hu, by rw [← hx, chartSobolevToLp_toChartSobolevSpace]⟩

/-- **Compact resolvent.** On a compact manifold, the realization in `L²(M, μ)` with domain
`H^m(M)`, `m > 0`, of an operator `P` on the smooth functions has compact resolvent as soon as its
resolvent set is nonempty. -/
theorem hasCompactResolvent_chartSobolevRealization (hm : 0 < m) {z : ℂ}
    (hz : z ∈ (chartSobolevRealization hμ hc ψ hψ P hm.le).resolventSet) :
    (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent := by
  rw [chartSobolevRealization_def] at hz ⊢
  exact ContinuousLinearMap.hasCompactResolvent_domainOperator
    (isCompactOperator_chartSobolevToLp hc ψ hμ hψ hm)
    (ContinuousLinearMap.isInvertible_iff_bijective.2
      (ContinuousLinearMap.bijective_smul_sub_of_mem_resolventSet hz))

variable [NeZero n]

/-- **Self-adjoint elliptic operators have compact resolvent.** On a compact manifold modelled on
`ℝⁿ` with `n ≠ 0`, with a finite measure `μ` that has a smooth positive density, the realization
in `L²(M, μ)` with domain `H^m(M)` of a formally self-adjoint elliptic classical pseudodifferential
operator of order `m > 0` has compact resolvent. -/
theorem IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent :=
  TauCeti.hasCompactResolvent_chartSobolevRealization hμ hc ψ hψ hm
    (hPe.isSelfAdjoint_chartSobolevRealization hμ hc ψ hψ hm.le hPP).I_mem_resolventSet

include hμ in
/-- **Smooth eigenbasis of a self-adjoint elliptic operator.** Let `M` be a compact manifold
modelled on `ℝⁿ` with `n ≠ 0`, `μ` a finite measure with a smooth positive density, and `P` a
formally self-adjoint elliptic classical pseudodifferential operator of order `m > 0`. Then
`L²(M, μ)` has a Hilbert basis `bₖ` consisting of the classes of smooth functions `uₖ` with
`P uₖ = λₖ uₖ` for real `λₖ`, and only finitely many `k` have `|λₖ|` below any given bound. -/
theorem IsClassicalElliptic.exists_hilbertBasis_toLp_eq_and_apply_eq_smul
    (hPe : IsClassicalElliptic m P) (hm : 0 < m)
    (hPP : ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
      (u : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (lam : κ → ℝ),
      (∀ k, ContinuousMap.toLp 2 μ ℂ (u k : C(M, ℂ)) = b k) ∧
        (∀ k, P (u k) = (lam k : ℂ) • u k) ∧ Northcott fun k ↦ |lam k| := by
  -- Work with the realization of `P` for a chart partition of `M`.
  obtain ⟨N, c, ψ, hψ⟩ :=
    (isCompact_univ : IsCompact (univ : Set M)).exists_sum_cutoffPullback_eq_one
      (E := CoordinateSpace n)
  have hψ' (x : M) := hψ x (mem_univ x)
  have hc (i : Fin N) : chartAt (CoordinateSpace n) (c i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (c i)
  have hA := hPe.isSelfAdjoint_chartSobolevRealization hμ hc ψ hψ' hm.le hPP
  have hR := hPe.hasCompactResolvent_chartSobolevRealization hμ hc ψ hψ' hm hPP
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hR
  -- Each basis vector is smooth.
  have hu (k : κ) : ∃ u, P u = (lam k : ℂ) • u ∧ ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) = b k :=
    let ⟨hk, hAk⟩ := hb k
    hPe.exists_toLp_eq_of_chartSobolevRealization_eq_smul hμ hc ψ hψ' hm (f := ⟨b k, hk⟩) hAk
  choose u hPu hub using hu
  refine ⟨κ, b, u, lam, hub, hPu, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    hR.northcott_norm_of_orthonormal b.orthonormal (lam := fun k ↦ (lam k : ℂ)) hb

end TauCeti
