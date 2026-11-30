/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum

/-!
# Sobolev domains of the powers of an elliptic operator on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `P` an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(M, μ)`, with domain `H^m(M)` (`TauCeti.chartSobolevRealization`), is
self-adjoint with compact resolvent. This holds when `n ≠ 0`, `P` is formally self-adjoint and
`m > 0` (`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`,
`TauCeti.IsClassicalElliptic.hasCompactResolvent_chartSobolevRealization`). If `A` is moreover
strictly positive, `0 ≤ re ⟪A u, u⟫` with `ker A = 0`, it has spectral powers `A^{-s} = G^s`,
where `G = A⁻¹` is its Green operator (`LinearPMap.negPow`), and `A^s`, the inverse of `A^{-s}`
on its range (`LinearPMap.posPow`). A typical example is `1 + Δ` for the Laplacian `Δ` of a
Riemannian metric, with `m = 2`.

This file identifies the domains of the integer powers with the Sobolev spaces:

`dom A^k = H^{k m}(M)` for every `k : ℕ`

(`TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`), and the graph
norm of `A^k` with the norm of `H^{k m}(M)`: there is `C` with `‖x‖_{H^{k m}} ≤ C ‖A^k x‖` and
`‖A^k x‖ ≤ C ‖x‖_{H^{k m}}` (`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast`).
Equivalently, `A^{-k}` is an isomorphism of `L²(M, μ)` onto `H^{k m}(M)`
(`TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow`). On a
smooth function `u`, `A^k u` is the class of `P^k u`
(`TauCeti.IsClassicalElliptic.posPow_natCast_chartSobolevRealization_toLp`). For instance, on the
circle with `A = 1 - ∂²`, `dom A^k = H^{2 k}`, and `‖A^k u‖`, the `ℓ²` norm of the Fourier
coefficients `(1 + j²)^k û(j)`, is equivalent to the norm of `H^{2 k}`.

Without any hypothesis on the kernel, the Green operator `G` gains exactly `m` orders: by elliptic
regularity in `L²` (`TauCeti.IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff`),
and since the kernel of `A` lies in every `H^t(M)`
(`TauCeti.IsClassicalElliptic.ker_chartSobolevRealization_subset_range_chartSobolevToLp`), for
`t ≥ 0` we have `G f ∈ H^{t + m}(M)` if and only if `f ∈ H^t(M)`, and `G ^ k f ∈ H^{t + k m}(M)`
if and only if `f ∈ H^t(M)`
(`TauCeti.IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff`).

For real `s ≥ 0`, the domain of `A ^ s` is contained in `H^{j m}(M)` for natural `j ≤ s` and
contains `H^{k m}(M)` for natural `k ≥ s`
(`TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization_subset_range`,
`TauCeti.IsClassicalElliptic.range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization`).
If `m > 0`, every power `A^{-s}` and `A^s`, `s ≥ 0`, maps smooth functions to smooth functions,
and smooth functions lie in the domain of every `A^s`
(`TauCeti.IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp`,
`TauCeti.IsClassicalElliptic.toLp_mem_domain_posPow_chartSobolevRealization`,
`TauCeti.IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp`): a smooth
function lies in every `H^{k m}(M)`, so it is `A^{-k} g` for some `g ∈ L²(M, μ)`, and the powers
of `A` commute.

The positivity hypothesis enters only through `A^{-k} = G^k`; the description of the range of
`G^k` (`TauCeti.IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization`) needs only
`ker A = 0`. It follows by induction on `k` from elliptic regularity on the Sobolev scale
(`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`): if `x ∈ H^s(M)` with `s ≥ 0`,
then `G x ∈ H^m(M)` satisfies `P (G x) = x ∈ H^s(M)`, so `G x ∈ H^{s + m}(M)`
(`TauCeti.IsClassicalElliptic.exists_chartSobolevToLp_eq_greenOperator`). Conversely if
`y ∈ H^{s + m}(M)`, then `P y ∈ H^s(M)` and `y = G (P y)`.

## Main results

* `TauCeti.IsClassicalElliptic.exists_chartSobolevToLp_eq_greenOperator`: the Green operator maps
  `H^s(M)` into `H^{s + m}(M)`.
* `TauCeti.IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff`: `G^k`
  gains exactly `k m` orders on every `H^t(M)`, `t ≥ 0`.
* `TauCeti.IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization`: the range of
  `G^k` is `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`: the domain of
  `A^k` is `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.posPow_natCast_chartSobolevRealization_toLp`: on smooth
  functions, `A^k` is `P^k`.
* `TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow`:
  `A^{-k}` is an isomorphism of `L²(M, μ)` onto `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast`: the norm of
  `H^{k m}(M)` is equivalent to the graph norm `‖A^k x‖` of `A^k`.
* `TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization_subset_range`,
  `TauCeti.IsClassicalElliptic.range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization`:
  the domains of the real powers lie between consecutive integer levels.
* `TauCeti.IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp`,
  `TauCeti.IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp`: for `m > 0`,
  the powers of `A` preserve smoothness.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator) and Chapter I, §8 (elliptic operators on a
  compact manifold as closed operators in `L²`).
-/

public section

noncomputable section

open MeasureTheory Set OpenPartialHomeomorph
open scoped ENNReal NNReal ContDiff Manifold Distributions BesselPotentialSpace InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ} {ι : Type*} [Fintype ι]
  {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

section Green

variable {hm : 0 ≤ m} (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)

/-! ### The Green operator gains `m` derivatives -/

omit [MeasurableSpace M] [BorelSpace M] in
variable (hψ) in
include hψ in
/-- Elliptic regularity on the Sobolev scale, with the orders given by equations: if `P` maps
`w ∈ H^s(M)` into `H^σ(M) ⊆ H^r(M)`, where `r + m = s`, then `w` lies in `H^{σ + m}(M)`. -/
private theorem IsClassicalElliptic.exists_chartSobolevInclusion_eq_of_extension_eq
    (hPe : IsClassicalElliptic m P) {r s σ t : ℝ} (hrs : r + m = s) (hσt : σ + m = t)
    (hrσ : r ≤ σ) {w : chartSobolevSpace hc ψ s} {x : chartSobolevSpace hc ψ σ}
    (hwx : chartSobolevExtension hc ψ hc ψ P s r w = chartSobolevInclusion hc ψ hrσ x) :
    ∃ y : chartSobolevSpace hc ψ t, chartSobolevInclusion hc ψ (by linarith) y = w := by
  obtain rfl : r = s - m := by linarith
  obtain rfl : σ = t - m := by linarith
  exact hPe.exists_chartSobolevInclusion_eq
    (hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)) hψ hψ _ hwx

/-- **The Green operator gains `m` derivatives.** Let `P` be elliptic of order `m ≥ 0`, with a
self-adjoint injective realization `A` in `L²(M, μ)` that has compact resolvent. For `s ≥ 0`, the
Green operator `G = A⁻¹` maps the image in `L²(M, μ)` of `x ∈ H^s(M)` to the image of some
`y ∈ H^{s + m}(M)`. -/
theorem IsClassicalElliptic.exists_chartSobolevToLp_eq_greenOperator
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s + m = t) (x : chartSobolevSpace hc ψ s) :
    ∃ y : chartSobolevSpace hc ψ t, chartSobolevToLp μ hc ψ hμ hψ (by linarith) y =
      (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h
        (chartSobolevToLp μ hc ψ hμ hψ hs x) := by
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  -- `G x = w` for some `w ∈ H^m(M)`, and `P w = x`, read in `H⁰(M)`.
  obtain ⟨w, hw⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ P hm).1
    (A.greenOperator_mem_domain hA h (chartSobolevToLp μ hc ψ hμ hψ hs x))
  have hPw := A.apply_greenOperator_of_ker_eq_bot hA h hker (chartSobolevToLp μ hc ψ hμ hψ hs x)
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm hw, chartSobolevToLp_apply] at hPw
  -- So `P w ∈ H^s(M)`, and elliptic regularity puts `w` in `H^{s + m}(M)`.
  obtain ⟨y, rfl⟩ := hPe.exists_chartSobolevInclusion_eq_of_extension_eq hψ (zero_add m) hst hs
    ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).injective hPw)
  refine ⟨y, ?_⟩
  rw [← hw, chartSobolevToLp_chartSobolevInclusion]

/-- **The Green operator gains exactly `m` orders.** On a compact manifold, let `P` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(M, μ)` is self-adjoint with compact resolvent, and let `G` be its Green operator. For
`f ∈ L²(M, μ)` and `t ≥ 0`, `G f ∈ H^{t + m}(M)` if and only if `f ∈ H^t(M)`. -/
theorem IsClassicalElliptic.greenOperator_chartSobolevRealization_mem_range_iff
    (hPe : IsClassicalElliptic m P) {t : ℝ} (ht : 0 ≤ t) (f : Lp ℂ 2 μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h f ∈
        range (chartSobolevToLp μ hc ψ hμ hψ (add_nonneg ht hm)) ↔
      f ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  have := h.hasOrthogonalProjection_ker
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  -- `A (G f) = f - Π f`, where the projection `Π f` onto the kernel of `A` is smooth.
  rw [← hPe.chartSobolevRealization_apply_mem_range_iff hμ hc ψ hψ hm ht
      ⟨_, A.greenOperator_mem_domain hA h f⟩, LinearPMap.apply_greenOperator]
  obtain ⟨w, hw⟩ := hPe.ker_chartSobolevRealization_subset_range_chartSobolevToLp hμ hc ψ hψ hm
    ht (A.ker.starProjection_apply_mem f)
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z + w, by rw [map_add, hz, hw, sub_add_cancel]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z - w, by rw [map_sub, hz, hw]⟩

/-- **The powers of the Green operator.** On a compact manifold, let `P` be an elliptic classical
pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)` is self-adjoint
with compact resolvent, and let `G` be its Green operator. For `f ∈ L²(M, μ)`, `t ≥ 0` and every
natural number `k`, `G ^ k f ∈ H^{t + k m}(M)` if and only if `f ∈ H^t(M)`. -/
theorem IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff
    (hPe : IsClassicalElliptic m P) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (f : Lp ℂ 2 μ) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k) f ∈
        range (chartSobolevToLp μ hc ψ hμ hψ
          (add_nonneg ht (mul_nonneg k.cast_nonneg hm))) ↔
      f ∈ range (chartSobolevToLp μ hc ψ hμ hψ ht) := by
  induction k generalizing t f with
  | zero =>
    rw [pow_zero, one_apply_eq_self,
      range_chartSobolevToLp_congr hc ψ hμ hψ (show t + ((0 : ℕ) : ℝ) * m = t by simp) _ ht]
  | succ k ih =>
    -- `G ^ (k + 1) f = G ^ k (G f)`, and `t + (k + 1) m = (t + m) + k m`.
    rw [pow_succ, mul_apply_eq_comp,
      range_chartSobolevToLp_congr hc ψ hμ hψ
        (show t + ((k + 1 : ℕ) : ℝ) * m = t + m + k * m by push_cast; ring) _
        (add_nonneg (add_nonneg ht hm) (mul_nonneg k.cast_nonneg hm)),
      ih (add_nonneg ht hm), hPe.greenOperator_chartSobolevRealization_mem_range_iff hA h ht]

/-! ### The range of `G^k` -/

/-- The range of `G^k` is `H^t(M)` for `t = k m`, stated for every `t` with `k m = t` so that the
induction can change the Sobolev order. -/
private theorem IsClassicalElliptic.range_greenOperator_pow_eq_of_eq
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hkt : k * m = t) :
    LinearMap.range (((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k :
        Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ ht : chartSobolevSpace hc ψ t →ₗ[ℂ] _) := by
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  set G := A.greenOperator hA h
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  induction k generalizing t with
  | zero =>
    -- `G^0 = 1` and `H⁰(M) = L²(M, μ)`: both ranges are everything.
    obtain rfl : t = 0 := by simpa using hkt.symm
    rw [pow_zero, chartSobolevToLp_zero, LinearMap.range_eq_top.2 fun f ↦ ⟨f, by simp⟩]
    exact (LinearMap.range_eq_top.2 (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).surjective).symm
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
    have hkm : k * m + m = t := by push_cast at hkt; linarith
    specialize ih hk rfl
    ext f
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · -- `G^{k + 1} g = G (G^k g)`, where `G^k g ∈ H^{k m}(M)`, so it lies in `H^{k m + m}(M)`.
      rintro ⟨g, rfl⟩
      have hg : (G ^ k) g ∈ LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ hk :
          chartSobolevSpace hc ψ (k * m) →ₗ[ℂ] _) := by
        rw [← ih]
        exact LinearMap.mem_range_self _ g
      obtain ⟨x, hx⟩ := hg
      simp only [ContinuousLinearMap.coe_coe] at hx
      obtain ⟨y, hy⟩ := hPe.exists_chartSobolevToLp_eq_greenOperator hA h hker hk hkm x
      exact ⟨y, by rw [hy, hx, pow_succ', mul_apply_eq_comp]⟩
    · -- If `y ∈ H^t(M)`, then `P y ∈ H^{k m}(M)` is `G^k g`, and `y = G (P y) = G^{k + 1} g`.
      rintro ⟨y, rfl⟩
      have hy := chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm
        (chartSobolevInclusion hc ψ (by linarith : m ≤ t) y)
      -- `P` maps `y ∈ H^t(M)` into `H^{k m}(M)`, compatibly with `H^t(M) ⊆ H^m(M)`.
      have hPy : chartSobolevExtension hc ψ hc ψ P m 0
          (chartSobolevInclusion hc ψ (by linarith : m ≤ t) y) =
            chartSobolevInclusion hc ψ hk (chartSobolevExtension hc ψ hc ψ P t (k * m) y) :=
        DFunLike.congr_fun
          (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
            hP hψ (by linarith) hk (by linarith) (by linarith)) y
      obtain ⟨g, hg⟩ : A ⟨_, hy⟩ ∈ LinearMap.range ((G ^ k : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
          Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) := by
        rw [ih, chartSobolevRealization_apply hμ hc ψ hψ P hm rfl,
          hPy]
        exact ⟨_, chartSobolevToLp_apply ..⟩
      refine ⟨g, ?_⟩
      simp only [ContinuousLinearMap.coe_coe] at hg
      rw [pow_succ', mul_apply_eq_comp, hg, A.greenOperator_apply_apply_of_ker_eq_bot
        hA h hker, Subtype.coe_mk, chartSobolevToLp_chartSobolevInclusion]

/-- **The range of `G^k` is `H^{k m}(M)`.** Let `P` be elliptic of order `m ≥ 0`, with a
self-adjoint injective realization `A` in `L²(M, μ)` that has compact resolvent, and Green
operator `G = A⁻¹`. For every `k : ℕ`, the range of `G^k` is the image of `H^{k m}(M)` in
`L²(M, μ)`. -/
theorem IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) :
    LinearMap.range (((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k :
        Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) :
        chartSobolevSpace hc ψ (k * m) →ₗ[ℂ] _) :=
  hPe.range_greenOperator_pow_eq_of_eq hA h hker k _ rfl

/-! ### The domains of the integer powers -/

variable (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)

include hpos in
/-- **The domain of `A^k` is `H^{k m}(M)`.** Let `P` be elliptic of order `m ≥ 0`, with a
strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact resolvent. For
every `k : ℕ`, the domain of the spectral power `A^k` is the image of `H^{k m}(M)` in
`L²(M, μ)`. -/
theorem IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) :
        chartSobolevSpace hc ψ (k * m) →ₗ[ℂ] _) := by
  rw [LinearPMap.posPow_domain, LinearPMap.negPow_natCast hpos,
    hPe.range_greenOperator_pow_chartSobolevRealization hA h hker]

include hpos in
/-- The image in `L²(M, μ)` of an element of `H^{k m}(M)` lies in the domain of `A^k`. -/
theorem IsClassicalElliptic.chartSobolevToLp_mem_domain_posPow_natCast
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {k : ℕ} (x : chartSobolevSpace hc ψ (k * m)) :
    chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) x ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain := by
  rw [hPe.domain_posPow_natCast_chartSobolevRealization hA h hpos hker]
  exact LinearMap.mem_range_self _ x

include hpos in
/-- Smooth functions lie in the domain of every integer power `A^k`. -/
theorem IsClassicalElliptic.toLp_mem_domain_posPow_natCast
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain := by
  rw [← chartSobolevToLp_toChartSobolevSpace hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) u]
  exact hPe.chartSobolevToLp_mem_domain_posPow_natCast hA h hpos hker _

include hpos in
/-- **On smooth functions, `A^k` is `P^k`.** Let `P` be elliptic of order `m ≥ 0`, with a
strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact resolvent. For every
`k : ℕ` and every smooth function `u`, the spectral power `A^k` sends the class of `u` in `L²` to
the class of `P^k u`. -/
theorem IsClassicalElliptic.posPow_natCast_chartSobolevRealization_toLp
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k
        ⟨ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)),
          hPe.toLp_mem_domain_posPow_natCast hA h hpos hker k u⟩ =
      ContinuousMap.toLp 2 μ ℂ ((P ^ k) u : C(M, ℂ)) := by
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- `G^k (P^k u) = u`, since `G (P v) = v` for every smooth `v`.
  have hG (k : ℕ) : (A.greenOperator hA h ^ k) (ContinuousMap.toLp 2 μ ℂ ((P ^ k) u : C(M, ℂ))) =
      ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
        ← chartSobolevRealization_toLp hμ hc ψ hψ P hm hP,
        A.greenOperator_apply_apply_of_ker_eq_bot hA h hker, ih]
  have hN : A.negPow hA h k (ContinuousMap.toLp 2 μ ℂ ((P ^ k) u : C(M, ℂ))) =
      ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) := by
    rw [LinearPMap.negPow_natCast hpos]
    exact hG k
  obtain ⟨_, hAk⟩ := LinearPMap.posPow_apply_of_negPow_apply_eq hpos hker hN
  exact hAk

/-! ### Equivalence of norms -/

include hpos in
/-- **`A^{-k}` is an isomorphism of `L²(M, μ)` onto `H^{k m}(M)`.** Let `P` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact
resolvent. For every `k : ℕ`, there is an isomorphism of Banach spaces `e : L²(M, μ) ≃ H^{k m}(M)`
whose composition with the inclusion `H^{k m}(M) ⊆ L²(M, μ)` is the spectral power `A^{-k}`. -/
theorem IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) :
    ∃ e : Lp ℂ 2 μ ≃L[ℂ] chartSobolevSpace hc ψ (k * m), ∀ f,
      chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) (e f) =
        (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h k f := by
  -- `A^{-k}` and `H^{k m}(M) ⊆ L²(M, μ)` are injective with the same range, the domain of `A^k`.
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h k) _
    (LinearPMap.negPow_injective hpos hker k)
    (chartSobolevToLp_injective hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) <| by
      rw [← LinearPMap.posPow_domain,
        hPe.domain_posPow_natCast_chartSobolevRealization hA h hpos hker]
  exact ⟨e, DFunLike.congr_fun he⟩

include hpos in
/-- **The Sobolev norm of `H^{k m}(M)` is equivalent to the norm `‖A^k x‖`.** Let `P` be
elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(M, μ)`
that has compact resolvent. For every `k : ℕ` there is a constant `C` such that for all
`x ∈ H^{k m}(M)`, `‖x‖_{H^{k m}} ≤ C ‖A^k x‖` and `‖A^k x‖ ≤ C ‖x‖_{H^{k m}}`, the norms of
`A^k x` taken in `L²(M, μ)`. -/
theorem IsClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) :
    ∃ C, ∀ x : chartSobolevSpace hc ψ (k * m),
      ‖x‖ ≤ C * ‖(chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k
        ⟨_, hPe.chartSobolevToLp_mem_domain_posPow_natCast hA h hpos hker x⟩‖ ∧
      ‖(chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k
        ⟨_, hPe.chartSobolevToLp_mem_domain_posPow_natCast hA h hpos hker x⟩‖ ≤ C * ‖x‖ := by
  obtain ⟨e, he⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker k
  refine ⟨max ‖(e : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (k * m))‖
    ‖(e.symm : chartSobolevSpace hc ψ (k * m) →L[ℂ] Lp ℂ 2 μ)‖, fun x ↦ ?_⟩
  -- `A^k x` is `e⁻¹ x`, since `A^{-k} (A^k x) = x`.
  have hx : (chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k
      ⟨_, hPe.chartSobolevToLp_mem_domain_posPow_natCast hA h hpos hker x⟩ = e.symm x := by
    refine e.injective (chartSobolevToLp_injective hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) ?_)
    rw [he, LinearPMap.negPow_posPow hpos hker, ContinuousLinearEquiv.apply_symm_apply]
  rw [hx]
  constructor
  · calc ‖x‖ = ‖e (e.symm x)‖ := by rw [ContinuousLinearEquiv.apply_symm_apply]
      _ ≤ ‖(e : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (k * m))‖ * ‖e.symm x‖ :=
        (e : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (k * m)).le_opNorm _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc ‖e.symm x‖
        ≤ ‖(e.symm : chartSobolevSpace hc ψ (k * m) →L[ℂ] Lp ℂ 2 μ)‖ * ‖x‖ :=
          (e.symm : chartSobolevSpace hc ψ (k * m) →L[ℂ] Lp ℂ 2 μ).le_opNorm _
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-! ### The domains of the real powers -/

include hpos in
/-- **Upper bound for the domains of real powers.** Under the hypotheses of
`TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`, for real `s ≥ 0` and
a natural number `k ≤ s`, the domain of `A ^ s` is contained in `H^{k m}(M)`. -/
theorem IsClassicalElliptic.domain_posPow_chartSobolevRealization_subset_range
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {s : ℝ≥0} {k : ℕ} (hks : k ≤ s) :
    (((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain : Set (Lp ℂ 2 μ)) ⊆
      range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) := by
  intro f hf
  have hk : f ∈ ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain :=
    LinearPMap.posPow_domain_antitone hpos hks hf
  rw [hPe.domain_posPow_natCast_chartSobolevRealization hA h hpos hker k] at hk
  exact hk

include hpos in
/-- **Lower bound for the domains of real powers.** Under the hypotheses of
`TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`, for real `s ≥ 0` and
a natural number `k ≥ s`, the domain of `A ^ s` contains `H^{k m}(M)`. -/
theorem IsClassicalElliptic.range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {s : ℝ≥0} {k : ℕ} (hsk : s ≤ k) :
    range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)) ⊆
      (((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain : Set (Lp ℂ 2 μ)) := by
  rintro _ ⟨x, rfl⟩
  exact LinearPMap.posPow_domain_antitone hpos hsk
    (hPe.chartSobolevToLp_mem_domain_posPow_natCast hA h hpos hker x)

include hpos in
/-- A smooth function is `A^{-k} g` for some `g ∈ L²(M, μ)`, for every natural number `k`. -/
private theorem IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_toLp
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ g, (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h k g =
      ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) := by
  have hu := hPe.toLp_mem_domain_posPow_natCast hA h hpos hker k u
  rw [LinearPMap.posPow_domain] at hu
  exact hu

include hpos in
/-- An element of the range of `A^{-r}` is smooth if, for every `t ≥ 0`, there is a natural number
`k ≤ r` with `t ≤ k m`. -/
private theorem IsClassicalElliptic.exists_toLp_eq_of_forall_negPow_chartSobolevRealization_eq
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {r : ℝ → ℝ≥0} (hr : ∀ t, ∃ k : ℕ, (k : ℝ≥0) ≤ r t ∧ t ≤ k * m) {g : ℝ → Lp ℂ 2 μ}
    {f : Lp ℂ 2 μ}
    (hf : ∀ t, (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h (r t) (g t) = f) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (v : C(M, ℂ)) = f := by
  refine (exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp hc ψ hμ hψ f).2 fun t ht ↦ ?_
  obtain ⟨k, hkr, htk⟩ := hr t
  refine range_chartSobolevToLp_subset hc ψ hμ hψ ht htk ?_
  exact hPe.domain_posPow_chartSobolevRealization_subset_range hA h hpos hker hkr
    (hf t ▸ LinearPMap.negPow_mem_posPow_domain _ _)

end Green

/-! ### Smooth functions -/

section Smooth

variable (hm : 0 < m) (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm.le))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm.le).ker = ⊥)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm.le u, (u : Lp ℂ 2 μ)⟫_ℂ)
include hker hpos

/-- **The negative powers preserve smoothness.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m > 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent and strictly positive. For every real `s ≥ 0` and every
smooth function `u`, `A^{-s} u` is the class of a smooth function. -/
theorem IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (v : C(M, ℂ)) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
          (ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ))) := by
  -- For `t ≤ k m`, write `u = A^{-k} g`; then `A^{-s} u = A^{-(s + k)} g` with `k ≤ s + k`.
  choose k hk using fun t : ℝ ↦ exists_nat_ge (t / m)
  choose g hg using fun t ↦
    hPe.exists_negPow_chartSobolevRealization_eq_toLp hA h hpos hker (k t) u
  refine hPe.exists_toLp_eq_of_forall_negPow_chartSobolevRealization_eq hA h hpos hker
    (r := fun t ↦ s + k t) (fun t ↦ ⟨k t, le_add_self, (div_le_iff₀ hm).1 (hk t)⟩) (g := g)
    fun t ↦ ?_
  rw [LinearPMap.negPow_add hpos, mul_apply_eq_comp, hg]

/-- **Smooth functions lie in the domains of the positive powers.** On a compact manifold, let
`P` be an elliptic classical pseudodifferential operator of order `m > 0` whose realization `A`
in `L²(M, μ)` is self-adjoint with compact resolvent and strictly positive. For every real
`s ≥ 0`, every smooth function lies in the domain of `A ^ s`. -/
theorem IsClassicalElliptic.toLp_mem_domain_posPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm.le).posPow hA h s).domain :=
  LinearPMap.posPow_domain_antitone hpos (Nat.le_ceil s)
    (hPe.toLp_mem_domain_posPow_natCast hA h hpos hker _ u)

/-- **The positive powers preserve smoothness.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m > 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent and strictly positive. For every real `s ≥ 0` and every
smooth function `u`, `A ^ s u` is the class of a smooth function. -/
theorem IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (v : C(M, ℂ)) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).posPow hA h s
          ⟨_, hPe.toLp_mem_domain_posPow_chartSobolevRealization hm hA h hker hpos s u⟩ := by
  -- For `t ≤ k m`, write `u = A^{-N} g` with `N = k + ⌈s⌉`; then `A ^ s u = A^{-(N - s)} g`
  -- with `k ≤ N - s`.
  choose k hk using fun t : ℝ ↦ exists_nat_ge (t / m)
  choose g hg using fun t ↦
    hPe.exists_negPow_chartSobolevRealization_eq_toLp hA h hpos hker (k t + ⌈s⌉₊) u
  have hsN (t : ℝ) : s ≤ ((k t + ⌈s⌉₊ : ℕ) : ℝ≥0) := by
    push_cast
    exact (Nat.le_ceil s).trans le_add_self
  refine hPe.exists_toLp_eq_of_forall_negPow_chartSobolevRealization_eq hA h hpos hker
    (r := fun t ↦ ((k t + ⌈s⌉₊ : ℕ) : ℝ≥0) - s)
    (fun t ↦ ⟨k t, ?_, (div_le_iff₀ hm).1 (hk t)⟩) (g := g) fun t ↦ ?_
  · rw [le_tsub_iff_right (hsN t)]
    push_cast
    exact add_le_add le_rfl (Nat.le_ceil s)
  · rw [eq_comm, LinearPMap.posPow_apply_eq_iff hpos hker, ← mul_apply_eq_comp,
      ← LinearPMap.negPow_add hpos, add_tsub_cancel_of_le (hsN t), hg t]

end Smooth

end TauCeti
