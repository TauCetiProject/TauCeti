/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm

/-!
# Sobolev domains of the integer powers of an elliptic operator on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `P` an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(M, μ)`, with domain `H^m(M)` (`TauCeti.chartSobolevRealization`), is
self-adjoint with compact resolvent. This holds when `P` is formally self-adjoint and `m > 0`
(`TauCeti.IsClassicalElliptic.isSelfAdjoint_chartSobolevRealization`,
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
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ} {hm : 0 ≤ m}
  (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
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
  rw [← hw, chartSobolevToLp_apply, chartSobolevToLp_apply,
    chartSobolevInclusion_chartSobolevInclusion_apply]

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
        hA h hker, Subtype.coe_mk, chartSobolevToLp_apply, chartSobolevToLp_apply,
        chartSobolevInclusion_chartSobolevInclusion_apply]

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
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  set T := chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)
  set N := A.negPow hA h k
  have hT := chartSobolevToLp_injective hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)
  have hrange : LinearMap.range (N : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) =
      LinearMap.range (T : chartSobolevSpace hc ψ (k * m) →ₗ[ℂ] _) := by
    rw [← LinearPMap.posPow_domain,
      hPe.domain_posPow_natCast_chartSobolevRealization hA h hpos hker]
  -- The linear isomorphism `L² ≃ range A^{-k} = range T ≃ H^{k m}(M)`.
  let e : Lp ℂ 2 μ ≃ₗ[ℂ] chartSobolevSpace hc ψ (k * m) :=
    (LinearEquiv.ofInjective _ (LinearPMap.negPow_injective hpos hker k)).trans
      ((LinearEquiv.ofEq _ _ hrange).trans (LinearEquiv.ofInjective _ hT).symm)
  have he (f : Lp ℂ 2 μ) : T (e f) = N f := by
    simp only [e, LinearEquiv.trans_apply]
    rw [← ContinuousLinearMap.coe_coe T, LinearEquiv.ofInjective_symm_apply]
    simp [N]
  -- It is continuous by the closed graph theorem: its graph is `{(f, x) | T x = A^{-k} f}`.
  have hgraph : ((e : Lp ℂ 2 μ →ₗ[ℂ] chartSobolevSpace hc ψ (k * m)).graph :
      Set (Lp ℂ 2 μ × chartSobolevSpace hc ψ (k * m))) = {p | T p.2 = N p.1} := by
    ext ⟨f, x⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearEquiv.coe_coe, mem_ofPred_eq]
    exact ⟨fun hx ↦ hx ▸ he f, fun hx ↦ hT (hx.trans (he f).symm)⟩
  have hcont : Continuous e := by
    refine LinearMap.continuous_of_isClosed_graph _ ?_
    rw [hgraph]
    exact isClosed_eq (T.continuous.comp continuous_snd) (N.continuous.comp continuous_fst)
  exact ⟨e.toContinuousLinearEquivOfContinuous hcont, he⟩

include hpos in
/-- **The Sobolev norm of `H^{k m}(M)` is the graph norm of `A^k`.** Let `P` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact
resolvent. For every `k : ℕ` there is a constant `C` such that for all `x ∈ H^{k m}(M)`,
`‖x‖_{H^{k m}} ≤ C ‖A^k x‖` and `‖A^k x‖ ≤ C ‖x‖_{H^{k m}}`, the norms of `A^k x` taken in
`L²(M, μ)`. -/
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

end TauCeti
