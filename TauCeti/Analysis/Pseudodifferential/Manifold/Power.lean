/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.L2
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.FractionalPower
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.Spectrum
import TauCeti.Geometry.Manifold.Sobolev.ComplexInterpolation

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

This file identifies the domains of the powers with the Sobolev spaces:

`dom A^s = H^{s m}(M)` for every real `s ≥ 0`

(`TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization`; for integer powers also
`TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`), and the graph norm
of `A^s` with the norm of `H^{s m}(M)`: there is `C` with `‖x‖_{H^{s m}} ≤ C ‖A^s x‖` and
`‖A^s x‖ ≤ C ‖x‖_{H^{s m}}` (`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow`).
Equivalently, `A^{-s}` is an isomorphism of `L²(M, μ)` onto `H^{s m}(M)`
(`TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow`). On a
smooth function `u`, `A^k u` is the class of `P^k u` for `k : ℕ`
(`TauCeti.IsClassicalElliptic.posPow_natCast_chartSobolevRealization_toLp`). For instance, on the
circle with `A = 1 - ∂²`, `dom A^s = H^{2 s}`, and `‖A^s u‖`, the `ℓ²` norm of the Fourier
coefficients `(1 + j²)^s û(j)`, is equivalent to the norm of `H^{2 s}`.

The positivity hypothesis enters only through `A^{-k} = G^k`; the description of the range of
`G^k` (`TauCeti.IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization`) needs only
`ker A = 0`. It follows by induction on `k` from elliptic regularity on the Sobolev scale
(`TauCeti.IsClassicalElliptic.exists_chartSobolevInclusion_eq`): if `x ∈ H^s(M)` with `s ≥ 0`,
then `G x ∈ H^m(M)` satisfies `P (G x) = x ∈ H^s(M)`, so `G x ∈ H^{s + m}(M)`
(`TauCeti.IsClassicalElliptic.exists_chartSobolevToLp_eq_greenOperator`). Conversely if
`y ∈ H^{s + m}(M)`, then `P y ∈ H^s(M)` and `y = G (P y)`.

Without any hypothesis on the kernel, elliptic regularity in `L²`
(`TauCeti.IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff`) and the regularity of
the kernel (`TauCeti.IsClassicalElliptic.ker_chartSobolevRealization_subset_range_chartSobolevToLp`)
show that the Green operator gains exactly `m` orders: for `t ≥ 0`, `G f ∈ H^{t + m}(M)` if and only
if `f ∈ H^t(M)`, and `G^k f ∈ H^{t + k m}(M)` if and only if `f ∈ H^t(M)`
(`TauCeti.IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff`).

The real powers are reached by complex interpolation. For `0 ≤ θ ≤ 1`, the domain of `A^θ` is
the complex interpolation space `[L²(M, μ), dom A]_θ`
(`LinearPMap.exists_complexMethodSpace_toSum_eq_iff_mem_domain_posPow`), and `[H⁰(M), H^m(M)]_θ`
is `H^{θ m}(M)` (`TauCeti.chartSobolevComplexMethodEquiv`). The isomorphisms
`L²(M, μ) ≃ H⁰(M)` and `G : L²(M, μ) ≃ H^m(M)` identify the couple `(L²(M, μ), dom A)` with
`(H⁰(M), H^m(M))`, hence their interpolation spaces, so `dom A^θ = H^{θ m}(M)`. For general `s`,
write `s = k + θ` with `k = ⌊s⌋₊`: then `A^{-s} = G^k A^{-θ}`, and `G^k` maps `H^{θ m}(M)` onto
`H^{s m}(M)` and nothing else into it, since it gains exactly `k m` orders.

If `m > 0`, every power `A^{-s}` and `A^s` maps smooth functions to smooth functions, and smooth
functions lie in the domain of every `A^s`: a smooth function lies in every `H^{k m}(M)`, so it is
`A^{-k} g` for some `g ∈ L²(M, μ)`, and the powers of `A` commute.

The integer powers are moreover the realizations of the powers of `P`: `A^k` is the realization
of `P^k` with domain `H^{k m}(M)`
(`TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`). The proof is by
induction on `k` through `G^{k + 1} = G G^k` and `P^{k + 1} = P^k ∘ P`: the realization of
`P^k ∘ P` has domain the `f ∈ H^m(M)` with `P f ∈ H^{k m}(M)` and acts as `P^k (P f)`
(`TauCeti.IsClassicalElliptic.mem_domain_chartSobolevRealization_comp_iff`,
`TauCeti.chartSobolevRealization_comp_apply`), so it inverts `G^{k + 1} = A^{-(k + 1)}`. The
extension of `P^k` is an isomorphism `H^t(M) → H^{t - k m}(M)` for every real `t` as soon as that
of `P` to `H^s(M) → H^{s - m}(M)` is bijective for one `s`
(`TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective`), which holds when
`A` is self-adjoint with compact resolvent and injective, without positivity
(`TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective`).

The negative powers `A^{-σ}`, `0 < σ < 1`, are Balakrishnan's resolvent integrals
`(sin (π σ) / π) ∫₀^∞ t ^ (-σ) (A + t)⁻¹ dt`, and the resolvents may be replaced by approximate
resolvents. If `(A + t) B t = 1 + R t` for `t > 0`, with remainders `R t : L²(M, μ) → H^{s m}(M)`
bounded uniformly in `t`, then `A^{-σ}` is the integral `(sin (π σ) / π) ∫₀^∞ t ^ (-σ) B t dt` up to
an operator `L²(M, μ) → H^{s m}(M)`
(`TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub`). This is the
abstract `LinearPMap.exists_negPow_eq_integral_sub_negPow_mul`, with `A^{-s}` identified with the
inclusion of `H^{s m}(M)`. It is the form in which a parametrix of `A + t` with remainders
bounded `L²(M, μ) → H^{s m}(M)`, uniformly in `t`, describes `A^{-σ}` modulo a bounded operator
`L²(M, μ) → H^{s m}(M)`.

## Main results

* `TauCeti.IsClassicalElliptic.exists_chartSobolevToLp_eq_greenOperator`: the Green operator maps
  `H^s(M)` into `H^{s + m}(M)`.
* `TauCeti.IsClassicalElliptic.greenOperator_chartSobolevRealization_mem_range_iff`,
  `TauCeti.IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff`: `G` gains
  exactly `m` orders, and `G^k` exactly `k m` orders, on every `H^t(M)`, `t ≥ 0`.
* `TauCeti.IsClassicalElliptic.range_greenOperator_pow_chartSobolevRealization`: the range of
  `G^k` is `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`: the domain of
  `A^k` is `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.posPow_natCast_chartSobolevRealization_toLp`: on smooth
  functions, `A^k` is `P^k`.
* `TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization`: the domain of `A^s` is
  `H^{s m}(M)` for every real `s ≥ 0`.
* `TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow`:
  `A^{-s}` is an isomorphism of `L²(M, μ)` onto `H^{s m}(M)`.
* `TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow`: the norm of `H^{s m}(M)` is
  equivalent to the graph norm `‖A^s x‖` of `A^s`.
* `TauCeti.IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp`,
  `TauCeti.IsClassicalElliptic.toLp_mem_domain_posPow_chartSobolevRealization`,
  `TauCeti.IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp`: for `m > 0`,
  the real powers preserve smooth functions.
* `TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub`: `A^{-σ}` is
  the resolvent integral of approximate resolvents of `A + t` up to an operator with values in
  `H^{s m}(M)`, when their remainders take values in `H^{s m}(M)` uniformly in `t`.
* `TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`: `A^k` is the
  realization of `P^k` with domain `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.mem_domain_posPow_natCast_iff`: the domain of `A^k` is
  `H^{k m}(M)`, as a membership statement.
* `TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective`: if `P` is an
  isomorphism `H^s(M) → H^{s - m}(M)` for one `s`, then `P^k` is an isomorphism
  `H^t(M) → H^{t - k m}(M)` for all `k` and `t`.
* `TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective`: `P^k` is an isomorphism
  `H^t(M) → H^{t - k m}(M)`, without the positivity assumption.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator) and Chapter I, §8 (elliptic operators on a
  compact manifold as closed operators in `L²`).
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* H. Triebel, *Interpolation Theory, Function Spaces, Differential Operators*, North-Holland,
  1978, §1.18.10 (domains of fractional powers as complex interpolation spaces).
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

section Integer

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

/-- **The Green operator gains `m` orders.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent, and let `G` be its Green operator. For `f ∈ L²(M, μ)` and
`t ≥ 0`, `G f ∈ H^{t + m}(M)` if and only if `f ∈ H^t(M)`. -/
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

include hpos in
/-- A smooth function is `A^{-k} g` for some `g ∈ L²(M, μ)`, for every natural number `k`. -/
private theorem IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_toLp
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ g, (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h k g =
      ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) := by
  have hu := hPe.toLp_mem_domain_posPow_natCast hA h hpos hker k u
  rw [LinearPMap.posPow_domain, LinearMap.mem_range] at hu
  exact hu

include hpos in
/-- An element of the range of `A^{-r}` is smooth if, for every `t ≥ 0`, there is a natural number
`k ≤ r` with `t ≤ k m`. -/
private theorem IsClassicalElliptic.exists_toLp_eq_of_forall_negPow_chartSobolevRealization_eq
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {r : ℝ → ℝ≥0}
    (hr : ∀ t, ∃ k : ℕ, (k : ℝ≥0) ≤ r t ∧ t ≤ k * m) {g : ℝ → Lp ℂ 2 μ} {f : Lp ℂ 2 μ}
    (hf : ∀ t, (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h (r t) (g t) = f) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (v : C(M, ℂ)) = f := by
  refine (exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp hc ψ hμ hψ f).2 fun t ht ↦ ?_
  obtain ⟨k, hkr, htk⟩ := hr t
  refine range_chartSobolevToLp_subset hc ψ hμ hψ ht htk ?_
  have hk : f ∈ ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain :=
    LinearPMap.posPow_domain_antitone hpos hkr (hf t ▸ LinearPMap.negPow_mem_posPow_domain _ _)
  rwa [hPe.domain_posPow_natCast_chartSobolevRealization hA h hpos hker k] at hk

/-! ### Real powers -/

/-- `G = A^{-1}` is an isomorphism of `L²(M, μ)` onto `H^m(M)`. -/
private theorem IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_greenOperator
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥) :
    ∃ e : Lp ℂ 2 μ ≃L[ℂ] chartSobolevSpace hc ψ m, ∀ f,
      chartSobolevToLp μ hc ψ hμ hψ hm (e f) =
        (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h f := by
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h) _
    (LinearPMap.greenOperator_injective hA h hker) (chartSobolevToLp_injective hc ψ hμ hψ hm) <| by
      simpa using hPe.range_greenOperator_pow_eq_of_eq hA h hker 1 hm (by simp)
  exact ⟨e, DFunLike.congr_fun he⟩

/-- `H⁰(M) ≃ L²(M, μ)` and an isomorphism `e₁ : L²(M, μ) ≃ H^m(M)` lying over `G` agree on the
intersection of the couple `(L²(M, μ), dom A)`. -/
private theorem fstToSum_chartSobolevSpaceZeroEquivLp_symm_eq
    (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {e₁ : Lp ℂ 2 μ ≃L[ℂ] chartSobolevSpace hc ψ m}
    (he₁ : ∀ f, chartSobolevToLp μ hc ψ hμ hψ hm (e₁ f) =
      (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h f)
    (x : ((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).inter) :
    (chartSobolevCouple hc ψ 0 m).fstToSum
        (((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm :
            Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0)
          (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).interFst x)) =
      (chartSobolevCouple hc ψ 0 m).sndToSum ((e₁ : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ m)
        (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).interSnd x)) := by
  refine CompatibleCouple.sumSpace_ext _
    (chartSobolevToLp_injective hc ψ hμ hψ (le_min le_rfl hm) ?_)
  have hx :=
    ((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).embed₀_interFst x
  rw [LinearPMap.domainCouple_embed₀, LinearPMap.domainCouple_embed₁,
    LinearPMap.negPow_one hpos, ContinuousLinearMap.id_apply] at hx
  simpa [chartSobolevToLp_chartSobolevInclusion, chartSobolevToLp_zero, he₁] using hx

/-- The inverses of `H⁰(M) ≃ L²(M, μ)` and of `e₁ : L²(M, μ) ≃ H^m(M)` agree on the intersection
of the couple `(H⁰(M), H^m(M))`. -/
private theorem fstToSum_chartSobolevSpaceZeroEquivLp_eq
    (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {e₁ : Lp ℂ 2 μ ≃L[ℂ] chartSobolevSpace hc ψ m}
    (he₁ : ∀ f, chartSobolevToLp μ hc ψ hμ hψ hm (e₁ f) =
      (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h f)
    (y : (chartSobolevCouple hc ψ 0 m).inter) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).fstToSum
        ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ : chartSobolevSpace hc ψ 0 →L[ℂ] Lp ℂ 2 μ)
          ((chartSobolevCouple hc ψ 0 m).interFst y)) =
      ((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).sndToSum
        ((e₁.symm : chartSobolevSpace hc ψ m →L[ℂ] Lp ℂ 2 μ)
          ((chartSobolevCouple hc ψ 0 m).interSnd y)) := by
  refine CompatibleCouple.sumSpace_ext _ ?_
  have hy := congrArg (chartSobolevToLp μ hc ψ hμ hψ (le_min le_rfl hm))
    ((chartSobolevCouple hc ψ 0 m).embed₀_interFst y)
  simp only [chartSobolevCouple_embed₀_apply, chartSobolevCouple_embed₁_apply,
    chartSobolevToLp_chartSobolevInclusion, chartSobolevToLp_zero] at hy
  simpa [LinearPMap.negPow_one hpos, ← he₁] using hy

/-- The map `L²(M, μ) + dom A → H⁰(M) + H^m(M)` induced by `H⁰(M) ≃ L²(M, μ)` and
`e₁ : L²(M, μ) ≃ H^m(M)` does not change the element of `L²(M, μ)` represented. -/
private theorem chartSobolevToLp_sumSpaceEmbed_sumLift
    (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {e₁ : Lp ℂ 2 μ ≃L[ℂ] chartSobolevSpace hc ψ m}
    (he₁ : ∀ f, chartSobolevToLp μ hc ψ hμ hψ hm (e₁ f) =
      (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h f)
    (w : ((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).SumSpace) :
    chartSobolevToLp μ hc ψ hμ hψ (le_min le_rfl hm) ((chartSobolevCouple hc ψ 0 m).sumSpaceEmbed
        (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).sumLift
          ((chartSobolevCouple hc ψ 0 m).fstToSum.comp
            ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm :
              Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0))
          ((chartSobolevCouple hc ψ 0 m).sndToSum.comp
            (e₁ : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ m))
          (fstToSum_chartSobolevSpaceZeroEquivLp_symm_eq hA h hpos hker he₁) w)) =
      ((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).sumSpaceEmbed w := by
  obtain ⟨x₀, x₁, rfl⟩ := CompatibleCouple.exists_fstToSum_add_sndToSum_eq _ w
  -- The `sumLift` laws are instantiated explicitly: the compatibility proof only has the type that
  -- `sumLift` expects up to unfolding the composition, which `simp` does not see through.
  have h₀ := CompatibleCouple.sumLift_fstToSum _ ((chartSobolevCouple hc ψ 0 m).fstToSum.comp
      ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0))
    ((chartSobolevCouple hc ψ 0 m).sndToSum.comp (e₁ : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ m))
    (fstToSum_chartSobolevSpaceZeroEquivLp_symm_eq hA h hpos hker he₁) x₀
  have h₁ := CompatibleCouple.sumLift_sndToSum _ ((chartSobolevCouple hc ψ 0 m).fstToSum.comp
      ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0))
    ((chartSobolevCouple hc ψ 0 m).sndToSum.comp (e₁ : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ m))
    (fstToSum_chartSobolevSpaceZeroEquivLp_symm_eq hA h hpos hker he₁) x₁
  simp [h₀, h₁, chartSobolevToLp_chartSobolevInclusion, chartSobolevToLp_zero, he₁,
    LinearPMap.negPow_one hpos]

/-- The map `H⁰(M) + H^m(M) → L²(M, μ) + dom A` induced by the inverses of `H⁰(M) ≃ L²(M, μ)`
and of `e₁ : L²(M, μ) ≃ H^m(M)` does not change the element of `L²(M, μ)` represented. -/
private theorem sumSpaceEmbed_sumLift_eq_chartSobolevToLp
    (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {e₁ : Lp ℂ 2 μ ≃L[ℂ] chartSobolevSpace hc ψ m}
    (he₁ : ∀ f, chartSobolevToLp μ hc ψ hμ hψ hm (e₁ f) =
      (chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h f)
    (w : (chartSobolevCouple hc ψ 0 m).SumSpace) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).sumSpaceEmbed
        ((chartSobolevCouple hc ψ 0 m).sumLift
          (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).fstToSum.comp
            (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ :
              chartSobolevSpace hc ψ 0 →L[ℂ] Lp ℂ 2 μ))
          (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).sndToSum.comp
            (e₁.symm : chartSobolevSpace hc ψ m →L[ℂ] Lp ℂ 2 μ))
          (fstToSum_chartSobolevSpaceZeroEquivLp_eq hA h hpos hker he₁) w) =
      chartSobolevToLp μ hc ψ hμ hψ (le_min le_rfl hm)
        ((chartSobolevCouple hc ψ 0 m).sumSpaceEmbed w) := by
  obtain ⟨y₀, y₁, rfl⟩ := CompatibleCouple.exists_fstToSum_add_sndToSum_eq _ w
  -- As in `chartSobolevToLp_sumSpaceEmbed_sumLift`, the `sumLift` laws are instantiated explicitly.
  have h₀ := CompatibleCouple.sumLift_fstToSum _
    (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).fstToSum.comp
      (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ : chartSobolevSpace hc ψ 0 →L[ℂ] Lp ℂ 2 μ))
    (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).sndToSum.comp
      (e₁.symm : chartSobolevSpace hc ψ m →L[ℂ] Lp ℂ 2 μ))
    (fstToSum_chartSobolevSpaceZeroEquivLp_eq hA h hpos hker he₁) y₀
  have h₁ := CompatibleCouple.sumLift_sndToSum _
    (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).fstToSum.comp
      (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ : chartSobolevSpace hc ψ 0 →L[ℂ] Lp ℂ 2 μ))
    (((chartSobolevRealization hμ hc ψ hψ P hm).domainCouple hA h hpos hker).sndToSum.comp
      (e₁.symm : chartSobolevSpace hc ψ m →L[ℂ] Lp ℂ 2 μ))
    (fstToSum_chartSobolevSpaceZeroEquivLp_eq hA h hpos hker he₁) y₁
  simp [h₀, h₁, chartSobolevToLp_chartSobolevInclusion, chartSobolevToLp_zero, ← he₁,
    LinearPMap.negPow_one hpos]

include hpos in
/-- **Interpolation of `dom A^θ`.** For `0 ≤ θ ≤ 1`, the range of `A^{-θ}` is `H^{θ m}(M)`: the
isomorphisms `L²(M, μ) ≃ H⁰(M)` and `G : L²(M, μ) ≃ H^m(M)` identify the couple `(L²(M, μ), dom A)`
with `(H⁰(M), H^m(M))`, so they identify the interpolation spaces `[L²(M, μ), dom A]_θ = dom A^θ`
and `[H⁰(M), H^m(M)]_θ = H^{θ m}(M)`. -/
private theorem IsClassicalElliptic.range_negPow_chartSobolevRealization_of_le_one
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {θ : ℝ≥0} (hθ : θ ≤ 1) :
    range ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h θ) =
      range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg θ.coe_nonneg hm)) := by
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  obtain ⟨e₁, he₁⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_greenOperator hA h hker
  have hθ' : (θ : ℝ) ∈ Icc 0 1 := ⟨θ.coe_nonneg, by exact_mod_cast hθ⟩
  have hθm : 0 ≤ (1 - (θ : ℝ)) * 0 + θ * m := by simpa using mul_nonneg θ.coe_nonneg hm
  have hmin : min 0 m ≤ (1 - (θ : ℝ)) * 0 + θ * m :=
    Convex.min_le_combo 0 m (sub_nonneg.2 hθ'.2) hθ'.1 (sub_add_cancel 1 (θ : ℝ))
  rw [← range_chartSobolevToLp_congr hc ψ hμ hψ (by ring) hθm]
  refine Subset.antisymm ?_ ?_
  · -- `A^{-θ} f` is the element of `[L², dom A]_θ` over `f`, carried to `[H⁰(M), H^m(M)]_θ`.
    rintro _ ⟨f, rfl⟩
    refine ⟨chartSobolevComplexMethodEquiv hc ψ 0 m hψ hθ'
      (CompatibleCouple.ComplexMethodSpace.map (θ : ℝ) _ _
        (fstToSum_chartSobolevSpaceZeroEquivLp_symm_eq hA h hpos hker he₁)
        ((A.domainCoupleComplexMethodEquiv hA h hpos hker θ hθ).symm f)), ?_⟩
    rw [← chartSobolevToLp_chartSobolevInclusion hc ψ hμ hψ (le_min le_rfl hm) hmin,
      chartSobolevInclusion_chartSobolevComplexMethodEquiv,
      CompatibleCouple.ComplexMethodSpace.toSum_map,
      chartSobolevToLp_sumSpaceEmbed_sumLift hA h hpos hker he₁,
      LinearPMap.sumSpaceEmbed_toSum_domainCoupleComplexMethodEquiv_symm_apply]
  · -- An element of `H^{θ m}(M)`, carried from `[H⁰(M), H^m(M)]_θ` to `[L², dom A]_θ`, lies in
    -- `dom A^θ`.
    rintro _ ⟨x, rfl⟩
    have hx := A.sumSpaceEmbed_toSum_mem_domain_posPow hA h hpos hker θ hθ
      (CompatibleCouple.ComplexMethodSpace.map (θ : ℝ) _ _
        (fstToSum_chartSobolevSpaceZeroEquivLp_eq hA h hpos hker he₁)
        ((chartSobolevComplexMethodEquiv hc ψ 0 m hψ hθ').symm x))
    rwa [CompatibleCouple.ComplexMethodSpace.toSum_map,
      sumSpaceEmbed_sumLift_eq_chartSobolevToLp hA h hpos hker he₁,
      sumSpaceEmbed_toSum_chartSobolevComplexMethodEquiv_symm_apply,
      chartSobolevToLp_chartSobolevInclusion, LinearPMap.posPow_domain] at hx

include hpos in
/-- **The domain of `A^s` is `H^{s m}(M)`.** Let `P` be elliptic of order `m ≥ 0`, with a
strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact resolvent. For every
real `s ≥ 0`, the domain of the spectral power `A^s` is the image of `H^{s m}(M)` in `L²(M, μ)`. -/
theorem IsClassicalElliptic.domain_posPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (s : ℝ≥0) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) :
        chartSobolevSpace hc ψ (s * m) →ₗ[ℂ] _) := by
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  set G := A.greenOperator hA h
  -- Write `s = k + θ` with `k = ⌊s⌋₊` and `0 ≤ θ < 1`, so that `A^{-s} = G^k A^{-θ}`.
  set k := ⌊s⌋₊
  have hks : (k : ℝ≥0) ≤ s := Nat.floor_le s.coe_nonneg
  have hθ1 : s - k ≤ 1 := tsub_le_iff_left.2 (by simpa [add_comm] using (Nat.lt_floor_add_one s).le)
  have hθm : 0 ≤ ((s - k : ℝ≥0) : ℝ) * m := mul_nonneg (NNReal.coe_nonneg _) hm
  have hkm : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
  have hsm : ((s - k : ℝ≥0) : ℝ) * m + k * m = s * m := by
    rw [NNReal.coe_sub hks, NNReal.coe_natCast]
    ring
  have hsplit (f : Lp ℂ 2 μ) : A.negPow hA h s f = (G ^ k) (A.negPow hA h (s - k) f) := by
    rw [← LinearPMap.negPow_natCast hpos, ← mul_apply_eq_comp, ← LinearPMap.negPow_add hpos,
      add_tsub_cancel_of_le hks]
  have hθ := hPe.range_negPow_chartSobolevRealization_of_le_one hA h hpos hker hθ1
  -- `G^k g ∈ H^{θ m + k m}(M)` exactly when `g ∈ H^{θ m}(M)`.
  have hG (g : Lp ℂ 2 μ) : (G ^ k) g ∈ range (chartSobolevToLp μ hc ψ hμ hψ
      (mul_nonneg s.coe_nonneg hm)) ↔ g ∈ range (A.negPow hA h (s - k)) := by
    rw [hθ, ← hPe.greenOperator_pow_chartSobolevRealization_mem_range_iff hA h k hθm,
      range_chartSobolevToLp_congr hc ψ hμ hψ hsm]
  ext f
  rw [LinearPMap.posPow_domain, LinearMap.mem_range, LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨g, rfl⟩
    rw [hsplit]
    exact (hG _).2 (mem_range_self g)
  · rintro ⟨y, rfl⟩
    -- `f ∈ H^{s m}(M) ⊆ H^{k m}(M)` is `G^k g`, and then `g ∈ H^{θ m}(M)` is `A^{-θ} z`.
    obtain ⟨g, hg⟩ : chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) y ∈
        LinearMap.range ((G ^ k : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) := by
      rw [hPe.range_greenOperator_pow_chartSobolevRealization hA h hker k]
      exact range_chartSobolevToLp_subset hc ψ hμ hψ hkm (hsm ▸ le_add_of_nonneg_left hθm)
        (mem_range_self y)
    simp only [ContinuousLinearMap.coe_coe] at hg
    obtain ⟨z, rfl⟩ := (hG g).1 (hg ▸ mem_range_self y)
    exact ⟨z, by rw [hsplit, hg]⟩

include hpos in
/-- The image in `L²(M, μ)` of an element of `H^{s m}(M)` lies in the domain of `A^s`. -/
theorem IsClassicalElliptic.chartSobolevToLp_mem_domain_posPow
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {s : ℝ≥0} (x : chartSobolevSpace hc ψ (s * m)) :
    chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) x ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain := by
  rw [hPe.domain_posPow_chartSobolevRealization hA h hpos hker]
  exact LinearMap.mem_range_self _ x

/-! ### Equivalence of norms -/

include hpos in
/-- **`A^{-s}` is an isomorphism of `L²(M, μ)` onto `H^{s m}(M)`.** Let `P` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact
resolvent. For every real `s ≥ 0`, there is an isomorphism of Banach spaces
`e : L²(M, μ) ≃ H^{s m}(M)` whose composition with the inclusion `H^{s m}(M) ⊆ L²(M, μ)` is the
spectral power `A^{-s}`. -/
theorem IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (s : ℝ≥0) :
    ∃ e : Lp ℂ 2 μ ≃L[ℂ] chartSobolevSpace hc ψ (s * m), ∀ f,
      chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) (e f) =
        (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h s f := by
  -- `A^{-s}` and `H^{s m}(M) ⊆ L²(M, μ)` are injective with the same range, the domain of `A^s`.
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h s) _
    (LinearPMap.negPow_injective hpos hker s)
    (chartSobolevToLp_injective hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm)) <| by
      rw [← LinearPMap.posPow_domain, hPe.domain_posPow_chartSobolevRealization hA h hpos hker]
  exact ⟨e, DFunLike.congr_fun he⟩

include hpos in
/-- **The Sobolev norm of `H^{s m}(M)` is equivalent to the norm `‖A^s x‖`.** Let `P` be
elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(M, μ)`
that has compact resolvent. For every real `s ≥ 0` there is a constant `C` such that for all
`x ∈ H^{s m}(M)`, `‖x‖_{H^{s m}} ≤ C ‖A^s x‖` and `‖A^s x‖ ≤ C ‖x‖_{H^{s m}}`, the norms of
`A^s x` taken in `L²(M, μ)`. -/
theorem IsClassicalElliptic.exists_norm_le_mul_norm_posPow
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (s : ℝ≥0) :
    ∃ C, ∀ x : chartSobolevSpace hc ψ (s * m),
      ‖x‖ ≤ C * ‖(chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s
        ⟨_, hPe.chartSobolevToLp_mem_domain_posPow hA h hpos hker x⟩‖ ∧
      ‖(chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s
        ⟨_, hPe.chartSobolevToLp_mem_domain_posPow hA h hpos hker x⟩‖ ≤ C * ‖x‖ := by
  obtain ⟨e, he⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker s
  refine ⟨max ‖(e : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m))‖
    ‖(e.symm : chartSobolevSpace hc ψ (s * m) →L[ℂ] Lp ℂ 2 μ)‖, fun x ↦ ?_⟩
  -- `A^s x` is `e⁻¹ x`, since `A^{-s} (A^s x) = x`.
  have hx : (chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s
      ⟨_, hPe.chartSobolevToLp_mem_domain_posPow hA h hpos hker x⟩ = e.symm x := by
    refine e.injective (chartSobolevToLp_injective hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) ?_)
    rw [he, LinearPMap.negPow_posPow hpos hker, ContinuousLinearEquiv.apply_symm_apply]
  rw [hx]
  constructor
  · calc ‖x‖ = ‖e (e.symm x)‖ := by rw [ContinuousLinearEquiv.apply_symm_apply]
      _ ≤ ‖(e : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m))‖ * ‖e.symm x‖ :=
        (e : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m)).le_opNorm _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc ‖e.symm x‖
        ≤ ‖(e.symm : chartSobolevSpace hc ψ (s * m) →L[ℂ] Lp ℂ 2 μ)‖ * ‖x‖ :=
          (e.symm : chartSobolevSpace hc ψ (s * m) →L[ℂ] Lp ℂ 2 μ).le_opNorm _
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Integer

/-! ### Negative powers from approximate resolvents -/

section ApproximateResolvent

variable {hm : 0 ≤ m} (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)

include hpos in
/-- **Negative powers from approximate resolvents with Sobolev remainders.** Let `P` be elliptic
of order `m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(M, μ)` that has
compact resolvent, and let `0 < σ < 1` and `s ≥ 0` real. Suppose that for every `t > 0` the
bounded operator `B t` on `L²(M, μ)` inverts `A + t` up to a remainder gaining `s m` orders: `B t`
takes its values in `H^m(M)` and

`(A + t) B t f = f + R t f`

with `R t : L²(M, μ) → H^{s m}(M)` bounded, a.e. strongly measurable and essentially bounded in
`t > 0`. Then `A^{-σ}` is Balakrishnan's integral of the approximate resolvents up to an operator
with values in `H^{s m}(M)`: there is a bounded `S : L²(M, μ) → H^{s m}(M)` with

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) B t dt - S`.

For a resolvent parametrix `B t`, built from symbols depending on the spectral parameter, this
describes `A^{-σ}` by the integral of the parametrix modulo a bounded operator
`L²(M, μ) → H^{s m}(M)`. -/
theorem IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (s : ℝ≥0) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) {B : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {R : ℝ → Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m)}
    (hBR : ∀ t > 0, ∀ f, ∃ hf : B t f ∈ (chartSobolevRealization hμ hc ψ hψ P hm).domain,
      chartSobolevRealization hμ hc ψ hψ P hm ⟨B t f, hf⟩ + (t : ℂ) • B t f =
        f + chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) (R t f))
    (hRm : AEStronglyMeasurable R (volume.restrict (Ioi 0))) {C : ℝ}
    (hRC : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖R t‖ ≤ C) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m),
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) • B t) -
          (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm)).comp S := by
  -- `A^{-s} = ι e` for the inclusion `ι : H^{s m}(M) → L²(M, μ)` and an isomorphism `e`, so the
  -- remainders are `ι R t = A^{-s} e⁻¹ R t`, of the form of `LinearPMap`'s abstract statement.
  obtain ⟨e, he⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker s
  set E : chartSobolevSpace hc ψ (s * m) →L[ℂ] Lp ℂ 2 μ := e.symm.toContinuousLinearMap
  obtain ⟨S, hS⟩ := LinearPMap.exists_negPow_eq_integral_sub_negPow_mul hpos hker s hσ hσ1
    (R := fun t ↦ E.comp (R t)) (fun t ht f ↦ by simpa [E, ← he] using hBR t ht f)
    ((ContinuousLinearMap.compL ℂ _ _ _ E).continuous.comp_aestronglyMeasurable hRm)
    (C := ‖E‖ * C) (hRC.mono fun t ht ↦ (E.opNorm_comp_le _).trans (by gcongr))
  refine ⟨(e : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m)).comp S, ?_⟩
  rw [hS]
  congr 1
  ext f : 1
  simp [he]

end ApproximateResolvent

/-! ### Smooth functions -/

section Smooth

variable (hm : 0 < m) (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm.le))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm.le).ker = ⊥)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain,
    0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ hc ψ hψ P hm.le u) (u : Lp ℂ 2 μ)))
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
  chartSobolevToLp_toChartSobolevSpace hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm.le) u ▸
    hPe.chartSobolevToLp_mem_domain_posPow hA h hpos hker _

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

section RealizationPow

/-! ### `A^k` is the realization of `P^k` -/

variable (hμ hc ψ hψ) (hPe : IsClassicalElliptic m P) (hm : 0 ≤ m)
  (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)

include hPe hker

/-- The realization of `P^k`, with domain `H^r(M)` for `r = k m`, is the inverse of `G^k` for the
Green operator `G = A⁻¹`: `G^k` maps `L²(M, μ)` into its domain and is a left inverse of it there,
and `G^k` inverts it on its domain. The order `r` is a variable so that `k = 0` can be specialized
to `r = 0`. -/
private theorem chartSobolevRealization_pow_greenOperator_pow (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hkr : k * m = r) :
    (∀ f, ∃ hf : ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k) f ∈
        (chartSobolevRealization hμ hc ψ hψ (P ^ k) hr).domain,
      chartSobolevRealization hμ hc ψ hψ (P ^ k) hr ⟨_, hf⟩ = f) ∧
    ∀ u : (chartSobolevRealization hμ hc ψ hψ (P ^ k) hr).domain,
      ((chartSobolevRealization hμ hc ψ hψ P hm).greenOperator hA h ^ k)
        (chartSobolevRealization hμ hc ψ hψ (P ^ k) hr u) = u := by
  induction k generalizing r with
  | zero =>
    -- `G^0 = 1` and `P^0 = 1`, whose realization in `L²(M, μ)` is the identity.
    obtain rfl : r = 0 := by simpa using hkr.symm
    rw [pow_zero (LinearPMap.greenOperator _ hA h), pow_zero P, chartSobolevRealization_one]
    exact ⟨fun f ↦ ⟨Submodule.mem_top, by simp⟩, fun u ↦ LinearMap.toPMap_apply LinearMap.id ⊤ u⟩
  | succ k ih =>
    have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
    have hPk := pow_mem_classicalPseudodifferentialOperators hP k
    have hkm : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
    have hkmr : k * m + m = r := by rw [← hkr]; push_cast; ring
    obtain ⟨ih₁, ih₂⟩ := ih hkm rfl
    -- `G^{k + 1} = G G^k`, and `P^{k + 1} = P^k ∘ P`.
    have hpow (f) : (LinearPMap.greenOperator _ hA h ^ (k + 1)) f =
        LinearPMap.greenOperator _ hA h ((LinearPMap.greenOperator _ hA h ^ k) f) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [pow_succ P k, Module.End.mul_eq_comp]
    refine ⟨fun f ↦ ?_, fun u ↦ ?_⟩
    · -- `G w` for `w = G^k f`, which lies in `H^{k m}(M)` with `P^k w = f`, lies in `H^m(M)`
      -- with `P (G w) = w`.
      obtain ⟨hw, hPw⟩ := ih₁ f
      have hAv := LinearPMap.apply_greenOperator_of_ker_eq_bot hA h hker
        ((LinearPMap.greenOperator _ hA h ^ k) f)
      have hmem : (LinearPMap.greenOperator _ hA h ^ (k + 1)) f ∈
          (chartSobolevRealization hμ hc ψ hψ ((P ^ k) ∘ₗ P) hr).domain := by
        rw [hpow]
        exact (hPe.mem_domain_chartSobolevRealization_comp_iff hμ hc ψ hψ hm hkm hr hPk
          hkmr).2 ⟨LinearPMap.greenOperator_mem_domain hA h _, by rwa [hAv]⟩
      obtain ⟨hf, _, heq⟩ :=
        chartSobolevRealization_comp_apply hμ hc ψ hψ hm hkm hr hP hPk hkmr ⟨_, hmem⟩
      refine ⟨hmem, heq.symm.trans ((congrArg _ (Subtype.ext ?_)).trans hPw)⟩
      exact (congrArg (fun v ↦ chartSobolevRealization hμ hc ψ hψ P hm v)
        (Subtype.ext (hpow f) : (⟨_, hf⟩ : (chartSobolevRealization hμ hc ψ hψ P hm).domain) =
          ⟨_, LinearPMap.greenOperator_mem_domain hA h _⟩)).trans hAv
    · -- `G^{k + 1} (P^{k + 1} u) = G (G^k (P^k (P u))) = G (P u) = u`.
      obtain ⟨hf, hPf, heq⟩ :=
        chartSobolevRealization_comp_apply hμ hc ψ hψ hm hkm hr hP hPk hkmr u
      rw [← heq, hpow, ih₂ ⟨_, hPf⟩]
      exact LinearPMap.greenOperator_apply_apply_of_ker_eq_bot hA h hker ⟨u, hf⟩

include hpos in
/-- **Integer powers of a positive elliptic operator.** On a compact manifold, let `P` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(M, μ)`, with domain `H^m(M)`, is self-adjoint with compact resolvent and strictly positive.
Then for every `k : ℕ` the spectral power `A^k` (`LinearPMap.posPow`) is the realization of `P^k`
in `L²(M, μ)`, with domain `H^{k m}(M)`. -/
theorem IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow (k : ℕ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k =
      chartSobolevRealization hμ hc ψ hψ (P ^ k) (mul_nonneg k.cast_nonneg hm) := by
  obtain ⟨h₁, h₂⟩ := chartSobolevRealization_pow_greenOperator_pow hμ hc ψ hψ hPe hm hA h hker k
    (mul_nonneg k.cast_nonneg hm) rfl
  rw [← LinearPMap.negPow_natCast hpos] at h₁ h₂
  refine LinearPMap.ext (le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_) fun x hx _ ↦ ?_
  · rw [LinearPMap.posPow_domain] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (h₁ f).1
  · rw [LinearPMap.posPow_domain]
    exact ⟨_, h₂ ⟨x, hx⟩⟩
  · rw [LinearPMap.posPow_apply_eq_iff hpos hker]
    exact (h₂ ⟨x, _⟩).symm

include hpos in
/-- **The domain of `A^k` is `H^{k m}(M)`.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)`, with
domain `H^m(M)`, is self-adjoint with compact resolvent and strictly positive. Then for every
`k : ℕ`, an element of `L²(M, μ)` lies in the domain of the spectral power `A^k` exactly when it
lies in the Sobolev space `H^{k m}(M)`. -/
theorem IsClassicalElliptic.mem_domain_posPow_natCast_iff (k : ℕ) {f : Lp ℂ 2 μ} :
    f ∈ ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k).domain ↔
      ∃ x, chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm) x = f := by
  rw [hPe.posPow_natCast_eq_chartSobolevRealization_pow hμ hc ψ hψ hm hA h hpos hker]
  exact mem_domain_chartSobolevRealization_iff hμ hc ψ hψ _ _

include hψ in
omit hker [MeasurableSpace M] [BorelSpace M] in
/-- **Powers of an invertible elliptic operator are invertible on the Sobolev scale.** On a compact
manifold, let `P` be an elliptic classical pseudodifferential operator of order `m` whose extension
`H^s(M) → H^{s - m}(M)` is bijective for one real `s`. Then for every `k : ℕ` and every real `t`
the extension of `P^k` to `H^t(M) → H^{t - k m}(M)` is bijective: it is the composite of the
extensions of `P` to `H^{t - j m}(M) → H^{t - (j + 1) m}(M)` for `j < k`, each bijective
(`TauCeti.IsClassicalElliptic.chartSobolevExtension_bijective_of_bijective`). -/
theorem IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective {s : ℝ}
    (hPb : Function.Bijective (chartSobolevExtension hc ψ hc ψ P s (s - m))) (k : ℕ) (t : ℝ) :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t (t - k * m)) := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- The target order is a variable so that it can be matched after each step.
  suffices key : ∀ (k : ℕ) (t r : ℝ), r = t - k * m →
      Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t r) from key k t _ rfl
  intro k
  induction k with
  | zero =>
    rintro t r hr
    obtain rfl : r = t := by simpa using hr
    have h1 : chartSobolevExtension hc ψ hc ψ (P ^ 0) r r = 1 := by
      rw [pow_zero, Module.End.one_eq_id]
      exact LinearMap.rangeClosureExtension_id_self
    rw [h1]
    exact Function.bijective_id
  | succ k ih =>
    rintro t r hr
    -- `P^{k + 1} = P^k ∘ P`, extended through `H^{t - m}(M)`.
    rw [pow_succ P k, Module.End.mul_eq_comp, ← chartSobolevExtension_comp_of_mem
      (pow_mem_classicalPseudodifferentialOperators hP k) hP hψ hψ le_rfl
      (by rw [hr]; push_cast; linarith)]
    exact (ih (t - m) r (by rw [hr]; push_cast; ring)).comp
      (hPe.chartSobolevExtension_bijective_of_bijective hP hψ hψ hPb t)

omit hPe in
include hA h in
/-- The extension of `P` to `H^m(M) → H⁰(M)` is bijective when its realization `A` in
`L²(M, μ)` is self-adjoint with compact resolvent and injective: through `H⁰(M) = L²(M, μ)`, its
inverse is the Green operator `G = A⁻¹`. -/
private theorem chartSobolevExtension_bijective_of_ker_eq_bot :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ P m 0) := by
  have h₁ := LinearPMap.apply_greenOperator_of_ker_eq_bot hA h hker
  have h₂ := LinearPMap.greenOperator_apply_apply_of_ker_eq_bot hA h hker
  set J₀ := chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ
  -- The realization of `P` sends the image of `x ∈ H^m(M)` to that of `P x`.
  have happ (x : chartSobolevSpace hc ψ m) :
      chartSobolevRealization hμ hc ψ hψ P hm
          ⟨_, chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ _ hm x⟩ =
        J₀ (chartSobolevExtension hc ψ hc ψ P m 0 x) :=
    chartSobolevRealization_apply hμ hc ψ hψ _ hm rfl
  refine ⟨fun x y hxy ↦ chartSobolevToLp_injective hc ψ hμ hψ hm ?_, fun y ↦ ?_⟩
  · -- `x = G (P x)`, and likewise for `y`.
    have hx := h₂ ⟨_, chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ _ hm x⟩
    have hy := h₂ ⟨_, chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ _ hm y⟩
    rw [happ] at hx hy
    exact hx.symm.trans (hxy ▸ hy)
  · -- `G (J₀ y)` is the image of some `x ∈ H^m(M)`, with `P x = y`.
    have hf := LinearPMap.greenOperator_mem_domain hA h (J₀ y)
    obtain ⟨x, hx⟩ := (mem_domain_chartSobolevRealization_iff hμ hc ψ hψ _ hm).1 hf
    refine ⟨x, J₀.injective ?_⟩
    rw [← chartSobolevRealization_apply hμ hc ψ hψ _ hm (y := ⟨_, hf⟩) hx, h₁]

include hA h in
/-- **`P^k` is an isomorphism `H^t(M) → H^{t - k m}(M)`.** On a compact manifold, let `P` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(M, μ)`, with domain `H^m(M)`, is self-adjoint with compact resolvent and injective. Then for
every `k : ℕ` and every real `t` the extension of `P^k` to `H^t(M) → H^{t - k m}(M)` is bijective.
No positivity is assumed. When `A` is moreover positive, the realization of `P^k` with domain
`H^{k m}(M)` is the spectral power `A^k`
(`TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`), defined as the
inverse of `A^{-k}` (`LinearPMap.posPow`, `LinearPMap.negPow`). -/
theorem IsClassicalElliptic.chartSobolevExtension_pow_bijective (k : ℕ) (t : ℝ) :
    Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) t (t - k * m)) :=
  hPe.chartSobolevExtension_pow_bijective_of_bijective hc ψ hψ (s := m)
    (by
      rw [sub_self]
      exact chartSobolevExtension_bijective_of_ker_eq_bot hμ hc ψ hψ hm hA h hker) k t

end RealizationPow

end TauCeti
