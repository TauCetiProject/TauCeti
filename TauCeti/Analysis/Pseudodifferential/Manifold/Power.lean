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
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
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

This file identifies the domains of the integer powers with the Sobolev spaces:

`dom A^k = H^{k m}(M)` for every `k : ℕ`

(`TauCeti.IsClassicalElliptic.domain_posPow_natCast_chartSobolevRealization`), and the graph
norm of `A^k` with the norm of `H^{k m}(M)`: there is `C` with `‖x‖_{H^{k m}} ≤ C ‖A^k x‖` and
`‖A^k x‖ ≤ C ‖x‖_{H^{k m}}` (`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast`).
Equivalently, `A^{-k}` is an isomorphism of `L²(M, μ)` onto `H^{k m}(M)`
(`TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_natCast`).
On a smooth function `u`, `A^k u` is the class of `P^k u`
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

Without any hypothesis on the kernel, elliptic regularity in `L²`
(`TauCeti.IsClassicalElliptic.chartSobolevRealization_apply_mem_range_iff`) and the regularity of
the kernel (`TauCeti.IsClassicalElliptic.ker_chartSobolevRealization_subset_range_chartSobolevToLp`)
show that the Green operator gains exactly `m` orders: for `t ≥ 0`, `G f ∈ H^{t + m}(M)` if and only
if `f ∈ H^t(M)`, and `G^k f ∈ H^{t + k m}(M)` if and only if `f ∈ H^t(M)`
(`TauCeti.IsClassicalElliptic.greenOperator_pow_chartSobolevRealization_mem_range_iff`).

The same holds for every real `s ≥ 0`:

`dom A^s = H^{s m}(M)`

(`TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization`), and `A^{-s}` is an
isomorphism of `L²(M, μ)` onto `H^{s m}(M)`
(`TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow`), so the
norm of `H^{s m}(M)` is equivalent to `‖A^s x‖`
(`TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow`). More generally `A^{-σ}` is an
isomorphism of `H^{τ m}(M)` onto `H^{(σ + τ) m}(M)` for all real `σ, τ ≥ 0` (in the namespace
`TauCeti`,
`IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp`), so
`A^{-σ}` gains exactly `σ m` orders
(`TauCeti.IsClassicalElliptic.negPow_chartSobolevRealization_mem_range_iff`). For `0 ≤ θ ≤ 1` this
is complex interpolation: the domain of `A^θ` is the interpolation space `[L²(M, μ), dom A]_θ`
(`LinearPMap.domainCoupleComplexMethodEquiv`), the isomorphisms `H⁰(M) ≃ L²(M, μ)` and
`A^{-1} : L²(M, μ) ≃ H^m(M)` identify the couple `(L²(M, μ), dom A)` with `(H⁰(M), H^m(M))`
(`LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow`), and
`[H⁰(M), H^m(M)]_θ = H^{θ m}(M)` (`TauCeti.chartSobolevComplexMethodEquiv`). A general `s` is
`k + θ` with `k = ⌊s⌋`, and `A^{-s} = G^k A^{-θ}`, where `G^k` gains exactly `k m` orders
(`LinearPMap.range_negPow_eq_of_le_one`). For instance, on the circle with `A = 1 - ∂²`,
`dom A^{1/2} = H^1`.

For real `s ≥ 0`, the domain of `A^s` therefore lies between consecutive integer levels: it is
contained in `H^{j m}(M)` for natural `j ≤ s` and contains `H^{k m}(M)` for natural `k ≥ s`.
Smooth functions lie in the domain of every `A^s`, since a smooth function lies in every
`H^{s m}(M)`. If `m > 0`, every power `A^{-s}` and `A^s` maps smooth functions to smooth functions:
a smooth function is `A^{-k} g` for some `g ∈ L²(M, μ)`, and the powers of `A` commute.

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

For `m > 0` the real powers act on the whole Sobolev scale: for real `s ≥ 0` and every real `t`,
including negative orders, `A^{-s}` extends from smooth functions to an isomorphism
`H^t(M) ≃ H^{t + s m}(M)`
(`IsClassicalElliptic.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`).
This isomorphism is unique, and its inverse extends `A^s`
(`IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`).
For `t ≥ 0` it is the restriction of `A^{-s}`, since `H^t(M)` is the range of `A^{-t / m}`
(`exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg` in the
namespace `TauCeti.IsClassicalElliptic`).
For `t < 0` it is conjugate to the case `t + k m ≥ 0` by the isomorphisms
`P^k : H^{r + k m}(M) ≃ H^r(M)`, since `A^{-s} = P^k A^{-s} A^{-k}` on smooth functions. For
instance, on the circle with `A = 1 - ∂²`, `A^{-1/2}` is an isomorphism `H^{-1} ≃ H^0`.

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

Such approximate resolvents come from right parametrices on the Sobolev scale: if
`(P - z) G z = 1 + V z` with `G z : H⁰(M) → H^{s'}(M)` and remainders `V z : H⁰(M) → H^{r'}(M)`,
`s m < r'`, then `G z` read in `L²(M, μ)` is a right parametrix of `A - z`
(`TauCeti.exists_mem_domain_chartSobolevRealization_sub_smul_eq_add`). If the remainders are
bounded uniformly in `z`, and the `G z` are continuous in `z` as operators into some `H^ρ(M)`,
`ρ ≤ m`, then the remainders are continuous into `H^{s m}(M)`, by the parametrix identity and
Ehrling's inequality (`TauCeti.continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add`). On a
set of spectral parameters containing the negative real axis, `A^{-σ}` is then Balakrishnan's
integral of the `G(-t)` up to an operator `L²(M, μ) → H^{s m}(M)`
(`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`). If the
parametrices are only given at the spectral parameters `-t` with `t > T`, as for symbols that are
elliptic with parameter only for large parameters, the integral runs over `t > T` and the integer
powers `A^{-(k + 1)}`, `k < K`, with `K ≥ s`, make up for the missing part
(`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`).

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
* `TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_natCast`:
  `A^{-k}` is an isomorphism of `L²(M, μ)` onto `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast`: the norm of
  `H^{k m}(M)` is equivalent to the graph norm `‖A^k x‖` of `A^k`.
* `TauCeti.IsClassicalElliptic.range_negPow_chartSobolevRealization`,
  `TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization`: for real `s ≥ 0`, the range
  of `A^{-s}` and the domain of `A^s` are `H^{s m}(M)`.
* `TauCeti.IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow`,
  `TauCeti.IsClassicalElliptic.exists_norm_le_mul_norm_posPow`: for real `s ≥ 0`, `A^{-s}` is an
  isomorphism of `L²(M, μ)` onto `H^{s m}(M)`, and the norm of `H^{s m}(M)` is equivalent to
  `‖A^s x‖`.
* `IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp`,
  `TauCeti.IsClassicalElliptic.negPow_chartSobolevRealization_mem_range_iff`: for real
  `σ, τ ≥ 0`, `A^{-σ}` is an isomorphism of `H^{τ m}(M)` onto `H^{(σ + τ) m}(M)`.
* `TauCeti.IsClassicalElliptic.domain_posPow_chartSobolevRealization_subset_range`,
  `TauCeti.IsClassicalElliptic.range_chartSobolevToLp_subset_domain_posPow_chartSobolevRealization`:
  `H^{k m}(M) ⊆ dom A^s ⊆ H^{j m}(M)` for natural `j ≤ s ≤ k`.
* `TauCeti.IsClassicalElliptic.toLp_mem_domain_posPow_chartSobolevRealization`: smooth functions
  lie in the domain of every `A^s`.
* `TauCeti.IsClassicalElliptic.exists_toLp_eq_negPow_chartSobolevRealization_toLp`,
  `TauCeti.IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp`: for `m > 0`,
  the real powers preserve smooth functions.
* `TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub`: `A^{-σ}` is
  the resolvent integral of approximate resolvents of `A + t` up to an operator with values in
  `H^{s m}(M)`, when their remainders take values in `H^{s m}(M)` uniformly in `t`.
* `TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`: the same for
  right parametrices `(P - z) G z = 1 + V z` on the Sobolev scale, with `G(-t)` read in `L²(M, μ)`.
* `TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`: the
  same for parametrices given only at the spectral parameters `-t`, `t > T`, with a combination of
  integer powers `A^{-(k + 1)}` added.
* `TauCeti.IsClassicalElliptic.posPow_natCast_eq_chartSobolevRealization_pow`: `A^k` is the
  realization of `P^k` with domain `H^{k m}(M)`.
* `TauCeti.IsClassicalElliptic.mem_domain_posPow_natCast_iff`: the domain of `A^k` is
  `H^{k m}(M)`, as a membership statement.
* `TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective_of_bijective`: if `P` is an
  isomorphism `H^s(M) → H^{s - m}(M)` for one `s`, then `P^k` is an isomorphism
  `H^t(M) → H^{t - k m}(M)` for all `k` and `t`.
* `TauCeti.IsClassicalElliptic.chartSobolevExtension_pow_bijective`: `P^k` is an isomorphism
  `H^t(M) → H^{t - k m}(M)`, without the positivity assumption.
* `exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg`
  (in the namespace `TauCeti.IsClassicalElliptic`):
  for real `s, t ≥ 0` and `m > 0`, `A^{-s}` restricts to an isomorphism `H^t(M) ≃ H^{t + s m}(M)`.
* `IsClassicalElliptic.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`:
  for real `s ≥ 0` and every real `t`, `A^{-s}` extends to an isomorphism
  `H^t(M) ≃ H^{t + s m}(M)`.
* `IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`:
  this isomorphism is unique, and its inverse extends `A^s`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator) and Chapter I, §8 (elliptic operators on a
  compact manifold as closed operators in `L²`).
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* H. Triebel, *Interpolation Theory, Function Spaces, Differential Operators*, North-Holland,
  1978, §1.18.10 (the domains of the fractional powers of a positive self-adjoint operator are
  complex interpolation spaces).
-/

public section

noncomputable section

open MeasureTheory Set OpenPartialHomeomorph TauCeti.CompatibleCouple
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

/-! ### Real powers -/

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
/-- An element of the range of `A^{-r}` is smooth if, for every `t ≥ 0`, there is a natural number
`k ≤ r` with `t ≤ k m`. -/
private theorem IsClassicalElliptic.exists_toLp_eq_of_forall_negPow_chartSobolevRealization_eq
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {r : ℝ → ℝ≥0}
    (hr : ∀ t, ∃ k : ℕ, (k : ℝ≥0) ≤ r t ∧ t ≤ k * m) {g : ℝ → Lp ℂ 2 μ} {f : Lp ℂ 2 μ}
    (hf : ∀ t, (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h (r t) (g t) = f) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) = f := by
  refine (exists_toLp_eq_iff_forall_mem_range_chartSobolevToLp hc ψ hμ hψ f).2 fun t ht ↦ ?_
  obtain ⟨k, hkr, htk⟩ := hr t
  refine range_chartSobolevToLp_subset hc ψ hμ hψ ht htk ?_
  exact hPe.domain_posPow_chartSobolevRealization_subset_range hA h hpos hker hkr
    (hf t ▸ LinearPMap.negPow_mem_posPow_domain _ _)

/-! ### Equivalence of norms -/

include hpos in
/-- **`A^{-k}` is an isomorphism of `L²(M, μ)` onto `H^{k m}(M)`.** Let `P` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact
resolvent. For every `k : ℕ`, there is an isomorphism of Banach spaces `e : L²(M, μ) ≃ H^{k m}(M)`
whose composition with the inclusion `H^{k m}(M) ⊆ L²(M, μ)` is the spectral power `A^{-k}`. -/
theorem IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_natCast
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
  obtain ⟨e, he⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_natCast hA h hpos hker k
  obtain ⟨C, hC⟩ := LinearPMap.exists_norm_le_mul_norm_posPow_of_negPow_eq hpos hker e he
  exact ⟨C, fun x ↦ hC x _⟩

end Integer

/-! ### The domains of the real powers -/

section RealPower

variable {hm : 0 ≤ m} (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm u, (u : Lp ℂ 2 μ)⟫_ℂ)

include hpos

/-- **The range of `A^{-θ}` for `0 ≤ θ ≤ 1`**, by complex interpolation. The isomorphisms
`H⁰(M) ≃ L²(M, μ)` and `A^{-1} : L²(M, μ) ≃ H^m(M)` identify the couple `(H⁰(M), H^m(M))` with
`(L²(M, μ), dom A)`, so `A^{-θ}` is an isomorphism of `L²(M, μ)` onto
`[H⁰(M), H^m(M)]_θ = H^{θ m}(M)`. -/
private theorem IsClassicalElliptic.range_negPow_chartSobolevRealization_of_le_one
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {θ : ℝ≥0} (hθ : θ ≤ 1) :
    LinearMap.range ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h θ :
        Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg θ.coe_nonneg hm) :
        chartSobolevSpace hc ψ (θ * m) →ₗ[ℂ] _) := by
  obtain ⟨e₁, he₁⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_natCast hA h hpos hker 1
  have h0 : (0 : ℝ) ≤ min 0 ((1 : ℕ) * m) := le_min le_rfl (mul_nonneg (Nat.cast_nonneg 1) hm)
  obtain ⟨E₁, hE₁⟩ := LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow hA h
    hpos hker (chartSobolevCouple hc ψ 0 ((1 : ℕ) * m))
    (j := (chartSobolevToLp μ hc ψ hμ hψ h0 : chartSobolevSpace hc ψ (min 0 ((1 : ℕ) * m)) →ₗ[ℂ] _))
    (chartSobolevToLp_injective hc ψ hμ hψ h0) (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm e₁
    (fun f ↦ by simp [chartSobolevToLp_chartSobolevInclusion, chartSobolevToLp_zero])
    (fun f ↦ by simpa [chartSobolevToLp_chartSobolevInclusion] using he₁ f) hθ
  have hθ' : (θ : ℝ) ∈ Icc 0 1 := ⟨θ.coe_nonneg, by exact_mod_cast hθ⟩
  have hle : min 0 ((1 : ℕ) * m) ≤ (1 - θ) * 0 + θ * ((1 : ℕ) * m) :=
    Convex.min_le_combo _ _ (sub_nonneg.2 hθ'.2) hθ'.1 (sub_add_cancel 1 _)
  -- `L²(M, μ) ≃ [H⁰(M), H^m(M)]_θ ≃ H^{θ m}(M)`, read in `L²(M, μ)`, is `A^{-θ}`.
  set E₂ := chartSobolevComplexMethodEquiv hc ψ 0 ((1 : ℕ) * m) hψ hθ'
  have hE (f : Lp ℂ 2 μ) : chartSobolevToLp μ hc ψ hμ hψ (h0.trans hle) (E₂ (E₁ f)) =
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h θ f := by
    rw [← chartSobolevToLp_chartSobolevInclusion hc ψ hμ hψ h0 hle,
      chartSobolevInclusion_chartSobolevComplexMethodEquiv]
    exact hE₁ f
  refine SetLike.coe_injective ?_
  simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [range_chartSobolevToLp_congr hc ψ hμ hψ (by push_cast; ring) _ (h0.trans hle)]
  ext f
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨E₂ (E₁ g), (hE g).trans hg⟩, fun ⟨y, hy⟩ ↦ ⟨E₁.symm (E₂.symm y), ?_⟩⟩
  rw [← hE, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hy]

/-- **The range of `A^{-s}` is `H^{s m}(M)`.** Let `P` be elliptic of order `m ≥ 0`, with a
strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact resolvent. For every
real `s ≥ 0`, the range of the spectral power `A^{-s}` is the image of `H^{s m}(M)` in
`L²(M, μ)`. -/
theorem IsClassicalElliptic.range_negPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (s : ℝ≥0) :
    LinearMap.range ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h s :
        Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) :
        chartSobolevSpace hc ψ (s * m) →ₗ[ℂ] _) := by
  -- `A^{-k} = G^k` maps `H^{θ m}(M)` exactly into `H^{(k + θ) m}(M) ⊆ H^{k m}(M)`.
  refine LinearPMap.range_negPow_eq_of_le_one hpos (Y := fun r ↦ LinearMap.range
      (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg r.coe_nonneg hm) :
        chartSobolevSpace hc ψ (r * m) →ₗ[ℂ] _))
    (fun θ hθ ↦ hPe.range_negPow_chartSobolevRealization_of_le_one hA h hpos hker hθ)
    (fun k θ _ ↦ ?_) (fun k θ _ f ↦ ?_) s
  · rw [LinearPMap.negPow_natCast hpos,
      hPe.range_greenOperator_pow_chartSobolevRealization hA h hker]
    rintro _ ⟨x, rfl⟩
    exact range_chartSobolevToLp_subset hc ψ hμ hψ (mul_nonneg k.cast_nonneg hm)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith [θ.coe_nonneg]) hm) ⟨x, rfl⟩
  · have hG := hPe.greenOperator_pow_chartSobolevRealization_mem_range_iff hA h k
      (mul_nonneg θ.coe_nonneg hm) f
    rw [range_chartSobolevToLp_congr hc ψ hμ hψ
      (show θ * m + k * m = ((k + θ : ℝ≥0) : ℝ) * m by push_cast; ring) _
      (mul_nonneg (k + θ : ℝ≥0).coe_nonneg hm)] at hG
    rw [LinearPMap.negPow_natCast hpos]
    exact hG

/-- **The domain of `A^s` is `H^{s m}(M)`.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(M, μ)`, with
domain `H^m(M)`, is self-adjoint with compact resolvent and strictly positive. For every real
`s ≥ 0`, the domain of the spectral power `A^s` is the image of `H^{s m}(M)` in `L²(M, μ)`. -/
theorem IsClassicalElliptic.domain_posPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (s : ℝ≥0) :
    ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain =
      LinearMap.range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) :
        chartSobolevSpace hc ψ (s * m) →ₗ[ℂ] _) := by
  rw [LinearPMap.posPow_domain, hPe.range_negPow_chartSobolevRealization hA h hpos hker]

/-- The image in `L²(M, μ)` of an element of `H^{s m}(M)` lies in the domain of `A^s`. -/
theorem IsClassicalElliptic.chartSobolevToLp_mem_domain_posPow
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    {s : ℝ≥0} (x : chartSobolevSpace hc ψ (s * m)) :
    chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) x ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain := by
  rw [hPe.domain_posPow_chartSobolevRealization hA h hpos hker]
  exact LinearMap.mem_range_self _ x

/-- **Smooth functions lie in the domains of the positive powers.** On a compact manifold, let
`P` be an elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A`
in `L²(M, μ)` is self-adjoint with compact resolvent and strictly positive. For every real
`s ≥ 0`, every smooth function lies in the domain of `A ^ s`. -/
theorem IsClassicalElliptic.toLp_mem_domain_posPow_chartSobolevRealization
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (s : ℝ≥0) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) ∈
      ((chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h s).domain :=
  chartSobolevToLp_toChartSobolevSpace hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) u ▸
    hPe.chartSobolevToLp_mem_domain_posPow hA h hpos hker _

/-- **On smooth functions, `A^k` is `P^k`.** Let `P` be elliptic of order `m ≥ 0`, with a
strictly positive self-adjoint realization `A` in `L²(M, μ)` that has compact resolvent. For every
`k : ℕ` and every smooth function `u`, the spectral power `A^k` sends the class of `u` in `L²` to
the class of `P^k u`. -/
theorem IsClassicalElliptic.posPow_natCast_chartSobolevRealization_toLp
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (chartSobolevRealization hμ hc ψ hψ P hm).posPow hA h k
        ⟨ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u),
          hPe.toLp_mem_domain_posPow_chartSobolevRealization hA h hpos hker k u⟩ =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass ((P ^ k) u)) := by
  set A := chartSobolevRealization hμ hc ψ hψ P hm
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- `G^k (P^k u) = u`, since `G (P v) = v` for every smooth `v`.
  have hG (k : ℕ) : (A.greenOperator hA h ^ k)
      (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass ((P ^ k) u))) =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
        ← chartSobolevRealization_toLp hμ hc ψ hψ P hm hP,
        A.greenOperator_apply_apply_of_ker_eq_bot hA h hker, ih]
  have hN : A.negPow hA h k (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass ((P ^ k) u))) =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) := by
    rw [LinearPMap.negPow_natCast hpos]
    exact hG k
  obtain ⟨_, hAk⟩ := LinearPMap.posPow_apply_of_negPow_apply_eq hpos hker hN
  exact hAk

/-- A smooth function is `A^{-k} g` for some `g ∈ L²(M, μ)`, for every natural number `k`. -/
private theorem IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_toLp
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (k : ℕ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ g, (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h k g =
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) := by
  have hu := hPe.toLp_mem_domain_posPow_chartSobolevRealization hA h hpos hker k u
  rw [LinearPMap.posPow_domain, LinearMap.mem_range] at hu
  exact hu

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
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h s) _
    (LinearPMap.negPow_injective hpos hker s)
    (chartSobolevToLp_injective hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm))
    (hPe.range_negPow_chartSobolevRealization hA h hpos hker s)
  exact ⟨e, DFunLike.congr_fun he⟩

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
  obtain ⟨C, hC⟩ := LinearPMap.exists_norm_le_mul_norm_posPow_of_negPow_eq hpos hker e he
  exact ⟨C, fun x ↦ hC x _⟩

/-- **`A^{-σ}` is an isomorphism of `H^{τ m}(M)` onto `H^{(σ + τ) m}(M)`.** Let `P` be elliptic of
order `m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(M, μ)` that has
compact resolvent. For all real `σ, τ ≥ 0`, there is an isomorphism of Banach spaces
`e : H^{τ m}(M) ≃ H^{(σ + τ) m}(M)` that is `A^{-σ}` read in `L²(M, μ)`. -/
theorem IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (σ τ : ℝ≥0) :
    ∃ e : chartSobolevSpace hc ψ (τ * m) ≃L[ℂ] chartSobolevSpace hc ψ ((σ + τ : ℝ≥0) * m), ∀ x,
      chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg (σ + τ).coe_nonneg hm) (e x) =
        (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ
          (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg τ.coe_nonneg hm) x) := by
  obtain ⟨eτ, heτ⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker τ
  obtain ⟨eστ, heστ⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker (σ + τ)
  exact LinearPMap.exists_continuousLinearEquiv_eq_negPow_of_negPow_eq hpos eτ heτ eστ heστ

/-- **`A^{-σ}` gains exactly `σ m` orders.** Let `P` be elliptic of order `m ≥ 0`, with a strictly
positive self-adjoint realization `A` in `L²(M, μ)` that has compact resolvent. For `f ∈ L²(M, μ)`
and real `σ, τ ≥ 0`, `A^{-σ} f ∈ H^{(σ + τ) m}(M)` if and only if `f ∈ H^{τ m}(M)`. -/
theorem IsClassicalElliptic.negPow_chartSobolevRealization_mem_range_iff
    (hPe : IsClassicalElliptic m P) (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥)
    (σ τ : ℝ≥0) (f : Lp ℂ 2 μ) :
    (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ f ∈
        range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg (σ + τ).coe_nonneg hm)) ↔
      f ∈ range (chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg τ.coe_nonneg hm)) := by
  obtain ⟨eτ, heτ⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker τ
  obtain ⟨eστ, heστ⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker (σ + τ)
  exact LinearPMap.negPow_mem_range_iff_of_negPow_eq hpos hker eτ heτ eστ heστ f

end RealPower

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
  -- `A^{-s} = ι e` for the inclusion `ι : H^{s m}(M) → L²(M, μ)` and an isomorphism `e`.
  obtain ⟨e, he⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker s
  exact LinearPMap.exists_negPow_eq_integral_sub_comp_of_negPow_eq hpos hker s hσ hσ1 _ e he hBR
    hRm hRC

variable (hμ hψ hm) in
/-- A right parametrix `G` of `P - z` on the Sobolev scale, with remainder `V`, gives a right
parametrix of the realization of `P` minus `z` in `L²(M, μ)`. -/
theorem exists_mem_domain_chartSobolevRealization_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators m) {s' r' : ℝ} (hms' : m ≤ s') (hr' : 0 ≤ r')
    {z : ℂ} {G : chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G) =
      1 + chartSobolevInclusion hc ψ hr' ∘L V) (f : Lp ℂ 2 μ) :
    ∃ hf : chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms')
        (G ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f)) ∈
          (chartSobolevRealization hμ hc ψ hψ P hm).domain,
      chartSobolevRealization hμ hc ψ hψ P hm ⟨_, hf⟩ - z • chartSobolevToLp μ hc ψ hμ hψ
          (hm.trans hms') (G ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f)) =
        f + chartSobolevToLp μ hc ψ hμ hψ hr'
          (V ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f)) := by
  set x := (chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm f
  have hy : chartSobolevToLp μ hc ψ hμ hψ hm (chartSobolevInclusion hc ψ hms' (G x)) =
      chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms') (G x) :=
    chartSobolevToLp_chartSobolevInclusion hc ψ hμ hψ hm hms' _
  refine ⟨hy ▸ chartSobolevToLp_mem_domain_chartSobolevRealization hμ hc ψ hψ P hm _, ?_⟩
  rw [chartSobolevRealization_apply hμ hc ψ hψ P hm hy]
  have hext := congrArg (fun L ↦ L (G x))
    (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
      (c' := c) (hc' := hc) (φ := ψ) (s := m) (t := 0) (s' := s') (t' := 0) hP hψ hms' le_rfl
      (by simp) (by linarith))
  have hx := congrArg (fun L ↦ L x) hGV
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self, chartSobolevInclusion_self] at hx hext
  rw [hext, eq_add_of_sub_eq hx]
  simp only [chartSobolevToLp_apply, map_add, map_smul, x,
    ContinuousLinearEquiv.apply_symm_apply]
  abel

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
variable (hψ hm) in
include hψ in
/-- **Continuity of the remainders.** Let `G z` be right parametrices of `P - z` on the Sobolev
scale, with remainders `V z` gaining `r'` orders, bounded uniformly in `z ∈ Λ`. If the `G z`,
followed by an inclusion into `H^ρ(M)` with `ρ ≤ m`, depend continuously on `z ∈ Λ`, then the
remainders depend continuously on `z ∈ Λ` as operators into `H^{σ'}(M)` for every `σ' < r'` with
`ρ - m ≤ σ'`. -/
theorem continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators m) {s' r' ρ σ' : ℝ} (hms' : m ≤ s')
    (hr' : 0 ≤ r') (hρs' : ρ ≤ s') (hρm : ρ ≤ m) (hσ' : ρ - m ≤ σ') (hσr' : σ' < r')
    {Λ : Set ℂ} {G : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : ∀ z ∈ Λ, chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G z -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G z) =
      1 + chartSobolevInclusion hc ψ hr' ∘L V z) {C : ℝ} (hV : ∀ z ∈ Λ, ‖V z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hρs' ∘L G z) Λ) :
    ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hσr'.le ∘L V z) Λ := by
  -- Followed further by the inclusion into `H^{ρ - m}(M)`, the remainders are expressed through
  -- the parametrices by the identity; Ehrling's inequality does the rest.
  refine (isCompactOperator_chartSobolevInclusion hc ψ hσr').continuousOn_comp_of_continuousOn_comp
    (chartSobolevInclusion_injective hc ψ hσ') hV ?_
  have hm0 : ρ - m ≤ 0 := by linarith
  refine ContinuousOn.congr ((((continuousOn_const (c := chartSobolevExtension hc ψ hc ψ P ρ
    (ρ - m))).clm_comp hG).sub (continuousOn_id.smul ((continuousOn_const
      (c := chartSobolevInclusion hc ψ (by linarith : ρ - m ≤ ρ))).clm_comp hG))).sub
        (continuousOn_const (c := chartSobolevInclusion hc ψ hm0))) fun z hz ↦ ?_
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx := congrArg (fun L ↦ chartSobolevInclusion hc ψ hm0 (L x)) (hGV z hz)
  have hext := congrArg (fun L ↦ L (G z x))
    (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
      (c' := c) (hc' := hc) (φ := ψ) (s := ρ) (t := ρ - m) (s' := s') (t' := 0) hP hψ hρs' hm0
      le_rfl (by linarith))
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self, map_sub, map_smul, map_add,
    chartSobolevInclusion_chartSobolevInclusion_apply, Pi.sub_apply, Pi.smul_apply',
    id] at hx hext ⊢
  rw [hext, sub_eq_iff_eq_add.1 hx]
  abel

include hpos in
/-- **Negative powers from parametrices on the Sobolev scale for large spectral parameters.** Let
`G z : H⁰(M) → H^{s'}(M)` be right parametrices of `P - z` with remainders
`V z : H⁰(M) → H^{r'}(M)`, for `z` in a set `Λ` containing the half-line `{-t | t > T}`, `T ≥ 0`,
the remainders bounded uniformly and the parametrices continuous in `z` as operators into some
`H^ρ(M)`, `ρ ≤ m`. Then for `0 < σ < 1`, `s m < r'` and natural `K ≥ s`, the negative power
`A^{-σ}` of the realization `A` of `P` is Balakrishnan's integral of the parametrices `G(-t)` over
`t > T`, read in `L²(M, μ)`, plus the combination `∑_{k < K} c_k A^{-(k + 1)}` of integer powers
with `c_k = (-1) ^ k T ^ (k + 1 - σ) / (k + 1 - σ)`, up to an operator `L²(M, μ) → H^{s m}(M)`.

Such parametrices come from symbols that are elliptic with parameter only for large spectral
parameters, as the weakly parametric resolvent parametrices of a positive elliptic operator of
any order are. For `T = 0` the integer powers drop out
(`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`). -/
theorem IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add
    (hPe : IsClassicalElliptic m P) (hP : P ∈ classicalPseudodifferentialOperators m)
    (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥) (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) {T : ℝ} (hT : 0 ≤ T) {s' r' ρ : ℝ} (hms' : m ≤ s')
    (hr' : 0 ≤ r') (hρs' : ρ ≤ s') (hρm : ρ ≤ m) (hsr' : s * m < r') {Λ : Set ℂ}
    (hΛ : ∀ t : ℝ, T < t → -(t : ℂ) ∈ Λ)
    {G : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : ∀ z ∈ Λ, chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G z -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G z) =
      1 + chartSobolevInclusion hc ψ hr' ∘L V z) {C : ℝ} (hV : ∀ z ∈ Λ, ‖V z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hρs' ∘L G z) Λ) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m),
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • ((∫ t in Ioi T, t ^ (-(σ : ℝ)) •
          (chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms') ∘L G (-t) ∘L
            ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm : Lp ℂ 2 μ →L[ℂ] _))) +
          ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
            (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h (k + 1)) -
          chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) ∘L S := by
  set e₀ := chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ
  have hsr : (s : ℝ) * m ≤ r' := hsr'.le
  -- The remainders `R t`, read in `L²(M, μ)` and in `H^{s m}(M)`.
  set R : ℝ → Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m) := fun t ↦
    chartSobolevInclusion hc ψ hsr ∘L V (-t) ∘L (e₀.symm : Lp ℂ 2 μ →L[ℂ] _)
  obtain ⟨e, he⟩ := hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow hA h hpos hker s
  have hRc : ContinuousOn R (Ioi T) := by
    have hV' := continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add hψ hm hP hms' hr'
      hρs' hρm (by nlinarith [s.coe_nonneg]) hsr' hGV hV hG
    exact ((hV'.comp (by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ)).continuousOn
      fun t ht ↦ hΛ t ht).clm_comp continuousOn_const).congr fun t _ ↦
        (ContinuousLinearMap.comp_assoc _ _ _).symm
  refine LinearPMap.exists_negPow_eq_integral_Ioi_add_sum_sub_comp_of_continuousOn hpos hker s
    hsK hσ hσ1 hT _ e he (R := R) (fun t ht f ↦ ?_) hRc (C := ‖chartSobolevInclusion hc ψ hsr‖ *
      (C * ‖(e₀.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0)‖)) fun t ht ↦ ?_
  · obtain ⟨hf, hBf⟩ := exists_mem_domain_chartSobolevRealization_sub_smul_eq_add hμ hψ hm hP hms'
      hr' (hGV (-t) (hΛ t ht)) f
    refine ⟨hf, ?_⟩
    rw [neg_smul, sub_neg_eq_add,
      ← chartSobolevToLp_chartSobolevInclusion hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) hsr] at hBf
    exact hBf
  · calc _ ≤ ‖chartSobolevInclusion hc ψ hsr‖ *
          (‖V (-t)‖ * ‖(e₀.symm : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ 0)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ _ := by gcongr; exact hV _ (hΛ t ht)

include hpos in
/-- **Negative powers from parametrices on the Sobolev scale.** Let `G z : H⁰(M) → H^{s'}(M)` be
right parametrices of `P - z` with remainders `V z : H⁰(M) → H^{r'}(M)`, for `z` in a set `Λ`
containing the negative real axis, the remainders bounded uniformly and the parametrices continuous
in `z` as operators into some `H^ρ(M)`, `ρ ≤ m`. Then for `0 < σ < 1` and `s m < r'`, the negative
power `A^{-σ}` of the realization `A` of `P` is Balakrishnan's integral of the parametrices
`G(-t)`, read in `L²(M, μ)`, up to an operator `L²(M, μ) → H^{s m}(M)`. -/
theorem IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add
    (hPe : IsClassicalElliptic m P) (hP : P ∈ classicalPseudodifferentialOperators m)
    (hker : (chartSobolevRealization hμ hc ψ hψ P hm).ker = ⊥) (s : ℝ≥0) {σ : ℝ≥0}
    (hσ : 0 < σ) (hσ1 : σ < 1) {s' r' ρ : ℝ} (hms' : m ≤ s') (hr' : 0 ≤ r') (hρs' : ρ ≤ s')
    (hρm : ρ ≤ m) (hsr' : s * m < r') {Λ : Set ℂ} (hΛ : ∀ t : ℝ, 0 < t → -(t : ℂ) ∈ Λ)
    {G : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ s'}
    {V : ℂ → chartSobolevSpace hc ψ 0 →L[ℂ] chartSobolevSpace hc ψ r'}
    (hGV : ∀ z ∈ Λ, chartSobolevExtension hc ψ hc ψ P s' 0 ∘L G z -
        z • (chartSobolevInclusion hc ψ (hm.trans hms') ∘L G z) =
      1 + chartSobolevInclusion hc ψ hr' ∘L V z) {C : ℝ} (hV : ∀ z ∈ Λ, ‖V z‖ ≤ C)
    (hG : ContinuousOn (fun z ↦ chartSobolevInclusion hc ψ hρs' ∘L G z) Λ) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace hc ψ (s * m),
      (chartSobolevRealization hμ hc ψ hψ P hm).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) •
          (chartSobolevToLp μ hc ψ hμ hψ (hm.trans hms') ∘L G (-t) ∘L
            ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).symm : Lp ℂ 2 μ →L[ℂ] _))) -
          chartSobolevToLp μ hc ψ hμ hψ (mul_nonneg s.coe_nonneg hm) ∘L S := by
  obtain ⟨S, hS⟩ := hPe.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add hA h hpos hP
    hker s (Nat.le_ceil s) hσ hσ1 le_rfl hms' hr' hρs' hρm hsr' hΛ hGV hV hG
  refine ⟨S, ?_⟩
  -- For `T = 0` the coefficients `0 ^ (k + 1 - σ)` of the integer powers vanish.
  rw [hS, Finset.sum_eq_zero fun k _ ↦ ?_, add_zero]
  have : (0 : ℝ) < k + 1 - σ := by
    have := NNReal.coe_lt_one.2 hσ1
    have := k.cast_nonneg (α := ℝ)
    linarith
  rw [Real.zero_rpow this.ne', mul_zero, zero_div, zero_smul]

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
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
          (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)) := by
  -- For `t ≤ k m`, write `u = A^{-k} g`; then `A^{-s} u = A^{-(s + k)} g` with `k ≤ s + k`.
  choose k hk using fun t : ℝ ↦ exists_nat_ge (t / m)
  choose g hg using fun t ↦
    hPe.exists_negPow_chartSobolevRealization_eq_toLp hA h hpos hker (k t) u
  refine hPe.exists_toLp_eq_of_forall_negPow_chartSobolevRealization_eq hA h hpos hker
    (r := fun t ↦ s + k t) (fun t ↦ ⟨k t, le_add_self, (div_le_iff₀ hm).1 (hk t)⟩) (g := g)
    fun t ↦ ?_
  rw [LinearPMap.negPow_add hpos, mul_apply_eq_comp, hg]

/-- **The positive powers preserve smoothness.** On a compact manifold, let `P` be an elliptic
classical pseudodifferential operator of order `m > 0` whose realization `A` in `L²(M, μ)` is
self-adjoint with compact resolvent and strictly positive. For every real `s ≥ 0` and every
smooth function `u`, `A ^ s u` is the class of a smooth function. -/
theorem IsClassicalElliptic.exists_toLp_eq_posPow_chartSobolevRealization_toLp
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).posPow hA h s
          ⟨_, hPe.toLp_mem_domain_posPow_chartSobolevRealization hA h hpos hker s u⟩ := by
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
  -- The realization is the operator `ι x ↦ J₀ (P x)` on the common domain `H^m(M)`.
  have hdef := chartSobolevRealization_def hμ hc ψ hψ P hm
  have hinv := ContinuousLinearMap.isInvertible_of_ker_domainOperator_eq_bot (hdef ▸ hA)
    (hdef ▸ h) (hdef ▸ hker)
  exact ((chartSobolevSpaceZeroEquivLp μ hc ψ hμ hψ).bijective.of_comp_iff' _).1
    (ContinuousLinearMap.isInvertible_iff_bijective.1 hinv)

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

/-! ### The powers on the whole Sobolev scale -/

section SobolevScale

variable (hm : 0 < m) (hA : IsSelfAdjoint (chartSobolevRealization hμ hc ψ hψ P hm.le))
  (h : (chartSobolevRealization hμ hc ψ hψ P hm.le).HasCompactResolvent)
  (hpos : ∀ u : (chartSobolevRealization hμ hc ψ hψ P hm.le).domain,
    0 ≤ RCLike.re ⟪chartSobolevRealization hμ hc ψ hψ P hm.le u, (u : Lp ℂ 2 μ)⟫_ℂ)
  (hker : (chartSobolevRealization hμ hc ψ hψ P hm.le).ker = ⊥)
include hpos hker

namespace IsClassicalElliptic

/-- **`A^{-s}` is an isomorphism `H^t(M) ≃ H^{t + s m}(M)` for `t ≥ 0`.** On a compact manifold,
let `P` be an elliptic classical pseudodifferential operator of order `m > 0` whose realization `A`
in `L²(M, μ)` is self-adjoint with compact resolvent and strictly positive. For all real `s ≥ 0`
and `t ≥ 0`, there is an isomorphism of Banach spaces `e : H^t(M) ≃ H^{t + s m}(M)` which, read
in `L²(M, μ)`, is the spectral power `A^{-s}`. This restates
`IsClassicalElliptic.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp`
with `t = (t / m) m`. -/
theorem exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ∃ e : chartSobolevSpace hc ψ t ≃L[ℂ] chartSobolevSpace hc ψ (t + s * m), ∀ x,
      chartSobolevToLp μ hc ψ hμ hψ (add_nonneg ht (mul_nonneg s.coe_nonneg hm.le)) (e x) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
          (chartSobolevToLp μ hc ψ hμ hψ ht x) := by
  -- With `r = t / m`, `H^t(M)` is the image of `A^{-r}` and `H^{t + s m}(M)` that of
  -- `A^{-(s + r)} = A^{-s} A^{-r}`.
  set r : ℝ≥0 := ⟨t / m, div_nonneg ht hm.le⟩
  have hr : (r : ℝ) * m = t := div_mul_cancel₀ t hm.ne'
  -- The isomorphisms for `A^{-r}` and `A^{-(s + r)}` land in `H^{r m}(M)` and `H^{(s + r) m}(M)`,
  -- whose orders equal `t` and `t + s m` only propositionally, so generalize the orders.
  suffices key : ∀ a b : ℝ, (r : ℝ) * m = a → ((s + r : ℝ≥0) : ℝ) * m = b →
      ∀ (ha : 0 ≤ a) (hb : 0 ≤ b), ∃ e : chartSobolevSpace hc ψ a ≃L[ℂ] chartSobolevSpace hc ψ b,
        ∀ x, chartSobolevToLp μ hc ψ hμ hψ hb (e x) =
          (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
            (chartSobolevToLp μ hc ψ hμ hψ ha x) from
    key t (t + s * m) hr (by rw [NNReal.coe_add, add_mul, hr, add_comm]) ht _
  rintro a b rfl rfl _ _
  exact hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp hA h hpos hker
    s r

end IsClassicalElliptic

/-- **`A^{-s}` is an isomorphism `H^t(M) ≃ H^{t + s m}(M)` for every real `t`.** On a compact
manifold, let `P` be an elliptic classical pseudodifferential operator of order `m > 0` whose
realization `A` in `L²(M, μ)` is self-adjoint with compact resolvent and strictly positive. For all
real `s ≥ 0` and every real `t`, including negative orders, there is an isomorphism of Banach spaces
`e : H^t(M) ≃ H^{t + s m}(M)` extending the spectral power `A^{-s}` from smooth functions: if
`u` and `v` are smooth and `A^{-s} u = v`, then `e u = v`. Its uniqueness, and the inverse
extending `A^s`, are
`IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow`.
-/
theorem IsClassicalElliptic.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0) (t : ℝ) :
    ∃ e : chartSobolevSpace hc ψ t ≃L[ℂ] chartSobolevSpace hc ψ (t + s * m),
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) =
            (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
              (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)) →
          e (toChartSobolevSpace hc ψ t u) = toChartSobolevSpace hc ψ (t + s * m) v := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  -- A smooth function is determined by its class in `L²(M, μ)`.
  have hinj : Function.Injective fun u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ ↦
      ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u) := fun u v huv ↦
    toChartSobolevSpace_injective hc ψ hψ 0 <| chartSobolevToLp_injective hc ψ hμ hψ le_rfl <| by
      rwa [chartSobolevToLp_toChartSobolevSpace, chartSobolevToLp_toChartSobolevSpace]
  -- With `t + k m ≥ 0`, `e` is `A^{-s} : H^{t + k m} ≃ H^{t + k m + s m}` conjugated by `P^k`.
  obtain ⟨k, hk⟩ := exists_nat_ge (-t / m)
  have hτ : 0 ≤ t + k * m := by
    rw [div_le_iff₀ hm] at hk
    linarith
  obtain ⟨e₀, he₀⟩ :=
    hPe.exists_continuousLinearEquiv_chartSobolevToLp_eq_negPow_chartSobolevToLp_of_nonneg hm hA h
      hpos hker s hτ
  -- The extensions of `P^k` from `H^a(M)` to `H^{a - k m}(M)` are isomorphisms.
  have hb (a r : ℝ) (har : a - k * m = r) :
      Function.Bijective (chartSobolevExtension hc ψ hc ψ (P ^ k) a r) := by
    subst har
    exact hPe.chartSobolevExtension_pow_bijective hμ hc ψ hψ hm.le hA h hker k a
  let B (a r : ℝ) (har : a - k * m = r) := ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.2 (hb a r har).1) (LinearMap.range_eq_top.2 (hb a r har).2)
  have hB (a r : ℝ) (har : a - k * m = r) (w : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      B a r har (toChartSobolevSpace hc ψ a w) = toChartSobolevSpace hc ψ r ((P ^ k) w) :=
    chartSobolevExtension_toChartSobolevSpace_of_mem
      (pow_mem_classicalPseudodifferentialOperators hP k) hψ har.ge w
  -- If `w = A^{-k} u` for smooth `w` and `u`, then `P^k w = u`.
  have hPk (w u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
      (hwu : ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass w) =
        (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h k
          (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u))) : (P ^ k) w = u := hinj <| by
    dsimp only
    rwa [← hPe.posPow_natCast_chartSobolevRealization_toLp hA h hpos hker k w,
      LinearPMap.posPow_apply_eq_iff hpos hker]
  have h₁ : t + k * m - k * m = t := by ring
  have h₂ : t + k * m + s * m - k * m = t + s * m := by ring
  refine ⟨(B _ _ h₁).symm.trans (e₀.trans (B _ _ h₂)), fun u v huv ↦ ?_⟩
  -- `u = P^k w` for the smooth `w` with `w = A^{-k} u`, and `v = P^k w'` for the smooth `w'`
  -- with `w' = A^{-s} w`.
  obtain ⟨w, hw⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp hm hA h hker hpos k u
  obtain ⟨w', hw'⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp hm hA h hker hpos s w
  have hPw' : (P ^ k) w' = v := hPk w' v <| hw'.trans <| by
    rw [hw, huv, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← LinearPMap.negPow_add hpos,
      ← LinearPMap.negPow_add hpos, add_comm]
  have he₀w : e₀ (toChartSobolevSpace hc ψ (t + k * m) w) =
      toChartSobolevSpace hc ψ (t + k * m + s * m) w' :=
    chartSobolevToLp_injective hc ψ hμ hψ (add_nonneg hτ (mul_nonneg s.coe_nonneg hm.le)) <| by
      rw [he₀, chartSobolevToLp_toChartSobolevSpace, chartSobolevToLp_toChartSobolevSpace, hw']
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, ← hPk w u hw,
    ← hB _ _ h₁, ContinuousLinearEquiv.symm_apply_apply, he₀w, hB _ _ h₂, hPw']

/-- **The isomorphism `A^{-s} : H^t(M) ≃ H^{t + s m}(M)` is unique, with inverse `A^s`.** On a
compact manifold, let `P` be an elliptic classical pseudodifferential operator of order `m > 0`
whose realization `A` in `L²(M, μ)` is self-adjoint with compact resolvent and strictly positive.
For all real `s ≥ 0` and every real `t`, there is exactly one isomorphism of Banach spaces
`e : H^t(M) ≃ H^{t + s m}(M)` extending the spectral power `A^{-s}` from smooth functions: if `u`
and `v` are smooth and `A^{-s} u = v`, then `e u = v`. Its inverse extends `A^s` in the same way:
if `u` and `v` are smooth and `A^s u = v`, then `e⁻¹ u = v`. -/
theorem
    IsClassicalElliptic.existsUnique_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow
    (hPe : IsClassicalElliptic m P) (s : ℝ≥0) (t : ℝ) :
    ∃! e : chartSobolevSpace hc ψ t ≃L[ℂ] chartSobolevSpace hc ψ (t + s * m),
      (∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) =
            (chartSobolevRealization hμ hc ψ hψ P hm.le).negPow hA h s
              (ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass u)) →
          e (toChartSobolevSpace hc ψ t u) = toChartSobolevSpace hc ψ (t + s * m) v) ∧
      ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
        (chartSobolevRealization hμ hc ψ hψ P hm.le).posPow hA h s
            ⟨_, hPe.toLp_mem_domain_posPow_chartSobolevRealization hA h hpos hker s u⟩ =
          ContinuousMap.toLp 2 μ ℂ (ContinuousMap.ofClass v) →
        e.symm (toChartSobolevSpace hc ψ (t + s * m) u) = toChartSobolevSpace hc ψ t v := by
  obtain ⟨e, he⟩ :=
    hPe.exists_continuousLinearEquiv_toChartSobolevSpace_eq_of_toLp_eq_negPow hm hA h hpos hker s t
  refine ⟨e, ⟨he, fun u v huv ↦ ?_⟩, ?_⟩
  · rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (he v u ((LinearPMap.posPow_apply_eq_iff hpos hker s _ _).1 huv)).symm
  -- Two such isomorphisms agree on the dense smooth functions, whose images are smooth.
  rintro e' ⟨he', -⟩
  refine ContinuousLinearEquiv.coe_injective <| LinearMap.rangeClosure_ext _ fun u ↦ ?_
  obtain ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_chartSobolevRealization_toLp hm hA h hker hpos s u
  exact (he' u v hv).trans (he u v hv).symm

end SobolevScale

end TauCeti
