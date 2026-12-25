/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.FractionalPower
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Commute
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ComplexInterpolation.Basic

/-!
# Sobolev domains of the powers of an elliptic operator on a vector bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms, and `P : Γ(E) → Γ(E)` an elliptic
classical pseudodifferential operator of order `m ≥ 0`. Read the Sobolev spaces `H^s(M; E)`
through chart and frame data whose chart cutoffs add up to `1`. Suppose the realization `A` of `P`
in `L²(E, μ)`, with domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), is
self-adjoint with compact resolvent. This holds when the Hermitian metric is smooth (its real part
is a smooth Riemannian metric, `IsContMDiffRiemannianBundle`), `P` is formally self-adjoint and
`m > 0` (`TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization`,
`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`). If `A`
is moreover strictly positive, `0 ≤ re ⟪A u, u⟫` with `ker A = 0`, it has spectral powers
`A^{-s} = G^s`, where `G = A⁻¹` is its Green operator (`LinearPMap.negPow`), and `A^s`, the inverse
of `A^{-s}` on its range (`LinearPMap.posPow`). A typical example is `1 + ∇*∇` for a metric
connection `∇` on a Hermitian bundle, with `m = 2`.

For such a strictly positive realization, the domains of the powers are the Sobolev spaces

`dom A^s = H^{s m}(M; E)` for every real `s ≥ 0`

(`TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization`),
and the norm `‖A^s x‖` with the norm of `H^{s m}(M; E)`: there is `C` with
`‖x‖_{H^{s m}} ≤ C ‖A^s x‖` and `‖A^s x‖ ≤ C ‖x‖_{H^{s m}}`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow`). Equivalently, `A^{-s}` is an
isomorphism of `L²(E, μ)` onto `H^{s m}(M; E)`, and more generally `A^{-σ}` is an isomorphism of
`H^{τ m}(M; E)` onto `H^{(σ + τ) m}(M; E)` for all real `σ, τ ≥ 0`
(`exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow` in the namespace
`TauCeti.IsSectionClassicalElliptic`), so `A^{-σ}` gains exactly `σ m` orders. For instance, for
an operator of order `m = 2` such as `1 + ∇*∇`, `dom A^{1/2} = H^1(M; E)`.
Moreover `A^k` is the realization of `P^k` with domain `H^{k m}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow`), so on
a smooth section `u` it is the class of `P^k u`, and the extension of `P^k` is an isomorphism
`H^s(M; E) → H^{s - k m}(M; E)` for every real `s`
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective`). Every smooth
section lies in the domain of every power `A^s`. This is the bundle form of the results of
`TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic`, for operators on functions.

**Continuity in the coefficients.** When `ker A = 0`, the Green operator `G` is the inverse of
the extension `H^m(M; E) → H⁰(M; E)` of `P`, read in `L²(E, μ)`
(`TauCeti.greenOperator_sectionChartSobolevRealization_eq_comp_inverse`). Let
`P_y = ∑ₖ fₖ(y) Aₖ` be a finite-dimensional family of classical operators of order `m`, with
continuous coefficients `fₖ` on a topological space `Y`. The extensions of `P_y` depend
continuously on `y` in operator norm, hence so do their inverses, since inversion is continuous on
the invertible operators. So if every realization `A_y` is self-adjoint with compact resolvent and
injective, its Green operator depends continuously on `y` in operator norm
(`TauCeti.continuous_greenOperator_sectionChartSobolevRealization_sum_smul`), and if every `A_y`
is moreover positive, so does every spectral power `A_y^{-s}`
(`TauCeti.continuous_negPow_sectionChartSobolevRealization_sum_smul`), since the power `G ↦ G^s`
is continuous on the positive operators.

For `m > 0` the real powers act on the whole Sobolev scale. Every power `A^{-s}` and `A^s` maps
smooth sections to smooth sections
(`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp`,
`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_posPow_sectionChartSobolevRealization_toLp`),
and for real `s ≥ 0` and every real `r`, including negative orders, `A^{-s}` extends from smooth
sections to an isomorphism `H^r(M; E) ≃ H^{r + s m}(M; E)`, which is unique and whose inverse
extends `A^s` (`existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow`
in the namespace `TauCeti.IsSectionClassicalElliptic`). For instance, for `1 + ∇*∇`, of order
`m = 2`, `A^{-1/2}` is an isomorphism `H^{-1}(M; E) ≃ H^0(M; E)`.

## The argument

We first separate the two inclusions in the description of the range of `G^k`. By elliptic
regularity, `G f ∈ H^{s + m}(M; E)` if and only if `f ∈ H^s(M; E)` for `s ≥ 0`, since the
projection of `f` onto the kernel is smooth
(`TauCeti.IsSectionClassicalElliptic.greenOperator_sectionChartSobolevRealization_mem_range_iff`).
Iteration gives the inclusion of the range of `G^k` in `H^{k m}(M; E)`. More generally, for
`k ≤ s`, the same bound holds for the range of `G^s`, the domain of `LinearPMap.posPow`.
For a nonnegative realization with nontrivial kernel and `s > 0`, this is the reduced domain:
it excludes nonzero kernel vectors, which belong to the full spectral-power domain.

In the other direction the composition formula
(`TauCeti.sectionChartSobolevRealization_comp_apply`) gives `G^{k + 1} P^k u = G u` on
`H^{k m}(M; E)` by induction. The extra factor of `G` kills the projection onto the kernel.
When `A` is injective we can cancel that factor, so every such `u` is in the range of `G^k`.
This direction uses no ellipticity. Combining the inclusions identifies the range of `G^k`
(`TauCeti.IsSectionClassicalElliptic.range_greenOperator_pow_sectionChartSobolevRealization`).
For a positive realization, `A^{-k} = G^k`, so the same identity identifies the inverse
`A^k` with the realization of `P^k`.

For a strictly positive realization the real powers come from complex interpolation
(Triebel, §1.18.10). For `0 ≤ θ ≤ 1`, the domain of `A^θ` is the interpolation space
`[L²(E, μ), dom A]_θ`
(`LinearPMap.domainCoupleComplexMethodEquiv`). The isomorphisms `H⁰(M; E) ≃ L²(E, μ)` and
`A^{-1} : L²(E, μ) ≃ H^m(M; E)` identify the couple `(L²(E, μ), dom A)` with
`(H⁰(M; E), H^m(M; E))` (`LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow`),
and `[H⁰(M; E), H^m(M; E)]_θ = H^{θ m}(M; E)` (`TauCeti.sectionChartSobolevComplexMethodEquiv`). A
general `s` is `k + θ` with `k = ⌊s⌋`, and `A^{-s} = G^k A^{-θ}`, where `G^k` gains exactly `k m`
orders (`LinearPMap.range_negPow_eq_of_le_one`).

For a smooth section `u`, commutation with `G` gives `G A^{-s} u = G^{k + 1} A^{-s} P^k u`.
Thus `A^{-s} u` lies in `H^{k m}(M; E)` for every `k`, so it is smooth when `m > 0`
(`TauCeti.exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection`).
On `H^r(M; E)` with
`r ≥ 0`, the isomorphism `A^{-s} : H^r(M; E) ≃ H^{r + s m}(M; E)` is the restriction of `A^{-s}`.
For `r < 0` choose `k` with `r + k m ≥ 0`. Since `A^{-s} = P^k A^{-s} A^{-k}` on smooth sections,
the isomorphism is the one for `r + k m` conjugated by the isomorphisms
`P^k : H^{a + k m}(M; E) ≃ H^a(M; E)`. It is unique because smooth sections are dense.

## Main results

* `IsSelfAdjoint.greenOperator_pow_succ_sectionChartSobolevRealization_pow` and
  `IsSelfAdjoint.greenOperator_pow_sectionChartSobolevRealization_pow` give
  `G^{k + 1} P^k u = G u` on `H^{k m}(M; E)` and, when `A` is injective, `G^k P^k u = u`.
* For strictly positive `A`, `IsSelfAdjoint.range_negPow_sectionChartSobolevRealization_of_le_one`
  gives `range A^{-θ} = H^{θ m}(M; E)` for `0 ≤ θ ≤ 1` directly from the realization domain.
  `IsSelfAdjoint.sectionChartSobolevToLpSection_mem_domain_posPow` gives the inclusion
  `H^{s m}(M; E) ⊆ dom A^s` without ellipticity for all `s ≥ 0`.
* `TauCeti.IsSectionClassicalElliptic.greenOperator_sectionChartSobolevRealization_mem_range_iff`:
  `G` gains exactly `m` orders on every `H^s(M; E)`, `s ≥ 0`, and `G^k` gains exactly `k m` orders
  (`greenOperator_pow_sectionChartSobolevRealization_mem_range_iff` in the same namespace).
* `TauCeti.IsSectionClassicalElliptic.range_greenOperator_pow_sectionChartSobolevRealization`: the
  range of `G^k` is `H^{k m}(M; E)` when `A` is injective.
* `TauCeti.posPow_natCast_sectionChartSobolevRealization_toLp`: on
  smooth sections, `A^k` is `P^k`, and `A^{-k}` and `P^k` invert each other
  (`TauCeti.negPow_natCast_contMDiffSectionToLp_pow_apply`,
  `TauCeti.pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast`).
* `TauCeti.IsSectionClassicalElliptic.range_negPow_sectionChartSobolevRealization`,
  `TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization`: for real
  `s ≥ 0`, the range of `A^{-s}` and the domain of `A^s` are `H^{s m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.range_negPow_eq_domain_sectionChartSobolevRealization`: for
  `s m = r`, the range of `A^{-s}` is the domain `H^r(M; E)` of the realization of every operator
  `Γ(E) → Γ(F)` of order `r`.
* `exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow` and
  `exists_norm_le_mul_norm_posPow` in the namespace `TauCeti.IsSectionClassicalElliptic`: for real
  `s ≥ 0`, `A^{-s}` is an isomorphism of `L²(E, μ)` onto `H^{s m}(M; E)`, and the norm of
  `H^{s m}(M; E)` is equivalent to `‖A^s x‖`.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_sq_le_mul_re_inner_and_re_inner_le_mul_norm_sq`:
  the quadratic form `re ⟪A f, f⟫` is equivalent to the squared norm of `H^{m/2}(M; E)`.
* `exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow` and
  `negPow_sectionChartSobolevRealization_mem_range_iff` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for real `σ, τ ≥ 0`, `A^{-σ}` is an isomorphism of
  `H^{τ m}(M; E)` onto `H^{(σ + τ) m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization_subset_range`,
  `range_sectionChartSobolevToLpSection_subset_domain_posPow_sectionChartSobolevRealization` in
  the namespace `IsSelfAdjoint` give `H^{r m}(M; E) ⊆ dom A^s ⊆ H^{j m}(M; E)` for `j ≤ s ≤ r`
  with `j` a natural number and `r` real.
* `IsSelfAdjoint.exists_norm_posPow_sectionChartSobolevToLpSection_le`: the estimate
  `‖A^s x‖ ≤ C ‖x‖_{H^{s m}}` needs no ellipticity.
* `IsSelfAdjoint.toLp_mem_domain_posPow_sectionChartSobolevRealization`:
  for strictly positive `A`, smooth sections lie in the domain of every power `A^s`, `s ≥ 0`.
* `TauCeti.IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow`: `A^k`
  is the realization of `P^k` with domain `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective`,
  `TauCeti.IsSectionClassicalElliptic.isInvertible_sectionChartSobolevExtension_pow`: `P^k` is an
  isomorphism `H^s(M; E) → H^{s - k m}(M; E)` for injective `A`, even without nonnegativity.
* `TauCeti.sectionChartSobolevExtension_bijective_of_ker_eq_bot`: if `A` is injective, the
  extension of `P` to `H^m(M; E) → H⁰(M; E)` is bijective, and
  `TauCeti.greenOperator_sectionChartSobolevRealization_eq_comp_inverse`: `G` is its inverse.
* `TauCeti.continuous_greenOperator_sectionChartSobolevRealization_sum_smul`,
  `TauCeti.continuous_negPow_sectionChartSobolevRealization_sum_smul`: along a continuous
  finite-dimensional family of operators, the Green operators and the spectral powers `A_y^{-s}`
  depend continuously on the parameter in operator norm.
* `TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp`,
  `TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_posPow_sectionChartSobolevRealization_toLp`:
  for `m > 0`, the real powers preserve smooth sections.
* `exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow_of_nonneg` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for real `s, r ≥ 0` and `m > 0`, `A^{-s}` restricts to an
  isomorphism `H^r(M; E) ≃ H^{r + s m}(M; E)`.
* `exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for real `s ≥ 0` and every real `r`, `A^{-s}` extends to an
  isomorphism `H^r(M; E) ≃ H^{r + s m}(M; E)`.
* `existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in the
  same namespace: this isomorphism is unique, and its inverse extends `A^s`.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_negPow_toLp_le`: for `r + s m ≥ 0`, `A^{-s}` is
  bounded from `H^r(M; E)` into `L²(E, μ)` on smooth sections, for instance from `H^{-s m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.negPow_natCast_sectionChartSobolevToLpSection`: for
  `s ≥ k m` and a strictly positive realization `A`, the inverse of this isomorphism is `A^{-k}`,
  read in `L²(E, μ)`.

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

open Bundle MeasureTheory Set OpenPartialHomeomorph TauCeti.CompatibleCouple
open scoped ENNReal NNReal ContDiff Manifold Distributions InnerProductSpace

open TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

section NonnegativeOrder

variable {hm : 0 ≤ m}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)

namespace TauCeti.IsSectionClassicalElliptic

variable (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : IsSectionClassicalElliptic m P)
include hP hPe

/-! ### The Green operator gains `m` orders -/

/-- **The Green operator gains `m` orders.** On a compact manifold, let `P : Γ(E) → Γ(E)` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(E, μ)`
is self-adjoint with compact resolvent, and let `G` be its Green operator. For `f ∈ L²(E, μ)` and
`s ≥ 0`, `G f ∈ H^{s + m}(M; E)` if and only if `f ∈ H^s(M; E)`. -/
theorem greenOperator_sectionChartSobolevRealization_mem_range_iff
    {s : ℝ} (hs : 0 ≤ s) (f : LpSection ℂ V E 2 μ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h f ∈
        range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (add_nonneg hs hm)) ↔
      f ∈ range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) := by
  have := h.hasOrthogonalProjection_ker
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
  -- `A (G f) = f - Π f`, where the projection `Π f` onto the kernel of `A` lies in `H^s(M; E)`.
  rw [← hPe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
      b hψ hρψ hm hP hs ⟨_, A.greenOperator_mem_domain hA h f⟩, LinearPMap.apply_greenOperator]
  obtain ⟨w, hw⟩ :=
    hPe.ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection hμ he ψ t ρ
      hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ hm hP hs (A.ker.starProjection_apply_mem f)
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z + w, by rw [map_add, hz, hw, sub_add_cancel]⟩
  · rintro ⟨z, hz⟩
    exact ⟨z - w, by rw [map_sub, hz, hw]⟩

/-- **The powers of the Green operator.** On a compact manifold, let `P : Γ(E) → Γ(E)` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(E, μ)`
is self-adjoint with compact resolvent, and let `G` be its Green operator. For `f ∈ L²(E, μ)`,
`s ≥ 0` and every natural number `k`, `G ^ k f ∈ H^{s + k m}(M; E)` if and only if
`f ∈ H^s(M; E)`. -/
theorem greenOperator_pow_sectionChartSobolevRealization_mem_range_iff
    (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (f : LpSection ℂ V E 2 μ) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h ^ k) f ∈
        range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (add_nonneg hs (mul_nonneg k.cast_nonneg hm))) ↔
      f ∈ range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) := by
  induction k generalizing s f with
  | zero =>
    have hzero : s + ((0 : ℕ) : ℝ) * m = s := by simp
    rw [pow_zero, one_apply_eq_self, range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ
      hρψ hzero _ hs]
  | succ k ih =>
    -- `G ^ (k + 1) f = G ^ k (G f)`, and `s + (k + 1) m = (s + m) + k m`.
    have hstep : s + ((k + 1 : ℕ) : ℝ) * m = s + m + k * m := by push_cast; ring
    rw [pow_succ, mul_apply_eq_comp,
      range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ
        hstep _
        (add_nonneg (add_nonneg hs hm) (mul_nonneg k.cast_nonneg hm)),
      ih (add_nonneg hs hm),
      hPe.greenOperator_sectionChartSobolevRealization_mem_range_iff hA h hP hs]

end TauCeti.IsSectionClassicalElliptic

/-! ### The range of `G^k` -/

/-- Even when the realization has a kernel, every value of `G^k` lies in `H^{k m}(M; E)`. -/
theorem IsSelfAdjoint.greenOperator_pow_mem_range_sectionChartSobolevToLpSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (k : ℕ) (f : LpSection ℂ V E 2 μ) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h ^ k) f ∈
        range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (mul_nonneg k.cast_nonneg hm)) := by
  have hf := (hPe.greenOperator_pow_sectionChartSobolevRealization_mem_range_iff hA h hP k
    le_rfl f).2 (by
      rw [sectionChartSobolevToLpSection_zero]
      exact (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).surjective f)
  rwa [range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ
    (zero_add _) _ (mul_nonneg k.cast_nonneg hm)] at hf

/-- For an elliptic realization, the range of `G^s` lies in `H^{k m}(M; E)` for every natural
number `k ≤ s`. This range is the domain of `LinearPMap.posPow`. For a nonnegative realization
with nontrivial kernel and `s > 0`, this reduced domain excludes nonzero kernel vectors, which
belong to the full spectral-power domain. If `G` is not nonnegative, the functional calculus
gives zero and this domain is the zero subspace. -/
theorem TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization_subset_range
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    {s : ℝ≥0} {k : ℕ} (hks : k ≤ s) :
    (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h
        s).domain : Set (LpSection ℂ V E 2 μ)) ⊆
      range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg k.cast_nonneg hm)) := by
  intro f hf
  rw [LinearPMap.posPow_domain] at hf
  obtain ⟨g, rfl⟩ := hf
  have hks' : (k : ℝ) ≤ s := by exact_mod_cast hks
  rw [ContinuousLinearMap.coe_coe, LinearPMap.negPow_def,
    CFC.rpow_eq_pow_mul_rpow_sub _ hks', mul_apply_eq_comp]
  exact hA.greenOperator_pow_mem_range_sectionChartSobolevToLpSection h hP hPe k _

namespace IsSelfAdjoint

/-! ### Inverting the realization of `P^k` on its domain -/

/-- On the domain of the realization of `P^k`, the extra factor of `G` kills the projection
onto the kernel. Thus `G^{k + 1} P^k = G` without an injectivity assumption. -/
theorem greenOperator_pow_succ_sectionChartSobolevRealization_pow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (k : ℕ) :
    ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
        (mul_nonneg k.cast_nonneg hm)).domain,
      (LinearPMap.greenOperator _ hA h ^ (k + 1))
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
          (mul_nonneg k.cast_nonneg hm) u) = LinearPMap.greenOperator _ hA h u := by
  induction k with
  | zero =>
    rw [pow_one, pow_zero P, Module.End.one_eq_id]
    intro u
    rw [sectionChartSobolevRealization_id_apply]
  | succ k ih =>
    have hPk := pow_mem_sectionClassicalPseudodifferentialOperators hP k
    have hkm : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
    have hkmr : k * m + m = ((k + 1 : ℕ) : ℝ) * m := by push_cast; ring
    rw [pow_succ P k, Module.End.mul_eq_comp, pow_succ']
    intro u
    obtain ⟨hf, hPf, heq⟩ := sectionChartSobolevRealization_comp_apply hμ he ψ t ρ hρ b hψ hρψ he
      ψ t ρ hρ b hψ hρψ hm he ψ t ρ hρ b hψ hρψ hkm (mul_nonneg (k + 1).cast_nonneg hm) hP hPk
      hkmr u
    have := h.hasOrthogonalProjection_ker
    rw [← heq, mul_apply_eq_comp, ih ⟨_, hPf⟩, LinearPMap.greenOperator_apply_apply,
      map_sub, LinearPMap.greenOperator_apply_of_mem_ker hA h (Submodule.starProjection_apply_mem
        _ _), sub_zero]

/-- For an injective realization, `G^k` inverts the realization of `P^k` on its domain. -/
theorem greenOperator_pow_sectionChartSobolevRealization_pow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥)
    (k : ℕ) :
    ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
        (mul_nonneg k.cast_nonneg hm)).domain,
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).greenOperator hA h ^ k)
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
          (mul_nonneg k.cast_nonneg hm) u) = u := by
  intro u
  apply LinearPMap.greenOperator_injective hA h hker
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact hA.greenOperator_pow_succ_sectionChartSobolevRealization_pow h hP k u

/-- If the realization is injective, `H^{k m}(M; E)` lies in the range of `G^k` even without
ellipticity. -/
theorem sectionChartSobolevToLpSection_mem_range_greenOperator_pow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥)
    {k : ℕ} (x : sectionChartSobolevSpace he ψ t ρ hρ b (k * m)) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg k.cast_nonneg hm) x ∈
      range (LinearPMap.greenOperator _ hA h ^ k) := by
  have hx := sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ
    hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k) (mul_nonneg k.cast_nonneg hm) x
  exact ⟨_, hA.greenOperator_pow_sectionChartSobolevRealization_pow h hP hker k ⟨_, hx⟩⟩

end IsSelfAdjoint

namespace TauCeti

/-- **The range of `G^k` is `H^{k m}(M; E)`.** Let `P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`,
with a self-adjoint injective realization `A` in `L²(E, μ)` that has compact resolvent, and Green
operator `G = A⁻¹`. For every `k : ℕ`, the range of `G^k` is the image of `H^{k m}(M; E)` in
`L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.range_greenOperator_pow_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (k : ℕ) :
    LinearMap.range (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h ^ k : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 μ) :
        LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg k.cast_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (k * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact hA.greenOperator_pow_mem_range_sectionChartSobolevToLpSection h hP hPe k f
  · rintro _ ⟨x, rfl⟩
    exact hA.sectionChartSobolevToLpSection_mem_range_greenOperator_pow h hP hker x

end TauCeti

/-! ### Fractional powers on the interpolation interval -/

variable (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    P hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)

namespace IsSelfAdjoint

section Interpolation

variable
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)
include hpos hker

/-- **The range of `A^{-θ}` is `H^{θ m}(M; E)` for `0 ≤ θ ≤ 1`.** Let `A` be a self-adjoint
realization in `L²(E, μ)` with domain `H^m(M; E)`, `m ≥ 0`, and compact resolvent. Suppose `A`
is nonnegative with trivial kernel. Complex interpolation between `H⁰(M; E) ≃ L²(E, μ)` and
`A^{-1} : L²(E, μ) ≃ H^m(M; E)` identifies the range with the image of
`[H⁰(M; E), H^m(M; E)]_θ = H^{θ m}(M; E)` in `L²(E, μ)`. -/
theorem range_negPow_sectionChartSobolevRealization_of_le_one
    {θ : ℝ≥0} (hθ : θ ≤ 1) :
    LinearMap.range ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h θ : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg θ.coe_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (θ * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  -- At exponent one the range of `G` is the realization domain, by injectivity alone.
  obtain ⟨e₁, he₁⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    (LinearPMap.greenOperator _ hA h) _ (LinearPMap.greenOperator_injective hA h hker)
    (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hm) <| by
      rw [LinearPMap.range_greenOperator_of_ker_eq_bot hA h hker]
      exact Submodule.ext fun _ ↦
        mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          _ _
  have h0 : (0 : ℝ) ≤ min 0 m := le_min le_rfl hm
  obtain ⟨Φ₁, hΦ₁⟩ := LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow hA h
    hpos hker (sectionChartSobolevCouple he ψ t ρ hρ b 0 m)
    (j := (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ h0 :
      sectionChartSobolevSpace he ψ t ρ hρ b (min 0 m) →ₗ[ℂ] LpSection ℂ V E 2 μ))
    (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ h0)
    (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm e₁
    (fun f ↦ by simp [sectionChartSobolevToLpSection_sectionChartSobolevInclusion,
      sectionChartSobolevToLpSection_zero])
    (fun f ↦ by
      rw [LinearPMap.negPow_one hpos]
      simpa [sectionChartSobolevToLpSection_sectionChartSobolevInclusion] using
        DFunLike.congr_fun he₁ f) hθ
  have hθ' : (θ : ℝ) ∈ Icc 0 1 := ⟨θ.coe_nonneg, by exact_mod_cast hθ⟩
  have hle : min 0 m ≤ (1 - θ) * 0 + θ * m :=
    Convex.min_le_combo _ _ (sub_nonneg.2 hθ'.2) hθ'.1 (sub_add_cancel 1 _)
  -- `L²(E, μ) ≃ [H⁰(M; E), H^m(M; E)]_θ ≃ H^{θ m}(M; E)`, read in `L²(E, μ)`, is `A^{-θ}`.
  set Φ₂ := sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b 0 m hψ hρψ hθ'
  have hΦ (f : LpSection ℂ V E 2 μ) :
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (h0.trans hle) (Φ₂ (Φ₁ f)) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).negPow hA h θ f := by
    rw [← sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ hρψ h0
        hle, sectionChartSobolevInclusion_sectionChartSobolevComplexMethodEquiv]
    exact hΦ₁ f
  refine SetLike.coe_injective ?_
  simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ (by simp) _
    (h0.trans hle)]
  ext f
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨Φ₂ (Φ₁ g), (hΦ g).trans hg⟩, fun ⟨y, hy⟩ ↦ ⟨Φ₁.symm (Φ₂.symm y), ?_⟩⟩
  rw [← hΦ, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hy]

end Interpolation

/-! ### Lower bounds for the domains without ellipticity -/

variable (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)
include hpos hP hker

/-- For a strictly positive realization of a classical operator of order `m ≥ 0`,
`H^{s m}(M; E)` lies in the domain of `A^s` for every real `s ≥ 0`. No ellipticity is required. -/
theorem sectionChartSobolevToLpSection_mem_domain_posPow
    {s : ℝ≥0} (x : sectionChartSobolevSpace he ψ t ρ hρ b (s * m)) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) x ∈
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow
        hA h s).domain := by
  -- Split `s = k + θ` and apply the fractional result to `P^k x ∈ H^{θ m}`.
  obtain ⟨k, θ, hθ, rfl⟩ : ∃ (k : ℕ) (θ : ℝ≥0), θ ≤ 1 ∧ s = k + θ :=
    ⟨⌊s⌋₊, s - ⌊s⌋₊, tsub_le_iff_left.2 (Nat.lt_floor_add_one s).le,
      (add_tsub_cancel_of_le (Nat.floor_le (by positivity))).symm⟩
  have hkm := mul_nonneg k.cast_nonneg hm
  have hθm := mul_nonneg θ.coe_nonneg hm
  have hr := mul_nonneg (k + θ : ℝ≥0).coe_nonneg hm
  have hsum : θ * m + k * m = ((k + θ : ℝ≥0) : ℝ) * m := by push_cast; ring
  -- The zero operator of order `θ m` has domain `H^{θ m}`. Composing it with `P^k` gives
  -- the domain witnesses for both `x` and `P^k x` in one step.
  obtain ⟨hx, hPx, -⟩ := sectionChartSobolevRealization_comp_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t
    ρ hρ b hψ hρψ hkm he ψ t ρ hρ b hψ hρψ hθm hr
    (pow_mem_sectionClassicalPseudodifferentialOperators hP k) (Q := 0) (Submodule.zero_mem _) hsum
    ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he ψ t ρ hρ b hψ hρψ _ hr x⟩
  let B := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k) hkm
  have hB : B ⟨_, hx⟩ ∈ LinearMap.range
      (LinearPMap.negPow _ hA h θ : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
    rw [hA.range_negPow_sectionChartSobolevRealization_of_le_one h hpos hker hθ]
    exact (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b
      hψ hρψ 0 hθm).mp hPx
  obtain ⟨g, hg⟩ := hB
  rw [LinearPMap.posPow_domain, LinearPMap.negPow_add hpos, LinearPMap.negPow_natCast hpos]
  refine ⟨g, ?_⟩
  rw [ContinuousLinearMap.coe_coe] at hg
  rw [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hg]
  exact hA.greenOperator_pow_sectionChartSobolevRealization_pow h hP hker k ⟨_, hx⟩

/-- For a strictly positive realization and real exponents `0 ≤ s ≤ r`, the domain of `A^s`
contains `H^{r m}(M; E)`. -/
theorem range_sectionChartSobolevToLpSection_subset_domain_posPow_sectionChartSobolevRealization
    {s r : ℝ≥0} (hsr : s ≤ r) :
    range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg r.coe_nonneg hm)) ⊆
      (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA
        h s).domain : Set (LpSection ℂ V E 2 μ)) := by
  rintro _ ⟨x, rfl⟩
  exact LinearPMap.posPow_domain_antitone hsr
    (hA.sectionChartSobolevToLpSection_mem_domain_posPow h hpos hP hker x)

/-- For a strictly positive realization of a classical operator, `A^s` is bounded from
`H^{s m}(M; E)` into `L²(E, μ)`, without ellipticity. -/
theorem exists_norm_posPow_sectionChartSobolevToLpSection_le (s : ℝ≥0) :
    ∃ C ≥ 0, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b (s * m),
      ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).posPow hA h s
          ⟨_, hA.sectionChartSobolevToLpSection_mem_domain_posPow h hpos hP hker x⟩‖ ≤
        C * ‖x‖ := by
  obtain ⟨C, hC, hbound⟩ := ContinuousLinearMap.exists_norm_le_of_range_le_range
    (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm))
    (LinearPMap.negPow _ hA h s) (LinearPMap.negPow_injective hpos hker s) <| by
      rw [← LinearPMap.posPow_domain]
      exact
        hA.range_sectionChartSobolevToLpSection_subset_domain_posPow_sectionChartSobolevRealization
          h hpos hP hker (le_refl s)
  exact ⟨C, hC, fun x ↦ hbound x _ (LinearPMap.negPow_posPow hpos hker s _)⟩

/-- Let a classical operator of order `m ≥ 0` have a self-adjoint realization `A` in `L²(E, μ)`
with compact resolvent. If `A` is nonnegative with trivial kernel, the class of every smooth
section lies in the domain of `A^s` for all real `s ≥ 0`. -/
theorem toLp_mem_domain_posPow_sectionChartSobolevRealization
    (s : ℝ≥0) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiffSection.toLp 2 μ u ∈
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA
        h s).domain := by
  simpa only [sectionChartSobolevToLpSection_toSectionChartSobolevSpace] using
    hA.sectionChartSobolevToLpSection_mem_domain_posPow h hpos hP hker (s := s)
      (toSectionChartSobolevSpace he ψ t ρ hρ b _ u)

end IsSelfAdjoint

namespace TauCeti.IsSectionClassicalElliptic

variable (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : IsSectionClassicalElliptic m P)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)
include hpos hP hPe hker

/-! ### The domains of the real powers -/

/-- **The range of `A^{-s}` is `H^{s m}(M; E)`.** Let `P : Γ(E) → Γ(E)` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact
resolvent. For every real `s ≥ 0`, the range of the spectral power `A^{-s}` is the image of
`H^{s m}(M; E)` in `L²(E, μ)`. -/
theorem range_negPow_sectionChartSobolevRealization
    (s : ℝ≥0) :
    LinearMap.range ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg s.coe_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (s * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  -- `A^{-k} = G^k` maps `H^{θ m}(M; E)` exactly into `H^{(k + θ) m}(M; E) ⊆ H^{k m}(M; E)`.
  refine LinearPMap.range_negPow_eq_of_le_one hpos (Y := fun r ↦ LinearMap.range
      (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg r.coe_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (r * m) →ₗ[ℂ] LpSection ℂ V E 2 μ))
    (fun θ hθ ↦ hA.range_negPow_sectionChartSobolevRealization_of_le_one h hpos hker hθ)
    (fun k θ _ ↦ ?_) (fun k θ _ f ↦ ?_) s
  · rw [← LinearPMap.posPow_domain]
    exact
      hA.range_sectionChartSobolevToLpSection_subset_domain_posPow_sectionChartSobolevRealization
        h hpos hP hker (le_self_add : (k : ℝ≥0) ≤ k + θ)
  · have hG := hPe.greenOperator_pow_sectionChartSobolevRealization_mem_range_iff hA h hP k
      (mul_nonneg θ.coe_nonneg hm) f
    have hsum : θ * m + k * m = ((k + θ : ℝ≥0) : ℝ) * m := by push_cast; ring
    rw [range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ hsum _
      (mul_nonneg (k + θ : ℝ≥0).coe_nonneg hm)] at hG
    rw [LinearPMap.negPow_natCast hpos]
    exact hG

/-- **The domain of `A^s` is `H^{s m}(M; E)`.** On a compact manifold, let `P : Γ(E) → Γ(E)` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(E, μ)`, with domain `H^m(M; E)`, is self-adjoint with compact resolvent and strictly positive.
For every real `s ≥ 0`, the domain of the spectral power `A^s` is the image of `H^{s m}(M; E)` in
`L²(E, μ)`. -/
theorem domain_posPow_sectionChartSobolevRealization
    (s : ℝ≥0) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h
        s).domain =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg s.coe_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (s * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  rw [LinearPMap.posPow_domain, hPe.range_negPow_sectionChartSobolevRealization hA h hpos hP hker]

section TargetBundle

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}

/-- **The range of `A^{-s}` is the domain of every operator of order `s m`.** Let
`P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For real `s ≥ 0` with `s m = r`, the range of
`A^{-s}` is the domain `H^r(M; E)` of the realization of every operator `D : Γ(E) → Γ(F)` of
order `r`. -/
theorem range_negPow_eq_domain_sectionChartSobolevRealization
    {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {r : ℝ} {hr : 0 ≤ r} {s : ℝ≥0} (hs : s * m = r) :
    LinearMap.range ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).negPow hA h s : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ D
        hr).domain := by
  ext f
  rw [mem_domain_sectionChartSobolevRealization_iff,
    hPe.range_negPow_sectionChartSobolevRealization hA h hpos hP hker s, LinearMap.mem_range]
  exact Set.ext_iff.1 (range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ hs
    (mul_nonneg s.coe_nonneg hm) hr) f

end TargetBundle

/-- **`A^{-s}` is an isomorphism of `L²(E, μ)` onto `H^{s m}(M; E)`.** Let `P : Γ(E) → Γ(E)` be
elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)`
that has compact resolvent. For every real `s ≥ 0`, there is an isomorphism of Banach spaces
`L : L²(E, μ) ≃ H^{s m}(M; E)` whose composition with the inclusion `H^{s m}(M; E) ⊆ L²(E, μ)` is
the spectral power `A^{-s}`. -/
theorem exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow
    (s : ℝ≥0) :
    ∃ L : LpSection ℂ V E 2 μ ≃L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (s * m), ∀ f,
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm)
          (L f) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
          h s f := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
      h s) _
    (LinearPMap.negPow_injective hpos hker s)
    (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm))
    (hPe.range_negPow_sectionChartSobolevRealization hA h hpos hP hker s)
  exact ⟨L, DFunLike.congr_fun hL⟩

/-- **The Sobolev norm of `H^{s m}(M; E)` is equivalent to the norm `‖A^s x‖`.** Let
`P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For every real `s ≥ 0` there is a constant `C` such
that for all `x ∈ H^{s m}(M; E)`, `‖x‖_{H^{s m}} ≤ C ‖A^s x‖` and `‖A^s x‖ ≤ C ‖x‖_{H^{s m}}`, the
norms of `A^s x` taken in `L²(E, μ)`. -/
theorem exists_norm_le_mul_norm_posPow
    (s : ℝ≥0) :
    ∃ C, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b (s * m),
      ‖x‖ ≤ C * ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).posPow hA h s
          ⟨_, hA.sectionChartSobolevToLpSection_mem_domain_posPow h hpos hP hker x⟩‖ ∧
      ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).posPow hA h s
          ⟨_, hA.sectionChartSobolevToLpSection_mem_domain_posPow h hpos hP hker x⟩‖ ≤
        C * ‖x‖ := by
  obtain ⟨L, hL⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker s
  obtain ⟨C, hC⟩ := LinearPMap.exists_norm_le_mul_norm_posPow_of_negPow_eq hpos hker L hL
  exact ⟨C, fun x ↦ hC x _⟩

include hA h in
/-- **The quadratic form of `A` is equivalent to the squared norm of `H^{m/2}(M; E)`.** Let
`P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent, and let `r + r = m`. There is a constant `C` such
that whenever `f` in the domain `H^m(M; E)` of `A` is the image in `L²(E, μ)` of `y ∈ H^r(M; E)`,
`‖y‖²_{H^r} ≤ C re ⟪A f, f⟫` and `re ⟪A f, f⟫ ≤ C ‖y‖²_{H^r}`: both sides are equivalent to
`‖A^{1/2} f‖² = re ⟪A f, f⟫`. -/
theorem exists_norm_sq_le_mul_re_inner_and_re_inner_le_mul_norm_sq {r : ℝ} (hr : r + r = m) :
    ∃ C, ∀ (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).domain) (y : sectionChartSobolevSpace he ψ t ρ hρ b r),
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith) y = f →
        ‖y‖ ^ 2 ≤ C * RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
          hρ b hψ hρψ P hm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ ∧
        RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
          f, (f : LpSection ℂ V E 2 μ)⟫_ℂ ≤ C * ‖y‖ ^ 2 := by
  -- The orders `r` and `(1 / 2) m` are equal but not definitionally so.
  obtain rfl : r = ((1 / 2 : ℝ≥0) : ℝ) * m := by push_cast; linarith
  obtain ⟨C, hC⟩ := hPe.exists_norm_le_mul_norm_posPow hA h hpos hP hker (1 / 2)
  refine ⟨C ^ 2, fun f y hy ↦ ?_⟩
  -- `re ⟪A f, f⟫ = ‖A^{1/2} f‖²`, and `f` is the image of `y`.
  obtain ⟨hu, hAu⟩ := LinearPMap.re_inner_apply_eq_norm_posPow_half_sq hpos hker f
  obtain ⟨h₁, h₂⟩ := hC y
  rw [show (⟨_, hA.sectionChartSobolevToLpSection_mem_domain_posPow h hpos hP hker y⟩ :
      (LinearPMap.posPow _ hA h (1 / 2)).domain) = ⟨f, hu⟩ from Subtype.ext hy] at h₁ h₂
  rw [hAu, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2⟩

/-! ### Shifting the Sobolev order -/

/-- **`A^{-σ}` is an isomorphism of `H^{τ m}(M; E)` onto `H^{(σ + τ) m}(M; E)`.** Let
`P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For all real `σ, τ ≥ 0`, there is an isomorphism of
Banach spaces `L : H^{τ m}(M; E) ≃ H^{(σ + τ) m}(M; E)` that is `A^{-σ}` read in `L²(E, μ)`. -/
theorem exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow
    (σ τ : ℝ≥0) :
    ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b (τ * m) ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b ((σ + τ : ℝ≥0) * m), ∀ x,
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg (σ + τ).coe_nonneg hm)
          (L x) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
          h σ (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (mul_nonneg τ.coe_nonneg hm) x) := by
  obtain ⟨Lτ, hLτ⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker τ
  obtain ⟨Lστ, hLστ⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker
      (σ + τ)
  exact LinearPMap.exists_continuousLinearEquiv_eq_negPow_of_negPow_eq hpos Lτ hLτ Lστ hLστ

/-- **`A^{-σ}` gains exactly `σ m` orders.** Let `P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`,
with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact resolvent.
For `f ∈ L²(E, μ)` and real `σ, τ ≥ 0`, `A^{-σ} f ∈ H^{(σ + τ) m}(M; E)` if and only if
`f ∈ H^{τ m}(M; E)`. -/
theorem negPow_sectionChartSobolevRealization_mem_range_iff
    (σ τ : ℝ≥0) (f : LpSection ℂ V E 2 μ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA h
        σ f ∈ range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (mul_nonneg (σ + τ).coe_nonneg hm)) ↔
      f ∈ range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg τ.coe_nonneg hm)) := by
  obtain ⟨Lτ, hLτ⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker τ
  obtain ⟨Lστ, hLστ⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker
      (σ + τ)
  exact LinearPMap.negPow_mem_range_iff_of_negPow_eq hpos hker Lτ hLτ Lστ hLστ f

end TauCeti.IsSectionClassicalElliptic

end NonnegativeOrder

namespace TauCeti

/-! ### `A^k` is the realization of `P^k` -/

section RealizationPow

variable (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hm : 0 ≤ m)
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)

include hP hpos hker

/-- **On smooth sections, `A^{-k}` inverts `P^k`.** Suppose that the realization of a classical
operator of order `m ≥ 0` is strictly positive and self-adjoint with compact resolvent. Then
`A^{-k}` sends the class of `P^k u` in `L²` to the class of `u` for every smooth section `u`. -/
theorem negPow_natCast_contMDiffSectionToLp_pow_apply (k : ℕ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA h k
        (ContMDiffSection.toLp 2 μ ((P ^ k) u)) =
      ContMDiffSection.toLp 2 μ u := by
  rw [LinearPMap.negPow_natCast hpos,
    ← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
      (mul_nonneg k.cast_nonneg hm) (pow_mem_sectionClassicalPseudodifferentialOperators hP k)]
  exact hA.greenOperator_pow_sectionChartSobolevRealization_pow h hP hker k _

/-- **On smooth sections, `A^k` is `P^k`.** Under the hypotheses of
`TauCeti.negPow_natCast_contMDiffSectionToLp_pow_apply`, the spectral power `A^k` sends the class
of a smooth section `u` in `L²` to the class of `P^k u`. -/
theorem posPow_natCast_sectionChartSobolevRealization_toLp (k : ℕ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h k
        ⟨_, hA.toLp_mem_domain_posPow_sectionChartSobolevRealization h hpos hP hker k u⟩ =
      ContMDiffSection.toLp 2 μ ((P ^ k) u) := by
  rw [LinearPMap.posPow_apply_eq_iff hpos hker]
  exact (negPow_natCast_contMDiffSectionToLp_pow_apply hP hm hA h hpos hker k u).symm

/-- **On smooth sections, `P^k` inverts `A^{-k}`.** Under the hypotheses of
`TauCeti.negPow_natCast_contMDiffSectionToLp_pow_apply`, if smooth sections `w`, `u` satisfy
`w = A^{-k} u` in `L²(E, μ)`, then `P^k w = u`. -/
theorem pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast (k : ℕ)
    {w u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hwu : ContMDiffSection.toLp 2 μ w =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
        h k (ContMDiffSection.toLp 2 μ u)) :
    (P ^ k) w = u := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact ContMDiffSection.toLp_injective (p := 2) (μ := μ) <| by
    rwa [← posPow_natCast_sectionChartSobolevRealization_toLp hP hm hA h hpos hker k w,
      LinearPMap.posPow_apply_eq_iff hpos hker]

end RealizationPow

/-! ### Invertibility on the Sobolev scale -/

section Extension

variable (hm : 0 ≤ m)
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)
include hA h hker

/-- The extension of `P` to `H^m(M; E) → H⁰(M; E)` is bijective when its realization `A` in
`L²(E, μ)` is self-adjoint with compact resolvent and injective: through `H⁰(M; E) = L²(E, μ)`,
its inverse is the Green operator `G = A⁻¹`. -/
theorem sectionChartSobolevExtension_bijective_of_ker_eq_bot :
    Function.Bijective (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0) := by
  -- The realization is the operator `ι x ↦ J₀ (P x)` on the common domain `H^m(M; E)`.
  have hdef := sectionChartSobolevRealization_def hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
  have hinv := ContinuousLinearMap.isInvertible_of_ker_domainOperator_eq_bot (hdef ▸ hA)
    (hdef ▸ h) (hdef ▸ hker)
  have hJ₀ := (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).bijective
  exact (hJ₀.of_comp_iff' _).1 (ContinuousLinearMap.isInvertible_iff_bijective.1 hinv)

end Extension

section EllipticPowers

variable (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : IsSectionClassicalElliptic m P) (hm : 0 ≤ m)
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)

include hP hPe hker

section Bijective

include hA h

/-- **`P^k` is an isomorphism `H^u(M; E) → H^{u - k m}(M; E)`.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(E, μ)`, with domain `H^m(M; E)`, is self-adjoint with compact resolvent and
injective. Then for every `k : ℕ` and every real `u` the extension of `P^k` to
`H^u(M; E) → H^{u - k m}(M; E)` is bijective. No positivity is assumed. When `A` is moreover
positive, the realization of `P^k` with domain `H^{k m}(M; E)` is the spectral power `A^k`
(`TauCeti.IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow`),
defined as the inverse of `A^{-k}` (`LinearPMap.posPow`, `LinearPMap.negPow`). -/
theorem IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective (k : ℕ) (u : ℝ) :
    Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ^ k) u (u - k * m)) :=
  hPe.sectionChartSobolevExtension_pow_bijective_of_bijective hP hψ hρψ (s := m)
    (by
      rw [sub_self]
      exact sectionChartSobolevExtension_bijective_of_ker_eq_bot hm hA h hker) k u

/-- **`P^k` is invertible from `H^p(M; E)` to `H^q(M; E)`, `q = p - k m`.** This is
`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective` in the form of
`ContinuousLinearMap.IsInvertible`, with the target order `q` any real equal to `p - k m`. -/
theorem IsSectionClassicalElliptic.isInvertible_sectionChartSobolevExtension_pow (k : ℕ)
    {p q : ℝ} (hpq : q = p - k * m) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ^ k) p q).IsInvertible := by
  subst hpq
  exact ContinuousLinearMap.isInvertible_iff_bijective.2
    (hPe.sectionChartSobolevExtension_pow_bijective hP hm hA h hker k p)

end Bijective

include hpos

/-- **Integer powers of a positive elliptic operator.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(E, μ)`, with domain `H^m(M; E)`, is self-adjoint with compact resolvent and
strictly positive. Then for every `k : ℕ` the spectral power `A^k` (`LinearPMap.posPow`) is the
realization of `P^k` in `L²(E, μ)`, with domain `H^{k m}(M; E)`. -/
theorem IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow (k : ℕ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h
        k =
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
        (mul_nonneg k.cast_nonneg hm) := by
  refine LinearPMap.ext ?_ fun x _ hx ↦ ?_
  · rw [LinearPMap.posPow_domain, LinearPMap.negPow_natCast hpos,
      hPe.range_greenOperator_pow_sectionChartSobolevRealization hA h hP hker]
    exact Submodule.ext fun _ ↦
      (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        _ _).symm
  · rw [LinearPMap.posPow_apply_eq_iff hpos hker, LinearPMap.negPow_natCast hpos]
    exact (hA.greenOperator_pow_sectionChartSobolevRealization_pow h hP hker k ⟨x, hx⟩).symm

/-- **The inverse of `P^k` on the Sobolev scale is `A^{-k}`.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and strictly positive. For
`k : ℕ` and real `r ≥ k m`, the inverse of the isomorphism `P^k : H^r(M; E) → H^{r - k m}(M; E)`
agrees, read in `L²(E, μ)`, with the spectral power `A^{-k}`
(`LinearPMap.negPow`). -/
theorem IsSectionClassicalElliptic.negPow_natCast_sectionChartSobolevToLpSection
    (k : ℕ) {r : ℝ} (hr : k * m ≤ r)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b (r - k * m)) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA h
        k (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (sub_nonneg.2 hr) x) =
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        ((mul_nonneg k.cast_nonneg hm).trans hr)
        ((sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ^ k) r (r - k * m)).inverse
          x) := by
  have hkm : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
  have hPk := pow_mem_sectionClassicalPseudodifferentialOperators hP k
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
  set Ext := sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ^ k) r (r - k * m)
  have hinv : Ext.IsInvertible :=
    hPe.isInvertible_sectionChartSobolevExtension_pow hP hm hA h hker k rfl
  set z := Ext.inverse x
  -- `z ∈ H^r(M; E)` lies in `H^{k m}(M; E)`, the domain of the realization `A^k` of `P^k`.
  set w := sectionChartSobolevInclusion he ψ t ρ hρ b hr z
  have hpow := hPe.posPow_natCast_eq_sectionChartSobolevRealization_pow hP hm hA h hpos hker k
  have hw' := sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ
    hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k) hkm w
  have hw : sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hkm w ∈
      (A.posPow hA h k).domain := by
    rwa [hpow]
  -- `A^k z` is the image of `P^k z = x`.
  have happ : A.posPow hA h k ⟨_, hw⟩ =
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (sub_nonneg.2 hr) x := by
    refine ((LinearPMap.ext_iff.1 hpow).2 (hg := hw')).trans ?_
    rw [sectionChartSobolevRealization_apply_sectionChartSobolevInclusion hμ he ψ t ρ hρ b hψ hρψ he
      ψ t ρ hρ b hψ hρψ _ hkm hPk hr (sub_nonneg.2 hr) le_rfl (y := ⟨_, hw'⟩) rfl,
      hinv.self_apply_inverse]
  rw [← happ, LinearPMap.negPow_posPow hpos hker]
  simp [w]

end EllipticPowers

/-! ### Green operators and powers along continuous families -/

section Family

variable {hm : 0 ≤ m}

/-- **The Green operator inverts the extension.** On a compact manifold, let `P : Γ(E) → Γ(E)` be
an operator whose realization `A` in `L²(E, μ)`, with domain `H^m(M; E)`, is self-adjoint with
compact resolvent and injective. Then the Green operator `G = A⁻¹` is the inverse of the
extension `H^m(M; E) → H⁰(M; E)` of `P`, read in `L²(E, μ)` through `H⁰(M; E) = L²(E, μ)` and the
injection of `H^m(M; E)` into `L²(E, μ)`. -/
theorem greenOperator_sectionChartSobolevRealization_eq_comp_inverse
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
    (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).HasCompactResolvent)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h =
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm ∘L
        (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0).inverse ∘L
          ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm :
            LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b 0) := by
  have hinv := ContinuousLinearMap.isInvertible_iff_bijective.2
    (sectionChartSobolevExtension_bijective_of_ker_eq_bot hm hA h hker)
  set J₀ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  ext1 f
  -- `x = P⁻¹ f ∈ H^m(M; E)` is sent by the realization to `f`, so `G f = x`.
  set x := (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0).inverse (J₀.symm f)
  have happ : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
        hψ hρψ he ψ t ρ hρ b hψ hρψ P hm x⟩ = f := by
    rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm rfl,
      hinv.self_apply_inverse, ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← happ]
  exact LinearPMap.greenOperator_apply_apply_of_ker_eq_bot hA h hker _

variable {Y N : Type*} [TopologicalSpace Y] [Fintype N]
  {A : N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {f : N → Y → ℂ}
  {hR : ∀ y, IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b
    hψ hρψ (∑ k, f k y • A k) hm)}
  {hRc : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (∑ k, f k y • A k) hm).HasCompactResolvent}

/-- **The Green operator depends continuously on the coefficients.** On a compact manifold, let
`A₁, …, A_N : Γ(E) → Γ(E)` be classical pseudodifferential operators of order `m ≥ 0` and
`f₁, …, f_N` continuous complex functions on a topological space `Y`. Suppose that for every `y`
the realization `A_y` of `P_y = ∑ₖ fₖ(y) Aₖ` in `L²(E, μ)` is self-adjoint with compact resolvent
and injective. Then its Green operator `A_y⁻¹` depends continuously on `y` in operator norm. -/
theorem continuous_greenOperator_sectionChartSobolevRealization_sum_smul
    (hA : ∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) (hf : ∀ k, Continuous (f k))
    (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (∑ k, f k y • A k) hm).ker = ⊥) :
    Continuous fun y ↦
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (∑ k, f k y • A k) hm).greenOperator (hR y) (hRc y) := by
  simp_rw [greenOperator_sectionChartSobolevRealization_eq_comp_inverse (hR _) (hRc _) (hker _)]
  exact (continuous_const.clm_comp (continuous_inverse_sectionChartSobolevExtension_sum_smul hA hf
    hψ hρψ (sub_self m).ge fun y ↦
      sectionChartSobolevExtension_bijective_of_ker_eq_bot hm (hR y) (hRc y) (hker y))).clm_comp
    continuous_const

/-- **The spectral powers depend continuously on the coefficients.** On a compact manifold, let
`A₁, …, A_N : Γ(E) → Γ(E)` be classical pseudodifferential operators of order `m ≥ 0` and
`f₁, …, f_N` continuous complex functions on a topological space `Y`. Suppose that for every `y`
the realization `A_y` of `P_y = ∑ₖ fₖ(y) Aₖ` in `L²(E, μ)` is self-adjoint with compact resolvent
and strictly positive. Then for every real `s ≥ 0` the spectral power `A_y^{-s}` depends
continuously on `y` in operator norm. -/
theorem continuous_negPow_sectionChartSobolevRealization_sum_smul
    (hA : ∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) (hf : ∀ k, Continuous (f k))
    (hpos : ∀ y, ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (∑ k, f k y • A k) hm).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (∑ k, f k y • A k) hm u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : ∀ y, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (∑ k, f k y • A k) hm).ker = ⊥) (s : ℝ≥0) :
    Continuous fun y ↦
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (∑ k, f k y • A k) hm).negPow (hR y) (hRc y) s :=
  LinearPMap.continuous_negPow hpos
    (continuous_greenOperator_sectionChartSobolevRealization_sum_smul hA hf hker) s

end Family

section PositiveOrder

namespace IsSectionClassicalElliptic

variable (hm : 0 < m)
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm.le))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm.le).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm.le).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm.le).ker = ⊥)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : IsSectionClassicalElliptic m P)
include hP hPe

/-! ### Smooth sections -/

/-- **The negative powers preserve smoothness.** For an elliptic operator of positive order
with self-adjoint realization and compact resolvent, `A^{-s}` preserves smooth sections even
when the realization has a kernel. If the Green operator is not nonnegative, the functional
calculus gives zero. -/
theorem exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp
    (s : ℝ≥0) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h s (ContMDiffSection.toLp 2 μ u) := by
  refine (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ
    hρψ _).2 fun r hr ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (r / m)
  have hkm := mul_nonneg k.cast_nonneg hm.le
  refine range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ hr
    ((div_le_iff₀ hm).1 hk) ?_
  -- It suffices to show that `G A^{-s} u = G^{k + 1} A^{-s} P^k u` lies in `H^{k m + m}`.
  have hsucc : k * m + m = ((k + 1 : ℕ) : ℝ) * m := by push_cast; ring
  rw [← hPe.greenOperator_sectionChartSobolevRealization_mem_range_iff hA h hP hkm,
    range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ
      hsucc _
      (mul_nonneg (k + 1).cast_nonneg hm.le)]
  set G := LinearPMap.greenOperator _ hA h
  set N := LinearPMap.negPow _ hA h s
  have hcomm : Commute N G := by
    unfold N
    rw [LinearPMap.negPow_def]
    exact (Commute.refl G).rpow_left (s : ℝ)
  have hu : (G ^ (k + 1)) (ContMDiffSection.toLp 2 μ ((P ^ k) u)) =
      G (ContMDiffSection.toLp 2 μ u) := by
    rw [← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
      hkm (pow_mem_sectionClassicalPseudodifferentialOperators hP k)]
    exact hA.greenOperator_pow_succ_sectionChartSobolevRealization_pow h hP k _
  rw [← hcomm.apply_apply, ← hu, (hcomm.pow_right _).apply_apply]
  exact hA.greenOperator_pow_mem_range_sectionChartSobolevToLpSection h hP hPe _ _

include hpos hker

/-- **The positive powers preserve smoothness.** On a compact manifold, let `P : Γ(E) → Γ(E)` be
an elliptic classical pseudodifferential operator of order `m > 0` whose realization `A` in
`L²(E, μ)` is self-adjoint with compact resolvent and strictly positive. For every real `s ≥ 0`
and every smooth section `u`, `A ^ s u` is the class of a smooth section. -/
theorem exists_toLp_eq_posPow_sectionChartSobolevRealization_toLp
    (s : ℝ≥0) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).posPow hA h s
          ⟨_, hA.toLp_mem_domain_posPow_sectionChartSobolevRealization h hpos hP hker s u⟩ := by
  -- Write `A^s u = A^{-(k - s)} P^k u` with `k = ⌈s⌉`.
  obtain ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h hP
    (⌈s⌉₊ - s) ((P ^ ⌈s⌉₊) u)
  refine ⟨v, hv.trans ?_⟩
  rw [eq_comm, LinearPMap.posPow_apply_eq_iff hpos hker, ← mul_apply_eq_comp,
    ← LinearPMap.negPow_add hpos, add_tsub_cancel_of_le (Nat.le_ceil s),
    negPow_natCast_contMDiffSectionToLp_pow_apply hP hm.le hA h hpos hker]

/-! ### The powers on the whole Sobolev scale -/

/-- **`A^{-s}` is an isomorphism `H^r(M; E) ≃ H^{r + s m}(M; E)` for `r ≥ 0`.** On a compact
manifold, let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order
`m > 0` whose realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and strictly
positive. For all real `s ≥ 0` and `r ≥ 0`, there is an isomorphism of Banach spaces
`L : H^r(M; E) ≃ H^{r + s m}(M; E)` which, read in `L²(E, μ)`, is the spectral power `A^{-s}`.
This restates
`TauCeti.IsSectionClassicalElliptic.exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow`
with `r = (r / m) m`. -/
theorem exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow_of_nonneg
    (s : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m), ∀ x,
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (add_nonneg hr (mul_nonneg s.coe_nonneg hm.le)) (L x) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h s (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr x) := by
  -- With `τ = r / m`, `H^r(M; E)` is the image of `A^{-τ}` and `H^{r + s m}(M; E)` that of
  -- `A^{-(s + τ)} = A^{-s} A^{-τ}`.
  set τ : ℝ≥0 := ⟨r / m, div_nonneg hr hm.le⟩
  have hτ : (τ : ℝ) * m = r := div_mul_cancel₀ r hm.ne'
  -- The isomorphism for `A^{-s}` lands in `H^{(s + τ) m}(M; E)` from `H^{τ m}(M; E)`, whose orders
  -- equal `r + s m` and `r` only propositionally, so generalize the orders.
  suffices key : ∀ a c : ℝ, (τ : ℝ) * m = a → ((s + τ : ℝ≥0) : ℝ) * m = c →
      ∀ (ha : 0 ≤ a) (hc : 0 ≤ c), ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b a ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b c, ∀ x,
        sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hc (L x) =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
            hm.le).negPow hA h s
            (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ ha x) from
    key r (r + s * m) hτ (by rw [NNReal.coe_add, add_mul, hτ, add_comm]) hr _
  rintro a c rfl rfl _ _
  exact hPe.exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow hA h hpos hP hker s τ

/-- **`A^{-s}` is an isomorphism `H^r(M; E) ≃ H^{r + s m}(M; E)` for every real `r`.** On a compact
manifold, let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order
`m > 0` whose realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and strictly
positive. For all real `s ≥ 0` and every real `r`, including negative orders, there is an
isomorphism of Banach spaces `L : H^r(M; E) ≃ H^{r + s m}(M; E)` extending the spectral power
`A^{-s}` from smooth sections: if `u` and `v` are smooth and `A^{-s} u = v`, then `L u = v`. Its
uniqueness, and the inverse extending `A^s`, are
`existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in the
namespace `TauCeti.IsSectionClassicalElliptic`. -/
theorem exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    (s : ℝ≥0) (r : ℝ) :
    ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ v =
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
              hm.le).negPow hA h s (ContMDiffSection.toLp 2 μ u) →
          L (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v := by
  -- A smooth section is determined by its class in `L²(E, μ)`.
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- With `r + k m ≥ 0`, `L` is `A^{-s} : H^{r + k m} ≃ H^{r + k m + s m}` conjugated by `P^k`.
  obtain ⟨k, hk⟩ := exists_nat_ge (-r / m)
  have hτ : 0 ≤ r + k * m := by linarith [(div_le_iff₀ hm).1 hk]
  obtain ⟨L₀, hL₀⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow_of_nonneg hm hA h hpos hker
      hP s hτ
  -- The extensions of `P^k` from `H^a(M; E)` to `H^{a - k m}(M; E)` are isomorphisms.
  have hb (a c : ℝ) (hac : a - k * m = c) : Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ^ k) a c) :=
    ContinuousLinearMap.isInvertible_iff_bijective.1
      (hPe.isInvertible_sectionChartSobolevExtension_pow hP hm.le hA h hker k hac.symm)
  let B (a c : ℝ) (hac : a - k * m = c) := ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.2 (hb a c hac).1) (LinearMap.range_eq_top.2 (hb a c hac).2)
  have hB (a c : ℝ) (hac : a - k * m = c) (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      B a c hac (toSectionChartSobolevSpace he ψ t ρ hρ b a w) =
        toSectionChartSobolevSpace he ψ t ρ hρ b c ((P ^ k) w) :=
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      (pow_mem_sectionClassicalPseudodifferentialOperators hP k) hψ hρψ hac.ge w
  have h₁ : r + k * m - k * m = r := by ring
  have h₂ : r + k * m + s * m - k * m = r + s * m := by ring
  refine ⟨(B _ _ h₁).symm.trans (L₀.trans (B _ _ h₂)), fun u v huv ↦ ?_⟩
  -- `u = P^k w` for the smooth `w` with `w = A^{-k} u`, and `v = P^k w'` for the smooth `w'`
  -- with `w' = A^{-s} w`.
  obtain ⟨w, hw⟩ :=
    hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h hP k u
  obtain ⟨w', hw'⟩ :=
    hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h hP s w
  have hPw' : (P ^ k) w' = v :=
    pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast hP hm.le hA h hpos hker k <|
      hw'.trans <| by rw [hw, huv, (LinearPMap.commute_negPow_negPow hpos s k).apply_apply]
  have hL₀w : L₀ (toSectionChartSobolevSpace he ψ t ρ hρ b (r + k * m) w) =
      toSectionChartSobolevSpace he ψ t ρ hρ b (r + k * m + s * m) w' :=
    sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
      (add_nonneg hτ (mul_nonneg s.coe_nonneg hm.le)) <| by
      rw [hL₀, sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
        sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hw']
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    ← pow_apply_eq_of_contMDiffSectionToLp_eq_negPow_natCast hP hm.le hA h hpos hker k hw,
    ← hB _ _ h₁, ContinuousLinearEquiv.symm_apply_apply, hL₀w, hB _ _ h₂, hPw']

/-- **The isomorphism `A^{-s} : H^r(M; E) ≃ H^{r + s m}(M; E)` is unique, with inverse `A^s`.** On
a compact manifold, let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of
order `m > 0` whose realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and
strictly positive. For all real `s ≥ 0` and every real `r`, there is exactly one isomorphism of
Banach spaces `L : H^r(M; E) ≃ H^{r + s m}(M; E)` extending the spectral power `A^{-s}` from smooth
sections: if `u` and `v` are smooth and `A^{-s} u = v`, then `L u = v`. Its inverse extends `A^s`
in the same way: if `u` and `v` are smooth and `A^s u = v`, then `L⁻¹ u = v`. -/
theorem existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    (s : ℝ≥0) (r : ℝ) :
    ∃! L : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ v =
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
              hm.le).negPow hA h s (ContMDiffSection.toLp 2 μ u) →
          L (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
      ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
            hm.le).posPow hA h s
            ⟨_, hA.toLp_mem_domain_posPow_sectionChartSobolevRealization h hpos hP hker s u⟩ =
          ContMDiffSection.toLp 2 μ v →
        L.symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b r v := by
  obtain ⟨L, hL⟩ := hPe.exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    hm hA h hpos hker hP s r
  refine ⟨L, ⟨hL, fun u v huv ↦ ?_⟩, ?_⟩
  · rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (hL v u ((LinearPMap.posPow_apply_eq_iff hpos hker s _ _).1 huv)).symm
  -- Two such isomorphisms agree on the dense smooth sections, whose images are smooth.
  rintro L' ⟨hL', -⟩
  refine ContinuousLinearEquiv.coe_injective <| LinearMap.rangeClosure_ext _ fun u ↦ ?_
  obtain ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h
    hP s u
  exact (hL' u v hv).trans (hL u v hv).symm

/-- **`A^{-s}` is bounded from `H^r(M; E)` into `L²(E, μ)`, for `r ≥ -s m`.** On a compact
manifold, let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order
`m > 0` whose realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and strictly
positive. For real `s ≥ 0` and every real `r` with `r + s m ≥ 0`, there is `C` such that
`‖A^{-s} u‖ ≤ C ‖u‖_{H^r}` for every smooth section `u`, the norm of `A^{-s} u` taken in
`L²(E, μ)`. For `r = -s m` this bounds the `L²` norm of `A^{-s} u` by the norm of `u` in the
Sobolev space `H^{-s m}(M; E)` of negative order. -/
theorem exists_norm_negPow_toLp_le
    (s : ℝ≥0) {r : ℝ} (hr : 0 ≤ r + s * m) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h s (ContMDiffSection.toLp 2 μ u)‖ ≤
        C * ‖toSectionChartSobolevSpace he ψ t ρ hρ b r u‖ := by
  -- `A^{-s} u` is the image in `L²(E, μ)` of the extension `H^r(M; E) ≃ H^{r + s m}(M; E)` of
  -- `A^{-s}` at `u`.
  obtain ⟨L, hL⟩ := hPe.exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    hm hA h hpos hker hP s r
  set T := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hr ∘L
    (L : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
  refine ⟨‖T‖, fun u ↦ ?_⟩
  obtain ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h
    hP s u
  have hTu : T (toSectionChartSobolevSpace he ψ t ρ hρ b r u) = ContMDiffSection.toLp 2 μ v := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL u v hv,
      sectionChartSobolevToLpSection_toSectionChartSobolevSpace]
  rw [← hv, ← hTu]
  exact T.le_opNorm _

end IsSectionClassicalElliptic

end PositiveOrder

end TauCeti
