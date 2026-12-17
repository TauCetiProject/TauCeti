/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.FractionalPower
import TauCeti.Analysis.Normed.Operator.Banach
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

This file identifies the domains of the powers with the Sobolev spaces:

`dom A^s = H^{s m}(M; E)` for every real `s ≥ 0`

(`TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization`, and
`TauCeti.IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization` for
integer powers), and the norm `‖A^s x‖` with the norm of `H^{s m}(M; E)`: there is `C` with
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

The positivity hypothesis enters only through `A^{-k} = G^k`; the description of the range of
`G^k` (`TauCeti.IsSectionClassicalElliptic.range_greenOperator_pow_sectionChartSobolevRealization`)
needs only `ker A = 0`. It follows by induction on `k` from elliptic regularity on the Sobolev
scale (`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`): if
`x ∈ H^s(M; E)` with `s ≥ 0`, then `G x ∈ H^m(M; E)` satisfies `P (G x) = x ∈ H^s(M; E)`, so
`G x ∈ H^{s + m}(M; E)`. Conversely if `y ∈ H^{s + m}(M; E)`, then `P y ∈ H^s(M; E)` and
`y = G (P y)`. Without any hypothesis on the kernel, elliptic regularity in `L²`
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevRealization_apply_mem_range_iff`) and the
regularity of the kernel show that `G` gains exactly `m` orders: for `s ≥ 0`,
`G f ∈ H^{s + m}(M; E)` if and only if `f ∈ H^s(M; E)`
(`TauCeti.IsSectionClassicalElliptic.greenOperator_sectionChartSobolevRealization_mem_range_iff`).

The identification of `A^k` with the realization of `P^k` is again an induction on `k`, through
`G^{k + 1} = G G^k` and `P^{k + 1} = P^k ∘ P`: the realization of `P^k ∘ P` has domain the
`f ∈ H^m(M; E)` with `P f ∈ H^{k m}(M; E)` and acts as `P^k (P f)`
(`TauCeti.IsSectionClassicalElliptic.mem_domain_sectionChartSobolevRealization_comp_iff`,
`TauCeti.sectionChartSobolevRealization_comp_apply`), so it inverts `G^{k + 1} = A^{-(k + 1)}`.

The real powers come from complex interpolation (Triebel, §1.18.10). For `0 ≤ θ ≤ 1`, the domain
of `A^θ` is the interpolation space `[L²(E, μ), dom A]_θ`
(`LinearPMap.domainCoupleComplexMethodEquiv`). The isomorphisms `H⁰(M; E) ≃ L²(E, μ)` and
`A^{-1} : L²(E, μ) ≃ H^m(M; E)` identify the couple `(L²(E, μ), dom A)` with
`(H⁰(M; E), H^m(M; E))` (`LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow`),
and `[H⁰(M; E), H^m(M; E)]_θ = H^{θ m}(M; E)` (`TauCeti.sectionChartSobolevComplexMethodEquiv`). A
general `s` is `k + θ` with `k = ⌊s⌋`, and `A^{-s} = G^k A^{-θ}`, where `G^k` gains exactly `k m`
orders (`LinearPMap.range_negPow_eq_of_le_one`).

For every `k`, a smooth section `u` is `A^{-k} g` for some `g ∈ L²(E, μ)`, so
`A^{-s} u = A^{-(s + k)} g` lies in `H^{k m}(M; E)` for every `k`, and is therefore smooth
(`TauCeti.exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection`). On `H^r(M; E)` with
`r ≥ 0`, the isomorphism `A^{-s} : H^r(M; E) ≃ H^{r + s m}(M; E)` is the restriction of `A^{-s}`.
For `r < 0` choose `k` with `r + k m ≥ 0`. Since `A^{-s} = P^k A^{-s} A^{-k}` on smooth sections,
the isomorphism is the one for `r + k m` conjugated by the isomorphisms
`P^k : H^{a + k m}(M; E) ≃ H^a(M; E)`. It is unique because smooth sections are dense.

## Main results

* `TauCeti.IsSectionClassicalElliptic.greenOperator_sectionChartSobolevRealization_mem_range_iff`:
  `G` gains exactly `m` orders on every `H^s(M; E)`, `s ≥ 0`, and `G^k` gains exactly `k m` orders
  (`greenOperator_pow_sectionChartSobolevRealization_mem_range_iff` in the same namespace).
* `TauCeti.IsSectionClassicalElliptic.range_greenOperator_pow_sectionChartSobolevRealization`: the
  range of `G^k` is `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization`: the
  domain of `A^k` is `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.posPow_natCast_sectionChartSobolevRealization_toLp`: on
  smooth sections, `A^k` is `P^k`, and `A^{-k}` and `P^k` invert each other
  (`TauCeti.IsSectionClassicalElliptic.negPow_natCast_toLp_pow_apply`,
  `TauCeti.IsSectionClassicalElliptic.pow_apply_eq_of_toLp_eq_negPow_natCast`).
* `exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow_natCast` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: `A^{-k}` is an isomorphism of `L²(E, μ)` onto
  `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast`: the norm of
  `H^{k m}(M; E)` is equivalent to the norm `‖A^k x‖`.
* `TauCeti.IsSectionClassicalElliptic.range_negPow_sectionChartSobolevRealization`,
  `TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization`: for real
  `s ≥ 0`, the range of `A^{-s}` and the domain of `A^s` are `H^{s m}(M; E)`.
* `exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow` and
  `exists_norm_le_mul_norm_posPow` in the namespace `TauCeti.IsSectionClassicalElliptic`: for real
  `s ≥ 0`, `A^{-s}` is an isomorphism of `L²(E, μ)` onto `H^{s m}(M; E)`, and the norm of
  `H^{s m}(M; E)` is equivalent to `‖A^s x‖`.
* `exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow` and
  `negPow_sectionChartSobolevRealization_mem_range_iff` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: for real `σ, τ ≥ 0`, `A^{-σ}` is an isomorphism of
  `H^{τ m}(M; E)` onto `H^{(σ + τ) m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization_subset_range`,
  `range_sectionChartSobolevToLpSection_subset_domain_posPow_sectionChartSobolevRealization` in
  the same namespace: `H^{k m}(M; E) ⊆ dom A^s ⊆ H^{j m}(M; E)` for natural `j ≤ s ≤ k`.
* `TauCeti.IsSectionClassicalElliptic.toLp_mem_domain_posPow_sectionChartSobolevRealization`:
  smooth sections lie in the domain of every power `A^s`.
* `TauCeti.IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow`: `A^k`
  is the realization of `P^k` with domain `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective`,
  `TauCeti.IsSectionClassicalElliptic.isInvertible_sectionChartSobolevExtension_pow`: `P^k` is an
  isomorphism `H^s(M; E) → H^{s - k m}(M; E)`, without the positivity assumption.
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

namespace TauCeti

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

section Integer

variable {hm : 0 ≤ m}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)

/-! ### The Green operator gains `m` orders -/

/-- **The Green operator gains `m` orders.** On a compact manifold, let `P : Γ(E) → Γ(E)` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(E, μ)`
is self-adjoint with compact resolvent, and let `G` be its Green operator. For `f ∈ L²(E, μ)` and
`s ≥ 0`, `G f ∈ H^{s + m}(M; E)` if and only if `f ∈ H^s(M; E)`. -/
theorem IsSectionClassicalElliptic.greenOperator_sectionChartSobolevRealization_mem_range_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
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
theorem IsSectionClassicalElliptic.greenOperator_pow_sectionChartSobolevRealization_mem_range_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (f : LpSection ℂ V E 2 μ) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h ^ k) f ∈
        range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (add_nonneg hs (mul_nonneg k.cast_nonneg hm))) ↔
      f ∈ range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs) := by
  induction k generalizing s f with
  | zero =>
    rw [pow_zero, one_apply_eq_self, range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ
      hρψ (show s + ((0 : ℕ) : ℝ) * m = s by simp) _ hs]
  | succ k ih =>
    -- `G ^ (k + 1) f = G ^ k (G f)`, and `s + (k + 1) m = (s + m) + k m`.
    rw [pow_succ, mul_apply_eq_comp,
      range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ
        (show s + ((k + 1 : ℕ) : ℝ) * m = s + m + k * m by push_cast; ring) _
        (add_nonneg (add_nonneg hs hm) (mul_nonneg k.cast_nonneg hm)),
      ih (add_nonneg hs hm),
      hPe.greenOperator_sectionChartSobolevRealization_mem_range_iff hA h hP hs]

/-! ### The range of `G^k` -/

/-- The range of `G^k` is `H^u(M; E)` for `u = k m`, stated for every `u` with `k m = u` so that
the induction can change the Sobolev order. -/
private theorem IsSectionClassicalElliptic.range_greenOperator_pow_eq_of_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥)
    (k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hku : k * m = u) :
    LinearMap.range (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h ^ k : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 μ) :
        LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hu :
        sectionChartSobolevSpace he ψ t ρ hρ b u →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
  set G := A.greenOperator hA h
  induction k generalizing u with
  | zero =>
    -- `G^0 = 1` and `H⁰(M; E) = L²(E, μ)`: both ranges are everything.
    obtain rfl : u = 0 := by simpa using hku.symm
    rw [pow_zero, sectionChartSobolevToLpSection_zero,
      LinearMap.range_eq_top.2 fun f ↦ ⟨f, by simp⟩]
    exact (LinearMap.range_eq_top.2
      (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).surjective).symm
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
    have hkm : k * m + m = u := by push_cast at hku; linarith
    specialize ih hk rfl
    ext f
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · -- Every `g` lies in `H⁰(M; E) = L²(E, μ)`, so `G^{k + 1} g ∈ H^{0 + (k + 1) m}(M; E)`.
      rintro ⟨g, rfl⟩
      have hg := (hPe.greenOperator_pow_sectionChartSobolevRealization_mem_range_iff hA h hP (k + 1)
        le_rfl g).2 (by
          rw [sectionChartSobolevToLpSection_zero]
          exact (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).surjective g)
      rw [range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ
        (show 0 + ((k + 1 : ℕ) : ℝ) * m = u by rw [zero_add, hku]) _ hu] at hg
      exact hg
    · -- If `y ∈ H^u(M; E)`, then `A y ∈ H^{k m}(M; E)` by elliptic regularity, so `A y = G^k g`
      -- and `y = G (A y) = G^{k + 1} g`.
      rintro ⟨y, rfl⟩
      have hy := sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t
        ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
        (sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : m ≤ u) y)
      rw [sectionChartSobolevToLpSection_sectionChartSobolevInclusion] at hy
      obtain ⟨g, hg⟩ : A ⟨_, hy⟩ ∈ LinearMap.range ((G ^ k : LpSection ℂ V E 2 μ →L[ℂ]
          LpSection ℂ V E 2 μ) : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
        rw [ih]
        refine (hPe.sectionChartSobolevRealization_apply_mem_range_iff hμ he ψ t ρ hρ b hψ hρψ he ψ
          t ρ hρ b hψ hρψ hm hP hk ⟨_, hy⟩).2 ?_
        rw [range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ hkm _ hu]
        exact mem_range_self y
      refine ⟨g, ?_⟩
      simp only [ContinuousLinearMap.coe_coe] at hg
      rw [pow_succ', mul_apply_eq_comp, hg, A.greenOperator_apply_apply_of_ker_eq_bot hA h hker]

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
        sectionChartSobolevSpace he ψ t ρ hρ b (k * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) :=
  hPe.range_greenOperator_pow_eq_of_eq hA h hP hker k _ rfl

/-! ### The domains of the integer powers -/

variable (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    P hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)

include hpos in
/-- **The domain of `A^k` is `H^{k m}(M; E)`.** Let `P : Γ(E) → Γ(E)` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact
resolvent. For every `k : ℕ`, the domain of the spectral power `A^k` is the image of
`H^{k m}(M; E)` in `L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (k : ℕ) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h
        k).domain =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg k.cast_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (k * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  rw [LinearPMap.posPow_domain, LinearPMap.negPow_natCast hpos,
    hPe.range_greenOperator_pow_sectionChartSobolevRealization hA h hP hker]

include hpos in
/-- The image in `L²(E, μ)` of an element of `H^{k m}(M; E)` lies in the domain of `A^k`. -/
theorem IsSectionClassicalElliptic.sectionChartSobolevToLpSection_mem_domain_posPow_natCast
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) {k : ℕ} (x : sectionChartSobolevSpace he ψ t ρ hρ b (k * m)) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg k.cast_nonneg hm) x ∈
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow
        hA h k).domain := by
  rw [hPe.domain_posPow_natCast_sectionChartSobolevRealization hA h hpos hP hker]
  exact LinearMap.mem_range_self _ x

include hpos in
/-- Smooth sections lie in the domain of every integer power `A^k`. -/
theorem IsSectionClassicalElliptic.toLp_mem_domain_posPow_natCast
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (k : ℕ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiffSection.toLp 2 μ u ∈
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow
        hA h k).domain := by
  rw [← sectionChartSobolevToLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ hρψ
    (mul_nonneg k.cast_nonneg hm) u]
  exact hPe.sectionChartSobolevToLpSection_mem_domain_posPow_natCast hA h hpos hP hker _

/-! ### Real powers -/

include hpos in
/-- **Upper bound for the domains of real powers.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization`, for real
`s ≥ 0` and a natural number `k ≤ s`, the domain of `A ^ s` is contained in `H^{k m}(M; E)`. -/
theorem IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization_subset_range
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) {s : ℝ≥0} {k : ℕ} (hks : k ≤ s) :
    (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h
        s).domain : Set (LpSection ℂ V E 2 μ)) ⊆
      range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg k.cast_nonneg hm)) := by
  intro f hf
  have hk : f ∈ ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).posPow hA h k).domain :=
    LinearPMap.posPow_domain_antitone hpos hks hf
  rw [hPe.domain_posPow_natCast_sectionChartSobolevRealization hA h hpos hP hker k] at hk
  exact hk

namespace IsSectionClassicalElliptic

include hpos in
/-- **Lower bound for the domains of real powers.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization`, for real
`s ≥ 0` and a natural number `k ≥ s`, the domain of `A ^ s` contains `H^{k m}(M; E)`. -/
theorem range_sectionChartSobolevToLpSection_subset_domain_posPow_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) {s : ℝ≥0} {k : ℕ} (hsk : s ≤ k) :
    range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg k.cast_nonneg hm)) ⊆
      (((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA
        h s).domain : Set (LpSection ℂ V E 2 μ)) := by
  rintro _ ⟨x, rfl⟩
  exact LinearPMap.posPow_domain_antitone hpos hsk
    (hPe.sectionChartSobolevToLpSection_mem_domain_posPow_natCast hA h hpos hP hker x)

end IsSectionClassicalElliptic

include hpos in
/-- **Smooth sections lie in the domains of the positive powers.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization`, every
smooth section lies in the domain of `A ^ s` for every real `s ≥ 0`. -/
theorem IsSectionClassicalElliptic.toLp_mem_domain_posPow_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiffSection.toLp 2 μ u ∈
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA
        h s).domain :=
  hPe.range_sectionChartSobolevToLpSection_subset_domain_posPow_sectionChartSobolevRealization hA h
    hpos hP hker (Nat.le_ceil s)
    ⟨toSectionChartSobolevSpace he ψ t ρ hρ b _ u,
      sectionChartSobolevToLpSection_toSectionChartSobolevSpace ..⟩

/-! ### Equivalence of norms -/

namespace IsSectionClassicalElliptic

include hpos in
/-- **`A^{-k}` is an isomorphism of `L²(E, μ)` onto `H^{k m}(M; E)`.** Let `P : Γ(E) → Γ(E)` be
elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)`
that has compact resolvent. For every `k : ℕ`, there is an isomorphism of Banach spaces
`e : L²(E, μ) ≃ H^{k m}(M; E)` whose composition with the inclusion `H^{k m}(M; E) ⊆ L²(E, μ)` is
the spectral power `A^{-k}`. -/
theorem exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow_natCast
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (k : ℕ) :
    ∃ L : LpSection ℂ V E 2 μ ≃L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (k * m), ∀ f,
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg k.cast_nonneg hm)
          (L f) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
          h k f := by
  -- `A^{-k}` and `H^{k m}(M; E) ⊆ L²(E, μ)` are injective with the same range, the domain of
  -- `A^k`.
  obtain ⟨L, hL⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
      h k) _
    (LinearPMap.negPow_injective hpos hker k)
    (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
      (mul_nonneg k.cast_nonneg hm)) <| by
      rw [← LinearPMap.posPow_domain,
        hPe.domain_posPow_natCast_sectionChartSobolevRealization hA h hpos hP hker]
  exact ⟨L, DFunLike.congr_fun hL⟩

end IsSectionClassicalElliptic

include hpos in
/-- **The Sobolev norm of `H^{k m}(M; E)` is equivalent to the norm `‖A^k x‖`.** Let
`P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For every `k : ℕ` there is a constant `C` such that
for all `x ∈ H^{k m}(M; E)`, `‖x‖_{H^{k m}} ≤ C ‖A^k x‖` and `‖A^k x‖ ≤ C ‖x‖_{H^{k m}}`, the norms
of `A^k x` taken in `L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (k : ℕ) :
    ∃ C, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b (k * m),
      ‖x‖ ≤ C * ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).posPow hA h k
          ⟨_, hPe.sectionChartSobolevToLpSection_mem_domain_posPow_natCast hA h hpos hP hker x⟩‖ ∧
      ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).posPow hA h k
          ⟨_, hPe.sectionChartSobolevToLpSection_mem_domain_posPow_natCast hA h hpos hP hker x⟩‖ ≤
        C * ‖x‖ := by
  obtain ⟨L, hL⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow_natCast hA h hpos hP
      hker k
  obtain ⟨C, hC⟩ := LinearPMap.exists_norm_le_mul_norm_posPow_of_negPow_eq hpos hker L hL
  exact ⟨C, fun x ↦ hC x _⟩

end Integer

/-! ### The domains of the real powers -/

section RealPower

variable {hm : 0 ≤ m}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    P hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)

include hpos

/-- **The range of `A^{-θ}` for `0 ≤ θ ≤ 1`**, by complex interpolation. The isomorphisms
`H⁰(M; E) ≃ L²(E, μ)` and `A^{-1} : L²(E, μ) ≃ H^m(M; E)` identify the couple
`(H⁰(M; E), H^m(M; E))` with `(L²(E, μ), dom A)`, so `A^{-θ}` is an isomorphism of `L²(E, μ)`
onto `[H⁰(M; E), H^m(M; E)]_θ = H^{θ m}(M; E)`. -/
private theorem IsSectionClassicalElliptic.range_negPow_sectionChartSobolevRealization_of_le_one
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    LinearMap.range ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h θ : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg θ.coe_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (θ * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  obtain ⟨e₁, he₁⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow_natCast hA h hpos hP
      hker 1
  have h0 : (0 : ℝ) ≤ min 0 ((1 : ℕ) * m) := le_min le_rfl (mul_nonneg (Nat.cast_nonneg 1) hm)
  obtain ⟨Φ₁, hΦ₁⟩ := LinearPMap.exists_continuousLinearEquiv_complexMethodSpace_eq_negPow hA h
    hpos hker (sectionChartSobolevCouple he ψ t ρ hρ b 0 ((1 : ℕ) * m))
    (j := (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ h0 :
      sectionChartSobolevSpace he ψ t ρ hρ b (min 0 ((1 : ℕ) * m)) →ₗ[ℂ] LpSection ℂ V E 2 μ))
    (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ h0)
    (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm e₁
    (fun f ↦ by simp [sectionChartSobolevToLpSection_sectionChartSobolevInclusion,
      sectionChartSobolevToLpSection_zero])
    (fun f ↦ by simpa [sectionChartSobolevToLpSection_sectionChartSobolevInclusion] using he₁ f) hθ
  have hθ' : (θ : ℝ) ∈ Icc 0 1 := ⟨θ.coe_nonneg, by exact_mod_cast hθ⟩
  have hle : min 0 ((1 : ℕ) * m) ≤ (1 - θ) * 0 + θ * ((1 : ℕ) * m) :=
    Convex.min_le_combo _ _ (sub_nonneg.2 hθ'.2) hθ'.1 (sub_add_cancel 1 _)
  -- `L²(E, μ) ≃ [H⁰(M; E), H^m(M; E)]_θ ≃ H^{θ m}(M; E)`, read in `L²(E, μ)`, is `A^{-θ}`.
  set Φ₂ := sectionChartSobolevComplexMethodEquiv he ψ t ρ hρ b 0 ((1 : ℕ) * m) hψ hρψ hθ'
  have hΦ (f : LpSection ℂ V E 2 μ) :
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (h0.trans hle) (Φ₂ (Φ₁ f)) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).negPow hA h θ f := by
    rw [← sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ hρψ h0
        hle, sectionChartSobolevInclusion_sectionChartSobolevComplexMethodEquiv]
    exact hΦ₁ f
  refine SetLike.coe_injective ?_
  simp only [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ (by push_cast; ring) _
    (h0.trans hle)]
  ext f
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨Φ₂ (Φ₁ g), (hΦ g).trans hg⟩, fun ⟨y, hy⟩ ↦ ⟨Φ₁.symm (Φ₂.symm y), ?_⟩⟩
  rw [← hΦ, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hy]

/-- **The range of `A^{-s}` is `H^{s m}(M; E)`.** Let `P : Γ(E) → Γ(E)` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact
resolvent. For every real `s ≥ 0`, the range of the spectral power `A^{-s}` is the image of
`H^{s m}(M; E)` in `L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.range_negPow_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) :
    LinearMap.range ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).negPow hA h s : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg s.coe_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (s * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  -- `A^{-k} = G^k` maps `H^{θ m}(M; E)` exactly into `H^{(k + θ) m}(M; E) ⊆ H^{k m}(M; E)`.
  refine LinearPMap.range_negPow_eq_of_le_one hpos (Y := fun r ↦ LinearMap.range
      (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg r.coe_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (r * m) →ₗ[ℂ] LpSection ℂ V E 2 μ))
    (fun θ hθ ↦ hPe.range_negPow_sectionChartSobolevRealization_of_le_one hA h hpos hP hker hθ)
    (fun k θ _ ↦ ?_) (fun k θ _ f ↦ ?_) s
  · rw [LinearPMap.negPow_natCast hpos,
      hPe.range_greenOperator_pow_sectionChartSobolevRealization hA h hP hker]
    rintro _ ⟨x, rfl⟩
    exact range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ
      (mul_nonneg k.cast_nonneg hm)
      (mul_le_mul_of_nonneg_right (by push_cast; linarith [θ.coe_nonneg]) hm) ⟨x, rfl⟩
  · have hG := hPe.greenOperator_pow_sectionChartSobolevRealization_mem_range_iff hA h hP k
      (mul_nonneg θ.coe_nonneg hm) f
    rw [range_sectionChartSobolevToLpSection_congr he ψ t ρ hρ b hμ hψ hρψ
      (show θ * m + k * m = ((k + θ : ℝ≥0) : ℝ) * m by push_cast; ring) _
      (mul_nonneg (k + θ : ℝ≥0).coe_nonneg hm)] at hG
    rw [LinearPMap.negPow_natCast hpos]
    exact hG

/-- **The domain of `A^s` is `H^{s m}(M; E)`.** On a compact manifold, let `P : Γ(E) → Γ(E)` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(E, μ)`, with domain `H^m(M; E)`, is self-adjoint with compact resolvent and strictly positive.
For every real `s ≥ 0`, the domain of the spectral power `A^s` is the image of `H^{s m}(M; E)` in
`L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h
        s).domain =
      LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg s.coe_nonneg hm) :
        sectionChartSobolevSpace he ψ t ρ hρ b (s * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
  rw [LinearPMap.posPow_domain, hPe.range_negPow_sectionChartSobolevRealization hA h hpos hP hker]

/-- The image in `L²(E, μ)` of an element of `H^{s m}(M; E)` lies in the domain of `A^s`. -/
theorem IsSectionClassicalElliptic.sectionChartSobolevToLpSection_mem_domain_posPow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) {s : ℝ≥0} (x : sectionChartSobolevSpace he ψ t ρ hρ b (s * m)) :
    sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) x ∈
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow
        hA h s).domain := by
  rw [hPe.domain_posPow_sectionChartSobolevRealization hA h hpos hP hker]
  exact LinearMap.mem_range_self _ x

/-- **`A^{-s}` is an isomorphism of `L²(E, μ)` onto `H^{s m}(M; E)`.** Let `P : Γ(E) → Γ(E)` be
elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)`
that has compact resolvent. For every real `s ≥ 0`, there is an isomorphism of Banach spaces
`L : L²(E, μ) ≃ H^{s m}(M; E)` whose composition with the inclusion `H^{s m}(M; E) ⊆ L²(E, μ)` is
the spectral power `A^{-s}`. -/
theorem
    IsSectionClassicalElliptic.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) :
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
theorem IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) :
    ∃ C, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b (s * m),
      ‖x‖ ≤ C * ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).posPow hA h s
          ⟨_, hPe.sectionChartSobolevToLpSection_mem_domain_posPow hA h hpos hP hker x⟩‖ ∧
      ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).posPow hA h s
          ⟨_, hPe.sectionChartSobolevToLpSection_mem_domain_posPow hA h hpos hP hker x⟩‖ ≤
        C * ‖x‖ := by
  obtain ⟨L, hL⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker s
  obtain ⟨C, hC⟩ := LinearPMap.exists_norm_le_mul_norm_posPow_of_negPow_eq hpos hker L hL
  exact ⟨C, fun x ↦ hC x _⟩

/-- **`A^{-σ}` is an isomorphism of `H^{τ m}(M; E)` onto `H^{(σ + τ) m}(M; E)`.** Let
`P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For all real `σ, τ ≥ 0`, there is an isomorphism of
Banach spaces `L : H^{τ m}(M; E) ≃ H^{(σ + τ) m}(M; E)` that is `A^{-σ}` read in `L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (σ τ : ℝ≥0) :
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
theorem IsSectionClassicalElliptic.negPow_sectionChartSobolevRealization_mem_range_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (σ τ : ℝ≥0) (f : LpSection ℂ V E 2 μ) :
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

end RealPower

/-! ### `A^k` is the realization of `P^k` -/

section RealizationPow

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

/-- The realization of `P^k`, with domain `H^r(M; E)` for `r = k m`, is the inverse of `G^k` for
the Green operator `G = A⁻¹`: `G^k` maps `L²(E, μ)` into its domain and is a left inverse of it
there, and `G^k` inverts it on its domain. The order `r` is a variable so that `k = 0` can be
specialized to `r = 0`. -/
private theorem sectionChartSobolevRealization_pow_greenOperator_pow (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hkr : k * m = r) :
    (∀ f, ∃ hf : ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).greenOperator hA h ^ k) f ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
          hr).domain,
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k) hr
        ⟨_, hf⟩ = f) ∧
    ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
        hr).domain,
      ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).greenOperator hA h ^ k)
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k) hr
          u) = u := by
  induction k generalizing r with
  | zero =>
    -- `G^0 = 1` and `P^0 = 1`, whose realization in `L²(E, μ)` is the identity.
    obtain rfl : r = 0 := by simpa using hkr.symm
    rw [pow_zero (LinearPMap.greenOperator _ hA h), pow_zero P,
      sectionChartSobolevRealization_one]
    exact ⟨fun f ↦ ⟨Submodule.mem_top, by simp⟩, fun u ↦ LinearMap.toPMap_apply LinearMap.id ⊤ u⟩
  | succ k ih =>
    have hPk := pow_mem_sectionClassicalPseudodifferentialOperators hP k
    have hkm : (0 : ℝ) ≤ k * m := mul_nonneg k.cast_nonneg hm
    have hkmr : k * m + m = r := by rw [← hkr]; push_cast; ring
    obtain ⟨ih₁, ih₂⟩ := ih hkm rfl
    -- `G^{k + 1} = G G^k`, and `P^{k + 1} = P^k ∘ P`.
    have hpow (f) : (LinearPMap.greenOperator _ hA h ^ (k + 1)) f =
        LinearPMap.greenOperator _ hA h ((LinearPMap.greenOperator _ hA h ^ k) f) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [pow_succ P k, Module.End.mul_eq_comp]
    refine ⟨fun f ↦ ?_, fun u ↦ ?_⟩
    · -- `G w` for `w = G^k f`, which lies in `H^{k m}(M; E)` with `P^k w = f`, lies in
      -- `H^m(M; E)` with `P (G w) = w`.
      obtain ⟨hw, hPw⟩ := ih₁ f
      have hAv := LinearPMap.apply_greenOperator_of_ker_eq_bot hA h hker
        ((LinearPMap.greenOperator _ hA h ^ k) f)
      have hmem : (LinearPMap.greenOperator _ hA h ^ (k + 1)) f ∈
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
            ((P ^ k) ∘ₗ P) hr).domain := by
        rw [hpow]
        exact (hPe.mem_domain_sectionChartSobolevRealization_comp_iff hμ he ψ t ρ hρ b hψ hρψ he ψ
          t ρ hρ b hψ hρψ hm he ψ t ρ hρ b hψ hρψ hkm hr hP hPk hkmr).2
          ⟨LinearPMap.greenOperator_mem_domain hA h _, by rwa [hAv]⟩
      obtain ⟨hf, _, heq⟩ := sectionChartSobolevRealization_comp_apply hμ he ψ t ρ hρ b hψ hρψ he ψ
        t ρ hρ b hψ hρψ hm he ψ t ρ hρ b hψ hρψ hkm hr hP hPk hkmr ⟨_, hmem⟩
      -- `P (G^{k + 1} f) = P (G w) = w`.
      have hPGw : sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
          ⟨_, hf⟩ = (LinearPMap.greenOperator _ hA h ^ k) f := by
        rw [← hAv]
        exact congrArg _ (Subtype.ext (hpow f))
      refine ⟨hmem, ?_⟩
      rw [← heq]
      exact (congrArg _ (Subtype.ext hPGw)).trans hPw
    · -- `G^{k + 1} (P^{k + 1} u) = G (G^k (P^k (P u))) = G (P u) = u`.
      obtain ⟨hf, hPf, heq⟩ := sectionChartSobolevRealization_comp_apply hμ he ψ t ρ hρ b hψ hρψ he
        ψ t ρ hρ b hψ hρψ hm he ψ t ρ hρ b hψ hρψ hkm hr hP hPk hkmr u
      rw [← heq, hpow, ih₂ ⟨_, hPf⟩]
      exact LinearPMap.greenOperator_apply_apply_of_ker_eq_bot hA h hker ⟨u, hf⟩

include hpos in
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
  obtain ⟨h₁, h₂⟩ := sectionChartSobolevRealization_pow_greenOperator_pow hP hPe hm hA h hker k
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
/-- **The domain of `A^k` is `H^{k m}(M; E)`.** On a compact manifold, let `P : Γ(E) → Γ(E)` be an
elliptic classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in
`L²(E, μ)`, with domain `H^m(M; E)`, is self-adjoint with compact resolvent and strictly positive.
Then for every `k : ℕ`, a section in `L²(E, μ)` lies in the domain of the spectral power `A^k`
exactly when it lies in the Sobolev space `H^{k m}(M; E)`. -/
theorem IsSectionClassicalElliptic.mem_domain_posPow_natCast_iff (k : ℕ)
    {f : LpSection ℂ V E 2 μ} :
    f ∈ ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow
        hA h k).domain ↔
      ∃ x, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
        (mul_nonneg k.cast_nonneg hm) x = f := by
  rw [hPe.posPow_natCast_eq_sectionChartSobolevRealization_pow hP hm hA h hpos hker]
  exact mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    _ _

include hpos in
/-- **On smooth sections, `A^k` is `P^k`.** Let `P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`,
with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact resolvent.
For every `k : ℕ` and every smooth section `u`, the spectral power `A^k` sends the class of `u` in
`L²` to the class of `P^k u`. -/
theorem IsSectionClassicalElliptic.posPow_natCast_sectionChartSobolevRealization_toLp (k : ℕ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h k
        ⟨ContMDiffSection.toLp 2 μ u, hPe.toLp_mem_domain_posPow_natCast hA h hpos hP hker k u⟩ =
      ContMDiffSection.toLp 2 μ ((P ^ k) u) := by
  -- `A^k` is the realization of `P^k`, which is `P^k` on smooth sections.
  rw [← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P ^ k)
    (mul_nonneg k.cast_nonneg hm) (pow_mem_sectionClassicalPseudodifferentialOperators hP k)]
  apply (LinearPMap.ext_iff.1
    (hPe.posPow_natCast_eq_sectionChartSobolevRealization_pow hP hm hA h hpos hker k)).2

include hpos in
/-- **On smooth sections, `A^{-k}` inverts `P^k`.** Let `P : Γ(E) → Γ(E)` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact
resolvent. For every `k : ℕ` and every smooth section `u`, `A^{-k}` sends the class of `P^k u` in
`L²` to the class of `u`. -/
theorem IsSectionClassicalElliptic.negPow_natCast_toLp_pow_apply (k : ℕ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA h k
        (ContMDiffSection.toLp 2 μ ((P ^ k) u)) =
      ContMDiffSection.toLp 2 μ u :=
  ((LinearPMap.posPow_apply_eq_iff hpos hker _ _ _).1
    (hPe.posPow_natCast_sectionChartSobolevRealization_toLp hP hm hA h hpos hker k u)).symm

include hpos in
/-- **On smooth sections, `P^k` inverts `A^{-k}`.** Let `P : Γ(E) → Γ(E)` be elliptic of order
`m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact
resolvent. If `k : ℕ` and the smooth sections `w`, `u` satisfy `w = A^{-k} u` in `L²(E, μ)`, then
`P^k w = u`. -/
theorem IsSectionClassicalElliptic.pow_apply_eq_of_toLp_eq_negPow_natCast (k : ℕ)
    {w u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hwu : ContMDiffSection.toLp 2 μ w =
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
        h k (ContMDiffSection.toLp 2 μ u)) :
    (P ^ k) w = u := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact ContMDiffSection.toLp_injective (p := 2) (μ := μ) <| by
    rwa [← hPe.posPow_natCast_sectionChartSobolevRealization_toLp hP hm hA h hpos hker k w,
      LinearPMap.posPow_apply_eq_iff hpos hker]

omit hPe hP in
include hA h in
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

include hA h in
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

include hA h in
/-- **`P^k` is invertible from `H^p(M; E)` to `H^q(M; E)`, `q = p - k m`.** This is
`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective` in the form of
`ContinuousLinearMap.IsInvertible`, with the target order `q` any real equal to `p - k m`. -/
theorem IsSectionClassicalElliptic.isInvertible_sectionChartSobolevExtension_pow (k : ℕ)
    {p q : ℝ} (hpq : q = p - k * m) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P ^ k) p q).IsInvertible := by
  subst hpq
  exact ContinuousLinearMap.isInvertible_iff_bijective.2
    (hPe.sectionChartSobolevExtension_pow_bijective hP hm hA h hker k p)

include hpos in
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

end RealizationPow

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

/-! ### Smooth sections -/

section Smooth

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
include hpos hker

namespace IsSectionClassicalElliptic

/-- An element of the range of `A^{-r}` is smooth if, for every `s ≥ 0`, there is a natural number
`k ≤ r` with `s ≤ k m`. -/
private theorem exists_toLp_eq_of_forall_negPow_sectionChartSobolevRealization_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {r : ℝ → ℝ≥0} (hr : ∀ s, ∃ k : ℕ, (k : ℝ≥0) ≤ r s ∧ s ≤ k * m)
    {g : ℝ → LpSection ℂ V E 2 μ} {f : LpSection ℂ V E 2 μ}
    (hf : ∀ s, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).negPow hA h (r s) (g s) = f) :
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ v = f := by
  refine (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he ψ t ρ hρ b hμ hψ
    hρψ f).2 fun s hs ↦ ?_
  obtain ⟨k, hkr, hsk⟩ := hr s
  refine range_sectionChartSobolevToLpSection_subset he ψ t ρ hρ b hμ hψ hρψ hs hsk ?_
  exact hPe.domain_posPow_sectionChartSobolevRealization_subset_range hA h hpos hP hker hkr
    (hf s ▸ LinearPMap.negPow_mem_posPow_domain _ _)

/-- A smooth section is `A^{-k} g` for some `g ∈ L²(E, μ)`, for every natural number `k`. -/
private theorem exists_negPow_sectionChartSobolevRealization_eq_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (k : ℕ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ g, (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm.le).negPow hA h k g = ContMDiffSection.toLp 2 μ u := by
  have hu := hPe.toLp_mem_domain_posPow_natCast hA h hpos hP hker k u
  rw [LinearPMap.posPow_domain, LinearMap.mem_range] at hu
  exact hu

/-- **The negative powers preserve smoothness.** On a compact manifold, let `P : Γ(E) → Γ(E)` be
an elliptic classical pseudodifferential operator of order `m > 0` whose realization `A` in
`L²(E, μ)` is self-adjoint with compact resolvent and strictly positive. For every real `s ≥ 0`
and every smooth section `u`, `A^{-s} u` is the class of a smooth section. -/
theorem exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ≥0) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).negPow hA h s (ContMDiffSection.toLp 2 μ u) := by
  -- For `r ≤ k m`, write `u = A^{-k} g`; then `A^{-s} u = A^{-(s + k)} g` with `k ≤ s + k`.
  choose k hk using fun r : ℝ ↦ exists_nat_ge (r / m)
  choose g hg using fun r ↦
    exists_negPow_sectionChartSobolevRealization_eq_toLp hm hA h hpos hker hP hPe (k r) u
  refine exists_toLp_eq_of_forall_negPow_sectionChartSobolevRealization_eq hm hA h hpos hker hP hPe
    (r := fun r ↦ s + k r) (fun r ↦ ⟨k r, le_add_self, (div_le_iff₀ hm).1 (hk r)⟩) (g := g)
    fun r ↦ ?_
  rw [LinearPMap.negPow_add hpos, mul_apply_eq_comp, hg]

/-- **The positive powers preserve smoothness.** On a compact manifold, let `P : Γ(E) → Γ(E)` be
an elliptic classical pseudodifferential operator of order `m > 0` whose realization `A` in
`L²(E, μ)` is self-adjoint with compact resolvent and strictly positive. For every real `s ≥ 0`
and every smooth section `u`, `A ^ s u` is the class of a smooth section. -/
theorem exists_toLp_eq_posPow_sectionChartSobolevRealization_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ≥0) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ContMDiffSection.toLp 2 μ v =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm.le).posPow hA h s
          ⟨_, hPe.toLp_mem_domain_posPow_sectionChartSobolevRealization hA h hpos hP hker s u⟩ := by
  -- For `r ≤ k m`, write `u = A^{-N} g` with `N = k + ⌈s⌉`; then `A ^ s u = A^{-(N - s)} g`
  -- with `k ≤ N - s`.
  choose k hk using fun r : ℝ ↦ exists_nat_ge (r / m)
  choose g hg using fun r ↦
    exists_negPow_sectionChartSobolevRealization_eq_toLp hm hA h hpos hker hP hPe (k r + ⌈s⌉₊) u
  have hsN (r : ℝ) : s ≤ ((k r + ⌈s⌉₊ : ℕ) : ℝ≥0) := by
    push_cast
    exact (Nat.le_ceil s).trans le_add_self
  refine exists_toLp_eq_of_forall_negPow_sectionChartSobolevRealization_eq hm hA h hpos hker hP hPe
    (r := fun r ↦ ((k r + ⌈s⌉₊ : ℕ) : ℝ≥0) - s)
    (fun r ↦ ⟨k r, ?_, (div_le_iff₀ hm).1 (hk r)⟩) (g := g) fun r ↦ ?_
  · rw [le_tsub_iff_right (hsN r)]
    push_cast
    exact add_le_add le_rfl (Nat.le_ceil s)
  · rw [eq_comm, LinearPMap.posPow_apply_eq_iff hpos hker, ← mul_apply_eq_comp,
      ← LinearPMap.negPow_add hpos, add_tsub_cancel_of_le (hsN r), hg r]

end IsSectionClassicalElliptic

end Smooth

/-! ### The powers on the whole Sobolev scale -/

section SobolevScale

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
include hpos hker

namespace IsSectionClassicalElliptic

/-- **`A^{-s}` is an isomorphism `H^r(M; E) ≃ H^{r + s m}(M; E)` for `r ≥ 0`.** On a compact
manifold, let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order
`m > 0` whose realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and strictly
positive. For all real `s ≥ 0` and `r ≥ 0`, there is an isomorphism of Banach spaces
`L : H^r(M; E) ≃ H^{r + s m}(M; E)` which, read in `L²(E, μ)`, is the spectral power `A^{-s}`.
This restates
`TauCeti.IsSectionClassicalElliptic.exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow`
with `r = (r / m) m`. -/
theorem exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow_of_nonneg
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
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
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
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
    hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h hpos hker hP k u
  obtain ⟨w', hw'⟩ :=
    hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h hpos hker hP s w
  have hPw' : (P ^ k) w' = v :=
    hPe.pow_apply_eq_of_toLp_eq_negPow_natCast hP hm.le hA h hpos hker k <| hw'.trans <| by
    rw [hw, huv, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← LinearPMap.negPow_add hpos,
      ← LinearPMap.negPow_add hpos, add_comm]
  have hL₀w : L₀ (toSectionChartSobolevSpace he ψ t ρ hρ b (r + k * m) w) =
      toSectionChartSobolevSpace he ψ t ρ hρ b (r + k * m + s * m) w' :=
    sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
      (add_nonneg hτ (mul_nonneg s.coe_nonneg hm.le)) <| by
      rw [hL₀, sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
        sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hw']
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    ← hPe.pow_apply_eq_of_toLp_eq_negPow_natCast hP hm.le hA h hpos hker k hw,
    ← hB _ _ h₁, ContinuousLinearEquiv.symm_apply_apply, hL₀w, hB _ _ h₂, hPw']

/-- **The isomorphism `A^{-s} : H^r(M; E) ≃ H^{r + s m}(M; E)` is unique, with inverse `A^s`.** On
a compact manifold, let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of
order `m > 0` whose realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and
strictly positive. For all real `s ≥ 0` and every real `r`, there is exactly one isomorphism of
Banach spaces `L : H^r(M; E) ≃ H^{r + s m}(M; E)` extending the spectral power `A^{-s}` from smooth
sections: if `u` and `v` are smooth and `A^{-s} u = v`, then `L u = v`. Its inverse extends `A^s`
in the same way: if `u` and `v` are smooth and `A^s u = v`, then `L⁻¹ u = v`. -/
theorem existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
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
            ⟨_, hPe.toLp_mem_domain_posPow_sectionChartSobolevRealization hA h hpos hP hker s u⟩ =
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
  obtain ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h hpos hker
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
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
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
  obtain ⟨v, hv⟩ := hPe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hm hA h hpos hker
    hP s u
  have hTu : T (toSectionChartSobolevSpace he ψ t ρ hρ b r u) = ContMDiffSection.toLp 2 μ v := by
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL u v hv,
      sectionChartSobolevToLpSection_toSectionChartSobolevSpace]
  rw [← hv, ← hTu]
  exact T.le_opNorm _

end IsSectionClassicalElliptic

end SobolevScale

end TauCeti
