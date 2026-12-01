/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Power
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Sobolev domains of the integer powers of an elliptic operator on a vector bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms, and `P : Γ(E) → Γ(E)` an elliptic
classical pseudodifferential operator of order `m ≥ 0`. Read the Sobolev spaces `H^s(M; E)`
through chart and frame data whose chart cutoffs add up to `1`. Suppose the realization `A` of `P`
in `L²(E, μ)`, with domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), is
self-adjoint with compact resolvent. This holds when `P` is formally self-adjoint and `m > 0`
(`TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization`,
`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization`). If `A`
is moreover strictly positive, `0 ≤ re ⟪A u, u⟫` with `ker A = 0`, it has spectral powers
`A^{-s} = G^s`, where `G = A⁻¹` is its Green operator (`LinearPMap.negPow`), and `A^s`, the inverse
of `A^{-s}` on its range (`LinearPMap.posPow`). A typical example is `1 + ∇*∇` for a metric
connection `∇` on a Hermitian bundle, with `m = 2`.

This file identifies the domains of the integer powers with the Sobolev spaces:

`dom A^k = H^{k m}(M; E)` for every `k : ℕ`

(`TauCeti.IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization`), and
the graph norm of `A^k` with the norm of `H^{k m}(M; E)`: there is `C` with
`‖x‖_{H^{k m}} ≤ C ‖A^k x‖` and `‖A^k x‖ ≤ C ‖x‖_{H^{k m}}`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast`). Equivalently,
`A^{-k}` is an isomorphism of `L²(E, μ)` onto `H^{k m}(M; E)`.
Moreover `A^k` is the realization of `P^k` with domain `H^{k m}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow`), so on
a smooth section `u` it is the class of `P^k u`, and the extension of `P^k` is an isomorphism
`H^s(M; E) → H^{s - k m}(M; E)` for every real `s`
(`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective`). For real `s ≥ 0`,
the domain of `A^s` lies between consecutive integer levels: it is contained in `H^{j m}(M; E)`
for natural `j ≤ s` and contains `H^{k m}(M; E)` for natural `k ≥ s`. In particular every smooth
section lies in the domain of every power `A^s`. This is the bundle form of the results of
`TauCeti.Analysis.Pseudodifferential.Manifold.Power`, for operators on functions.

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

## Main results

* `TauCeti.IsSectionClassicalElliptic.greenOperator_sectionChartSobolevRealization_mem_range_iff`:
  `G` gains exactly `m` orders on every `H^s(M; E)`, `s ≥ 0`, and `G^k` gains exactly `k m` orders
  (`greenOperator_pow_sectionChartSobolevRealization_mem_range_iff` in the same namespace).
* `TauCeti.IsSectionClassicalElliptic.range_greenOperator_pow_sectionChartSobolevRealization`: the
  range of `G^k` is `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization`: the
  domain of `A^k` is `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.posPow_natCast_sectionChartSobolevRealization_toLp`: on
  smooth sections, `A^k` is `P^k`.
* `exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow` in the namespace
  `TauCeti.IsSectionClassicalElliptic`: `A^{-k}` is an isomorphism of `L²(E, μ)` onto
  `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow_natCast`: the norm of
  `H^{k m}(M; E)` is equivalent to the graph norm `‖A^k x‖` of `A^k`.
* `TauCeti.IsSectionClassicalElliptic.domain_posPow_sectionChartSobolevRealization_subset_range`,
  `TauCeti.IsSectionClassicalElliptic.range_subset_domain_posPow_sectionChartSobolevRealization`:
  `H^{k m}(M; E) ⊆ dom A^s ⊆ H^{j m}(M; E)` for natural `j ≤ s ≤ k`.
* `TauCeti.IsSectionClassicalElliptic.toLp_mem_domain_posPow_sectionChartSobolevRealization`:
  smooth sections lie in the domain of every power `A^s`.
* `TauCeti.IsSectionClassicalElliptic.posPow_natCast_eq_sectionChartSobolevRealization_pow`: `A^k`
  is the realization of `P^k` with domain `H^{k m}(M; E)`.
* `TauCeti.IsSectionClassicalElliptic.sectionChartSobolevExtension_pow_bijective`: `P^k` is an
  isomorphism `H^s(M; E) → H^{s - k m}(M; E)`, without the positivity assumption.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator) and Chapter I, §8 (elliptic operators on a
  compact manifold as closed operators in `L²`).
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open Bundle MeasureTheory Set OpenPartialHomeomorph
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

/-- **The Green operator gains `m` derivatives.** Let `P : Γ(E) → Γ(E)` be elliptic of order
`m ≥ 0`, with a self-adjoint injective realization `A` in `L²(E, μ)` that has compact resolvent.
For `s ≥ 0`, the Green operator `G = A⁻¹` maps the image in `L²(E, μ)` of `x ∈ H^s(M; E)` to the
image of some `y ∈ H^{s + m}(M; E)`. -/
theorem IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_greenOperator
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s + m = u) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    ∃ y : sectionChartSobolevSpace he ψ t ρ hρ b u,
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith) y =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm).greenOperator hA h
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs x) := by
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
  set f := sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs x
  -- `G f = w` for some `w ∈ H^m(M; E)`, and `P w = x`, read in `H⁰(M; E)`.
  obtain ⟨w, hw⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
    hρ b hψ hρψ P hm).1 (A.greenOperator_mem_domain hA h f)
  have hPw := A.apply_greenOperator_of_ker_eq_bot hA h hker f
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hw,
    show f = _ from sectionChartSobolevToLpSection_apply ..] at hPw
  -- So `P w ∈ H^s(M; E)`, and elliptic regularity puts `w` in `H^{s + m}(M; E)`.
  obtain ⟨y, rfl⟩ := hPe.exists_sectionChartSobolevInclusion_eq_of_add_eq hP hψ hρψ hψ hρψ
    (zero_add m) hsu hs
    ((sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).injective hPw)
  refine ⟨y, ?_⟩
  rw [← hw, sectionChartSobolevToLpSection_sectionChartSobolevInclusion]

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
    · -- `G^{k + 1} g = G (G^k g)`, where `G^k g ∈ H^{k m}(M; E)`, so it lies in `H^u(M; E)`.
      rintro ⟨g, rfl⟩
      have hg : (G ^ k) g ∈ LinearMap.range (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ
          hρψ hk : sectionChartSobolevSpace he ψ t ρ hρ b (k * m) →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
        rw [← ih]
        exact LinearMap.mem_range_self _ g
      obtain ⟨x, hx⟩ := hg
      simp only [ContinuousLinearMap.coe_coe] at hx
      obtain ⟨y, hy⟩ := hPe.exists_sectionChartSobolevToLpSection_eq_greenOperator hA h hP hker hk
        hkm x
      exact ⟨y, by rw [hy, hx, pow_succ', mul_apply_eq_comp]⟩
    · -- If `y ∈ H^u(M; E)`, then `P y ∈ H^{k m}(M; E)` is `G^k g`, and
      -- `y = G (P y) = G^{k + 1} g`.
      rintro ⟨y, rfl⟩
      have hy := sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t
        ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
        (sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : m ≤ u) y)
      -- `P` maps `y ∈ H^u(M; E)` into `H^{k m}(M; E)`, compatibly with `H^u(M; E) ⊆ H^m(M; E)`.
      have hPy : sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0
          (sectionChartSobolevInclusion he ψ t ρ hρ b (by linarith : m ≤ u) y) =
            sectionChartSobolevInclusion he ψ t ρ hρ b hk
              (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P u (k * m) y) :=
        DFunLike.congr_fun (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem hP
          hψ hρψ (by linarith) hk (by linarith) (by linarith)) y
      obtain ⟨g, hg⟩ : A ⟨_, hy⟩ ∈ LinearMap.range ((G ^ k : LpSection ℂ V E 2 μ →L[ℂ]
          LpSection ℂ V E 2 μ) : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ) := by
        rw [ih, sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
          hm rfl, hPy]
        exact ⟨_, sectionChartSobolevToLpSection_apply ..⟩
      refine ⟨g, ?_⟩
      simp only [ContinuousLinearMap.coe_coe] at hg
      rw [pow_succ', mul_apply_eq_comp, hg, A.greenOperator_apply_apply_of_ker_eq_bot hA h hker,
        Subtype.coe_mk, sectionChartSobolevToLpSection_sectionChartSobolevInclusion]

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

include hpos in
/-- **On smooth sections, `A^k` is `P^k`.** Let `P : Γ(E) → Γ(E)` be elliptic of order `m ≥ 0`,
with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact resolvent.
For every `k : ℕ` and every smooth section `u`, the spectral power `A^k` sends the class of `u` in
`L²` to the class of `P^k u`. -/
theorem IsSectionClassicalElliptic.posPow_natCast_sectionChartSobolevRealization_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (k : ℕ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).posPow hA h k
        ⟨ContMDiffSection.toLp 2 μ u, hPe.toLp_mem_domain_posPow_natCast hA h hpos hP hker k u⟩ =
      ContMDiffSection.toLp 2 μ ((P ^ k) u) := by
  set A := sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
  -- `G^k (P^k u) = u`, since `G (P v) = v` for every smooth `v`.
  have hG (k : ℕ) : (A.greenOperator hA h ^ k) (ContMDiffSection.toLp 2 μ ((P ^ k) u)) =
      ContMDiffSection.toLp 2 μ u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
        ← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hP,
        A.greenOperator_apply_apply_of_ker_eq_bot hA h hker, ih]
  have hN : A.negPow hA h k (ContMDiffSection.toLp 2 μ ((P ^ k) u)) =
      ContMDiffSection.toLp 2 μ u := by
    rw [LinearPMap.negPow_natCast hpos]
    exact hG k
  obtain ⟨_, hAk⟩ := LinearPMap.posPow_apply_of_negPow_apply_eq hpos hker hN
  exact hAk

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

include hpos in
/-- **Lower bound for the domains of real powers.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.domain_posPow_natCast_sectionChartSobolevRealization`, for real
`s ≥ 0` and a natural number `k ≥ s`, the domain of `A ^ s` contains `H^{k m}(M; E)`. -/
theorem IsSectionClassicalElliptic.range_subset_domain_posPow_sectionChartSobolevRealization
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
  hPe.range_subset_domain_posPow_sectionChartSobolevRealization hA h hpos hP hker (Nat.le_ceil s)
    ⟨toSectionChartSobolevSpace he ψ t ρ hρ b _ u,
      sectionChartSobolevToLpSection_toSectionChartSobolevSpace ..⟩

/-! ### Equivalence of norms -/

include hpos in
/-- **`A^{-k}` is an isomorphism of `L²(E, μ)` onto `H^{k m}(M; E)`.** Let `P : Γ(E) → Γ(E)` be
elliptic of order `m ≥ 0`, with a strictly positive self-adjoint realization `A` in `L²(E, μ)`
that has compact resolvent. For every `k : ℕ`, there is an isomorphism of Banach spaces
`e : L²(E, μ) ≃ H^{k m}(M; E)` whose composition with the inclusion `H^{k m}(M; E) ⊆ L²(E, μ)` is
the spectral power `A^{-k}`. -/
theorem
    IsSectionClassicalElliptic.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (k : ℕ) :
    ∃ e : LpSection ℂ V E 2 μ ≃L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b (k * m), ∀ f,
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg k.cast_nonneg hm)
          (e f) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
          h k f := by
  -- `A^{-k}` and `H^{k m}(M; E) ⊆ L²(E, μ)` are injective with the same range, the domain of
  -- `A^k`.
  obtain ⟨e, he⟩ := ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).negPow hA
      h k) _
    (LinearPMap.negPow_injective hpos hker k)
    (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
      (mul_nonneg k.cast_nonneg hm)) <| by
      rw [← LinearPMap.posPow_domain,
        hPe.domain_posPow_natCast_sectionChartSobolevRealization hA h hpos hP hker]
  exact ⟨e, DFunLike.congr_fun he⟩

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
  set H := sectionChartSobolevSpace he ψ t ρ hρ b (k * m)
  obtain ⟨L, hL⟩ :=
    hPe.exists_continuousLinearEquiv_sectionChartSobolevToLpSection_eq_negPow hA h hpos hP hker k
  refine ⟨max ‖(L : LpSection ℂ V E 2 μ →L[ℂ] H)‖ ‖(L.symm : H →L[ℂ] LpSection ℂ V E 2 μ)‖,
    fun x ↦ ?_⟩
  -- `A^k x` is `L⁻¹ x`, since `A^{-k} (A^k x) = x`.
  have hx : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).posPow hA h k
      ⟨_, hPe.sectionChartSobolevToLpSection_mem_domain_posPow_natCast hA h hpos hP hker x⟩ =
        L.symm x := by
    refine L.injective (sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ
      (mul_nonneg k.cast_nonneg hm) ?_)
    rw [hL, LinearPMap.negPow_posPow hpos hker, ContinuousLinearEquiv.apply_symm_apply]
  rw [hx]
  constructor
  · calc ‖x‖ = ‖L (L.symm x)‖ := by rw [ContinuousLinearEquiv.apply_symm_apply]
      _ ≤ ‖(L : LpSection ℂ V E 2 μ →L[ℂ] H)‖ * ‖L.symm x‖ :=
        (L : LpSection ℂ V E 2 μ →L[ℂ] H).le_opNorm _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc ‖L.symm x‖ ≤ ‖(L.symm : H →L[ℂ] LpSection ℂ V E 2 μ)‖ * ‖x‖ :=
          (L.symm : H →L[ℂ] LpSection ℂ V E 2 μ).le_opNorm _
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Integer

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
      refine ⟨hmem, heq.symm.trans ((congrArg _ (Subtype.ext ?_)).trans hPw)⟩
      exact (congrArg (fun v ↦ sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b
        hψ hρψ P hm v) (Subtype.ext (hpow f) :
          (⟨_, hf⟩ : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
            hm).domain) = ⟨_, LinearPMap.greenOperator_mem_domain hA h _⟩)).trans hAv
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

omit hPe hP in
include hA h in
/-- The extension of `P` to `H^m(M; E) → H⁰(M; E)` is bijective when its realization `A` in
`L²(E, μ)` is self-adjoint with compact resolvent and injective: through `H⁰(M; E) = L²(E, μ)`,
its inverse is the Green operator `G = A⁻¹`. -/
private theorem sectionChartSobolevExtension_bijective_of_ker_eq_bot :
    Function.Bijective (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0) := by
  have h₁ := LinearPMap.apply_greenOperator_of_ker_eq_bot hA h hker
  have h₂ := LinearPMap.greenOperator_apply_apply_of_ker_eq_bot hA h hker
  set J₀ := sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ
  -- The realization of `P` sends the image of `x ∈ H^m(M; E)` to that of `P x`.
  have happ (x : sectionChartSobolevSpace he ψ t ρ hρ b m) :
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
          ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ
            hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm x⟩ =
        J₀ (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b P m 0 x) :=
    sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm rfl
  refine ⟨fun x y hxy ↦ sectionChartSobolevToLpSection_injective he ψ t ρ hρ b hμ hψ hρψ hm ?_,
    fun y ↦ ?_⟩
  · -- `x = G (P x)`, and likewise for `y`.
    have hx := h₂ ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he
      ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm x⟩
    have hy := h₂ ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he
      ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm y⟩
    rw [happ] at hx hy
    exact hx.symm.trans (hxy ▸ hy)
  · -- `G (J₀ y)` is the image of some `x ∈ H^m(M; E)`, with `P x = y`.
    have hf := LinearPMap.greenOperator_mem_domain hA h (J₀ y)
    obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t
      ρ hρ b hψ hρψ _ hm).1 hf
    refine ⟨x, J₀.injective ?_⟩
    rw [← sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm
      (y := ⟨_, hf⟩) hx, h₁]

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

end RealizationPow

end TauCeti
