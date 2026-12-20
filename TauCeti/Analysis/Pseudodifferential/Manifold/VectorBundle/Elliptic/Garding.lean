/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power

/-!
# Gårding's inequality for nonnegative self-adjoint elliptic operators on a bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre and a
smooth Hermitian metric (its real part is a smooth Riemannian metric), and `P : Γ(E) → Γ(E)` an
elliptic classical pseudodifferential operator of order `m`, a positive integer, which is formally
self-adjoint for `μ` and the metric, `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P v⟫ dμ`, and **nonnegative**,
`0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth section `u`. Read the Sobolev spaces `H^s(M; E)` through
chart and frame data whose chart cutoffs add up to `1` (`TauCeti.sectionChartSobolevSpace`), and
let `A` be the realization of `P` in `L²(E, μ)` with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`). This file proves **Gårding's inequality**: there is a
constant `C` with

`‖x‖²_{H^{m/2}} ≤ C (re ⟪A x, x⟫ + ‖x‖²_{L²})` for every `x ∈ H^m(M; E)`

(`TauCeti.IsSectionClassicalElliptic.exists_norm_sq_le_mul_re_inner_add_norm_sq`), and so
`‖u‖²_{H^{m/2}} ≤ C (re ∫ ⟪P u, u⟫ dμ + ‖u‖²_{L²})` for every smooth section `u`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_sq_le_mul_re_integral_inner_add_norm_sq`). For an
operator of Laplace type, `m = 2`, this is the inequality `Q(u, u) + ‖u‖²_{L²} ≥ c ‖u‖²_{H¹}` for
the energy form `Q(u, u) = re ∫ ⟪P u, u⟫ dμ`, with `c = C⁻¹`; for the rough Laplacian `∇*∇`,
`Q(u, u) = ‖∇u‖²_{L²}`. The term `‖u‖²_{L²}` cannot be dropped: on a nonempty closed manifold,
the trivial connection `d` on the trivial line bundle has `∇*∇ 1 = 0`, while `1` has positive
`H¹` norm.

## The argument

The nonnegativity of `P` on smooth sections passes to the realization: `0 ≤ re ⟪A x, x⟫` for every
`x ∈ H^m(M; E)` (`TauCeti.re_inner_sectionChartSobolevRealization_nonneg`), since both sides are
continuous on `H^m(M; E)`, in which the smooth sections are dense. The identity has order
`0 ≤ m - 1`, so `1 + P` is again an elliptic, formally self-adjoint classical operator of order `m`;
its realization `A₁` is `1 + A` on `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization_id_add_apply`), a self-adjoint operator with compact
resolvent and `re ⟪A₁ x, x⟫ ≥ ‖x‖²`
(`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add`), hence strictly positive
(`TauCeti.ker_sectionChartSobolevRealization_id_add`). By the spectral calculus,
`re ⟪A₁ x, x⟫ = ‖A₁^{1/2} x‖²` (`LinearPMap.re_inner_apply_eq_norm_posPow_half_sq`), and by the
identification of the domains of the powers of a strictly positive elliptic operator with Sobolev
spaces, `‖A₁^{1/2} ·‖` is equivalent to the norm of `H^{m/2}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow`). So

`‖x‖²_{H^{m/2}} ≤ C ‖A₁^{1/2} x‖² = C re ⟪A₁ x, x⟫ = C (re ⟪A x, x⟫ + ‖x‖²)`.

Unlike the classical proof of Gårding's inequality from the principal symbol and bounded
lower-order coefficients in charts, this argument goes through the Sobolev characterization of the
domains of the powers of `A₁`, which is already available for every strictly positive elliptic
operator on a bundle. The integer order is what makes the identity an operator of order `m - 1`
in the calculus of classical operators.

## Main results

* `TauCeti.re_inner_sectionChartSobolevRealization_nonneg`: an operator that is nonnegative on
  smooth sections has a nonnegative realization.
* `TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add`,
  `TauCeti.ker_sectionChartSobolevRealization_id_add`: for such an operator `P`, the realization of
  `1 + P` is bounded below by `1` and injective.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_sq_le_mul_re_inner_add_norm_sq`: Gårding's
  inequality on the domain `H^m(M; E)` of the realization.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_sq_le_mul_re_integral_inner_add_norm_sq`:
  Gårding's inequality on smooth sections.

## References

* L. Gårding, *Dirichlet's problem for linear elliptic partial differential equations*,
  Math. Scand. 1 (1953), 55–72.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of a positive elliptic operator and their Sobolev domains).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ} (hm : 0 ≤ m)

/-- **Nonnegativity passes from smooth sections to the realization.** Let `P : Γ(E) → Γ(E)` be a
classical pseudodifferential operator of order `m ≥ 0` with `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth
section `u`. Its realization `A` in `L²(E, μ)`, with domain `H^m(M; E)`, satisfies
`0 ≤ re ⟪A f, f⟫` for every `f` in its domain: both sides are continuous on `H^m(M; E)`, in which
the smooth sections are dense. -/
theorem re_inner_sectionChartSobolevRealization_nonneg
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).domain) :
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t
    ρ hρ b hψ hρψ P hm).1 f.property
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hx,
    ← hx]
  -- Both sides are continuous on `H^m(M; E)`, in which the smooth sections are dense.
  refine (sectionChartReading he ψ t ρ hρ b m).denseRange_toRangeClosure.induction_on x
    (isClosed_le continuous_const (by fun_prop)) fun u ↦ ?_
  rw [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ (by simp),
    sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, ContMDiffSection.inner_toLp]
  exact hPnn u

/-- **`1 + P` is bounded below by `1`.** Let `P : Γ(E) → Γ(E)` be a classical pseudodifferential
operator of order `m ≥ 0` with `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth section `u`. The realization
`A₁` of `1 + P` in `L²(E, μ)`, with domain `H^m(M; E)`, satisfies `‖f‖² ≤ re ⟪A₁ f, f⟫`. -/
theorem norm_sq_le_re_inner_sectionChartSobolevRealization_id_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm).domain) :
    ‖(f : LpSection ℂ V E 2 μ)‖ ^ 2 ≤
      RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (LinearMap.id + P) hm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ := by
  obtain ⟨hf, h⟩ := sectionChartSobolevRealization_id_add_apply hμ he ψ t ρ hρ b hψ hρψ hm hP f
  rw [h, inner_add_left, map_add, inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right
    (re_inner_sectionChartSobolevRealization_nonneg hμ he ψ t ρ hρ b hψ hρψ hm hP hPnn ⟨f, hf⟩)

/-- **`1 + P` has an injective realization.** Under the hypotheses of
`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add`, the realization of `1 + P` in
`L²(E, μ)` has trivial kernel. -/
theorem ker_sectionChartSobolevRealization_id_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  obtain ⟨y, rfl, hy⟩ := LinearPMap.mem_ker_iff.1 hf
  have h := norm_sq_le_re_inner_sectionChartSobolevRealization_id_add hμ he ψ t ρ hρ b hψ hρψ hm hP
    hPnn y
  rw [hy, inner_zero_left, map_zero] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (by positivity)))

namespace IsSectionClassicalElliptic

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] in
/-- For an elliptic classical operator `P` of positive integer order `m`, `1 + P` is again an
elliptic classical operator of order `m`, since the identity has order `0 ≤ m - 1`. -/
private theorem id_add (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) {k : ℕ} (hk : m = k + 1) :
    LinearMap.id + P ∈ sectionClassicalPseudodifferentialOperators m ∧
      IsSectionClassicalElliptic m (LinearMap.id + P) := by
  have hid (j : ℕ) {r : ℝ} (hr : r = j) :
      (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators r :=
    sectionClassicalPseudodifferentialOperators_le j (by rw [hr]; ring)
      id_mem_sectionClassicalPseudodifferentialOperators
  refine ⟨add_mem (hid (k + 1) (by rw [hk]; push_cast; ring)) hP, ?_⟩
  rw [add_comm, isSectionClassicalElliptic_add_iff (hid k (by rw [hk]; ring))]
  exact hPe

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- If `P` is formally self-adjoint for `μ` and the Hermitian metric, so is `1 + P`. -/
private theorem forall_integral_inner_id_add_eq
    (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    ∀ u v, ∫ x, ⟪(LinearMap.id + P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (LinearMap.id + P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) v x⟫_ℂ ∂μ := by
  intro u v
  rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp]
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, inner_add_left, inner_add_right]
  simp only [ContMDiffSection.inner_toLp]
  rw [hPP]

variable (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  {k : ℕ} (hk : m = k + 1)
  (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
  (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
include hE hP hPe hk hPP hPnn

/-- **Gårding's inequality.** On a compact manifold, let `P : Γ(E) → Γ(E)` be an elliptic classical
pseudodifferential operator of positive integer order `m` on a bundle with a smooth Hermitian
metric, formally self-adjoint for `μ` and nonnegative, `0 ≤ re ∫ ⟪P u, u⟫ dμ` on smooth sections.
Then there is a constant `C` such that every `x ∈ H^m(M; E)` satisfies

`‖x‖²_{H^{m/2}} ≤ C (re ⟪A x, x⟫ + ‖x‖²_{L²})`,

where `A` is the realization of `P` in `L²(E, μ)` with domain `H^m(M; E)`, `x` is read in
`H^{m/2}(M; E)` through the inclusion `H^m(M; E) ⊆ H^{m/2}(M; E)` and in `L²(E, μ)` through
`TauCeti.sectionChartSobolevToLpSection`. -/
theorem exists_norm_sq_le_mul_re_inner_add_norm_sq :
    ∃ C, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b m,
      ‖sectionChartSobolevInclusion he ψ t ρ hρ b (half_le_self_iff.2 hm) x‖ ^ 2 ≤
        C * (RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
            P hm ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he
              ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm x⟩,
            sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x⟫_ℂ +
          ‖sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x‖ ^ 2) := by
  -- The realization `A₁` of `1 + P` is self-adjoint with compact resolvent, and strictly positive.
  obtain ⟨hP₁, hP₁e⟩ := id_add hP hPe hk
  have hA₁ := hP₁e.isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hm hE hP₁
    (forall_integral_inner_id_add_eq hPP)
  have h₁ := hP₁e.hasCompactResolvent_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hE hP₁
    (by rw [hk]; positivity) (forall_integral_inner_id_add_eq hPP)
  have hpos₁ := fun f ↦ (sq_nonneg _).trans
    (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add hμ he ψ t ρ hρ b hψ hρψ hm hP hPnn f)
  have hker₁ := ker_sectionChartSobolevRealization_id_add hμ he ψ t ρ hρ b hψ hρψ hm hP hPnn
  -- The norm of `H^{(1/2) m}(M; E)` is equivalent to `‖A₁^{1/2} ·‖`.
  obtain ⟨C, hC⟩ := hP₁e.exists_norm_le_mul_norm_posPow hA₁ h₁ hpos₁ hP₁ hker₁ (1 / 2)
  refine ⟨C ^ 2, fun x ↦ ?_⟩
  -- The orders `(1 / 2) m` and `m / 2` are equal but not definitionally so; generalize the order.
  suffices key : ∀ (r : ℝ) (hr : ((1 / 2 : ℝ≥0) : ℝ) * m = r) (hrm : r ≤ m),
      ‖sectionChartSobolevInclusion he ψ t ρ hρ b hrm x‖ ^ 2 ≤ C ^ 2 * (RCLike.re
        ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
          ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ
            hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm x⟩,
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x⟫_ℂ +
        ‖sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x‖ ^ 2) from
    key _ (by push_cast; ring) _
  rintro _ rfl hrm
  set f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm).domain :=
    ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm x⟩
  -- `re ⟪A₁ f, f⟫ = ‖A₁^{1/2} f‖²`, and `re ⟪A₁ f, f⟫ = re ⟪A f, f⟫ + ‖f‖²`.
  obtain ⟨hu, hAu⟩ := LinearPMap.re_inner_apply_eq_norm_posPow_half_sq hpos₁ hker₁ f
  obtain ⟨hf, hqf⟩ := sectionChartSobolevRealization_id_add_apply hμ he ψ t ρ hρ b hψ hρψ hm hP f
  -- The image of `x` in `H^{(1/2) m}(M; E)` has the same image `f` in `L²(E, μ)` as `x`.
  have h₁y := (hC (sectionChartSobolevInclusion he ψ t ρ hρ b hrm x)).1
  rw [show (⟨_, hA₁.sectionChartSobolevToLpSection_mem_domain_posPow h₁ hpos₁ hP₁ hker₁
      (sectionChartSobolevInclusion he ψ t ρ hρ b hrm x)⟩ :
        (LinearPMap.posPow _ hA₁ h₁ (1 / 2)).domain) = ⟨f, hu⟩ from
      Subtype.ext (sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ
        hρψ _ hrm x)] at h₁y
  calc _ ≤ (C * ‖LinearPMap.posPow _ hA₁ h₁ (1 / 2) ⟨f, hu⟩‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h₁y 2
    _ = _ := by
      rw [mul_pow, ← hAu, hqf, inner_add_left, map_add, inner_self_eq_norm_sq, add_comm]

include hμ hψ hρψ hm in
/-- **Gårding's inequality on smooth sections.** On a compact manifold, let `P : Γ(E) → Γ(E)` be an
elliptic classical pseudodifferential operator of positive integer order `m` on a bundle with a
smooth Hermitian metric, formally self-adjoint for `μ` and nonnegative,
`0 ≤ re ∫ ⟪P u, u⟫ dμ` on smooth sections. Then there is a constant `C` such that every smooth
section `u` satisfies

`‖u‖²_{H^{m/2}} ≤ C (re ∫ ⟪P u, u⟫ dμ + ‖u‖²_{L²})`.

For an operator of Laplace type, `m = 2`, this bounds the `H¹` norm by the energy form. -/
theorem exists_norm_sq_le_mul_re_integral_inner_add_norm_sq :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖toSectionChartSobolevSpace he ψ t ρ hρ b (m / 2) u‖ ^ 2 ≤
        C * (RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ) + ‖ContMDiffSection.toLp 2 μ u‖ ^ 2) := by
  obtain ⟨C, hC⟩ := hPe.exists_norm_sq_le_mul_re_inner_add_norm_sq hμ he ψ t ρ hρ b hψ hρψ hm hE hP
    hk hPP hPnn
  refine ⟨C, fun u ↦ ?_⟩
  have h := hC (toSectionChartSobolevSpace he ψ t ρ hρ b m u)
  rwa [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm rfl,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ (by simp),
    sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, ContMDiffSection.inner_toLp,
    LinearMap.rangeClosureMap_toRangeClosure] at h

end IsSectionClassicalElliptic

end TauCeti
