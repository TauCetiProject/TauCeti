/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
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
`0 ≤ m - 1`, so `1 + P` is again an elliptic, formally self-adjoint classical operator of order `m`
(`TauCeti.id_add_mem_sectionClassicalPseudodifferentialOperators`,
`TauCeti.IsSectionClassicalElliptic.id_add`, `TauCeti.forall_integral_inner_id_add_eq`); its
realization `A₁` is `1 + A` on `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization_id_add_apply`), a self-adjoint operator with compact
resolvent and `re ⟪A₁ x, x⟫ ≥ ‖x‖²`
(`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add`), hence strictly positive
(`TauCeti.ker_sectionChartSobolevRealization_id_add`). By the spectral calculus,
`re ⟪A₁ x, x⟫ = ‖A₁^{1/2} x‖²` (`LinearPMap.re_inner_apply_eq_norm_posPow_half_sq`), and by the
identification of the domains of the powers of a strictly positive elliptic operator with Sobolev
spaces, `‖A₁^{1/2} ·‖` is equivalent to the norm of `H^{m/2}(M; E)`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow`); together, `re ⟪A₁ x, x⟫` is
equivalent to `‖x‖²_{H^{m/2}}`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_sq_le_mul_re_inner_and_re_inner_le_mul_norm_sq`).
So

`‖x‖²_{H^{m/2}} ≤ C ‖A₁^{1/2} x‖² = C re ⟪A₁ x, x⟫ = C (re ⟪A x, x⟫ + ‖x‖²)`.

Unlike the classical proof of Gårding's inequality from the principal symbol and bounded
lower-order coefficients in charts, this argument goes through the Sobolev characterization of the
domains of the powers of `A₁`, which is already available for every strictly positive elliptic
operator on a bundle. The integer order is what makes the identity an operator of order `m - 1`
in the calculus of classical operators.

## Main results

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

namespace IsSectionClassicalElliptic

variable (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  {k : ℕ} (hk : m = k + 1)
  (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
  (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
include hE hP hPe hk hPP hPnn

include hμ hψ hρψ hm in
/-- The squared norm of `H^r(M; E)`, `r + r = m`, is bounded by the quadratic form of the
realization `A₁` of `1 + P`: there is `C` with `‖y‖²_{H^r} ≤ C re ⟪A₁ f, f⟫` whenever `f` in the
domain `H^m(M; E)` of `A₁` is the image in `L²(E, μ)` of `y ∈ H^r(M; E)`. -/
private theorem exists_norm_sq_le_mul_re_inner_id_add {r : ℝ} (hr : r + r = m) :
    ∃ C, ∀ (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (LinearMap.id + P) hm).domain) (y : sectionChartSobolevSpace he ψ t ρ hρ b r),
      sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (by linarith) y = f →
        ‖y‖ ^ 2 ≤ C * RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
          hρ b hψ hρψ (LinearMap.id + P) hm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ := by
  -- The realization `A₁` of `1 + P` is self-adjoint with compact resolvent, and strictly positive.
  have hP₁ :=
    id_add_mem_sectionClassicalPseudodifferentialOperators hP (hk.trans (Nat.cast_succ k).symm)
  have hP₁e := hPe.id_add hk
  have hA₁ := hP₁e.isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hm hE hP₁
    (forall_integral_inner_id_add_eq hPP)
  have h₁ := hP₁e.hasCompactResolvent_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hE hP₁
    (by rw [hk]; positivity) (forall_integral_inner_id_add_eq hPP)
  have hpos₁ := fun f ↦ (sq_nonneg _).trans
    (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add (hμ := hμ) (he := he) (ψ := ψ)
      (ρ := ρ) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) hm hP hPnn f)
  have hker₁ := ker_sectionChartSobolevRealization_id_add (hμ := hμ) (he := he) (ψ := ψ) (ρ := ρ)
    (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) hm hP hPnn
  -- The squared norm of `H^r(M; E)` is equivalent to `re ⟪A₁ f, f⟫ = ‖A₁^{1/2} f‖²`.
  obtain ⟨C, hC⟩ :=
    hP₁e.exists_norm_sq_le_mul_re_inner_and_re_inner_le_mul_norm_sq hA₁ h₁ hpos₁ hP₁ hker₁ hr
  exact ⟨C, fun f y hy ↦ (hC f y hy).1⟩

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
  obtain ⟨C, hC⟩ := exists_norm_sq_le_mul_re_inner_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk
    hPP hPnn (add_halves m)
  refine ⟨C, fun x ↦ ?_⟩
  -- The realization of `1 + P` at the image `f` of `x` in `L²(E, μ)` is `f + A f`.
  set f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm).domain :=
    ⟨_, sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b
      hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm x⟩
  obtain ⟨hf, hqf⟩ := sectionChartSobolevRealization_id_add_apply hμ he ψ t ρ hρ b hψ hρψ hm hP f
  have h := hC f _ (sectionChartSobolevToLpSection_sectionChartSobolevInclusion he ψ t ρ hρ b hμ hψ
    hρψ _ (half_le_self_iff.2 hm) x)
  rwa [hqf, inner_add_left, map_add, inner_self_eq_norm_sq, add_comm] at h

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
  obtain ⟨C, hC⟩ := exists_norm_sq_le_mul_re_inner_id_add hμ he ψ t ρ hρ b hψ hρψ hm hE hP hPe hk
    hPP hPnn (add_halves m)
  refine ⟨C, fun u ↦ ?_⟩
  -- On smooth sections the realization of `1 + P` is `1 + P`.
  have h := hC ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
    hρ b hψ hρψ _ hm u⟩ (toSectionChartSobolevSpace he ψ t ρ hρ b (m / 2) u)
    (sectionChartSobolevToLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ hρψ _ u)
  rwa [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm
      (id_add_mem_sectionClassicalPseudodifferentialOperators hP (hk.trans (Nat.cast_succ k).symm))
      u, LinearMap.add_apply, LinearMap.id_apply, map_add, inner_add_left, map_add,
    inner_self_eq_norm_sq, ContMDiffSection.inner_toLp, add_comm] at h

end IsSectionClassicalElliptic

end TauCeti
