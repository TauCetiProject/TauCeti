/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Truncation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff

/-!
# Spectral truncation of an elliptic operator on a vector bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle over `M` with finite-dimensional model fibre whose
fibres carry Hermitian inner products with continuous norms, and `P : Γ(E) → Γ(E)` a classical
pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(E, μ)` is self-adjoint,
strictly positive and has compact resolvent. A typical example is `L = 1 + ∇*∇` for a metric
connection `∇`, with `m = 2`. Let `B` be a Hilbert basis of `L²(E, μ)` consisting of the classes
of smooth eigensections `uₖ`, `P uₖ = λₖ uₖ`, as provided for a formally self-adjoint elliptic `P`
by `TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq`. Its spectral truncation at
`Λ` is the coordinate projection

`Π_Λ = B.projection {k | λₖ ≤ Λ}`

onto the eigensections with eigenvalues at most `Λ`. This file shows that it is a finite-rank
operator whose range is spanned by smooth eigensections, that it has a smooth kernel, and that it
approximates the identity from `H^{s m}(M; E)` to `L²(E, μ)` at the rate `Λ^{-s}`:

* **Finite rank.** Only finitely many eigenvalues `λₖ` are at most `Λ`, and
  `Π_Λ f = ∑_{λₖ ≤ Λ} ⟪uₖ, f⟫ uₖ` (`TauCeti.exists_finset_projection_setOf_le_apply_eq_sum`).
* **Smooth kernels.** If the Hermitian metric of `E` is smooth, then on smooth sections `Π_Λ`
  agrees in `L²` with an operator of order `-∞`
  (`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_projection`). More
  generally, so does `T Π_Λ` for every linear map `T` from `L²(E, μ)` to `L²(F, μ)` sending the
  eigensections `uₖ` with `λₖ ≤ Λ` to smooth sections `wₖ`
  (`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection`).
  The operator constructed is `s ↦ ∑_{λₖ ≤ Λ} (∫ ⟪uₖ, s⟫ dμ) • wₖ`, which has order `-∞` with
  the smooth kernel `∑_{λₖ ≤ Λ} wₖ(x) ⟪uₖ(y), ·⟫` by
  `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul`;
  the statements record only its existence.
* **The tail estimate.** For every real `s ≥ 0` there is a constant `C`, independent of `Λ`, with

  `‖x - Π_Λ x‖_{L²} ≤ C Λ^{-s} ‖x‖_{H^{s m}}` for all `Λ > 0` and `x ∈ H^{s m}(M; E)`

  (`TauCeti.IsSectionClassicalElliptic.exists_norm_sub_projection_apply_le`). It combines the
  abstract estimate `‖u - Π_Λ u‖ ≤ Λ^{-s} ‖A^s u‖` (`LinearPMap.norm_sub_projection_apply_le`)
  with the equivalence of `‖A^s ·‖` and the norm of `H^{s m}(M; E)`
  (`TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_posPow`).
* **Finite-rank approximation of bounded operators.** Hence every bounded operator `T` on
  `L²(E, μ)` is approximated by the finite-rank operators `T Π_Λ`:
  `‖T - T Π_Λ‖_{H^{s m} → L²} ≤ C ‖T‖ Λ^{-s}`
  (`TauCeti.IsSectionClassicalElliptic.exists_norm_comp_sub_comp_projection_comp_le`).

For `L = 1 + ∇*∇`, `s = 1/2` and `Λ = R²` the last estimate reads
`‖T - T Π_{R²}‖_{H¹ → L²} ≤ C ‖T‖ / R`. This is the bundle form of
`TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_comp_toLp_le`, for the Laplacian on
functions.

## Main results

* `TauCeti.exists_finset_projection_setOf_le_apply_eq_sum`: `Π_Λ` is a finite sum of rank-one
  projections onto smooth eigensections.
* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection`,
  `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_projection`: `T Π_Λ` and
  `Π_Λ` are given on smooth sections by operators of order `-∞`.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_sub_projection_apply_le`: the tail estimate
  from `H^{s m}(M; E)` to `L²(E, μ)`.
* `TauCeti.IsSectionClassicalElliptic.exists_norm_comp_sub_comp_projection_comp_le`: the
  approximation of bounded operators by finite-rank operators in the operator norm of
  `H^{s m}(M; E) → F`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §8 (the eigenfunction expansion of an elliptic operator) and §10 (its powers).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (approximation of operators by finite-rank operators built from eigensections).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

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
  {hm : 0 ≤ m}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    P hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  {ν : Type*} {B : HilbertBasis ν ℂ (LpSection ℂ V E 2 μ)}
  {u : ν → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {lam : ν → ℝ}
  (hB : ∀ k, B k = ContMDiffSection.toLp 2 μ (u k) ∧ P (u k) = (lam k : ℂ) • u k)

include hB in
/-- The vectors of a Hilbert basis of smooth eigensections of `P` are eigenvectors of its
realization. -/
private theorem exists_mem_domain_sectionChartSobolevRealization_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (k : ν) :
    ∃ hk : B k ∈
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).domain,
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
        ⟨B k, hk⟩ = (lam k : ℂ) • B k := by
  obtain ⟨hBk, hPu⟩ := hB k
  rw [hBk]
  exact ⟨_, sectionChartSobolevRealization_toLp_of_eq_smul hμ he ψ t ρ hρ b hψ hρψ hm hP hPu⟩

include h hpos hB in
/-- **The spectral truncation is a finite sum of rank-one maps onto smooth eigensections.** On a
compact manifold, let `P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order
`m ≥ 0` whose realization in `L²(E, μ)` has compact resolvent and a nonnegative quadratic form,
and let `B` be a Hilbert basis of `L²(E, μ)` consisting of the classes of smooth eigensections
`uₖ`, `P uₖ = λₖ uₖ`. For every real `Λ`, only finitely many eigenvalues `λₖ` are at most `Λ`,
and the truncation `B.projection {k | λₖ ≤ Λ}` is `f ↦ ∑_{λₖ ≤ Λ} ⟪uₖ, f⟫ uₖ`. -/
theorem exists_finset_projection_setOf_le_apply_eq_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (Λ : ℝ) :
    ∃ S : Finset ν, (∀ k, k ∈ S ↔ lam k ≤ Λ) ∧ ∀ f : LpSection ℂ V E 2 μ,
      B.projection {k | lam k ≤ Λ} f =
        ∑ k ∈ S, ⟪ContMDiffSection.toLp 2 μ (u k), f⟫_ℂ • ContMDiffSection.toLp 2 μ (u k) := by
  have hev : ∀ k, ∃ hk : B k ∈
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).domain,
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
        ⟨B k, hk⟩ = (lam k : ℂ) • B k :=
    exists_mem_domain_sectionChartSobolevRealization_eq_smul hB hP
  obtain ⟨S, hS, hsum⟩ := h.exists_finset_projection_setOf_le_apply_eq_sum B hev
    (fun k ↦ (hev k).elim fun hk hAk ↦
      LinearPMap.nonneg_of_apply_eq_smul hpos (u := ⟨B k, hk⟩) (B.orthonormal.ne_zero k) hAk) Λ
  exact ⟨S, hS, fun f ↦ (hsum f).trans (Finset.sum_congr rfl fun k _ ↦ by rw [(hB k).1])⟩

/-! ### Smooth kernels of truncated operators -/

section SmoothKernel

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {F : M → Type*}
  [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]

include h hpos hB in
/-- **Truncated operators have smooth kernels.** On a compact manifold, let `P : Γ(E) → Γ(E)` be a
classical pseudodifferential operator of order `m ≥ 0` whose realization in `L²(E, μ)` has compact
resolvent and a nonnegative quadratic form, let `B` be a Hilbert basis of `L²(E, μ)` consisting of
the classes of smooth eigensections `uₖ`, `P uₖ = λₖ uₖ`, and let the Hermitian metric of `E` be
smooth. Let `T : L²(E, μ) → L²(F, μ)` be a linear map sending each `uₖ` with `λₖ ≤ Λ` to the class
of a smooth section `wₖ` of `F`. Then `T ∘ Π_Λ`, where `Π_Λ = B.projection {k | λₖ ≤ Λ}`, is given
on smooth sections by an operator `Q` of order `-∞`: `[Q s] = T (Π_Λ [s])`. The statement only
asserts that such a `Q` exists; the proof takes `Q s = ∑_{λₖ ≤ Λ} (∫ ⟪uₖ, s⟫ dμ) • wₖ`, the integral
operator with the smooth kernel `∑_{λₖ ≤ Λ} wₖ(x) ⟪uₖ(y), ·⟫`, and applies
`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul`.
Uniqueness of `Q` is not formalised. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (T : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ W F 2 μ) (Λ : ℝ)
    (hT : ∀ k, lam k ≤ Λ → ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      T (ContMDiffSection.toLp 2 μ (u k)) = ContMDiffSection.toLp 2 μ w) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ s,
        ContMDiffSection.toLp 2 μ (Q s) =
          T (B.projection {k | lam k ≤ Λ} (ContMDiffSection.toLp 2 μ s)) := by
  obtain ⟨S, hS, hsum⟩ := exists_finset_projection_setOf_le_apply_eq_sum h hpos hB hP Λ
  choose! w hw using hT
  -- The finite-rank operator `s ↦ ∑_{k ∈ S} ⟪uₖ, s⟫_{L²} wₖ` on smooth sections.
  let Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
    ∑ k ∈ S, ((innerₛₗ ℂ (ContMDiffSection.toLp 2 μ (u k))).comp
      (ContMDiffSection.toLp 2 μ)).smulRight (w k)
  have hQ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      Q s = ∑ k ∈ S, (∫ y, ⟪u k y, s y⟫_ℂ ∂μ) • w k := by
    simp [Q, ContMDiffSection.inner_toLp]
  refine ⟨Q, mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul
    (fun e he ↦ (hasSmoothPositiveDensity_iff.1 hμ e he).imp fun _ hρ ↦ ⟨hρ.1, hρ.2.2⟩) hE
    (fun k _ ↦ (u k).isClosed_tsupport.isCompact) (fun k _ ↦ (w k).isClosed_tsupport.isCompact) hQ,
    fun s ↦ ?_⟩
  rw [hsum, map_sum, hQ, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [map_smul, map_smul, hw k ((hS k).1 hk), ContMDiffSection.inner_toLp]

include h hpos hB in
/-- **The spectral truncation has a smooth kernel.** On a compact manifold, let `P : Γ(E) → Γ(E)`
be a classical pseudodifferential operator of order `m ≥ 0` whose realization in `L²(E, μ)` has
compact resolvent and a nonnegative quadratic form, let `B` be a Hilbert basis of `L²(E, μ)`
consisting of the classes of smooth eigensections `uₖ`, `P uₖ = λₖ uₖ`, and let the Hermitian
metric of `E` be smooth. Then the truncation `Π_Λ = B.projection {k | λₖ ≤ Λ}` is given on smooth
sections by an operator `Q` of order `-∞`, `[Q s] = Π_Λ [s]`. The statement only asserts that
such a `Q` exists; the proof takes the integral operator with the smooth kernel
`∑_{λₖ ≤ Λ} uₖ(x) ⟪uₖ(y), ·⟫`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_projection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) (Λ : ℝ) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ s,
        ContMDiffSection.toLp 2 μ (Q s) =
          B.projection {k | lam k ≤ Λ} (ContMDiffSection.toLp 2 μ s) :=
  exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection h hpos hB hP hE
    LinearMap.id Λ fun k _ ↦ ⟨u k, rfl⟩

end SmoothKernel

variable (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)
include hA h hpos hker hB

namespace IsSectionClassicalElliptic

/-- **The tail estimate for the spectral truncation.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and strictly positive, and let
`B` be a Hilbert basis of `L²(E, μ)` of smooth eigensections `uₖ`, `P uₖ = λₖ uₖ`. For every real
`s ≥ 0` there is a constant `C` such that for all `Λ > 0` and `x ∈ H^{s m}(M; E)`,

`‖x - Π_Λ x‖ ≤ C Λ^{-s} ‖x‖_{H^{s m}}`,

the left side computed in `L²(E, μ)`, where `Π_Λ = B.projection {k | λₖ ≤ Λ}`. -/
theorem exists_norm_sub_projection_apply_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ≥0) :
    ∃ C, 0 ≤ C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b (s * m),
      ‖sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) x -
          B.projection {k | lam k ≤ Λ}
            (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
              (mul_nonneg s.coe_nonneg hm) x)‖ ≤
        C * Λ ^ (-(s : ℝ)) * ‖x‖ := by
  obtain ⟨C, hC⟩ := hPe.exists_norm_le_mul_norm_posPow hA h hpos hP hker s
  refine ⟨max C 0, le_max_right C 0, fun Λ hΛ x ↦ ?_⟩
  have hx := hPe.sectionChartSobolevToLpSection_mem_domain_posPow hA h hpos hP hker x
  have hΛs : 0 ≤ Λ ^ (-(s : ℝ)) := (Real.rpow_pos_of_pos hΛ _).le
  calc _ ≤ Λ ^ (-(s : ℝ)) * ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
          b hψ hρψ P hm).posPow hA h s ⟨_, hx⟩‖ :=
        LinearPMap.norm_sub_projection_apply_le hpos hker B
          (exists_mem_domain_sectionChartSobolevRealization_eq_smul hB hP) hΛ s ⟨_, hx⟩
    _ ≤ Λ ^ (-(s : ℝ)) * (max C 0 * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((hC x).2.trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg x))) hΛs
    _ = max C 0 * Λ ^ (-(s : ℝ)) * ‖x‖ := by ring

/-- **Approximation of bounded operators by finite-rank operators.** On a compact manifold, let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m ≥ 0` whose
realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and strictly positive, and let
`B` be a Hilbert basis of `L²(E, μ)` of smooth eigensections `uₖ`, `P uₖ = λₖ uₖ`. For every real
`s ≥ 0` there is a constant `C` such that every bounded operator `T` on `L²(E, μ)` satisfies,
for all `Λ > 0`,

`‖T ∘ ι - T ∘ Π_Λ ∘ ι‖ ≤ C ‖T‖ Λ^{-s}`,

where `ι : H^{s m}(M; E) → L²(E, μ)` is the inclusion and `Π_Λ = B.projection {k | λₖ ≤ Λ}`. -/
theorem exists_norm_comp_sub_comp_projection_comp_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ≥0) {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F] :
    ∃ C, ∀ (T : LpSection ℂ V E 2 μ →L[ℂ] F) (Λ : ℝ), 0 < Λ →
      ‖T ∘L sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) -
          T ∘L B.projection {k | lam k ≤ Λ} ∘L
            sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
              (mul_nonneg s.coe_nonneg hm)‖ ≤
        C * ‖T‖ * Λ ^ (-(s : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hPe.exists_norm_sub_projection_apply_le hA h hpos hB hker hP s
  refine ⟨C, fun T Λ hΛ ↦ ContinuousLinearMap.opNorm_le_bound _
    (by have := (Real.rpow_pos_of_pos hΛ (-(s : ℝ))).le; positivity) fun x ↦ ?_⟩
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_sub]
  calc _ ≤ ‖T‖ * (C * Λ ^ (-(s : ℝ)) * ‖x‖) :=
        (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC Λ hΛ x) (norm_nonneg T))
    _ = C * ‖T‖ * Λ ^ (-(s : ℝ)) * ‖x‖ := by ring

end IsSectionClassicalElliptic

end TauCeti
