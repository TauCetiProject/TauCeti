/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PolarDecomposition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.ClassicalOperator

/-!
# The second normalization of an elliptic operator is classical

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `μ` a finite measure on `M`
with a smooth positive density, `E`, `F` smooth complex vector bundles with smooth Hermitian
metrics, `P : Γ(E) → Γ(F)` an elliptic classical pseudodifferential operator of order `m` with
`2 m` a positive natural number, and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Let
`Q : Γ(E) → Γ(E)` be a classical operator of order `d > 0` with a Hermitian, positive definite
principal symbol, whose realization `A` in `L²(E, μ)` is self-adjoint, strictly positive and has
compact resolvent, such as `L = 1 + ∇*∇` for a metric connection `∇` (with `d = 2`).

Atiyah and Singer normalize `P` before forming the external product of two elliptic operators:
they replace it by `P (1 + P' P) ^ (-1/2) A ^ σ`, typically `P (1 + P' P) ^ (-1/2) L ^ (1/2)`, of
order `1`. The index of this operator on the Sobolev scale is that of `P`
(`exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_comp_negPow_symm_eq` in the
namespace `TauCeti.IsSectionClassicalElliptic`). This file shows that it is again a classical
pseudodifferential operator, and computes its principal symbol: there is a classical operator `N`
of order `d σ` which is `P (1 + P' P) ^ (-1/2) A ^ σ` on smooth sections, with principal symbol

`σ_{d σ}(N)(x, ξ) = U(x, ξ) σ_d(Q)(x, ξ) ^ σ`,

where `U = σ_m(P) (σ_m(P)† σ_m(P)) ^ (-1/2)` is the polar factor of `σ_m(P)`
(`TauCeti.sectionSymbolPolarFactor`), a unitary at nonzero covectors. When `σ_d(Q)` is a positive
scalar `w(x, ξ)`, as for `L` with `w(x, ξ) = |ξ| ^ 2`, this is `w ^ σ U`, and so
`σ(N)† σ(N) = σ(N) σ(N)† = w ^ (2 σ)`. For `L` and `σ = 1/2` these are the normalizations
`σ(N)† σ(N) = σ(N) σ(N)† = |ξ| ^ 2` of the factors of an external product.

## The argument

The operator `1 + P' P` is classical of order `2 m` with principal symbol the Gram symbol
`σ_m(P)† σ_m(P)`
(`TauCeti.sectionClassicalPrincipalSymbol_id_add_comp_of_forall_integral_inner_eq`), which is
Hermitian and positive definite since `σ_m(P)` is injective at nonzero covectors, and its
realization is self-adjoint, strictly positive and has compact resolvent. So its powers
`(1 + P' P) ^ (-s)` are classical, and in particular `(1 + P' P) ^ (-1/2)` is a classical operator
`T₁` of order `-m` with principal symbol `(σ_m(P)† σ_m(P)) ^ (-1/2)`, and `A ^ σ` is a classical
operator `T₂` of order `d σ` with principal symbol `σ_d(Q) ^ σ`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos`,
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_re_inner_pos` and the
corresponding principal symbol theorems). Then `N = P T₁ T₂`, and the principal symbol of a
composite is the composite of the principal symbols. Finally
`σ_m(P) (σ_m(P)† σ_m(P)) ^ (-1/2)` is the polar factor
(`TauCeti.comp_sectionSymbolRpow_sectionSymbolAdjoint_comp_self_neg_half_eq_sectionSymbolPolarFactor`).

## Main results

In the namespace `TauCeti.IsSectionClassicalElliptic`:

* `exists_mem_sectionClassicalPseudodifferentialOperators_negPow_id_add_comp`: the negative powers
  `(1 + P' P) ^ (-s)` are classical of order `-2 m s`, with principal symbol
  `(σ_m(P)† σ_m(P)) ^ (-s)`.
* `exists_mem_sectionClassicalPseudodifferentialOperators_comp_negPow_id_add_comp_comp_posPow`:
  the second normalization `P (1 + P' P) ^ (-1/2) A ^ σ` is classical of order `d σ`, with
  principal symbol `U σ_d(Q) ^ σ`.
* `exists_sectionClassicalPrincipalSymbol_comp_negPow_id_add_comp_comp_posPow_eq_smul`: for a
  scalar principal symbol `σ_d(Q) = w`, the principal symbol is `w ^ σ U`, with
  `σ(N)† σ(N) = σ(N) σ(N)† = w ^ (2 σ)`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the normalization of the factors of an external product).
* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307 (the powers of an elliptic operator are
  classical, with principal symbol the powers of the principal symbol).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold NNReal Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {d : ℝ}
  {κ ν : Type*} [Fintype κ] [Fintype ν] {c : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ j, c j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {Φ : ∀ j, 𝓓(⟨(c j).target, (c j).open_target⟩, ℝ)} {s₀ : κ → Trivialization V (π V E)}
  [∀ j, MemTrivializationAtlas (s₀ j)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₀ : ∀ j, tsupport (ρ₀ j) ⊆ (s₀ j).baseSet} {b₀ : Module.Basis ν ℂ V}
  (hΦ : ∀ x, ∑ j, (c j).cutoffPullback (hc j) (Φ j) 1 x = 1)
  (hρΦ : ∀ j, ∀ y ∈ tsupport (Φ j), ρ₀ j ((c j).symm y) = 1)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  (het : ∀ i, (e i).source ⊆ (t i).baseSet) {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

/-- The realization in `L²(E, μ)` of an operator `Γ(E) → Γ(E)` of order `d`, with domain
`H^d(M; E)` read through the chart and frame data `c`, `Φ`, `s₀`, `ρ₀`, `b₀`. -/
local notation "𝒜" X:max hd:max => sectionChartSobolevRealization hμ hc Φ s₀ ρ₀ hρ₀ b₀ hΦ hρΦ hc Φ
  s₀ ρ₀ hρ₀ b₀ hΦ hρΦ X hd

namespace IsSectionClassicalElliptic

include he het hφ in
/-- **The negative powers of `1 + P' P` are classical.** On a compact manifold of positive
dimension, let `E`, `F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an elliptic
classical pseudodifferential operator of order `m` with `2 m` a positive natural number, and
`P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Suppose that `M` has a finite atlas of charts `eᵢ`
whose sources lie in the base sets of trivializations `tᵢ` of `E`, with cutoffs `φᵢ` whose readings
on `M` add up to `1`. Then for every real `s ≥ 0` there is a classical pseudodifferential operator
`T` of order `-2 m s` which is `(1 + P' P) ^ (-s)` on smooth sections, and its principal symbol is
`(σ_m(P)† σ_m(P)) ^ (-s)`. For `s = 1/2`, `P T` is the normalization `P (1 + P' P) ^ (-1/2)` of
order `0`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_negPow_id_add_comp [NeZero n]
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hmm : 0 ≤ m + m) {k : ℕ}
    (hk : m + m = k + 1) (s : ℝ≥0) :
    ∃ T : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      T ∈ sectionClassicalPseudodifferentialOperators (-((m + m) * s)) ∧
      (∀ u, (𝒜 (LinearMap.id + P' ∘ₗ P) hmm).negPow
          (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
          (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
          s (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (T u)) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        sectionClassicalPrincipalSymbol (-((m + m) * s)) T x ξ =
          sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W
            (sectionClassicalPrincipalSymbol m P) x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ)
            (-(s : ℝ)) x ξ := by
  have hm : 0 < m + m := hk ▸ k.cast_add_one_pos
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hR := id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq
    hμ hE hF hP hPP' (hk.trans (Nat.cast_succ k).symm)
  -- The principal symbol of `1 + P' P` is the Gram symbol `σ_m(P)† σ_m(P)`, which is Hermitian and,
  -- as `σ_m(P)` is injective at nonzero covectors, positive definite.
  have hRσ : sectionClassicalPrincipalSymbol (m + m) (LinearMap.id + P' ∘ₗ P) = fun x ξ ↦
      sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol m P) x ξ ∘ₗ
        sectionClassicalPrincipalSymbol m P x ξ :=
    funext₂ (sectionClassicalPrincipalSymbol_id_add_comp_of_forall_integral_inner_eq hμ hE hF hP
      hPP' hk)
  have hRsym (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x) :
      ⟪sectionClassicalPrincipalSymbol (m + m) (LinearMap.id + P' ∘ₗ P) x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol (m + m) (LinearMap.id + P' ∘ₗ P) x ξ w⟫_ℂ := by
    rw [hRσ, LinearMap.comp_apply, LinearMap.comp_apply, sectionSymbolAdjoint_inner_left,
      sectionSymbolAdjoint_inner_right]
  have hRpos (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x)
      (hv : v ≠ 0) :
      0 < RCLike.re ⟪sectionClassicalPrincipalSymbol (m + m) (LinearMap.id + P' ∘ₗ P) x ξ v,
        v⟫_ℂ := by
    rw [hRσ, LinearMap.comp_apply, sectionSymbolAdjoint_inner_left, inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 ((isSectionClassicalElliptic_iff.1 hPe x
      ).sectionClassicalPrincipalSymbol_apply_ne_zero hξ hv)) 2
  -- The realization of `1 + P' P` is self-adjoint, strictly positive and has compact resolvent.
  have hRApos := re_inner_nonneg_sectionChartSobolevRealization_id_add_comp (hμ := hμ) (ψ := Φ)
    (t := s₀) (hρ := hρ₀) (b := b₀) (hψ := hΦ) (hρψ := hρΦ) hmm hP hP' hPP'
  have hRker := ker_sectionChartSobolevRealization_id_add_comp (hμ := hμ) (ψ := Φ) (t := s₀)
    (hρ := hρ₀) (b := b₀) (hψ := hΦ) (hρψ := hρΦ) hmm hP hP' hPP'
  obtain ⟨T, hT, hTA⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_negPow_of_re_inner_pos hμ hΦ hρΦ he het
      hφ hR hRsym hRpos hm _ _ hRApos hRker s
  refine ⟨T, hT, hTA, fun x ξ ↦ ?_⟩
  rw [sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow_of_re_inner_pos hμ hΦ hρΦ
    he het hφ hR hRsym hRpos hm _ _ hRApos hRker hTA, hRσ]

include he het hφ in
/-- **The second normalization of an elliptic operator is classical.** On a compact manifold of
positive dimension, let `E`, `F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an
elliptic classical pseudodifferential operator of order `m` with `2 m` a positive natural number,
and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Let `Q : Γ(E) → Γ(E)` be a classical operator of
order `d > 0` with a Hermitian, positive definite principal symbol, whose realization `A` in
`L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent, such as `1 + ∇*∇` for a
metric connection `∇`. Suppose that `M` has a finite atlas of charts `eᵢ` whose sources lie in the
base sets of trivializations `tᵢ` of `E`, with cutoffs `φᵢ` whose readings on `M` add up to `1`.

Then for every real `σ ≥ 0` there is a classical pseudodifferential operator `N : Γ(E) → Γ(F)` of
order `d σ` which is `P (1 + P' P) ^ (-1/2) A ^ σ` on smooth sections: every smooth section `u`
lies in the domain of `A ^ σ`, and `N u = P v` for the smooth section `v` with
`v = (1 + P' P) ^ (-1/2) A ^ σ u` in `L²(E, μ)`. Its principal symbol is
`σ_{d σ}(N)(x, ξ) = U(x, ξ) σ_d(Q)(x, ξ) ^ σ`, with `U` the polar factor of `σ_m(P)`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_comp_negPow_id_add_comp_comp_posPow
    [NeZero n]
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hmm : 0 ≤ m + m) {k : ℕ}
    (hk : m + m = k + 1) (hQ : Q ∈ sectionClassicalPseudodifferentialOperators d)
    (hQsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v w : E x),
      ⟪sectionClassicalPrincipalSymbol d Q x ξ v, w⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d Q x ξ w⟫_ℂ)
    (hQpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d Q x ξ v, v⟫_ℂ)
    (hd : 0 < d) (hA : IsSelfAdjoint (𝒜 Q hd.le)) (h : (𝒜 Q hd.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 Q hd.le).domain, 0 ≤ RCLike.re ⟪(𝒜 Q hd.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 Q hd.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      N ∈ sectionClassicalPseudodifferentialOperators (d * σ) ∧
      (∀ u, ∃ (hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 Q hd.le).posPow hA h σ).domain)
        (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          ContMDiffSection.toLp 2 μ v = (𝒜 (LinearMap.id + P' ∘ₗ P) hmm).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP'
              hk) 2⁻¹ ((𝒜 Q hd.le).posPow hA h σ ⟨_, hu⟩) ∧ N u = P v) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        sectionClassicalPrincipalSymbol (d * σ) N x ξ =
          sectionSymbolPolarFactor V W (sectionClassicalPrincipalSymbol m P) x ξ ∘ₗ
            sectionSymbolRpow V (sectionClassicalPrincipalSymbol d Q) σ x ξ := by
  -- `T₁` is `(1 + P' P) ^ (-1/2)` and `T₂` is `A ^ σ` on smooth sections.
  obtain ⟨T₁, hT₁, hT₁A, hσT₁⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_negPow_id_add_comp (s₀ := s₀)
      (hρ₀ := hρ₀) (b₀ := b₀) hμ hΦ hρΦ he het hφ hE hF hP hPe hPP' hmm hk 2⁻¹
  obtain ⟨T₂, hT₂, hT₂A⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_posPow_of_re_inner_pos hμ hΦ hρΦ he het
      hφ hQ hQsym hQpos hd hA h hApos hker σ
  have hord : m + (-((m + m) * ((2⁻¹ : ℝ≥0) : ℝ)) + d * σ) = d * σ := by
    push_cast
    ring
  have hN := comp_mem_sectionClassicalPseudodifferentialOperators hP
    (comp_mem_sectionClassicalPseudodifferentialOperators hT₁ hT₂)
  rw [hord] at hN
  refine ⟨P ∘ₗ T₁ ∘ₗ T₂, hN, fun u ↦ ?_, fun x ξ ↦ ?_⟩
  · obtain ⟨hu, hT₂u⟩ := hT₂A u
    exact ⟨hu, T₁ (T₂ u), by rw [hT₂u, hT₁A], rfl⟩
  -- The principal symbol of `P T₁ T₂` is `σ_m(P) (σ_m(P)† σ_m(P)) ^ (-1/2) σ_d(Q) ^ σ`.
  have hσN := sectionClassicalPrincipalSymbol_comp hP
    (comp_mem_sectionClassicalPseudodifferentialOperators hT₁ hT₂) x ξ
  rw [hord, sectionClassicalPrincipalSymbol_comp hT₁ hT₂, hσT₁,
    sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow_of_re_inner_pos hμ hΦ hρΦ he
      het hφ hQ hQsym hQpos hd hA h hApos hker (fun u ↦ hT₂A u)] at hσN
  rw [hσN, ← LinearMap.comp_assoc]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hneg : -(((2⁻¹ : ℝ≥0) : ℝ)) = -(1 / 2) := by norm_num
  rw [hneg,
    comp_sectionSymbolRpow_sectionSymbolAdjoint_comp_self_neg_half_eq_sectionSymbolPolarFactor hξ
      (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) ξ hξ).1]

include he het hφ in
/-- **The second normalization for a scalar principal symbol.** Under the hypotheses of
`exists_mem_sectionClassicalPseudodifferentialOperators_comp_negPow_id_add_comp_comp_posPow`, let
the principal symbol of `Q` be a positive scalar `σ_d(Q)(x, ξ) = w(x, ξ)` at nonzero covectors,
as for `1 + ∇*∇` with `w(x, ξ) = |ξ| ^ 2` and `d = 2`. Then the classical operator `N` of order
`d σ` which is `P (1 + P' P) ^ (-1/2) A ^ σ` on smooth sections has principal symbol `w ^ σ U` at
nonzero covectors, with `U` the polar factor of `σ_m(P)`, and this symbol is normalized:
`σ(N)† σ(N) = w ^ (2 σ)` and `σ(N) σ(N)† = w ^ (2 σ)`. For `w = |ξ| ^ 2` and `σ = 1/2` these are
`σ(N)† σ(N) = σ(N) σ(N)† = |ξ| ^ 2`. -/
theorem exists_sectionClassicalPrincipalSymbol_comp_negPow_id_add_comp_comp_posPow_eq_smul
    [NeZero n]
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hmm : 0 ≤ m + m) {k : ℕ}
    (hk : m + m = k + 1) (hQ : Q ∈ sectionClassicalPseudodifferentialOperators d)
    {w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    (hw : ∀ x ξ, ξ ≠ 0 → 0 < w x ξ)
    (hQw : ∀ x ξ, ξ ≠ 0 →
      sectionClassicalPrincipalSymbol d Q x ξ = ((w x ξ : ℝ) : ℂ) • LinearMap.id)
    (hd : 0 < d) (hA : IsSelfAdjoint (𝒜 Q hd.le)) (h : (𝒜 Q hd.le).HasCompactResolvent)
    (hApos : ∀ u : (𝒜 Q hd.le).domain, 0 ≤ RCLike.re ⟪(𝒜 Q hd.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 Q hd.le).ker = ⊥) (σ : ℝ≥0) :
    ∃ N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      N ∈ sectionClassicalPseudodifferentialOperators (d * σ) ∧
      (∀ u, ∃ (hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 Q hd.le).posPow hA h σ).domain)
        (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          ContMDiffSection.toLp 2 μ v = (𝒜 (LinearMap.id + P' ∘ₗ P) hmm).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP'
              hk) 2⁻¹ ((𝒜 Q hd.le).posPow hA h σ ⟨_, hu⟩) ∧ N u = P v) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        sectionClassicalPrincipalSymbol (d * σ) N x ξ =
            ((w x ξ ^ (σ : ℝ) : ℝ) : ℂ) • sectionSymbolPolarFactor V W
              (sectionClassicalPrincipalSymbol m P) x ξ ∧
          sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol (d * σ) N) x ξ ∘ₗ
              sectionClassicalPrincipalSymbol (d * σ) N x ξ =
            ((w x ξ ^ (2 * (σ : ℝ)) : ℝ) : ℂ) • LinearMap.id ∧
          sectionClassicalPrincipalSymbol (d * σ) N x ξ ∘ₗ
              sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol (d * σ) N) x ξ =
            ((w x ξ ^ (2 * (σ : ℝ)) : ℝ) : ℂ) • LinearMap.id := by
  -- A positive scalar principal symbol is Hermitian and positive definite.
  have hQsym (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v u : E x) :
      ⟪sectionClassicalPrincipalSymbol d Q x ξ v, u⟫_ℂ =
        ⟪v, sectionClassicalPrincipalSymbol d Q x ξ u⟫_ℂ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rw [hQw x ξ hξ, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.id_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hQpos (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x)
      (hv : v ≠ 0) : 0 < RCLike.re ⟪sectionClassicalPrincipalSymbol d Q x ξ v, v⟫_ℂ := by
    rw [hQw x ξ hξ, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    simpa [← Complex.ofReal_pow] using mul_pos (hw x ξ hξ) (pow_pos (norm_pos_iff.2 hv) 2)
  obtain ⟨N, hN, hNA, hσN⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_comp_negPow_id_add_comp_comp_posPow hμ
      hΦ hρΦ he het hφ hE hF hP hPe hPP' hmm hk hQ hQsym hQpos hd hA h hApos hker σ
  refine ⟨N, hN, hNA, fun x ξ hξ ↦ ?_⟩
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  -- `σ(N) = U σ_d(Q) ^ σ = w ^ σ U`, a multiple of the unitary `U`.
  have hσ : sectionClassicalPrincipalSymbol (d * σ) N x ξ =
      ((w x ξ ^ (σ : ℝ) : ℝ) : ℂ) • sectionSymbolPolarFactor V W
        (sectionClassicalPrincipalSymbol m P) x ξ := by
    rw [hσN, sectionSymbolRpow_eq_smul_of_eq_smul σ hξ (hw x ξ hξ).le (hQw x ξ hξ),
      LinearMap.comp_smul, LinearMap.comp_id]
  have hsq : ((‖((w x ξ ^ (σ : ℝ) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((w x ξ ^ (2 * (σ : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hw x ξ hξ).le _),
      ← Real.rpow_natCast, ← Real.rpow_mul (hw x ξ hξ).le, mul_comm]
    norm_num
  have hPx := isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) ξ hξ
  refine ⟨hσ, ?_, ?_⟩
  · rw [sectionSymbolAdjoint_eq, hσ,
      adjoint_smul_sectionSymbolPolarFactor_comp_smul_sectionSymbolPolarFactor hξ hPx.1, hsq]
  · rw [sectionSymbolAdjoint_eq, hσ,
      smul_sectionSymbolPolarFactor_comp_adjoint_smul_sectionSymbolPolarFactor hξ hPx.2, hsq]

end IsSectionClassicalElliptic

end TauCeti
