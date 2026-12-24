/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Normalization
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# Normalizing an equivariant elliptic operator within the classical calculus

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `μ` a finite measure on `M`
with a smooth positive density, and `E`, `F` smooth complex vector bundles with smooth Hermitian
metrics. Let a topological group `G` act on `M`, preserving `μ`, and on `E` and `F` by fibrewise
linear isometries, with strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`. Let
`P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of real order
`m ≥ 0`, with equivariant index `ind_G P` (`TauCeti.sectionChartSobolevEquivariantIndex`).

Let `Q : Γ(E) → Γ(E)` be an equivariant elliptic operator of order `d > 0` whose realization `A` in
`L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent, such as `1 + ∇*∇` for an
invariant metric connection `∇`. Two normalizations change the order of `P` to `d τ`, for real
`τ ≥ 0`:

* the composite `P A^{-σ} A^τ` with `σ d = m`, of principal symbol `σ_m(P) σ_d(Q) ^ (τ - σ)`;
* for `2 m` a positive natural number and `P'` a formal adjoint of `P`, the composite
  `P (1 + P' P)^{-1/2} A^τ`, of principal symbol `U σ_d(Q) ^ τ`, with `U` the polar factor of
  `σ_m(P)` (`TauCeti.sectionSymbolPolarFactor`).

On smooth sections both are classical pseudodifferential operators `N`. This file shows that `N` is
elliptic and equivariant, and that `ind_G N = ind_G P`.

Together the two give a normal form in every order. Suppose that the principal symbol of `Q` is a
positive scalar `w(x, ξ)`. Then for every real `r ≥ 0` there is an equivariant elliptic operator `N`
of order `r` with `ind_G N = ind_G P` and

`σ_r(N)(x, ξ) = w(x, ξ) ^ (r / d) U(x, ξ)`

at nonzero covectors
(`exists_symbol_eq_smul_sectionSymbolPolarFactor_and_sectionChartSobolevEquivariantIndex_eq`
in the namespace `TauCeti.IsSectionClassicalElliptic`). There is no condition on the order
`m ≥ 0`: the first normalization brings `P` to the order `1/2`, where the second applies, and
replaces its symbol by a positive multiple, which has the same polar factor. For `r = 1` this is
the reduction to order one of the factors of an external product of elliptic operators.

## The argument

Both normalizations are of the form `N = P C A^τ` on smooth sections, with `C` a bounded operator on
`L²(E, μ)` that commutes with `G` and for which `T = P C` is a bounded equivariant Fredholm operator
`L²(E, μ) → L²(F, μ)` with the equivariant index of `P`
(`exists_equivariantIndex_comp_negPow_eq` and `exists_equivariantIndex_comp_negPow_id_add_comp_eq`
in the namespace `TauCeti.IsSectionClassicalElliptic`).

*Equivariance.* `C A^τ` commutes with `G`, and a smooth section is determined by its class in
`L²(E, μ)`, so the equivariance of `P` passes to `N`
(`TauCeti.IsometricBundleAction.apply_eq_of_exists_mem_graph`).

*Index.* The bounded operator `N A^{-τ}` has the equivariant index of `N`. It agrees with `T` on the
smooth sections, since `A^{-τ}` preserves them, and these are dense in `L²(E, μ)`; so `N A^{-τ} = T`
(`sectionChartSobolevEquivariantIndex_eq_equivariantIndex_of_posPow` in the namespace
`TauCeti.IsSectionClassicalElliptic`).

## Main results

* `TauCeti.IsometricBundleAction.apply_eq_of_exists_mem_graph`: an operator `P B` on smooth
  sections, with `P` and `B` equivariant, is equivariant.

In the namespace `TauCeti.IsSectionClassicalElliptic`:

* `sectionChartSobolevEquivariantIndex_eq_equivariantIndex_of_posPow`: if `N = T A^τ` on
  smooth sections, with `T` a bounded equivariant Fredholm operator, then `N` and `T` have the same
  equivariant index.
* `exists_sectionChartSobolevEquivariantIndex_comp_negPow_comp_posPow_eq`: the operator
  `P A^{-σ} A^τ` is classical, elliptic and equivariant, with the equivariant index of `P`.
* `exists_sectionChartSobolevEquivariantIndex_comp_negPow_id_add_comp_comp_posPow_eq`: so is
  `P (1 + P' P)^{-1/2} A^τ`.
* `exists_symbol_eq_smul_sectionSymbolPolarFactor_and_sectionChartSobolevEquivariantIndex_eq`:
  the normal form of principal symbol `w ^ (r / d) U` in every order `r ≥ 0`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the equivariant index and its invariance under change of order) and §9 (the
  normalization of the factors of an external product).
-/

public section

noncomputable section

open Bundle MeasureTheory LinearPMap
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace ContRepresentation

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {P N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {G : Type*} [Group G] [MulAction G M]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F] in
/-- **An operator that factors through equivariant operators is equivariant.** Let a group `G` act
on a compact manifold, preserving the measure `μ`, which is positive on nonempty open sets, and on
Hermitian bundles `E` and `F` by fibrewise linear isometries `Φ` and `Ψ`, mapping smooth sections of
`E` to smooth sections. Let `P : Γ(E) → Γ(F)` commute with the actions, and let `B` be an
equivariant partially defined operator on `L²(E, μ)`. If `N = P B` on smooth sections, in the sense
that `B` maps the class of every smooth section `u` to the class of a smooth section `w` with
`N u = P w`, then `N` commutes with the actions. -/
theorem IsometricBundleAction.apply_eq_of_exists_mem_graph [μ.IsOpenPosMeasure]
    (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
    (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    {B : LpSection ℂ V E 2 μ →ₗ.[ℂ] LpSection ℂ V E 2 μ}
    (hB : B.IsEquivariant (Φ.lpSectionRepresentation hμG 2) (Φ.lpSectionRepresentation hμG 2))
    (hN : ∀ u, ∃ w, (ContMDiffSection.toLp 2 μ u, ContMDiffSection.toLp 2 μ w) ∈ B.graph ∧
      N u = P w) (g : G) {u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) : N v y = Ψ g y (N u (g⁻¹ • y)) := by
  obtain ⟨w, hw, hNu⟩ := hN u
  obtain ⟨w', hw', hNv⟩ := hN v
  obtain ⟨z, hz⟩ := hΦ g w
  -- `B` maps `v = g u` to `g w`, so `w' = g w`.
  have hgw := isEquivariant_iff.1 hB g _ _ hw
  rw [Φ.lpSectionRepresentation_apply_toLp hμG huv, Φ.lpSectionRepresentation_apply_toLp hμG hz]
    at hgw
  rw [hNv, hNu, ContMDiffSection.toLp_injective 2 μ (B.mem_graph_snd_inj hw' hgw rfl)]
  exact hPG g w z hz y

variable {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}
  {m k : ℝ} {hm : 0 ≤ m} {hk : 0 ≤ k} [TopologicalSpace G] {Φ : IsometricBundleAction ℂ V E G}
  {Ψ : IsometricBundleAction ℂ W F G} {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}

/-- The realization in `L²(E, μ)` of an operator `Γ(E) → Γ(E)` of order `d`, with domain
`H^d(M; E)`. -/
local notation "𝒜" X:max hd:max => sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
  hρ b hψ hρψ X hd

/-- The equivariant index of an equivariant elliptic operator `Γ(E) → Γ(F)` of order at least `0`,
as a function of the proofs that it is classical, elliptic and equivariant and that the
representations are strongly continuous. -/
local notation "indG" hm:max => sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t'
  χ hχ b' hφ hχφ hm Φ Ψ hμG

variable (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : IsSectionClassicalElliptic m P)
  (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)

variable
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
  (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {d : ℝ}
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators d) (hQe : IsSectionClassicalElliptic d Q)
  (hQG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q v y = Φ g y (Q u (g⁻¹ • y)))
  (hd : 0 < d)
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd.le))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hd.le).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    Q hd.le).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hd.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hd.le).ker = ⊥)

include hQ hQe hQG hpos hker in
/-- **The equivariant index of `N = T A^τ` is that of `T`.** On a compact manifold, let
`Q : Γ(E) → Γ(E)` be an equivariant elliptic operator of order `d > 0` whose realization `A` in
`L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent. Let `N : Γ(E) → Γ(F)` be an
equivariant elliptic classical pseudodifferential operator of order `k = τ d`, and
`T : L²(E, μ) → L²(F, μ)` a bounded equivariant Fredholm operator with `N u = T (A^τ u)` for every
smooth section `u`. Then the equivariant index of `N` is that of `T`: the bounded operator
`N A^{-τ}` has the equivariant index of `N`, and it is `T`, since the two agree on the dense
subspace of smooth sections. -/
theorem IsSectionClassicalElliptic.sectionChartSobolevEquivariantIndex_eq_equivariantIndex_of_posPow
    (hN : N ∈ sectionClassicalPseudodifferentialOperators k) (hNe : IsSectionClassicalElliptic k N)
    (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y)))
    {τ : ℝ≥0} (hτ : τ * d = k)
    {T : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2}
    (hT : T.toContinuousLinearMap.IsFredholm)
    (hTN : ∀ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 Q hd.le).posPow hA h τ).domain,
      T ((𝒜 Q hd.le).posPow hA h τ ⟨_, hu⟩) = ContMDiffSection.toLp 2 μ (N u)) :
    (indG hk) hN hNe hΦ hNG hcE hcF = T.equivariantIndex hT hcE hcF := by
  obtain ⟨S, hS, -, hSF, hSind⟩ :=
    hNe.exists_equivariantIndex_comp_negPow_eq (hμ := hμ) (he := he) (ψ := ψ) (t := t) (ρ := ρ)
      (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (he' := he') (φ := φ) (t' := t') (χ := χ)
      (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) (hm := hk) hN hΦ hNG hcE hcF hQ hQe hQG hA h
      hpos hker hτ
  refine hSind.symm.trans (ContIntertwiningMap.equivariantIndex_congr ?_ hSF hT hcE hcF)
  -- `S = N A^{-τ}` and `T` are bounded and agree on smooth sections.
  refine DFunLike.coe_injective ((ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n))
    (F := V) (E := E) 2 μ ENNReal.ofNat_ne_top).equalizer S.continuous T.continuous
      (funext fun v ↦ ?_))
  obtain ⟨u, hu⟩ := hQe.exists_toLp_eq_negPow_sectionChartSobolevRealization_toLp hd hA h hQ τ v
  obtain ⟨hu', hTu⟩ := hTN u
  obtain ⟨hv, hSv⟩ := hS (ContMDiffSection.toLp 2 μ v)
  have hAu : (𝒜 Q hd.le).posPow hA h τ ⟨_, hu'⟩ = ContMDiffSection.toLp 2 μ v := by
    simp only [hu]
    exact posPow_negPow hpos hker τ _
  refine hSv.trans (Eq.trans ?_ (hTu.symm.trans (congrArg T hAu)))
  rw [← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ N hk hN
    u]
  exact congrArg _ (Subtype.ext hu.symm)

/-! ### Operators `P C A^τ` with `C` bounded -/

/-- If `N = P C B` on smooth sections, with `C` a bounded operator on `L²(E, μ)` and `T = P C` a
map defined on all of `L²(E, μ)`, then `N = T B` on smooth sections. -/
private theorem toLp_eq_of_realization (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {C : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 μ}
    {T : LpSection ℂ V E 2 μ → LpSection ℂ W F 2 μ}
    (hT : ∀ f, ∃ hf : C f ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ P hm).domain, T f = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t'
        χ hχ b' hφ hχφ P hm ⟨_, hf⟩)
    {B : LpSection ℂ V E 2 μ →ₗ.[ℂ] LpSection ℂ V E 2 μ}
    (hN : ∀ u, ∃ (hu : ContMDiffSection.toLp 2 μ u ∈ B.domain)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ContMDiffSection.toLp 2 μ v = C (B ⟨_, hu⟩) ∧ N u = P v)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ hu : ContMDiffSection.toLp 2 μ u ∈ B.domain,
      T (B ⟨_, hu⟩) = ContMDiffSection.toLp 2 μ (N u) := by
  obtain ⟨hu, v, hv, hNu⟩ := hN u
  obtain ⟨hf, hTf⟩ := hT (B ⟨_, hu⟩)
  refine ⟨hu, ?_⟩
  rw [hTf, hNu, ← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
    hχφ P hm hP v]
  exact congrArg _ (Subtype.ext hv.symm)

omit [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm W F] [TopologicalSpace G] in
include hQ hQe hQG hΦ in
/-- If `N = P C A^τ` on smooth sections, with `C` a bounded operator on `L²(E, μ)` commuting with
the action, then `N` commutes with the actions. -/
private theorem apply_eq_of_toLp_eq_comp_posPow
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    {C : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 μ}
    (hC : ∀ g, Commute C (Φ.lpSectionRepresentation hμG 2 g)) {τ : ℝ≥0}
    (hN : ∀ u, ∃ (hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 Q hd.le).posPow hA h τ).domain)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ContMDiffSection.toLp 2 μ v = C ((𝒜 Q hd.le).posPow hA h τ ⟨_, hu⟩) ∧ N u = P v)
    (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) : N v y = Ψ g y (N u (g⁻¹ • y)) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hB := hQe.isEquivariant_posPow_sectionChartSobolevRealization Φ hμG hQ hΦ hQG hA h τ
  refine IsometricBundleAction.apply_eq_of_exists_mem_graph Φ Ψ hμG hΦ hPG
    (B := (C : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ V E 2 μ).compPMap
      ((𝒜 Q hd.le).posPow hA h τ))
    (IsEquivariant.of_map_apply (fun g x ↦ hB.apply_mem_domain g x) fun g x ↦ ?_)
    (fun u ↦ ?_) g huv y
  · rw [LinearMap.compPMap_apply, LinearMap.compPMap_apply]
    exact (congrArg C (hB.map_apply g x)).trans (congr($((hC g).eq) _))
  · obtain ⟨hu, w, hw, hNu⟩ := hN u
    exact ⟨w, (mem_graph_iff _).2 ⟨⟨_, hu⟩, rfl, hw.symm⟩, hNu⟩

/-! ### The two normalizations -/

namespace IsSectionClassicalElliptic

include hQ hQe hA hpos hE in
/-- The principal symbol of an elliptic operator with a self-adjoint nonnegative realization is
positive and injective at nonzero covectors. -/
private theorem isPositive_and_injective_of_realization (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    (sectionClassicalPrincipalSymbol d Q x ξ).IsPositive ∧
      Function.Injective (sectionClassicalPrincipalSymbol d Q x ξ) :=
  ⟨isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization hμ hE hd.le hQ
    hA.isFormalAdjoint hpos x ξ,
    (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hQe x) ξ hξ).1⟩

include hQ hQe hQG hpos hker hE in
/-- **Changing the order by powers of an invariant operator.** On a compact manifold of positive
dimension, let `E` carry a smooth Hermitian metric, let `P : Γ(E) → Γ(F)` be an equivariant elliptic
classical pseudodifferential operator of order `m ≥ 0`, and `Q : Γ(E) → Γ(E)` an equivariant
elliptic operator of order `d > 0` whose realization `A` in `L²(E, μ)` is self-adjoint, strictly
positive and has compact resolvent. Let `σ d = m` and `τ ≥ 0`. There is a classical
pseudodifferential operator `N` of order `d τ` which is `P A^{-σ} A^τ` on smooth sections:
`N u = P v` for the smooth section `v` with `v = A^{-σ} A^τ u` in `L²(E, μ)`. It is elliptic and
equivariant, its principal symbol is `σ_m(P) σ_d(Q) ^ (τ - σ)`, and its equivariant index is that of
`P`. -/
theorem exists_sectionChartSobolevEquivariantIndex_comp_negPow_comp_posPow_eq [NeZero n]
    {σ : ℝ≥0} (hσ : σ * d = m) (τ : ℝ≥0) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators (d * τ))
      (hNe : IsSectionClassicalElliptic (d * τ) N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∀ u, ∃ (hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 Q hd.le).posPow hA h τ).domain)
        (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          ContMDiffSection.toLp 2 μ v = (𝒜 Q hd.le).negPow hA h σ
            ((𝒜 Q hd.le).posPow hA h τ ⟨_, hu⟩) ∧ N u = P v) ∧
      (∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        sectionClassicalPrincipalSymbol (d * τ) N x ξ =
          sectionClassicalPrincipalSymbol m P x ξ ∘ₗ
            sectionSymbolRpow V (sectionClassicalPrincipalSymbol d Q) (τ - σ) x ξ) ∧
      (indG (mul_nonneg hd.le τ.coe_nonneg)) hN hNe hΦ hNG hcE hcF =
        (indG hm) hP hPe hΦ hPG hcE hcF := by
  obtain ⟨_, e₀, he₀, c, φ₀, -, hc, hφ₀, -⟩ :=
    exists_sum_cutoffPullback_eq_one_and_source_subset_baseSet (EM := CoordinateSpace n) (M := M)
      V E
  -- `S₁` is `A^{-σ}` and `S₂` is `A^τ` on smooth sections.
  obtain ⟨S₁, hS₁, hS₁A⟩ := hQe.exists_mem_sectionClassicalPseudodifferentialOperators_negPow hμ
    hψ hρψ he₀ hc hφ₀ hE hQ hd hA h hpos hker σ
  obtain ⟨S₂, hS₂, hS₂A⟩ := hQe.exists_mem_sectionClassicalPseudodifferentialOperators_posPow hμ
    hψ hρψ he₀ hc hφ₀ hE hQ hd hA h hpos hker τ
  have hσS₁ := hQe.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow hμ
    hψ hρψ he₀ hc hφ₀ hE hQ hd hA h hpos hker hS₁A
  have hσS₂ := hQe.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow hμ
    hψ hρψ he₀ hc hφ₀ hE hQ hd hA h hpos hker hS₂A
  have hQσ := hQe.isPositive_and_injective_of_realization hE hQ hd hA hpos
  have hord : m + (-(d * σ) + d * τ) = d * τ := by rw [← hσ]; ring
  have hN := comp_mem_sectionClassicalPseudodifferentialOperators hP
    (comp_mem_sectionClassicalPseudodifferentialOperators hS₁ hS₂)
  rw [hord] at hN
  have hσN (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      sectionClassicalPrincipalSymbol (d * τ) (P ∘ₗ S₁ ∘ₗ S₂) x ξ =
        sectionClassicalPrincipalSymbol m P x ξ ∘ₗ
          sectionSymbolRpow V (sectionClassicalPrincipalSymbol d Q) (τ - σ) x ξ := by
    have hcomp := sectionClassicalPrincipalSymbol_comp hP
      (comp_mem_sectionClassicalPseudodifferentialOperators hS₁ hS₂) x ξ
    rwa [hord, sectionClassicalPrincipalSymbol_comp hS₁ hS₂, hσS₁, hσS₂,
      sectionSymbolRpow_comp_sectionSymbolRpow hQσ, neg_add_eq_sub] at hcomp
  have hNe : IsSectionClassicalElliptic (d * τ) (P ∘ₗ S₁ ∘ₗ S₂) := by
    refine isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
    rw [hσN, LinearMap.coe_comp]
    exact (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) ξ hξ).comp
      (sectionSymbolRpow_bijective hQσ _ hξ)
  have hNA (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ∃ (hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 Q hd.le).posPow hA h τ).domain)
        (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          ContMDiffSection.toLp 2 μ v = (𝒜 Q hd.le).negPow hA h σ
            ((𝒜 Q hd.le).posPow hA h τ ⟨_, hu⟩) ∧ (P ∘ₗ S₁ ∘ₗ S₂) u = P v := by
    obtain ⟨hu, hS₂u⟩ := hS₂A u
    exact ⟨hu, S₁ (S₂ u), by rw [hS₂u, hS₁A], rfl⟩
  have hNG := apply_eq_of_toLp_eq_comp_posPow hΦ hQ hQe hQG hd hA h hPG
    (fun g ↦ hQe.commute_negPow_sectionChartSobolevRealization Φ hμG hQ hΦ hQG hA h σ g) hNA
  obtain ⟨T, hT, -, hTF, hTind⟩ := hPe.exists_equivariantIndex_comp_negPow_eq (he' := he')
    (φ := φ) (t' := t') (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) (hm := hm) hP hΦ
    hPG hcE hcF hQ hQe hQG hA h hpos hker hσ
  refine ⟨_, hN, hNe, hNG, hNA, hσN, ?_⟩
  refine (sectionChartSobolevEquivariantIndex_eq_equivariantIndex_of_posPow hΦ hcE hcF hQ hQe
    hQG hd hA h hpos hker hN hNe hNG (mul_comm _ _) hTF fun u ↦ ?_).trans hTind
  exact toLp_eq_of_realization hP hT hNA u

variable (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)

include hQ hQe hQG hpos hker in
/-- **The second normalization is elliptic and equivariant, and keeps the equivariant index.** On a
compact manifold of positive dimension, let `E`, `F` carry smooth Hermitian metrics, let
`P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of order `m ≥ 0`
with `2 m` a positive natural number, and `P'` a formal adjoint of `P`. Let `Q : Γ(E) → Γ(E)` be an
equivariant elliptic operator of order `d > 0` whose realization `A` in `L²(E, μ)` is self-adjoint,
strictly positive and has compact resolvent, and let `τ ≥ 0`. There is a classical
pseudodifferential operator `N` of order `d τ` which is `P (1 + P' P)^{-1/2} A^τ` on smooth
sections: `N u = P v` for the smooth section `v` with `v = (1 + P' P)^{-1/2} A^τ u` in `L²(E, μ)`.
It is elliptic and equivariant, its principal symbol is `U σ_d(Q) ^ τ`, with `U` the polar factor of
`σ_m(P)`, and its equivariant index is that of `P`. -/
theorem exists_sectionChartSobolevEquivariantIndex_comp_negPow_id_add_comp_comp_posPow_eq [NeZero n]
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {l : ℕ}
    (hl : m + m = l + 1) (τ : ℝ≥0) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators (d * τ))
      (hNe : IsSectionClassicalElliptic (d * τ) N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∀ u, ∃ (hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 Q hd.le).posPow hA h τ).domain)
        (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
          ContMDiffSection.toLp 2 μ v = (𝒜 (LinearMap.id + P' ∘ₗ P) (add_nonneg hm hm)).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hE hF
              hP hPP' hl)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm)
              hE hF hP hPP' hl) 2⁻¹ ((𝒜 Q hd.le).posPow hA h τ ⟨_, hu⟩) ∧ N u = P v) ∧
      (∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        sectionClassicalPrincipalSymbol (d * τ) N x ξ =
          sectionSymbolPolarFactor V W (sectionClassicalPrincipalSymbol m P) x ξ ∘ₗ
            sectionSymbolRpow V (sectionClassicalPrincipalSymbol d Q) τ x ξ) ∧
      (indG (mul_nonneg hd.le τ.coe_nonneg)) hN hNe hΦ hNG hcE hcF =
        (indG hm) hP hPe hΦ hPG hcE hcF := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨_, e₀, he₀, c, φ₀, -, hc, hφ₀, -⟩ :=
    exists_sum_cutoffPullback_eq_one_and_source_subset_baseSet (EM := CoordinateSpace n) (M := M)
      V E
  have hQσ := hQe.isPositive_and_injective_of_realization hE hQ hd hA hpos
  obtain ⟨N, hN, hNA, hσN⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_comp_negPow_id_add_comp_comp_posPow hμ
      hψ hρψ he₀ hc hφ₀ hE hF hP hPe hPP' (add_nonneg hm hm) hl hQ
      (fun x ξ ↦ (isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization hμ hE
        hd.le hQ hA.isFormalAdjoint hpos x ξ).isSymmetric)
      (fun x _ hξ _ hv ↦
        hQe.re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization hμ hE hQ
          hA.isFormalAdjoint hpos x hξ hv) hd hA h hpos hker τ
  have hNe : IsSectionClassicalElliptic (d * τ) N := by
    refine isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
    rw [hσN, LinearMap.coe_comp]
    exact (sectionSymbolPolarFactor_bijective hξ
      (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) ξ hξ)).comp
      (sectionSymbolRpow_bijective hQσ _ hξ)
  -- `(1 + P' P)^{-1/2}` commutes with the action on `L²(E, μ)`.
  have hNG := apply_eq_of_toLp_eq_comp_posPow hΦ hQ hQe hQG hd hA h hPG (fun g ↦
    (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP'
      hl).commute_negPow_sectionChartSobolevRealization Φ hμG
        (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ
          hE hF hP hPP' (hl.trans (Nat.cast_succ l).symm)) hΦ
        (Φ.id_add_comp_apply_eq_of_forall_integral_inner_eq Ψ hμG hΦ hPG hPP') _ _ 2⁻¹ g) hNA
  obtain ⟨T, hT, -, hTF, hTind⟩ := hPe.exists_equivariantIndex_comp_negPow_id_add_comp_eq
    (hμ := hμ) (he := he) (ψ := ψ) (t := t) (ρ := ρ) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ)
    (he' := he') (φ := φ) (t' := t') (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ)
    (hm := hm) hP hΦ hPG hcE hcF hE hF hPP' hl
  refine ⟨N, hN, hNe, hNG, hNA, hσN, ?_⟩
  refine (sectionChartSobolevEquivariantIndex_eq_equivariantIndex_of_posPow hΦ hcE hcF hQ hQe
    hQG hd hA h hpos hker hN hNe hNG (mul_comm _ _) hTF fun u ↦ ?_).trans hTind
  exact toLp_eq_of_realization hP hT hNA u

include hQ hQe hQG hd hA h hpos hker hE hF in
/-- **Normal form of an equivariant elliptic operator in every order.** On a compact manifold of
positive dimension, let `E`, `F` carry smooth Hermitian metrics and let `P : Γ(E) → Γ(F)` be an
equivariant elliptic classical pseudodifferential operator of real order `m ≥ 0`. Let
`Q : Γ(E) → Γ(E)` be an equivariant elliptic operator of order `d > 0` whose realization `A` in
`L²(E, μ)` is self-adjoint, strictly positive and has compact resolvent, and whose principal symbol
is a positive scalar `w(x, ξ)` at nonzero covectors, such as `1 + ∇*∇` for an invariant metric
connection `∇`, with `w(x, ξ) = |ξ| ^ 2` and `d = 2`. For every real `r ≥ 0` there is an equivariant
elliptic classical pseudodifferential operator `N` of order `r` with the equivariant index of `P`
and with principal symbol `w ^ (r / d) U` at nonzero covectors, where `U` is the polar factor of
`σ_m(P)`, a unitary. -/
theorem exists_symbol_eq_smul_sectionSymbolPolarFactor_and_sectionChartSobolevEquivariantIndex_eq
    [NeZero n] {w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    (hw : ∀ x ξ, ξ ≠ 0 → 0 < w x ξ)
    (hQw : ∀ x ξ, ξ ≠ 0 →
      sectionClassicalPrincipalSymbol d Q x ξ = ((w x ξ : ℝ) : ℂ) • LinearMap.id) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators r)
      (hNe : IsSectionClassicalElliptic r N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        sectionClassicalPrincipalSymbol r N x ξ = ((w x ξ ^ (r / d) : ℝ) : ℂ) •
          sectionSymbolPolarFactor V W (sectionClassicalPrincipalSymbol m P) x ξ) ∧
      (indG hr) hN hNe hΦ hNG hcE hcF =
        (indG hm) hP hPe hΦ hPG hcE hcF := by
  -- Write `r = d τ`.
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = r / d := ⟨.mk (r / d) (div_nonneg hr hd.le), rfl⟩
  obtain rfl : d * τ = r := by rw [hτ, mul_div_cancel₀ r hd.ne']
  -- First bring `P` to order `1/2`, for which `1 + N₁' N₁` has order `1`.
  obtain ⟨N₁, hN₁, hN₁e, hN₁G, -, hσN₁, hind₁⟩ :=
    hPe.exists_sectionChartSobolevEquivariantIndex_comp_negPow_comp_posPow_eq (he' := he')
      (φ := φ) (t' := t') (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) (hm := hm) hP hPG
      hE hΦ hcE hcF hQ hQe hQG hd hA h hpos hker (σ := .mk (m / d) (div_nonneg hm hd.le))
      (div_mul_cancel₀ m hd.ne') (.mk (1 / (2 * d)) (by positivity))
  obtain ⟨N₁', -, hN₁'⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq hμ hE hF hN₁
  obtain ⟨N, hN, hNe, hNG, -, hσN, hind⟩ :=
    hN₁e.exists_sectionChartSobolevEquivariantIndex_comp_negPow_id_add_comp_comp_posPow_eq
      (he' := he') (φ := φ) (t' := t') (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) hN₁
      hN₁G hE hΦ hcE hcF hQ hQe hQG hd hA h hpos hker hF hN₁' (l := 0) (by
        rw [NNReal.coe_mk]
        field_simp
        norm_num) τ
  refine ⟨N, hN, hNe, hNG, fun x ξ hξ ↦ ?_, hind.trans hind₁⟩
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [← hτ, hσN, sectionSymbolRpow_eq_smul_of_eq_smul τ hξ (hw x ξ hξ).le (hQw x ξ hξ),
    LinearMap.comp_smul, LinearMap.comp_id, sectionSymbolPolarFactor_of_ne_zero hξ,
    sectionSymbolPolarFactor_of_ne_zero hξ, hσN₁,
    sectionSymbolRpow_eq_smul_of_eq_smul _ hξ (hw x ξ hξ).le (hQw x ξ hξ), LinearMap.comp_smul,
    LinearMap.comp_id]
  exact congrArg _ (LinearMap.polarFactor_ofReal_smul (Real.rpow_pos_of_pos (hw x ξ hξ) _) _)

end IsSectionClassicalElliptic

end TauCeti
