/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.ConnectionLaplacian
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Normalization.EquivariantIndex

/-!
# Reducing equivariant elliptic operators to order one by a connection Laplacian

Let `M` be a closed Riemannian manifold of positive dimension, and `E`, `F` smooth complex vector
bundles over `M` with smooth Hermitian metrics. Let a topological group `G` act on `M` by smooth
isometries and on `E` and `F` by fibrewise linear isometries, with strongly continuous
representations on `L²(E, dV)` and `L²(F, dV)`, and let `∇` be a `G`-invariant complex-linear metric
connection on `E`.

Every equivariant elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of real order
`m ≥ 0` can be replaced by one of any other order `r ≥ 0` with the same equivariant index and with
principal symbol `|ξ| ^ r U(x, ξ)`, where `U` is the polar factor of `σ_m(P)`, a unitary at nonzero
covectors. The powers of the positive connection Laplacian `1 + ∇*∇`, whose principal symbol is
`|ξ| ^ 2`, change the order. For `r = 1` the new operator `N` satisfies

`σ₁(N)† σ₁(N) = |ξ| ^ 2`, `σ₁(N) σ₁(N)† = |ξ| ^ 2`.

This is the form in which Atiyah and Singer put the two factors of an external product of elliptic
operators: the square of the external product symbol of two such factors is `|ξ| ^ 2 + |η| ^ 2`.

## Main results

In the namespace `CovariantDerivative`:

* `exists_symbol_eq_smul_sectionSymbolPolarFactor_and_sectionChartSobolevEquivariantIndex_eq`:
  the operator of order `r`, with principal symbol `|ξ| ^ r U`.
* `exists_sectionSymbolAdjoint_comp_eq_norm_sq_smul_and_sectionChartSobolevEquivariantIndex_eq`:
  the operator of order one, with `σ₁(N)† σ₁(N) = σ₁(N) σ₁(N)† = |ξ| ^ 2`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the normalization of the factors of an external product).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions

namespace CovariantDerivative

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E)
  [ContMDiffCovariantDerivative cov ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
  (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    cov.IsMetricCompatible)

local instance instIsContinuousRiemannianBundleTangentSpaceNormalization :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceNormalization :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
  [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
  (hG : ∀ (g : G) (x : M) (u w : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    ⟪mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x u,
      mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x w⟫_ℝ = ⟪u, w⟫_ℝ)
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hinv : ∀ (g : G) (σ : Π x : M, E x),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      (fun x ↦ TotalSpace.mk' V x (σ x)) → ∀ y,
      cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
        ((Φ g y).toContinuousLinearMap.restrictScalars ℝ : E (g⁻¹ • y) →L[ℝ] E y) ∘L
          cov σ (g⁻¹ • y) ∘L
            mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (fun z : M ↦ g⁻¹ • z) y)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  (hm : 0 ≤ m) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : IsSectionClassicalElliptic m P)
  (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
  (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation
    (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) 2 g f)
  (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation
    (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) 2 g f)

/-- The equivariant index of an equivariant elliptic operator `Γ(E) → Γ(F)` of order at least `0`,
as a function of the proofs that it is classical, elliptic and equivariant and that the
representations are strongly continuous. -/
local notation "indG" hm:max => sectionChartSobolevEquivariantIndex
  hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
    (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k))

include cov hJ hE hF hcov hinv in
/-- **Every equivariant elliptic operator has a normal form in every order.** On a closed Riemannian
manifold of positive dimension, let a group `G` act by isometries, and on Hermitian bundles `E` and
`F` by fibrewise linear isometries, and let `∇` be an invariant complex-linear metric connection on
`E`. Let `P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential operator of real
order `m ≥ 0`. For every real `r ≥ 0` there is an equivariant elliptic classical pseudodifferential
operator `N` of order `r` with the equivariant index of `P` and with principal symbol `|ξ| ^ r U` at
nonzero covectors, where `U` is the polar factor of `σ_m(P)`. -/
theorem exists_symbol_eq_smul_sectionSymbolPolarFactor_and_sectionChartSobolevEquivariantIndex_eq
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators r)
      (hNe : IsSectionClassicalElliptic r N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        sectionClassicalPrincipalSymbol r N x ξ = ((‖ξ‖ ^ r : ℝ) : ℂ) •
          sectionSymbolPolarFactor V W (sectionClassicalPrincipalSymbol m P) x ξ) ∧
      (indG hr) hN hNe hΦ hNG hcE hcF = (indG hm) hP hPe hΦ hPG hcE hcF := by
  set covT := leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M
  obtain ⟨N, hN, hNe, hNG, hσN, hind⟩ :=
    hPe.exists_symbol_eq_smul_sectionSymbolPolarFactor_and_sectionChartSobolevEquivariantIndex_eq
      (he' := he') (φ := φ) (t' := t') (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ)
      (hm := hm) hP hPG hE hΦ hcE hcF
      (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators covT
        hJ)
      (cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian covT hJ)
      (cov.id_add_complexSmoothRoughLaplacian_smul_section_of_inner hJ Φ hG hinv) two_pos
      (cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
        hcov he ψ t ρ hρ b hψ hρψ)
      (cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ
        hE hcov he ψ t ρ hρ b hψ hρψ)
      (fun f ↦ (sq_nonneg _).trans
        (cov.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
          hJ hE hcov he ψ t ρ hρ b hψ hρψ f))
      (cov.ker_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian_eq_bot hJ hE hcov
        he ψ t ρ hρ b hψ hρψ) hF (w := fun _ ξ ↦ ‖ξ‖ ^ 2)
      (fun x ξ hξ ↦ pow_pos ((norm_pos_iff
        (E := TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)).2 hξ) 2)
      (fun x ξ _ ↦ cov.sectionClassicalPrincipalSymbol_id_add_complexSmoothRoughLaplacian covT hJ
        x ξ) hr
  refine ⟨N, hN, hNe, hNG, fun x ξ hξ ↦ ?_, hind⟩
  -- `(‖ξ‖ ^ 2) ^ (r / 2) = ‖ξ‖ ^ r`.
  rw [hσN x ξ hξ, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat,
    mul_div_cancel₀ r two_ne_zero]

include cov hJ hE hF hcov hinv in
/-- **Reduction to order one.** Under the hypotheses of
`CovariantDerivative.exists_symbol_eq_smul_sectionSymbolPolarFactor_and_sectionChartSobolevEquivariantIndex_eq`
there is an equivariant elliptic classical pseudodifferential operator `N : Γ(E) → Γ(F)` of order
`1` with the equivariant index of `P`, normalized so that `σ₁(N)† σ₁(N) = |ξ| ^ 2` and
`σ₁(N) σ₁(N)† = |ξ| ^ 2` at every covector `ξ`. -/
theorem
    exists_sectionSymbolAdjoint_comp_eq_norm_sq_smul_and_sectionChartSobolevEquivariantIndex_eq :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators 1)
      (hNe : IsSectionClassicalElliptic 1 N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol 1 N) x ξ ∘ₗ
            sectionClassicalPrincipalSymbol 1 N x ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) • LinearMap.id ∧
          sectionClassicalPrincipalSymbol 1 N x ξ ∘ₗ
              sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol 1 N) x ξ =
            ((‖ξ‖ ^ 2 : ℝ) : ℂ) • LinearMap.id) ∧
      (indG zero_le_one) hN hNe hΦ hNG hcE hcF = (indG hm) hP hPe hΦ hPG hcE hcF := by
  obtain ⟨N, hN, hNe, hNG, hσN, hind⟩ :=
    cov.exists_symbol_eq_smul_sectionSymbolPolarFactor_and_sectionChartSobolevEquivariantIndex_eq
      hJ hE hF hcov he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ Φ Ψ hG hΦ hinv hm hP hPe hPG hcE
      hcF zero_le_one
  refine ⟨N, hN, hNe, hNG, fun x ξ ↦ ?_, hind⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector, ContinuousLinearMap.opNorm_zero]
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  have hPx := isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) ξ hξ
  have hσ := hσN x ξ hξ
  have hnorm : ‖((‖ξ‖ ^ (1 : ℝ) : ℝ) : ℂ)‖ = ‖ξ‖ := by
    rw [Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ξ)]
  rw [sectionSymbolAdjoint_eq, hσ,
    adjoint_smul_sectionSymbolPolarFactor_comp_smul_sectionSymbolPolarFactor hξ hPx.1,
    smul_sectionSymbolPolarFactor_comp_adjoint_smul_sectionSymbolPolarFactor hξ hPx.2, hnorm]
  exact ⟨rfl, rfl⟩

end CovariantDerivative
