/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.MeasureTheory.Function.LpSection.Action.ContMDiff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian.Equivariant
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.SmoothSections
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Normalization.EquivariantIndex
import TauCeti.Topology.VectorBundle.IsometricAction.LinearAction

/-!
# Changing the order of an equivariant elliptic operator

Let a compact Lie group `G` act smoothly on a compact manifold `M`, preserving a finite measure `μ`
with a smooth positive density, and smoothly by fibrewise linear isometries on Hermitian bundles
`E` and `F` over `M`. Let `P : Γ(E) → Γ(F)` be an equivariant elliptic classical pseudodifferential
operator of order `m ≥ 0`. This file shows that `P` can be brought to any other order `k ≥ 0` within
the equivariant elliptic operators, without changing its equivariant index and changing its
principal symbol only by a positive factor: there is an equivariant elliptic classical operator
`N : Γ(E) → Γ(F)` of order `k` with

`σ_k(N)(x, ξ) = w(x, ξ) σ_m(P)(x, ξ)`, `w(x, ξ) > 0`, at nonzero covectors, and `ind_G N = ind_G P`.

No invariant metric, connection or auxiliary operator is part of the data. For `k = 1` this is the
reduction to order one of the factors of an external product of elliptic operators.

## The argument

By averaging over `G` there are an invariant measure `μ'` on `M` with a smooth positive density and
an equivariant nonnegative elliptic operator `L` of order `2` on `Γ(E)`, formally self-adjoint for
`μ'`, whose principal symbol is a positive scalar
(`TauCeti.LinearBundleAction.exists_measurePreserving_smul_and_isSectionClassicalElliptic_two`). The
realization `A` of `1 + L` in `L²(E, μ')` is self-adjoint and strictly positive, and has compact
resolvent. When `M` has positive dimension, `N = P A^{-m/2} A^{k/2}` is a classical operator of
order `k` with the equivariant index of `P`, and its principal symbol is that of `P` multiplied by a
power of the symbol of `L`
(`exists_sectionChartSobolevEquivariantIndex_comp_negPow_comp_posPow_eq` in the namespace
`TauCeti.IsSectionClassicalElliptic`). Both indices are taken in the `L²` spaces of `μ'`; they are
those for `μ`, since the equivariant index does not depend on the density
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_hasSmoothPositiveDensity`). In dimension `0`
every operator has every order, there are no nonzero covectors, and `N = P`.

## Main results

* `IsSectionClassicalElliptic.exists_symbol_eq_smul_and_sectionChartSobolevEquivariantIndex_eq`:
  the operator `N` of order `k`, with `σ_k(N) = w σ_m(P)` and `ind_G N = ind_G P`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (the equivariant index, invariant metrics and change of order) and §9 (the
  normalization of the factors of an external product).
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
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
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
  {m k : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}

namespace IsSectionClassicalElliptic

/-- The change of order by powers of `1 + L`, for an equivariant nonnegative elliptic operator `L`
of order `2` on `Γ(E)` which is formally self-adjoint for `μ` and has a positive scalar principal
symbol, on a manifold of positive dimension. -/
private theorem exists_symbol_eq_smul_and_equivariantIndex_eq_of_nonneg [NeZero n]
    (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hL : L ∈ sectionClassicalPseudodifferentialOperators 2) (hLe : IsSectionClassicalElliptic 2 L)
    {w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    (hw : ∀ x ξ, ξ ≠ 0 → 0 < w x ξ)
    (hLw : ∀ x ξ, sectionClassicalPrincipalSymbol 2 L x ξ = (w x ξ : ℂ) • LinearMap.id)
    (hLs : ∀ u v, ∫ x, ⟪L u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, L v x⟫_ℂ ∂μ)
    (hLnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪L u x, u x⟫_ℂ ∂μ))
    (hLG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, L v y = Φ g y (L u (g⁻¹ • y))) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators k)
      (hNe : IsSectionClassicalElliptic k N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol k N x ξ =
        ((w x ξ ^ (k / 2 - m / 2) : ℝ) : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) ∧
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hk Φ Ψ
          hμG hN hNe hΦ hNG hcE hcF =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF := by
  -- The operator `Q = 1 + L`, whose realization is strictly positive.
  have hQ : LinearMap.id + L ∈ sectionClassicalPseudodifferentialOperators 2 :=
    id_add_mem_sectionClassicalPseudodifferentialOperators hL (k := 2) (by norm_num)
  have hQe : IsSectionClassicalElliptic 2 (LinearMap.id + L) := hLe.id_add (k := 1) (by norm_num)
  have hQs := forall_integral_inner_id_add_eq hLs
  have hQG (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) :
      (LinearMap.id + L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) v y =
      Φ g y ((LinearMap.id + L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u (g⁻¹ • y)) := by
    simp only [LinearMap.add_apply, LinearMap.id_apply, ContMDiffSection.coe_add, Pi.add_apply,
      map_add, huv y, hLG g u v huv y]
  have hσQ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      sectionClassicalPrincipalSymbol 2 (LinearMap.id + L) x ξ = (w x ξ : ℂ) • LinearMap.id := by
    rw [add_comm, sectionClassicalPrincipalSymbol_add_of_mem_sub_one
      (sectionClassicalPseudodifferentialOperators_le 1 (by norm_num)
        id_mem_sectionClassicalPseudodifferentialOperators), hLw]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = k / 2 := ⟨.mk (k / 2) (by positivity), rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, (σ : ℝ) = m / 2 := ⟨.mk (m / 2) (by positivity), rfl⟩
  obtain rfl : 2 * (τ : ℝ) = k := by rw [hτ]; ring
  obtain ⟨N, hN, hNe, hNG, -, hσN, hind⟩ :=
    hPe.exists_sectionChartSobolevEquivariantIndex_comp_negPow_comp_posPow_eq (hμ := hμ) (he := he)
      (ψ := ψ) (t := t) (ρ := ρ) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (he' := he') (φ := φ)
      (t' := t') (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) (hm := hm) hP hPG hE hΦ hcE
      hcF hQ hQe hQG two_pos
      (hQe.isSelfAdjoint_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ zero_le_two hE hQ
        hQs)
      (hQe.hasCompactResolvent_sectionChartSobolevRealization _ he ψ t ρ hρ b hψ hρψ hE hQ two_pos
        hQs)
      (fun u ↦ (sq_nonneg _).trans
        (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add zero_le_two hL hLnn u))
      (ker_sectionChartSobolevRealization_id_add zero_le_two hL hLnn) (σ := σ)
      (by rw [hσ]; ring) τ
  refine ⟨N, hN, hNe, hNG, fun x ξ hξ ↦ ?_, hind⟩
  have := VectorBundle.finiteDimensional ℂ V E x
  rw [hσN, sectionSymbolRpow_eq_smul_of_eq_smul _ hξ (hw x ξ hξ).le (hσQ x ξ),
    LinearMap.comp_smul, LinearMap.comp_id, hσ, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LieGroup IG ∞ G] [CompactSpace G] [T2Space G]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]

/-- **An equivariant elliptic operator can be brought to any order `k ≥ 0` without changing its
equivariant index.** Let a compact Lie group `G` act smoothly on a compact manifold `M`, preserving
a finite measure `μ` with a smooth positive density, and smoothly by fibrewise linear isometries on
Hermitian bundles `E` and `F` over `M`, and let the metric of `E` be smooth. Let `P : Γ(E) → Γ(F)`
be an equivariant elliptic classical pseudodifferential operator of real order `m ≥ 0`. For every
real `k ≥ 0` there is an equivariant elliptic classical pseudodifferential operator
`N : Γ(E) → Γ(F)` of order `k` with the equivariant index of `P`, whose principal symbol is that of
`P` multiplied by a positive function `w` of the nonzero covectors. -/
theorem exists_symbol_eq_smul_and_sectionChartSobolevEquivariantIndex_eq
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y))) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators k)
      (hNe : IsSectionClassicalElliptic k N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∃ w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ,
        (∀ x ξ, ξ ≠ 0 → 0 < w x ξ) ∧ ∀ x ξ, ξ ≠ 0 →
          sectionClassicalPrincipalSymbol k N x ξ =
            (w x ξ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) ∧
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hk Φ Ψ
          hμG hN hNe hΦ.exists_contMDiffSection_apply_eq hNG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ.exists_contMDiffSection_apply_eq hPG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- In dimension `0`, take `N = P`: there are no nonzero covectors.
    have : Subsingleton (CoordinateSpace n) := by subst hn; infer_instance
    have hN := mem_sectionClassicalPseudodifferentialOperators_of_dim_eq_zero hn
      (.of_compactSpace P) k
    have hNe : IsSectionClassicalElliptic k P := isSectionClassicalElliptic_iff.2 fun x ↦
      isSectionClassicalEllipticAt_of_subsingleton x
    refine ⟨P, hN, hNe, hPG, ⟨1, fun _ _ _ ↦ one_pos, fun x ξ hξ ↦ ?_⟩, ?_⟩
    · have : Subsingleton (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
        inferInstanceAs (Subsingleton (CoordinateSpace n))
      exact absurd (ContinuousLinearMap.ext fun v ↦ by simp [Subsingleton.elim v 0]) hξ
    · exact sectionChartSobolevEquivariantIndex_eq_of_hasSmoothPositiveDensity hμ he ψ t ρ hρ b hψ
        hρψ he' φ t' χ hχ b' hφ hχφ hk Φ Ψ hμG hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm
        hμG hN hNe hΦ.exists_contMDiffSection_apply_eq hΨ.exists_contMDiffSection_apply_eq hPG _ _
        hP hPe _ _
  have : NeZero n := ⟨hn.ne'⟩
  -- An invariant density `μ'` and an equivariant nonnegative operator `L` of order `2`.
  have hsymm := hΦ.contMDiff_mk_linearIsometryEquiv_symm
  obtain ⟨μ', _, hμ', hμ'G, L, hL, hLe, ⟨w, hw, hLw⟩, hLs, hLnn, hLG⟩ :=
    (Φ.toLinearBundleAction
      hsymm.continuous).exists_measurePreserving_smul_and_isSectionClassicalElliptic_two hE
      (by simpa using hsymm) fun g y u ↦ by simp
  obtain ⟨N, hN, hNe, hNG, hσN, hind⟩ :=
    hPe.exists_symbol_eq_smul_and_equivariantIndex_eq_of_nonneg (hμ := hμ') (he := he) (ψ := ψ)
      (t := t) (ρ := ρ) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) (he' := he') (φ := φ)
      (t' := t') (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ) (hμG := hμ'G)
      hm hk hE hP hΦ.exists_contMDiffSection_apply_eq hPG
      (hΦ.continuous_lpSectionRepresentation_apply hμ'G ENNReal.ofNat_ne_top)
      (hΨ.continuous_lpSectionRepresentation_apply hμ'G ENNReal.ofNat_ne_top)
      (mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators (k := 2) hL)
      hLe hw hLw hLs hLnn (by simpa using hLG)
  refine ⟨N, hN, hNe, hNG, ⟨_, fun x ξ hξ ↦ Real.rpow_pos_of_pos (hw x ξ hξ) _, hσN⟩, ?_⟩
  -- The equivariant indices for `μ` are those for `μ'`.
  refine (sectionChartSobolevEquivariantIndex_eq_of_hasSmoothPositiveDensity hμ he ψ t ρ hρ b hψ
    hρψ he' φ t' χ hχ b' hφ hχφ hk Φ Ψ hμG hμ' he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hk hμ'G
    hN hNe hΦ.exists_contMDiffSection_apply_eq hΨ.exists_contMDiffSection_apply_eq hNG _ _ hN hNe
    _ _).trans (hind.trans ?_)
  exact (sectionChartSobolevEquivariantIndex_eq_of_hasSmoothPositiveDensity hμ he ψ t ρ hρ b hψ
    hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hμ' he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm hμ'G
    hP hPe hΦ.exists_contMDiffSection_apply_eq hΨ.exists_contMDiffSection_apply_eq hPG _ _ hP hPe
    _ _).symm

end IsSectionClassicalElliptic

end TauCeti
