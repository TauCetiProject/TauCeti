/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.SmoothingApproximation

/-!
# Classical approximations of the amplifications `P ⊗ 1` and `1 ⊗ Q`

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by
the product charts (`TauCeti.prodEuclideanChartedSpace`), and let `E₀`, `E₁` be Hermitian bundles
over `M` and `F₀`, `F₁` Hermitian bundles over `N`. A classical pseudodifferential operator
`P : Γ(E₀) → Γ(E₁)` of order `m` is, on compact `M`, a finite sum of chart quantizations
`∑ᵢ Op_{eᵢ}(aᵢ)` plus an operator `S` of order `-∞`
(`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`).
Its amplification `P ⊗ 1`, sending `s ⊠ u` to `P s ⊠ u`, is not a pseudodifferential operator on
`M × N`. This file shows that it is nevertheless a limit in operator norm, from
`H^r(M × N; E₀ ⊠ F₀)` to `H^q(M × N; E₁ ⊠ F₀)` with `0 < r`, `q ≤ 0` and `q ≤ r - m`, of the
classical operators of order `m`

`Q_ε + K = ∑ᵢ ∑ⱼ Op_{eᵢ × e'ⱼ}(c_ε (aᵢ ⊗ 1)) + K`

on `M × N` (`TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt`), for
`m > 0`. Here `e'ⱼ` are charts of `N` carrying a partition of unity, `c_ε (aᵢ ⊗ 1)` is the lift of
`aᵢ ⊗ 1` cut off in a cone of angular size `ε` around the axis of the first factor
(`TauCeti.ClassicalSymbol.conicLift`), and `K` is an operator of order `-∞` on `M × N`. More
precisely, for every `δ > 0` there are `K` and `ε₀ > 0` such that the distance is less than `δ` for
every `0 < ε ≤ ε₀`, every `R ≥ max 1 ε⁻¹` and all cutoffs of the cut-off lift. The same holds for
`1 ⊗ Q` with the lifts of `1 ⊗ bⱼ` cut off around the axis of the second factor
(`TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_lTensor_add_sub_lt`).

These approximants are the entries of the classical approximations `D_ε⁺` of the even-to-odd block
`D⁺ = [[P ⊗ 1, -(1 ⊗ Q†)], [1 ⊗ Q, P† ⊗ 1]]` of `D_P ⊗ 1 + Γ ⊗ D_Q`. Their difference from the
sums of the cut-off lifts has order `-∞`, which is the form in which the principal symbol of such
a block is shown to be positive relative to the uncut external product
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem`).

## The argument

The amplification splits as `(P - S) ⊗ 1 + S ⊗ 1`. The chart terms `(P - S) ⊗ 1` act from `H^r` to
`H^{r - m}`
(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul`)
and lie within `C ε ^ m` of `Q_ε` there
(`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le`), uniformly in the
cutoffs; the inclusion `H^{r - m} ⊆ H^q` does not increase norms. The rest, `T` minus the chart
terms followed by this inclusion, sends `s ⊠ u` to `S s ⊠ u`, and `S` and the identity have order
`0`; since `r > 0`, it is within `δ / 2` of an operator `K` of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul`).
The extension of `Q_ε` to `H^r → H^q` is its extension to `H^r → H^{r - m}` followed by the
inclusion, and `ε₀` is chosen with `C ε₀ ^ m ≤ δ / 2`.

## Main results

* `TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt`: `P ⊗ 1` is a
  norm limit of the classical operators `Q_ε + K`.
* `TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_lTensor_add_sub_lt`: the same for
  `1 ⊗ Q`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

open Bundle Set Function ContinuousLinearMap WithLp
open scoped ContDiff Manifold InnerProductSpace TensorProduct Distributions

namespace TauCeti

/-! ### Two estimates -/

section Estimates

/-- `ε₀ = (δ / (2 (C + 1))) ^ (1 / m)` makes `C ε ^ m ≤ δ / 2` for every `0 < ε ≤ ε₀`. -/
private theorem exists_pos_forall_mul_rpow_le {C δ m : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hm : 0 < m) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → C * ε ^ m ≤ δ / 2 := by
  have hx : 0 < δ / (2 * (C + 1)) := by positivity
  refine ⟨(δ / (2 * (C + 1))) ^ m⁻¹, Real.rpow_pos_of_pos hx _, fun ε hε hεε₀ ↦ ?_⟩
  have hεm : ε ^ m ≤ δ / (2 * (C + 1)) :=
    (Real.rpow_le_rpow hε.le hεε₀ hm.le).trans_eq (Real.rpow_inv_rpow hx.le hm.ne')
  calc C * ε ^ m ≤ (C + 1) * (δ / (2 * (C + 1))) :=
        mul_le_mul (by linarith) hεm (by positivity) (by positivity)
    _ = δ / 2 := by field_simp

/-- If `ι` does not increase norms, then `ι A + C` is within `‖B - A‖ + ‖C - D‖` of `ι B + D`. -/
private theorem norm_comp_add_sub_comp_add_le {X Y Z : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] [SeminormedAddCommGroup Z]
    [NormedSpace ℂ Z] (ι : Y →L[ℂ] Z) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (A B : X →L[ℂ] Y)
    (C D : X →L[ℂ] Z) : ‖ι ∘L A + C - (ι ∘L B + D)‖ ≤ ‖B - A‖ + ‖C - D‖ := by
  have h : ι ∘L A + C - (ι ∘L B + D) = ι ∘L (A - B) + (C - D) := by
    rw [comp_sub]; abel
  rw [h, norm_sub_rev B A]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact opNorm_le_bound _ (norm_nonneg _) fun x ↦ (hι _).trans ((A - B).le_opNorm x)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [T2Space X] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : X → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : X → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ν μ ν' μ' : Type*} [Fintype ν] [Fintype μ] [Fintype ν'] [Fintype μ']
  {e : ν → OpenPartialHomeomorph X (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ X}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ν → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), X; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis μ ℂ V}
  {e' : ν' → OpenPartialHomeomorph X (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ X}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν' → C^∞⟮𝓘(ℝ, CoordinateSpace n), X; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ' ℂ W}

/-- Let `T : H^r(E) → H^q(F)` be `ι Tc + (T - ι Tc)` for the inclusion `ι : H^{r - m} ⊆ H^q`. If
`Tc` is within `a` of the extension of a classical operator `Q` of order `m` to
`H^r → H^{r - m}`, and `T - ι Tc` within less than `b` of that of an operator `K` of order `-∞` to
`H^r → H^q`, then `T` is within less than `a + b` of the extension of `Q + K`. -/
private theorem norm_sectionChartSobolevExtension_add_sub_lt {m r q a c : ℝ}
    {Q K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hK : K ∈ sectionSmoothingPseudodifferentialOperators)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hqr : q ≤ r - m)
    {T : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q}
    {Tc : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (r - m)}
    (hTc : ‖Tc - sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q r (r - m)‖ ≤ a)
    (hTK : ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' K r q -
      (T - sectionChartSobolevInclusion he' φ t' χ hχ b' hqr ∘L Tc)‖ < c) :
    ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (Q + K) r q - T‖ < a + c := by
  -- The extension of `Q` to `H^r → H^q` is that to `H^r → H^{r - m}` followed by the inclusion.
  have hinc := sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem
    (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hQ hψ hρψ
    le_rfl hqr hqr le_rfl
  rw [sectionChartSobolevInclusion_self, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id] at hinc
  have hT : T = sectionChartSobolevInclusion he' φ t' χ hχ b' hqr ∘L Tc +
      (T - sectionChartSobolevInclusion he' φ t' χ hχ b' hqr ∘L Tc) := (add_sub_cancel _ _).symm
  rw [sectionChartSobolevExtension_add_of_mem hQ
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m
      hK) hψ hρψ hqr hqr, hinc, hT]
  exact (norm_comp_add_sub_comp_add_le _
    (norm_sectionChartSobolevInclusion_apply_le he' φ t' χ hχ b' hqr) _ _ _ _).trans_lt
    (add_lt_add_of_le_of_lt hTc hTK)

end Estimates

attribute [local instance] prodEuclideanChartedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {n' : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] [CompactSpace N]
  [SecondCountableTopology N]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle G₀ F₀]
  [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm G₀ F₀]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle G₁ F₁]
  [VectorBundle ℝ G₁ F₁] [VectorBundle ℂ G₁ F₁]
  [ContMDiffVectorBundle ∞ G₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G₀) (π _ (ExternalTensor ℂ E₀ F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G₀)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}

/-- The rest `T - (P - S) ⊗ 1 = S ⊗ 1` of the amplification `T = P ⊗ 1`, for an operator `S` of
order `-∞` on `M`, is a norm limit of operators of order `-∞` on `M × N` from `H^r` to `H^q`. -/
private theorem
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_sub_comp_lt_of_apply_tmul
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G₀) (π _ (ExternalTensor ℂ E₁ F₀))}
    [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G₀)}
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {m r q : ℝ} (hr : 0 < r) (hq : q ≤ 0) (hqr : q ≤ r - m)
    {P S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    (hS : S ∈ sectionSmoothingPseudodifferentialOperators)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q)
      (Tc : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = ((P - S) s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        Tc (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
            ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀, ExternalTensor ℂ E₁ F₀⟯,
          K ∈ sectionSmoothingPseudodifferentialOperators ∧
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ K r q -
              (T - sectionChartSobolevInclusion hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ hqr ∘L Tc)‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T Tc hT hTc δ hδ
  -- `T - (P - S) ⊗ 1` sends `s ⊠ u` to `S s ⊠ u`, so it is approximated as an amplification of
  -- an operator of order `0`.
  refine exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) (A := S) (A₂ := LinearMap.id) hE₀ hF₀
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hS) id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ hr hq _
    (fun σ σ' s u hσ hσ' ↦ ?_) hδ
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    hT σ ((P s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ fun _ ↦ by simp,
    hTc σ (((P - S) s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ fun _ ↦ by simp,
    LinearMap.rangeClosureMap_toRangeClosure, ← map_sub]
  congr 1
  ext p
  simp only [hσ', LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply,
    LinearMap.id_coe, id_eq]
  exact (by rw [← TensorProduct.sub_tmul, sub_sub_cancel] :
    ((P s) p.1 ⊗ₜ[ℂ] u p.2 - ((P s) p.1 - (S s) p.1) ⊗ₜ[ℂ] u p.2 : E₁ p.1 ⊗[ℂ] F₀ p.2) =
      (S s) p.1 ⊗ₜ[ℂ] u p.2)

/-- **`P ⊗ 1` is a norm limit of classical operators on `M × N`.** Let `M` and `N` be compact, with
Hermitian bundles `E₀`, `E₁` over `M` and `F₀` over `N`, the metrics of `E₀` and `F₀` smooth. Let
`P : Γ(E₀) → Γ(E₁)` differ by an operator of order `-∞` from the finite sum `∑ᵢ Op_{eᵢ}(aᵢ)` of
chart quantizations of classical symbols `aᵢ` of order `m > 0`, in charts `eᵢ` of `M` whose sources
lie in the base sets of the frames `t₀ᵢ`, `t₁ᵢ`, and let `θⱼ` be cutoffs in charts `e'ⱼ` of `N`
whose pullbacks add up to `1`, with `θ'ⱼ = 1` on the support of `θⱼ`. Read the sections of
`E₀ ⊠ F₀` and of `E₁ ⊠ F₀` with chart and frame data of `M × N`, those of `E₀ ⊠ F₀` with cutoffs
adding up to `1` and frame cutoffs equal to `1` over them, and let `0 < r`, `q ≤ 0` and
`q ≤ r - m`.

Let `T : H^r(M × N; E₀ ⊠ F₀) → H^q(M × N; E₁ ⊠ F₀)` be a continuous linear map sending every pure
tensor `s ⊠ u` to `P s ⊠ u`, such as the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_apply_tmul`. Then for every
`δ > 0` there are an operator `K` of order `-∞` on `M × N` and `ε₀ > 0` such that for every conic
cutoff `χ`, frequency cutoff `f`, `0 < ε ≤ ε₀` and `R ≥ max 1 ε⁻¹`, the extension `H^r → H^q` of
the classical operator

`∑ᵢ ∑ⱼ Op_{eᵢ × e'ⱼ}(c_ε (aᵢ ⊗ 1)) + K`,

with the product cutoffs `φᵢ ⊠ θⱼ`, `ψᵢ ⊠ θ'ⱼ` and the lifts of `aᵢ ⊗ 1` cut off near the axis of
the first factor, lies within `δ` of `T` in operator norm. -/
theorem exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G₀) (π _ (ExternalTensor ℂ E₁ F₀))}
    [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G₀)}
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {m r q : ℝ} (hm : 0 < m) (hr : 0 < r) (hq : q ≤ 0) (hqr : q ≤ r - m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (ht₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (ht₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    (hPa : P - ∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (ht₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (ht₀ i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G₀ (π G₀ F₀)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
            ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀, ExternalTensor ℂ E₁ F₀⟯,
          K ∈ sectionSmoothingPseudodifferentialOperators ∧ ∃ ε₀ > 0,
          ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
            (hε : 0 < ε) (hR₁ : 1 ≤ R), ε ≤ ε₀ → ε⁻¹ ≤ R →
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (∑ i, ∑ j,
              ((e i).prodEuclidean (e' j)).sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
                ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
                ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
                ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
                ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (ht₁ i)
                    (hτ j)))
                ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (ht₀ i)
                    (hτ j)))
                (((a i).rTensor G₀).conicLift ((fstL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) + K) r q -
              T‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  intro T hT δ hδ
  -- The chart terms `(P - S) ⊗ 1`, from `H^r` to `H^{r - m}`, and their distance `C ε ^ m` to the
  -- classical operators `Q_ε`.
  refine (exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) (F := F₀) hm.le he ht₀ ht₁ φ ψ a
      hψ₀ hρψ₀ (r := r) (q := r - m) le_rfl).elim fun Tc hTc ↦ ?_
  refine (exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm.le he ht₀ ht₁ φ ψ a he' hτ hθ hθθ' hψ₀ hρψ₀
    r).elim fun C hC ↦ ?_
  -- The rest `T - (P - S) ⊗ 1 = S ⊗ 1` is within `δ / 2` of an operator `K` of order `-∞`.
  refine (exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_sub_comp_lt_of_apply_tmul
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hE₀ hF₀ hr hq hqr hPa hψ₀ hρψ₀ T Tc
    (fun σ σ' s u hσ hσ' ↦ hT σ σ' s u hσ hσ') (fun σ σ' s u hσ hσ' ↦ hTc σ σ' s u hσ
      fun p ↦ by rw [hσ', sub_sub_cancel]) (half_pos hδ)).elim fun K hK ↦ ?_
  refine (exists_pos_forall_mul_rpow_le hC.1 hδ hm).elim fun ε₀ hε₀ ↦ ?_
  refine ⟨K, hK.1, ε₀, hε₀.1, fun χ f ε R hε hR₁ hεε₀ hR ↦ ?_⟩
  refine (norm_sectionChartSobolevExtension_add_sub_lt ?_ hK.1 hψ₀ hρψ₀ hqr
    ((hC.2 χ f hε hR₁ hR Tc fun s u σ σ' hσ hσ' ↦ hTc σ σ' s u hσ hσ').trans
      (hε₀.2 ε hε hεε₀)) hK.2).trans_eq (add_halves δ)
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      ..

/-- The rest `T - 1 ⊗ (P - S) = 1 ⊗ S` of the amplification `T = 1 ⊗ P`, for an operator `S` of
order `-∞` on `N`, is a norm limit of operators of order `-∞` on `M × N` from `H^r` to `H^q`. -/
private theorem
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_sub_comp_lt_of_tmul_apply
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₀ G₁) (π _ (ExternalTensor ℂ E₀ F₁))}
    [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₀ G₁)}
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {m r q : ℝ} (hr : 0 < r) (hq : q ≤ 0) (hqr : q ≤ r - m)
    {P S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    (hS : S ∈ sectionSmoothingPseudodifferentialOperators)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q)
      (Tc : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] P u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (P - S) u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        Tc (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
            ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁, ExternalTensor ℂ E₀ F₁⟯,
          K ∈ sectionSmoothingPseudodifferentialOperators ∧
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ K r q -
              (T - sectionChartSobolevInclusion hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ hqr ∘L Tc)‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T Tc hT hTc δ hδ
  -- `T - 1 ⊗ (P - S)` sends `s ⊠ u` to `s ⊠ S u`, so it is approximated as an amplification of
  -- an operator of order `0`.
  refine exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) (A := LinearMap.id) (A₂ := S) hE₀ hF₀
    id_mem_sectionClassicalPseudodifferentialOperators
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hS) hψ₀ hρψ₀ hr hq _
    (fun σ σ' s u hσ hσ' ↦ ?_) hδ
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    hT σ (s.externalTensorComplex (P u)).prodEuclideanChartedSpace s u hσ fun _ ↦ by simp,
    hTc σ (s.externalTensorComplex ((P - S) u)).prodEuclideanChartedSpace s u hσ fun _ ↦ by simp,
    LinearMap.rangeClosureMap_toRangeClosure, ← map_sub]
  congr 1
  ext p
  simp only [hσ', LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply,
    LinearMap.id_coe, id_eq]
  exact (by rw [← TensorProduct.tmul_sub, sub_sub_cancel] :
    (s p.1 ⊗ₜ[ℂ] (P u) p.2 - s p.1 ⊗ₜ[ℂ] ((P u) p.2 - (S u) p.2) : E₀ p.1 ⊗[ℂ] F₁ p.2) =
      s p.1 ⊗ₜ[ℂ] (S u) p.2)

/-- **`1 ⊗ Q` is a norm limit of classical operators on `M × N`.** Let `M` and `N` be compact, with
a Hermitian bundle `E₀` over `M` and Hermitian bundles `F₀`, `F₁` over `N`, the metrics of `E₀` and
`F₀` smooth. Let `Q : Γ(F₀) → Γ(F₁)` differ by an operator of order `-∞` from the finite sum
`∑ᵢ Op_{e'ᵢ}(bᵢ)` of chart quantizations of classical symbols `bᵢ` of order `m > 0`, in charts
`e'ᵢ` of `N` whose sources lie in the base sets of the frames `τ₀ᵢ`, `τ₁ᵢ`, and let `θⱼ` be cutoffs
in charts `eⱼ` of `M` whose pullbacks add up to `1`, with `θ'ⱼ = 1` on the support of `θⱼ`. Read
the sections of `E₀ ⊠ F₀` and of `E₀ ⊠ F₁` with chart and frame data of `M × N`, those of
`E₀ ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them, and let `0 < r`,
`q ≤ 0` and `q ≤ r - m`.

Let `T : H^r(M × N; E₀ ⊠ F₀) → H^q(M × N; E₀ ⊠ F₁)` be a continuous linear map sending every pure
tensor `s ⊠ u` to `s ⊠ Q u`, such as the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_apply`. Then for every
`δ > 0` there are an operator `K` of order `-∞` on `M × N` and `ε₀ > 0` such that for every conic
cutoff `χ`, frequency cutoff `f`, `0 < ε ≤ ε₀` and `R ≥ max 1 ε⁻¹`, the extension `H^r → H^q` of
the classical operator

`∑ᵢ ∑ⱼ Op_{eⱼ × e'ᵢ}(c_ε (1 ⊗ bᵢ)) + K`,

with the product cutoffs `θⱼ ⊠ φᵢ`, `θ'ⱼ ⊠ ψᵢ` and the lifts of `1 ⊗ bᵢ` cut off near the axis of
the second factor, lies within `δ` of `T` in operator norm. -/
theorem exists_norm_sectionChartSobolevExtension_conicLift_lTensor_add_sub_lt
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₀ G₁) (π _ (ExternalTensor ℂ E₀ F₁))}
    [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₀ G₁)}
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {m r q : ℝ} (hm : 0 < m) (hr : 0 < r) (hq : q ≤ 0) (hqr : q ≤ r - m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    (hQb : Q - ∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i) (φ i) (ψ i)
      (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
      (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V₀ (π V₀ E₀)} [∀ j, MemTrivializationAtlas (t j)]
    (ht : ∀ j, (e j).source ⊆ (t j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
            ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁, ExternalTensor ℂ E₀ F₁⟯,
          K ∈ sectionSmoothingPseudodifferentialOperators ∧ ∃ ε₀ > 0,
          ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
            (hε : 0 < ε) (hR₁ : 1 ≤ R), ε ≤ ε₀ → ε⁻¹ ≤ R →
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (∑ i, ∑ j,
              ((e j).prodEuclidean (e' i)).sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
                ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
                ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
                ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
                ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (ht j)
                    (hτ₁ i)))
                ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (ht j)
                    (hτ₀ i)))
                (((b i).lTensor V₀).conicLift ((sndL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) + K) r q -
              T‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  intro T hT δ hδ
  -- The chart terms `1 ⊗ (Q - S)`, from `H^r` to `H^{r - m}`, and their distance `C ε ^ m` to the
  -- classical operators `Q_ε`.
  refine (exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) (E := E₀) hm.le he' hτ₀ hτ₁ φ ψ b
      hψ₀ hρψ₀ (r := r) (q := r - m) le_rfl).elim fun Tc hTc ↦ ?_
  refine (exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm.le he' hτ₀ hτ₁ φ ψ b he ht hθ hθθ' hψ₀ hρψ₀
    r).elim fun C hC ↦ ?_
  -- The rest `T - 1 ⊗ (Q - S) = 1 ⊗ S` is within `δ / 2` of an operator `K` of order `-∞`.
  refine (exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_sub_comp_lt_of_tmul_apply
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hE₀ hF₀ hr hq hqr hQb hψ₀ hρψ₀ T Tc
    (fun σ σ' s u hσ hσ' ↦ hT σ σ' s u hσ hσ') (fun σ σ' s u hσ hσ' ↦ hTc σ σ' s u hσ
      fun p ↦ by rw [hσ', sub_sub_cancel]) (half_pos hδ)).elim fun K hK ↦ ?_
  refine (exists_pos_forall_mul_rpow_le hC.1 hδ hm).elim fun ε₀ hε₀ ↦ ?_
  refine ⟨K, hK.1, ε₀, hε₀.1, fun χ f ε R hε hR₁ hεε₀ hR ↦ ?_⟩
  refine (norm_sectionChartSobolevExtension_add_sub_lt ?_ hK.1 hψ₀ hρψ₀ hqr
    ((hC.2 χ f hε hR₁ hR Tc fun s u σ σ' hσ hσ' ↦ hTc σ σ' s u hσ hσ').trans
      (hε₀.2 ε hε hεε₀)) hK.2).trans_eq (add_halves δ)
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      ..

end TauCeti
