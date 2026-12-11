/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev.DifferentialOperator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.NegativePower
import TauCeti.Analysis.Pseudodifferential.Composition.Division

/-!
# From the negative power `A^{-σ}` to `A^{-(σ + 1)}` on a vector bundle

Let `V` be a real vector bundle over a compact manifold `M` modelled on `ℝⁿ`, with a smooth
Riemannian metric `g`, and let `P : Γ(V) → Γ(V)` be a real differential operator of order at most
`2`, such as an operator of Laplace type `1 + ∇*∇`, acting on the sections of the complexification
`ℂ ⊗ V` by complexification. Give the fibres of `ℂ ⊗ V` the Hermitian metric of the
complexification of `g`, let `μ` be a finite measure on `M` with a smooth positive density, and let
`A` be the realization of `P` in `L²(ℂ ⊗ V, μ)` with domain `H²(M; ℂ ⊗ V)`
(`TauCeti.sectionChartSobolevRealization`), self-adjoint, strictly positive and with compact
resolvent. Balakrishnan's formula describes the negative powers `A^{-σ}` for `0 < σ < 1` as chart
quantizations of Seeley's symbols, modulo operators gaining any number of orders (in the namespace
`TauCeti`, `exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`).
This file passes from `A^{-σ}` to `A^{-(σ + 1)} = A^{-1} A^{-σ}` without a new contour integral: it
is the bundle form of
`TauCeti.exists_negPow_add_one_chartSobolevRealization_eq_chartSobolevQuantization_sub`.

**The step.** This needs only that `P` is elliptic of order `2`. Suppose that
`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S` for classical matrix symbols `cᵢ` of order `a ≤ 0` vanishing at the
positions outside closed sets `Kᵢ`, with `S : L²(ℂ ⊗ V, μ) → H^{2 s}(M; ℂ ⊗ V)` for every `s`. Let
`p'ᵢ` be the symbols of `P` in the charts near the supports of cutoffs `ψᵢ` with `ψᵢ = 1` on `Kᵢ`,
with elliptic principal symbols. In each chart, dividing `cᵢ` by `p'ᵢ`
(`TauCeti.ClassicalSymbol.exists_coefficient_ofDifferentialSymbol_sharp_eq_add`) gives classical
symbols `c'ᵢ` of order `a - 2`, vanishing outside the support of `ψᵢ`, with principal symbol
`σ(p'ᵢ)⁻¹ σ(cᵢ)`, such that `p'ᵢ # c'ᵢ = cᵢ + dᵢ` with `dᵢ` of any order. Since
`P ∘ ∑ᵢ θᵢ Op(c'ᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # c'ᵢ) φᵢ`
(`TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevQuantization`), the operator
`T = ∑ᵢ θᵢ Op(c'ᵢ) φᵢ` satisfies `A T = A^{-σ} + R` with `R` mapping `L²(ℂ ⊗ V, μ)` into every
`H^{2 s}(M; ℂ ⊗ V)`. Applying the Green operator `A^{-1}`, which gains two orders
(in the namespace `TauCeti.IsSectionClassicalElliptic`,
`exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow`), gives
`A^{-(σ + 1)} = T - A^{-1} R`, again of the same form (in the namespace `TauCeti`,
`exists_negPow_add_one_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`).

## Main results

* In the namespace `TauCeti`,
  `exists_negPow_add_one_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`: if
  `A^{-σ}` is a chart quantization of classical matrix symbols modulo operators gaining every order,
  so is `A^{-(σ + 1)}`, with the principal symbols divided by those of `P`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers and their symbols).
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory TauCeti
open scoped ContDiff Manifold Topology NNReal Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2}

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr
    b.complexification.equivFunL.symm b.complexification.equivFunL.symm :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

namespace TauCeti

variable {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {κ' : Type*} {k' : γ → κ' → ℕ} {s' : γ → Finset κ'}
  {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
  {b' : γ → κ' → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)}

/-! ### From `A^{-σ}` to `A^{-(σ + 1)}` on a Hermitian bundle -/

section Abstract

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {E : M → Type*} [TopologicalSpace (TotalSpace W E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle W E] [VectorBundle ℝ W E] [VectorBundle ℂ W E]
  [ContMDiffVectorBundle ∞ W E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W E]
  {ν ν' : Type*} [Fintype ν] [Fintype ν'] {e₁ : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ)}
  {t₁ : ν → Trivialization W (π W E)} [∀ i, MemTrivializationAtlas (t₁ i)]
  {ρ₁ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet}
  {b₁ : Module.Basis ν' ℂ W}
  {hφ₁ : ∀ x, ∑ i, (e₁ i).cutoffPullback (he₁ i) (φ₁ i) 1 x = 1}
  {hρ₁φ₁ : ∀ i, ∀ y ∈ tsupport (φ₁ i), ρ₁ i ((e₁ i).symm y) = 1}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, E⟯}

/-- The realization of `Q` in `L²(E, μ)`, with domain `H²(M; E)`. -/
local notation "𝒜₁" => sectionChartSobolevRealization hμ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ he₁ φ₁ t₁
  ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ Q (zero_le_two : (0 : ℝ) ≤ 2)

/-- **From `A^{-σ}` to `A^{-(σ + 1)}`, for operators on the Sobolev scale.** Let `Q : Γ(E) → Γ(E)`
be an elliptic classical pseudodifferential operator of order `2` whose realization `A` in
`L²(E, μ)`, with domain `H²(M; E)`, is self-adjoint, strictly positive and has compact resolvent.
Let `a ≤ 0` and `s ≥ 0`. Suppose that `A^{-σ} = T - S` on `L²(E, μ) = H⁰(M; E)`, for operators
`T : H⁰(M; E) → H^{-a}(M; E)` and `S : L²(E, μ) → H^{2 s}(M; E)`, and that
`T' : H⁰(M; E) → H^{2 - a}(M; E)` satisfies `Q T' = T + D` for an operator
`D : H⁰(M; E) → H^{2 s - a}(M; E)`. Then `A^{-(σ + 1)} = T' - S'` for an operator
`S' : L²(E, μ) → H^{2 s}(M; E)`: apply `A^{-1}`, which gains two orders, to `A T' = A^{-σ} + S + D`.
-/
private theorem exists_negPow_add_one_eq_sub_of_sectionChartSobolevExtension_comp_eq_add
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 2) (hQe : IsSectionClassicalElliptic 2 Q)
    (hA : IsSelfAdjoint 𝒜₁) (h : (𝒜₁).HasCompactResolvent)
    (hpos : ∀ u : (𝒜₁).domain, 0 ≤ RCLike.re (inner ℂ (𝒜₁ u) (u : LpSection ℂ W E 2 μ)))
    (hker : (𝒜₁).ker = ⊥) {a : ℝ} (ha : a ≤ 0) {σ s : ℝ≥0}
    {T : sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ 0 →L[ℂ]
      sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (0 - a)}
    {T' : sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ 0 →L[ℂ]
      sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (0 - (a - 2))}
    {D : sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ 0 →L[ℂ]
      sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (0 - (a - s * 2))}
    {S : LpSection ℂ W E 2 μ →L[ℂ] sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (s * 2)}
    (hS : (𝒜₁).negPow hA h σ =
      sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ (by linarith) ∘L T ∘L
          ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁
            hρ₁φ₁).symm : LpSection ℂ W E 2 μ →L[ℂ] _) -
        sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ (by positivity) ∘L S)
    (hT' : sectionChartSobolevExtension he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ Q (0 - (a - 2))
        (0 - (((2 : ℕ) : ℝ) + (a - 2))) ∘L T' =
      sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (by push_cast; linarith) ∘L T +
        sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (by push_cast; linarith [s.coe_nonneg]) ∘L
          D) :
    ∃ S' : LpSection ℂ W E 2 μ →L[ℂ] sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ (s * 2),
      (𝒜₁).negPow hA h (σ + 1) =
        sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ (by linarith) ∘L T' ∘L
            ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁
              hρ₁φ₁).symm : LpSection ℂ W E 2 μ →L[ℂ] _) -
          sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ (by positivity) ∘L
            S' := by
  set A := 𝒜₁
  set J := ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁
    hρ₁φ₁).symm : LpSection ℂ W E 2 μ →L[ℂ] sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ 0)
  -- `A^{-1}` is an isomorphism `H^{2 s}(M; E) ≃ H^{2 (1 + s)}(M; E)`.
  obtain ⟨L, hL⟩ :=
    hQe.exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow hA h hpos hQ hker 1 s
  have hs1 : (s : ℝ) * 2 ≤ ((1 + s : ℝ≥0) : ℝ) * 2 := by push_cast; linarith
  have hsd : (s : ℝ) * 2 ≤ 0 - (a - s * 2) := by linarith
  refine ⟨sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hs1 ∘L (L : _ →L[ℂ] _) ∘L
    (S + sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hsd ∘L D ∘L J), ?_⟩
  refine ContinuousLinearMap.ext fun f ↦ ?_
  -- `T' f` lies in `H²(M; E)`, and `A (T' f) = T f + D f`.
  have h2 : (2 : ℝ) ≤ 0 - (a - 2) := by linarith
  have hy : sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ zero_le_two
      (sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ h2 (T' (J f))) =
        sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ (by linarith)
          (T' (J f)) := by
    rw [sectionChartSobolevToLpSection_sectionChartSobolevInclusion]
  have hx := hy ▸ sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he₁
    φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ Q zero_le_two
      (sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ h2 (T' (J f)))
  have hAx : A ⟨_, hx⟩ =
      sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ (by linarith) (T (J f)) +
        sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁
          (by linarith [s.coe_nonneg]) (D (J f)) := by
    rw [sectionChartSobolevRealization_apply_sectionChartSobolevInclusion hμ he₁ φ₁ t₁ ρ₁ hρ₁ b₁
      hφ₁ hρ₁φ₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ Q zero_le_two hQ h2
      (q := 0 - (((2 : ℕ) : ℝ) + (a - 2))) (by push_cast; linarith) (by push_cast; linarith) hy]
    have hT'f := DFunLike.congr_fun hT' (J f)
    simp only [ContinuousLinearMap.comp_apply, add_apply] at hT'f
    rw [hT'f, map_add, sectionChartSobolevToLpSection_sectionChartSobolevInclusion,
      sectionChartSobolevToLpSection_sectionChartSobolevInclusion]
  -- `T' f = A^{-1} (A (T' f)) = A^{-1} (A^{-σ} f + S f + D f)`.
  have hT := A.greenOperator_apply_apply_of_ker_eq_bot hA h hker ⟨_, hx⟩
  rw [hAx] at hT
  dsimp only at hT
  have hσ := DFunLike.congr_fun hS f
  simp only [sub_apply, ContinuousLinearMap.comp_apply] at hσ
  rw [eq_sub_iff_add_eq] at hσ
  rw [add_comm σ 1, LinearPMap.negPow_add hpos, LinearPMap.negPow_one hpos]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    mul_apply_eq_comp, add_apply, map_add, hL,
    sectionChartSobolevToLpSection_sectionChartSobolevInclusion]
  rw [← hT, ← hσ, map_add, map_add, LinearPMap.negPow_one hpos]
  abel

end Abstract

section Realization

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
  (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)

-- The Hermitian metric of `ℂ ⊗ V` from `g`, the real structures `NormedSpace.complexToReal` on its
-- fibres and model fibre with the real and smooth vector bundle structures for them, and the
-- continuity of its fibre norm, installed in the statements and proofs below, as for the negative
-- powers `0 < σ < 1` (in the namespace `TauCeti`,
-- `exists_negPow_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub`).
local macro "withComplexifiedMetric " F:term:max V:term:max n:term:max g:term:max " in "
    t:term : term =>
  `(letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] $V x) := ($g).complexificationNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (ℂ ⊗[ℝ] $V x) := ($g).complexificationInnerProductSpace
    letI : ∀ x, Module ℝ (ℂ ⊗[ℝ] $V x) := fun _ ↦ NormedSpace.complexToReal.toModule
    letI : NormedSpace ℝ (Complexification $F) := NormedSpace.complexToReal
    letI : VectorBundle ℝ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) :=
      instVectorBundleRealComplexification $F $V
    letI : ContMDiffVectorBundle ∞ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x)
        𝓘(ℝ, CoordinateSpace $n) :=
      instContMDiffVectorBundleComplexification
    haveI := ($g).continuousFiberNorm_complexification
    $t)

/-- The realization of the complexification of `P` in `L²(ℂ ⊗ V, μ)`, with domain `H²(M; ℂ ⊗ V)`
read through the chart and frame data `e₀`, `φ₀`, `t₀`, `ρ₀` and the complexified basis `b_ℂ`. -/
local notation "𝒜" => sectionChartSobolevRealization hμ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀
  hρ₀φ₀ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀ (ContMDiffSection.complexifyLinearMap P.val)
  (zero_le_two : (0 : ℝ) ≤ 2)

/-- The chart quantization `H⁰(M; ℂ ⊗ V) → H^{-a}(M; ℂ ⊗ V)` of classical matrix symbols `cᵢ` on
`ℂ^ι` of order `a`, through the cutoffs `θᵢ`, `φᵢ` in the charts `eᵢ` and the complexified frames
`tᵢ`, read in `L²(ℂ ⊗ V, μ)`. -/
local notation "𝒬[" c ", " hc ", " ha "]" => sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀
  (Module.Basis.complexification b) hμ hφ₀ hρ₀φ₀ ha ∘L sectionChartSobolevQuantization he₀ φ₀ t₀
  ρ₀ hρ₀ (Module.Basis.complexification b) he₀ φ₀ t₀ ρ₀ hρ₀ (Module.Basis.complexification b) he
  θ φ (fun i ↦ Trivialization.complexification (t i)) ρ
  (Trivialization.subset_baseSet_complexification t hρ)
  (fun i ↦ Trivialization.complexification (t i)) ρ
  (Trivialization.subset_baseSet_complexification t hρ)
  (fun i ↦ Symbol.map Φ (ClassicalSymbol.toSymbol (c i)))
  (fun i ↦ Symbol.HasCompactSpatialSupport.map (hc i) Φ) 0 ∘L
  (ContinuousLinearEquiv.symm (sectionChartSobolevSpaceZeroEquivLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀
    (Module.Basis.complexification b) hμ hφ₀ hρ₀φ₀) :
      LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ] _)

/-- **From `A^{-σ}` to `A^{-(σ + 1)}` on a vector bundle.** Let `P` be a real differential operator
of order at most `2` on the sections of `V` whose complexification is elliptic of order `2`
(Laplace type is not needed here). Read the Sobolev spaces `H^r(M; ℂ ⊗ V)` through chart and frame
data whose cutoffs add up to `1`, with the complexified basis `b_ℂ`, and let the realization `A` of
the complexification of `P` in `L²(ℂ ⊗ V, μ)`, for the Hermitian metric of the complexification of
`g`, be self-adjoint, strictly positive and with compact resolvent. Let `eᵢ` be charts over whose
sources `V` has frames `tᵢ`, `φᵢ`, `ψᵢ`, `θᵢ` cutoffs with `θᵢ = 1` on the support of `ψᵢ`, `ρᵢ`
supported in the base set of `tᵢ` and equal to `1` on `eᵢ⁻¹(supp θᵢ)` and `eᵢ⁻¹(supp φᵢ)`, and
`p'ᵢ` classical symbols of differential operators of order at most `2` on `ℝⁿ` with values in the
matrices on `ℂ^ι`, with elliptic principal symbols, equal near the supports of the `ψᵢ` to the
symbols of `P` read in the charts and the frames along `b`. Suppose that

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`

for classical matrix symbols `cᵢ` of order `a ≤ 0` vanishing at the positions outside closed sets
`Kᵢ` on which `ψᵢ = 1`, with an operator `S : L²(ℂ ⊗ V, μ) → H^{2 s}(M; ℂ ⊗ V)` for each `s ≥ 0`,
the matrices acting on the model fibre through the coordinates along `b_ℂ`. Then there are classical
matrix symbols `c'ᵢ` of order `a - 2`, vanishing outside the supports of the `ψᵢ`, with principal
symbols `σ(p'ᵢ)⁻¹ ∘ σ(cᵢ)`, such that for each `s ≥ 0`

`A^{-(σ + 1)} = ∑ᵢ θᵢ Op(c'ᵢ) φᵢ - S'`

with an operator `S' : L²(ℂ ⊗ V, μ) → H^{2 s}(M; ℂ ⊗ V)`. This is the bundle form of
`TauCeti.exists_negPow_add_one_chartSobolevRealization_eq_chartSobolevQuantization_sub`. -/
theorem exists_negPow_add_one_sectionChartSobolevRealization_eq_sectionChartSobolevQuantization_sub
    (hPe : IsSectionClassicalElliptic 2 (ContMDiffSection.complexifyLinearMap P.val))
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1)
    (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
      differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2
            P).toSymbol.coefficient (x, ξ))
    (hell : ∀ i, (ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i) (b' i) (hb' i)
      (hk' i)).principal.IsElliptic)
    {K : γ → Set (CoordinateSpace n)} (hK : ∀ i, IsClosed (K i))
    (hKψ : ∀ i, ∀ x ∈ K i, ψ i x = 1) {a : ℝ} (ha : a ≤ 0)
    {c : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) a}
    (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport)
    (hcK : ∀ i, ∀ x ∉ K i, ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0) {σ : ℝ≥0} :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥),
    (∀ s : ℝ≥0, ∃ S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
        sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (s * 2),
      (𝒜).negPow hA h σ = 𝒬[c, hc, (by linarith)] -
        sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
          (by positivity) ∘L S) →
    ∃ (c' : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) (a - 2))
      (hc' : ∀ i, (c' i).toSymbol.HasCompactSpatialSupport),
      (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c' i).toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ i x ξ, (c' i).principal.coefficient (x, ξ) =
        ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i) (b' i) (hb' i)
          (hk' i)).principal.coefficient (x, ξ)).inverse ∘L (c i).principal.coefficient (x, ξ)) ∧
      ∀ s : ℝ≥0, ∃ S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
          sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (s * 2),
        (𝒜).negPow hA h (σ + 1) = 𝒬[c', hc', (by linarith)] -
          sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
            (by positivity) ∘L S := by
  intro hA h hpos hker hS
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  -- In each chart, divide `cᵢ` by `p'ᵢ` within the support of `ψᵢ`.
  choose c' hc' hc'ψ hprin hsharp using fun i ↦
    ClassicalSymbol.exists_coefficient_ofDifferentialSymbol_sharp_eq_add (hb' i) (hk' i) (hell i)
      (hK i) (ψ i).contDiff (ψ i).hasCompactSupport (hKψ i) (c i) (hcK i)
      (μ' := a - 2) (by push_cast; ring)
  refine ⟨c', hc', hc'ψ, hprin, fun s ↦ ?_⟩
  -- The smoothing symbols `dᵢ = p'ᵢ # c'ᵢ - cᵢ`, as symbols of order `a - 2 s`.
  choose d hd hcd using fun i ↦ hsharp i (a - s * 2)
  -- On the Sobolev scale, `P ∑ᵢ θᵢ Op(c'ᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # c'ᵢ) φᵢ`, and `p'ᵢ # c'ᵢ = cᵢ + dᵢ`.
  have hPQ := sectionChartSobolevExtension_comp_sectionChartSobolevQuantization b he₀ hρ₀ he ht hρ
    hφ₀ hρ₀φ₀ hθψ hρθ hρφ hb' hk' heq hc' hc'ψ (r := 0) le_rfl
    (q := 0 - (((2 : ℕ) : ℝ) + (a - 2))) (by push_cast; linarith)
  simp only [sectionChartSobolevInclusion_self, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp] at hPQ
  have hca : a ≤ ((2 : ℕ) : ℝ) + (a - 2) := by push_cast; linarith
  have hda : a - s * 2 ≤ ((2 : ℕ) : ℝ) + (a - 2) := by push_cast; linarith [s.coe_nonneg]
  have hT (i : γ) := ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp
    (v := v' i) (hb' i) (hk' i) (hc' i) (ψ i).hasCompactSupport.isCompact (hc'ψ i)
  have hQ := sectionChartSobolevQuantization_sub he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀
    hρ₀ b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
    (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
    (Trivialization.subset_baseSet_complexification t hρ) _ _ (fun i ↦ (hT i).map Φ)
    (fun i ↦ ((hd i).inclusion hda).map Φ) (fun i ↦ by
      rw [← Symbol.map_sub]
      exact ((hT i).sub ((hd i).inclusion hda)).map Φ) 0
  have hsum : (fun i ↦ ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i) (b' i) (hb' i)
      (hk' i)).toSymbol.sharp (c' i).toSymbol (hc' i)).map Φ -
        (Symbol.inclusion hda (d i)).map Φ) =
      fun i ↦ Symbol.inclusion hca ((c i).toSymbol.map Φ) :=
    funext fun i ↦ Symbol.ext (funext fun p ↦ by
      simp [Symbol.coefficient_inclusion, hcd i p])
  simp only [hsum] at hQ
  simp only [Symbol.map_inclusion] at hQ
  rw [← sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀
      b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ _ ρ _ _ ρ _ hca _
      (fun i ↦ (hc i).map Φ),
    ← sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀
      b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ _ ρ _ _ ρ _ hda _
      (fun i ↦ (hd i).map Φ), eq_sub_iff_add_eq] at hQ
  rw [← hQ] at hPQ
  obtain ⟨S, hS⟩ := hS s
  refine withComplexifiedMetric F V n g in ?_
  exact exists_negPow_add_one_eq_sub_of_sectionChartSobolevExtension_comp_eq_add hP hPe hA h hpos
    hker ha hS hPQ

end Realization

end TauCeti
