/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PositivePower
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Section
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The principal symbol of the positive powers of an operator of Laplace type on a bundle

Let `V` be a real vector bundle over a compact manifold `M` modelled on `ℝⁿ`, with a smooth
Riemannian metric `g`, and let `P : Γ(V) → Γ(V)` be a real differential operator of order at most
`2` whose geometric principal symbol is a negative scalar at every nonzero covector,
`σ(P)(ξ) = r(x, ξ) • id` with `r < 0`, such as an operator of Laplace type `1 + ∇*∇`, where
`r = -‖ξ‖²`. Give the fibres of `ℂ ⊗ V` the Hermitian metric of the complexification of `g`, let
`μ` be a finite measure on `M` with a smooth positive density, and let `A` be the realization of
the complexification of `P` in `L²(ℂ ⊗ V, μ)` with domain `H²(M; ℂ ⊗ V)`
(`TauCeti.sectionChartSobolevRealization`), assumed self-adjoint, strictly positive and with compact
resolvent. Its principal symbol in the angular-frequency convention is `-r(x, ξ) • id`, a positive
scalar (`TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap`).

This file shows that for every `σ ≥ 0` the positive power `A^σ` is, on smooth sections, a
classical pseudodifferential operator `Q` of order `2 σ` whose principal symbol is the `σ`-th power
of that of `A`,

`σ_{2σ}(Q)(x, ξ) = (-r(x, ξ)) ^ σ • id`,

modulo remainders `S` that map `L²(ℂ ⊗ V, μ)` into every Sobolev space `H^s(M; ℂ ⊗ V)`:
`A^σ u = Q u - S u` for every smooth section `u`
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_rpow_and_posPow_eq_sub`). For an operator of
Laplace type with constant `c`, `σ(P)(ξ) = -c ‖ξ‖² • id`, the principal symbol of `Q` is
`c ^ σ ‖ξ‖ ^ (2 σ) • id` (in the namespace `TauCeti`,
`IsSectionLaplaceType.exists_sectionClassicalPrincipalSymbol_eq_and_posPow_eq_sub`); for
`L = 1 + ∇*∇`, of Laplace type with constant `1`, the power `L^{s/2}` is thus `‖ξ‖ ^ s • id` at
the level of principal symbols. A remainder of this kind is the difference between two classical
operators of order `2 σ` only when it has order `-∞` (in the namespace `TauCeti`,
`mem_sectionSmoothingPseudodifferentialOperators_of_mem_of_forall_norm_sectionChartReading_le`),
so every classical operator which is `A^σ` on smooth sections has the principal symbol of `Q`.
This is the bundle form of the description of the scalar powers behind
`TauCeti.classicalPrincipalSymbol_eq_rpow_of_posPow_chartSobolevRealization`.

## The argument

Seeley's construction describes `A^σ` on `H^{2 σ}(M; ℂ ⊗ V)` as `Op_χ(d) - S`, where
`Op_χ(d) = ∑ᵢ θᵢ Op(dᵢ) φᵢ` is the chart quantization of classical matrix symbols `dᵢ` of order
`2 σ` with principal symbols `ψᵢ(x) qᵢ(x, ξ) ^ σ • id`, `qᵢ` being the principal symbol of the
complexification of `P` read in the chart `eᵢ`, and `S` maps `L²(ℂ ⊗ V, μ)` into every
`H^{2 s}(M; ℂ ⊗ V)` (in the namespace `TauCeti`,
`exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`). On smooth
sections `Op_χ(d)` is the sum `Q` of the chart quantizations
(`OpenPartialHomeomorph.sectionChartQuantization`) of the `dᵢ`, a classical operator of order
`2 σ`. Read back through the charts and frames
(`OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization`), the chart
principal symbols add up to `∑ᵢ φᵢ(eᵢ x) (-r(x, ξ)) ^ σ • id = (-r(x, ξ)) ^ σ • id`: in each chart,
`qᵢ(eᵢ x, η) = -r(x, ξ)` at the frequency `η` dual to `ξ ∘ (deᵢ)⁻¹`, because the summands of order
`2` of the chart symbol of `P` give its principal symbol (in the namespace
`TauCeti.ClassicalSymbol`,
`coefficient_principal_ofDifferentialOperatorMatrix_sectionChartCompression`).

## Main results

* `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_rpow_and_posPow_eq_sub`: `A^σ` is a classical
  operator of order `2 σ` with principal symbol `(-r) ^ σ • id`, modulo remainders mapping `L²`
  into every Sobolev space.
* `IsSectionLaplaceType.exists_sectionClassicalPrincipalSymbol_eq_and_posPow_eq_sub` in the
  namespace `TauCeti`: for an operator of Laplace type with constant `c`, the principal symbol is
  `c ^ σ ‖ξ‖ ^ (2 σ) • id`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator and their principal symbols).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory OpenPartialHomeomorph Set
open scoped ContDiff Manifold NNReal Distributions InnerProductSpace TensorProduct Topology

namespace TauCeti

/-! ### Operators of Laplace type on vector bundles -/

section LaplaceType

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr
    b.complexification.equivFunL.symm b.complexification.equivFunL.symm :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

variable {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
  (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)

-- The Hermitian metric of `ℂ ⊗ V` from `g`, the real structures `NormedSpace.complexToReal` on its
-- fibres and model fibre with the real and smooth vector bundle structures for them, and the
-- continuity of its fibre norm, installed in the statements and proofs below, as in
-- `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.PositivePower`.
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

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)] [Fintype γ] in
/-- **Seeley's chart scalar is the principal symbol of `-P`.** Let `q` be the scalar symbol of the
summands of order `2` of a matrix differential symbol that agrees, near the support of `ψ`, with
the classical symbol of the matrix of compressions of `P` in the chart `e` and the frame `t` along
`b`, by a cutoff `θ` equal to `1` on the support of `ψ`, as in Seeley's construction. At a point
`e x` of the support of `ψ`, and a nonzero covector `ξ ∈ T*ₓM` at which the geometric principal
symbol of `P` is `r • id`, `q (e x, η) = -r` at the frequency `η` dual to `ξ ∘ (de_x)⁻¹`, provided
the model fibre is nonzero. -/
private theorem apply_eq_neg_of_sectionPrincipalSymbol_eq_smul [DecidableEq ι] [Nonempty ι]
    {i : γ} {θ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {κ' : Type*} {k : κ' → ℕ} {s : Finset κ'} {v : ∀ α, Fin (k α) → CoordinateSpace n}
    {c : κ' → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)} (hc : ∀ α ∈ s, ContDiff ℝ ∞ (c α))
    (hk : ∀ α ∈ s, k α ≤ 2) {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ y η, differentialSymbol {α ∈ s | k α = 2} v c (y, η) =
      (q (y, η) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ))
    (heq : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ η, differentialSymbol s v c (y, η) =
      (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
        (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
          θ θ (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P).toSymbol.coefficient (y, η))
    {x : M} (hx : x ∈ (e i).source) (hψx : e i x ∈ tsupport ψ)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {r : ℝ}
    (hr : sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint P ξ =
      r • LinearMap.id) :
    q (e i x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)) = -r := by
  classical
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)
  have hη : η ≠ 0 := toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hx hξ
  have hηξ := innerSL_toDual_symm_comp_inverse_mvfderiv
    (IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hx ξ
  -- The summands of order `2` of the two differential symbols agree at `e x`, and those of the
  -- matrix of compressions give its principal symbol.
  have h := differentialSymbol_filter_eq_of_forall_eq hc hk
    (fun α _ ↦ ClassicalSymbol.contDiff_coordinateCoeffMatrix _ α)
    (fun α hα ↦ (ClassicalSymbol.mem_coordinateIndices (α := α)).1 hα) (x := e i x)
    (fun η' ↦ by rw [heq.self_of_nhdsSet _ hψx η',
      ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol]) hη
  rw [hq, ← ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix_eq_differentialSymbol
    _ hη] at h
  -- Read the diagonal entry at an index `l`.
  obtain ⟨l⟩ := ‹Nonempty ι›
  have h1 := congrArg (fun L : (ι → ℂ) →L[ℂ] (ι → ℂ) ↦ L (Pi.single l 1) l) h
  simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  rw [ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix_sectionChartCompression
    (he i) θ θ (t i) (ht i) (t i) (ht i) P (fun j ↦ LinearMap.toContinuousLinearMap (b.coord j)) ⇑b
    ((e i).map_source hx) hη] at h1
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent spaces of `ℝⁿ` with
  -- `ℝⁿ`, which is the identity.
  have hmv : (innerSL ℝ η).comp
      (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (e i) x) =
      (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x) := by
    ext w
    exact congrArg (innerSL ℝ η) (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ x w).symm
  rw [(e i).left_inv hx, hmv, hηξ, hθψ _ hψx, hr] at h1
  have hxt : x ∈ (t i).baseSet := ht i hx
  rw [Finset.sum_eq_single l (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)] at h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    (t i).continuousLinearMapAt_symmL hxt, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, one_mul, Pi.single_eq_same, Complex.I_sq] at h1
  rw [neg_one_mul] at h1
  exact_mod_cast h1

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
include ht in
/-- **The principal symbol of Seeley's chart quantization.** Let the classical matrix symbols `cᵢ`
of order `m` have principal symbols `ψᵢ(x) qᵢ(x, ξ) ^ a • id` at nonzero frequencies, where `qᵢ` is
Seeley's chart scalar of `P` as in `apply_eq_neg_of_sectionPrincipalSymbol_eq_smul`. Then at a
nonzero covector `ξ ∈ T*ₓM` at which the geometric principal symbol of `P` is `r • id`, the chart
quantization `∑ᵢ θᵢ Op(cᵢ) φᵢ` on the sections of `ℂ ⊗ V` has principal symbol `(-r) ^ a • id`,
provided the model fibre is nonzero. -/
private theorem sectionClassicalPrincipalSymbol_sum_sectionChartQuantization [DecidableEq ι]
    [Nonempty ι] {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hθt : ∀ i, (e i).symm '' tsupport (θ i) ⊆ ((t i).complexification).baseSet)
    (hφt : ∀ i, (e i).symm '' tsupport (φ i) ⊆ ((t i).complexification).baseSet)
    {k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ} {s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)}
    {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)}
    (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    {q : γ → CoordinateSpace n × CoordinateSpace n → ℝ}
    (hpq : ∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
      (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ))
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
        (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
          (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2
          P).toSymbol.coefficient (x, ξ))
    {m a : ℝ} {c : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) m}
    (hprin : ∀ i x ξ, ξ ≠ 0 → (c i).principal.coefficient (x, ξ) =
      (ψ i x * q i (x, ξ) ^ a) • ContinuousLinearMap.id ℂ (ι → ℂ))
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {r : ℝ}
    (hr : sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint P ξ =
      r • LinearMap.id) :
    withComplexifiedMetric F V n g in
    sectionClassicalPrincipalSymbol m (∑ i, (e i).sectionChartQuantization (he i)
        (t i).complexification (t i).complexification (θ i) (φ i) (hθt i) (hφt i) ((c i).map Φ))
        x ξ = (((-r) ^ a : ℝ) : ℂ) • LinearMap.id := by
  refine withComplexifiedMetric F V n g in ?_
  -- The `i`-th chart contributes `φᵢ(eᵢ x) (-r) ^ a`, and the `φᵢ` add up to `1`.
  have hterm (i : γ) (u : ℂ ⊗[ℝ] V x) : sectionClassicalPrincipalSymbol m
      ((e i).sectionChartQuantization (he i) (t i).complexification (t i).complexification (θ i)
        (φ i) (hθt i) (hφt i) ((c i).map Φ)) x ξ u =
      (((e i).cutoffPullback (he i) (φ i) 1 x * (-r) ^ a : ℝ) : ℂ) • u := by
    by_cases hx : x ∈ (e i).source
    · rw [(e i).sectionClassicalPrincipalSymbol_sectionChartQuantization (he i) _ _ _ _ _ _ _ hx,
        (e i).cutoffPullback_one_apply_of_mem (he i) _ hx]
      by_cases hφx : φ i (e i x) = 0
      · simp [hφx]
      have hψ1 : ψ i (e i x) = 1 := (hφψ i).self_of_nhdsSet _ (subset_tsupport _ hφx)
      have hψx : e i x ∈ tsupport (ψ i) := subset_tsupport _ <| by
        rw [Function.mem_support, hψ1]
        exact one_ne_zero
      have hη := toDual_symm_comp_inverse_mvfderiv_ne_zero
        (IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hx hξ
      have hxt : x ∈ ((t i).complexification).baseSet := by
        rw [Trivialization.baseSet_complexification]
        exact ht i hx
      rw [ClassicalSymbol.principal_map, HomogeneousSymbol.coefficient_map, hprin i _ _ hη,
        hθψ i _ hψx, hψ1, apply_eq_neg_of_sectionPrincipalSymbol_eq_smul b he ht (hθψ i) (hb' i)
          (hk' i) (hpq i) (heq i) hx hψx hξ hr]
      -- The trivialization of `ℂ ⊗ V` at `x` is inverted by its inverse map.
      have hu : (t i).complexification.symmₗ ℂ x
          ((t i).complexification.continuousLinearMapAt ℂ x u) = u :=
        (t i).complexification.symmL_continuousLinearMapAt hxt u
      simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply, map_smul,
        smul_apply, one_mul]
      rw [← Trivialization.symmₗ_apply (R := ℂ) _ hxt, ← Complex.coe_smul, map_smul, hu, smul_smul]
      push_cast
      -- The two sides differ only in the instances of `ℂ ⊗ V` installed above.
      rfl
    · rw [(e i).sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem (he i) _ _ _ _
        _ _ _ hx, (e i).cutoffPullback_apply_of_notMem (he i) _ _ hx]
      simp
  have hsum := sectionClassicalPrincipalSymbol_sum Finset.univ (fun i _ ↦
    (e i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (he i)
      (t i).complexification (t i).complexification (θ i) (φ i) (hθt i) (hφt i) ((c i).map Φ)) x ξ
  refine LinearMap.ext fun u ↦ (LinearMap.congr_fun hsum u).trans ?_
  rw [LinearMap.sum_apply, Finset.sum_congr rfl fun i _ ↦ hterm i u, ← Finset.sum_smul,
    ← Complex.ofReal_sum, ← Finset.sum_mul]
  simp [hφ x]

include hρ in
/-- **Seeley's chart quantization on smooth sections.** Read in `L²(ℂ ⊗ V, μ)`, the chart
quantization `Op_χ(c) : H^r(M; ℂ ⊗ V) → H^{r - m}(M; ℂ ⊗ V)` of classical matrix symbols `cᵢ` of
order `m ≤ r`, applied to a smooth section `u`, is the class of the smooth section `∑ᵢ Op(cᵢ) u`,
the sum of the chart quantizations (`OpenPartialHomeomorph.sectionChartQuantization`) of the
`cᵢ`. -/
private theorem sectionChartSobolevToLpSection_sectionChartSobolevQuantization_smooth
    {φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hθt : ∀ i, (e i).symm '' tsupport (θ i) ⊆ ((t i).complexification).baseSet)
    (hφt : ∀ i, (e i).symm '' tsupport (φ i) ⊆ ((t i).complexification).baseSet)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {m r : ℝ} (hk : 0 ≤ r - m)
    (c : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) m) :
    withComplexifiedMetric F V n g in
    ∀ (hc : ∀ i, ((c i).toSymbol.map Φ).HasCompactSpatialSupport)
      (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯),
    sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀ hk
        (sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
          b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ)
          (fun i ↦ (t i).complexification) ρ
          (Trivialization.subset_baseSet_complexification t hρ)
          (fun i ↦ (c i).toSymbol.map Φ) hc r
          (toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification r u)) =
      ContMDiffSection.toLp 2 μ ((∑ i, (e i).sectionChartQuantization (he i)
        (t i).complexification (t i).complexification (θ i) (φ i) (hθt i) (hφt i)
        ((c i).map Φ)) u) := by
  intro hc u
  refine withComplexifiedMetric F V n g in ?_
  have key := sectionChartSobolevQuantization_toSectionChartSobolevSpace_toSymbol he₀ t₀ hρ₀
    b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    hφ₀ hρ₀φ₀ hθt hφt hρφ hρθ (fun i ↦ (c i).map Φ)
    (fun i ↦ by rw [ClassicalSymbol.toSymbol_map]; exact hc i) r u
  simp only [ClassicalSymbol.toSymbol_map] at key
  rw [key, LinearMap.sum_apply]
  -- The instances of `ℂ ⊗ V` installed above are those of the lemma only up to unfolding, hence
  -- `erw`.
  erw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace]


include ht hρ in
/-- **The positive powers of an operator of Laplace type on a bundle and their principal symbol.**
Let `P` be a real differential operator of order at most `2` on the sections of `V` whose geometric
principal symbol is a negative scalar at every nonzero covector, and let the charts, frames and
cutoffs be as in Seeley's description of the powers (in the namespace `TauCeti`,
`exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`). Give the
fibres of `ℂ ⊗ V` the Hermitian metric of the complexification of a smooth Riemannian metric `g` on
`V`, let `μ` be a finite measure with a smooth positive density, and suppose that the realization
`A` of the complexification of `P` in `L²(ℂ ⊗ V, μ)` with domain `H²(M; ℂ ⊗ V)` is self-adjoint,
strictly positive and has compact resolvent. Let `σ ≥ 0`. Then there is a classical
pseudodifferential operator `Q` of order `2 σ` on the sections of `ℂ ⊗ V` such that

* at every nonzero covector `ξ ∈ T*ₓM` at which the geometric principal symbol of `P` is `r • id`,
  the principal symbol of order `2 σ` of `Q` is `(-r) ^ σ • id`, the `σ`-th power of the principal
  symbol `-r • id` of the complexification of `P`;
* `A^σ` is `Q` on smooth sections modulo remainders gaining every order from `L²`: for every
  `s ≥ 0` there is a bounded operator `S : L²(ℂ ⊗ V, μ) → H^s(M; ℂ ⊗ V)` with
  `A^σ u = Q u - S u` for every smooth section `u` in the domain of `A^σ` (which is all of them). -/
theorem exists_sectionClassicalPrincipalSymbol_eq_rpow_and_posPow_eq_sub
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) (σ : ℝ≥0) :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥),
    ∃ Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators (2 * σ) ∧
      (∀ (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}, ξ ≠ 0 → ∀ {r : ℝ},
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint P ξ =
          r • (LinearMap.id : V x →ₗ[ℝ] V x) →
        sectionClassicalPrincipalSymbol (2 * σ) Q x ξ =
          (((-r) ^ (σ : ℝ) : ℝ) : ℂ) • (LinearMap.id : ℂ ⊗[ℝ] V x →ₗ[ℂ] ℂ ⊗[ℝ] V x)) ∧
      ∀ s : ℝ≥0, ∃ S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
          sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification s,
        ∀ u (hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜).posPow hA h σ).domain),
          (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (Q u) -
            sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
              s.coe_nonneg (S (ContMDiffSection.toLp 2 μ u)) := by
  intro hA h hpos hker
  classical
  refine withComplexifiedMetric F V n g in ?_
  -- Seeley's description `A^σ = Op_χ(d) - S` by classical symbols `dᵢ`.
  obtain ⟨-, -, k', s', v', b', hb', hk', q, -, hpq, heq, d, hd, -, hprin, hS⟩ :=
    exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub b he₀ hρ₀
      hφ₀ hρ₀φ₀ he ht hρ hμ g hP hφ hφψ hθψ hρθ σ hA h hpos hker
  -- The cutoffs `θᵢ` and `φᵢ` are supported in the chart targets, where `ρᵢ = 1`.
  have hθt (i : γ) : (e i).symm '' tsupport (θ i) ⊆ ((t i).complexification).baseSet := by
    rw [Trivialization.baseSet_complexification]
    exact (image_mono (θ i).tsupport_subset).trans
      ((e i).symm_image_target_eq_source.subset.trans (ht i))
  have hφθ (i : γ) : tsupport (φ i) ⊆ tsupport (θ i) := fun y hy ↦ by
    have hψy : y ∈ tsupport (ψ i) := subset_tsupport _ (by simp [(hφψ i).self_of_nhdsSet y hy])
    exact subset_tsupport _ (by simp [hθψ i y hψy])
  have hφt (i : γ) : (e i).symm '' tsupport (φ i) ⊆ ((t i).complexification).baseSet :=
    (image_mono (hφθ i)).trans (hθt i)
  -- The operator `Q = ∑ᵢ Op(dᵢ)` on smooth sections, of order `2 σ`.
  refine ⟨∑ i, (e i).sectionChartQuantization (he i) (t i).complexification
    (t i).complexification (θ i) (φ i) (hθt i) (hφt i) ((d i).map Φ),
    Submodule.sum_mem _ fun i _ ↦
      (e i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (he i)
        (t i).complexification (t i).complexification (θ i) (φ i) (hθt i) (hφt i) ((d i).map Φ),
    fun x ξ hξ r hr ↦ ?_, fun s ↦ ?_⟩
  · -- On a zero fibre there is nothing to prove; otherwise the model fibre is nonzero.
    rcases subsingleton_or_nontrivial (ℂ ⊗[ℝ] V x) with hV | hV
    · exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    have : Nontrivial (Complexification F) :=
      ((trivializationAt (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) x).linearEquivAt ℂ x
        (FiberBundle.mem_baseSet_trivializationAt _ _ x)).injective.nontrivial
    have : Nonempty ι := b.complexification.index_nonempty
    exact sectionClassicalPrincipalSymbol_sum_sectionChartQuantization b he ht g hφ hφψ hθψ hθt hφt
      hb' hk' hpq heq hprin x hξ hr
  · -- Apply Seeley's description to the chart readings of order `2 σ` of `u`, whose class in `L²`
    -- is that of `u`, and compose its remainder `L² → H^{2 (s / 2)}` with the inclusion into
    -- `H^s`.
    obtain ⟨S, hS⟩ := hS (s / 2)
    have hs : (s : ℝ) ≤ ((s / 2 : ℝ≥0) : ℝ) * 2 := by
      push_cast
      linarith
    refine ⟨sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hs ∘L S,
      fun u hu ↦ ?_⟩
    obtain ⟨hx, hSx⟩ := hS (toSectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
      (2 * σ) u)
    have hJ := sectionChartSobolevToLpSection_toSectionChartSobolevSpace (μ := μ) he₀ φ₀ t₀ ρ₀
      hρ₀ b.complexification hμ hφ₀ hρ₀φ₀ (by positivity : (0 : ℝ) ≤ 2 * σ) u
    rw [show (⟨_, hu⟩ : ((𝒜).posPow hA h σ).domain) = ⟨_, hx⟩ from Subtype.ext hJ.symm,
      hSx, hJ, sectionChartSobolevToLpSection_sectionChartSobolevQuantization_smooth
        hμ b he₀ hρ₀ hφ₀ hρ₀φ₀ he hρ g hθt hφt (fun i y hy ↦ hρθ i y (hφθ i hy)) hρθ]
    -- The instances of `ℂ ⊗ V` installed above are those of the lemma only up to unfolding,
    -- hence `erw`.
    erw [ContinuousLinearMap.comp_apply,
      sectionChartSobolevToLpSection_sectionChartSobolevInclusion]
    rfl

include ht hρ in
/-- **The positive powers of an operator of Laplace type on a bundle and their principal symbol**,
in terms of the metric. If `P` is of Laplace type with constant `c`, `σ(P)(ξ) = -c ‖ξ‖² • id`
(`TauCeti.IsSectionLaplaceType`), then `A^σ` is, on smooth sections and modulo remainders mapping
`L²(ℂ ⊗ V, μ)` into every `H^s(M; ℂ ⊗ V)`, a classical pseudodifferential operator `Q` of order
`2 σ` with principal symbol `c ^ σ ‖ξ‖ ^ (2 σ) • id` at every nonzero covector `ξ ∈ T*ₓM`. For
instance, if `A` is the realization of `L = 1 + ∇*∇` for a metric connection, then `L^{s/2}` has
principal symbol `‖ξ‖ ^ s • id` in this sense. -/
theorem IsSectionLaplaceType.exists_sectionClassicalPrincipalSymbol_eq_and_posPow_eq_sub
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] {c : ℝ}
    (hL : IsSectionLaplaceType P c) {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) (σ : ℝ≥0) :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : LpSection ℂ (Complexification F)
        (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ)))
      (_ : (𝒜).ker = ⊥),
    ∃ Q : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators (2 * σ) ∧
      (∀ (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}, ξ ≠ 0 →
        sectionClassicalPrincipalSymbol (2 * σ) Q x ξ =
          ((c ^ (σ : ℝ) * ‖ξ‖ ^ (2 * (σ : ℝ)) : ℝ) : ℂ) •
            (LinearMap.id : ℂ ⊗[ℝ] V x →ₗ[ℂ] ℂ ⊗[ℝ] V x)) ∧
      ∀ s : ℝ≥0, ∃ S : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →L[ℂ]
          sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification s,
        ∀ u (hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜).posPow hA h σ).domain),
          (𝒜).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (Q u) -
            sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hμ hφ₀ hρ₀φ₀
              s.coe_nonneg (S (ContMDiffSection.toLp 2 μ u)) := by
  intro hA h hpos hker
  refine withComplexifiedMetric F V n g in ?_
  have hP (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ) (hζ : ζ ≠ 0) :
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id :=
    ⟨-(c * ‖ζ‖ ^ 2), neg_neg_of_pos (mul_pos hL.pos
      (pow_pos ((norm_pos_iff (E := TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ)).2 hζ) 2)),
      hL.sectionPrincipalSymbol_eq BoundarylessManifold.isInteriorPoint ζ⟩
  obtain ⟨Q, hQ, hQσ, hS⟩ := exists_sectionClassicalPrincipalSymbol_eq_rpow_and_posPow_eq_sub hμ b
    he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ g hP hφ hφψ hθψ hρθ σ hA h hpos hker
  refine ⟨Q, hQ, fun x ξ hξ ↦ ?_, hS⟩
  rw [hQσ x hξ (hL.sectionPrincipalSymbol_eq BoundarylessManifold.isInteriorPoint ξ), neg_neg,
    Real.mul_rpow hL.pos.le (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (x := ‖ξ‖) (by positivity), Nat.cast_ofNat]

end LaplaceType

end TauCeti
