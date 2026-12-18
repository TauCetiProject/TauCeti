/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The principal symbol of Seeley's chart quantizations of an operator of Laplace type

Let `P : Γ(V) → Γ(V)` be a real differential operator of order at most `2` on the sections of a
real vector bundle `V` over a manifold `M` modelled on `ℝⁿ`. Seeley's construction of the powers
of the realization of the complexification of `P` reads `P` in charts `eᵢ` and frames along a
basis `b` of the model fibre, and replaces the summands of order `2` of the resulting matrix
differential symbol by a scalar `qᵢ(x, ξ) • id`. It then quantizes, in each chart, classical matrix
symbols whose principal symbols are functions of `qᵢ`, and patches the results into an operator
`∑ᵢ θᵢ Op(cᵢ) φᵢ` on the sections of `ℂ ⊗ V` (`OpenPartialHomeomorph.sectionChartQuantization`).

This file computes the principal symbols of these operators, for powers of every real exponent,
and identifies the Sobolev chart quantization `Op_χ(c)` on smooth sections with them.

## Main results

* `TauCeti.apply_eq_neg_of_sectionPrincipalSymbol_eq_smul`: at a nonzero covector `ξ ∈ T*ₓM` at
  which the geometric principal symbol of `P` is `r • id`, Seeley's chart scalar is
  `qᵢ(eᵢ x, η) = -r` at the frequency `η` dual to `ξ ∘ (deᵢ)⁻¹`.
* `TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization`: if the classical matrix
  symbols `cᵢ` of order `m` have principal symbols `ψᵢ qᵢ ^ a • id`, with `ψᵢ = 1` near the support
  of the partition of unity `φᵢ`, then `∑ᵢ θᵢ Op(cᵢ) φᵢ` has principal symbol `(-r) ^ a • id`.
* `TauCeti.sectionChartSobolevToLpSection_sectionChartSobolevQuantization_smooth`: read in `L²`,
  the Sobolev chart quantization `Op_χ(c)` of a smooth section `u` is the class of
  `∑ᵢ θᵢ Op(cᵢ) φᵢ u`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator and their principal symbols).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory OpenPartialHomeomorph Set
open scoped ContDiff Manifold Distributions InnerProductSpace TensorProduct Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2}

/-! ### Seeley's chart scalar -/

section Chart

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)

/-- **Seeley's chart scalar is the principal symbol of `-P`.** Let `q` be the scalar symbol of the
summands of order `2` of a matrix differential symbol that agrees, near the support of `ψ`, with
the classical symbol of the matrix of compressions of `P` in the chart `e` and the frame `t` along
`b`, by a cutoff `θ` equal to `1` on the support of `ψ`, as in Seeley's construction. At a point
`e x` of the support of `ψ`, and a nonzero covector `ξ ∈ T*ₓM` at which the geometric principal
symbol of `P` is `r • id`, `q (e x, η) = -r` at the frequency `η` dual to `ξ ∘ (de_x)⁻¹`, provided
the model fibre is nonzero. -/
theorem apply_eq_neg_of_sectionPrincipalSymbol_eq_smul [Nonempty ι]
    {θ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ y ∈ tsupport ψ, θ y = 1)
    {κ : Type*} {k : κ → ℕ} {s : Finset κ} {v : ∀ α, Fin (k α) → CoordinateSpace n}
    {c : κ → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)} (hc : ∀ α ∈ s, ContDiff ℝ ∞ (c α))
    (hk : ∀ α ∈ s, k α ≤ 2) {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ y η, differentialSymbol {α ∈ s | k α = 2} v c (y, η) =
      (q (y, η) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ))
    (heq : ∀ᶠ y in 𝓝ˢ (tsupport ψ), ∀ η, differentialSymbol s v c (y, η) =
      (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
        e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
          (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P).toSymbol.coefficient (y, η))
    {x : M} (hx : x ∈ e.source) (hψx : e x ∈ tsupport ψ)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {r : ℝ}
    (hr : sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint P ξ =
      r • LinearMap.id) :
    q (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)) = -r := by
  set η := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)
  have hη : η ≠ 0 := toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx hξ
  have hηξ := innerSL_toDual_symm_comp_inverse_mvfderiv
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hx ξ
  -- The summands of order `2` of the two differential symbols agree at `e x`, and those of the
  -- matrix of compressions give its principal symbol.
  have h := differentialSymbol_filter_eq_of_forall_eq hc hk
    (fun α _ ↦ ClassicalSymbol.contDiff_coordinateCoeffMatrix _ α)
    (fun α hα ↦ (ClassicalSymbol.mem_coordinateIndices (α := α)).1 hα) (x := e x)
    (fun η' ↦ by rw [heq.self_of_nhdsSet _ hψx η',
      ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol]) hη
  rw [hq, ← ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix_eq_differentialSymbol
    _ hη] at h
  -- `mvfderiv` is `mfderiv` followed by the identification of the tangent spaces of `ℝⁿ` with
  -- `ℝⁿ`, which is the identity.
  have hmv : (innerSL ℝ η).comp
      (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) e x) =
      (innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x) := by
    ext w
    exact congrArg (innerSL ℝ η) (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ x w).symm
  have hσ : sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := e.symm (e x))
      BoundarylessManifold.isInteriorPoint P ((innerSL ℝ η).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) e (e.symm (e x)))) =
      r • LinearMap.id := by
    rw [e.left_inv hx, hmv, hηξ, hr]
  rw [coefficient_principal_sectionChartCompression_eq_smul he t ht b θ (e.map_source hx) hη hσ,
    hθψ _ hψx] at h
  -- Read the diagonal entry at an index `l`.
  obtain ⟨l⟩ := ‹Nonempty ι›
  have h1 := congrArg (fun L : (ι → ℂ) →L[ℂ] (ι → ℂ) ↦ L (Pi.single l 1) l) h
  simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, one_mul] at h1
  exact_mod_cast h1

end Chart

/-! ### The principal symbol of Seeley's chart quantization -/

section Quantization

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr
    b.complexification.equivFunL.symm b.complexification.equivFunL.symm :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

variable {γ : Type*} [Fintype γ]
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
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

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [Fintype γ] in
include ht in
/-- Cutoffs `θᵢ` on the chart targets, carried back to `M` by the charts `eᵢ`, are supported in the
base sets of the complexified frames `tᵢ`, which contain the chart sources. -/
theorem symm_image_tsupport_subset_baseSet_complexification
    (θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (i : γ) :
    (e i).symm '' tsupport (θ i) ⊆ ((t i).complexification).baseSet :=
  Trivialization.subset_baseSet_complexification t
    (fun i ↦ ((e i).symm_image_tsupport_subset_source (θ i)).trans (ht i)) i

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [DecidableEq ι] in
/-- Seeley's chart quantization `∑ᵢ θᵢ Op(cᵢ) φᵢ` of classical matrix symbols `cᵢ` of order `m` is
a classical pseudodifferential operator of order `m` on the sections of `ℂ ⊗ V`. -/
theorem sum_sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
    {φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hθt : ∀ i, (e i).symm '' tsupport (θ i) ⊆ ((t i).complexification).baseSet)
    (hφt : ∀ i, (e i).symm '' tsupport (φ i) ⊆ ((t i).complexification).baseSet)
    {m : ℝ} (c : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) m) :
    withComplexifiedMetric F V n g in
    ∑ i, (e i).sectionChartQuantization (he i) (t i).complexification (t i).complexification
      (θ i) (φ i) (hθt i) (hφt i) ((c i).map Φ) ∈ sectionClassicalPseudodifferentialOperators m :=
  withComplexifiedMetric F V n g in
  Submodule.sum_mem _ fun i _ ↦
    (e i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (he i)
      (t i).complexification (t i).complexification (θ i) (φ i) (hθt i) (hφt i) ((c i).map Φ)

include ht in
/-- **The principal symbol of Seeley's chart quantization.** Let the classical matrix symbols `cᵢ`
of order `m` have principal symbols `ψᵢ(x) qᵢ(x, ξ) ^ a • id` at nonzero frequencies, where `qᵢ` is
Seeley's chart scalar of `P` as in `TauCeti.apply_eq_neg_of_sectionPrincipalSymbol_eq_smul`. Then
at a nonzero covector `ξ ∈ T*ₓM` at which the geometric principal symbol of `P` is `r • id`, the
chart quantization `∑ᵢ θᵢ Op(cᵢ) φᵢ` on the sections of `ℂ ⊗ V` has principal symbol
`(-r) ^ a • id`. -/
theorem sectionClassicalPrincipalSymbol_sum_sectionChartQuantization
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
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
  -- On a zero fibre there is nothing to prove; otherwise the model fibre is nonzero.
  rcases subsingleton_or_nontrivial (ℂ ⊗[ℝ] V x) with hV | hV
  · exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  have : Nontrivial (Complexification F) :=
    ((trivializationAt (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) x).linearEquivAt ℂ x
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)).injective.nontrivial
  have : Nonempty ι := b.complexification.index_nonempty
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
        hθψ i _ hψx, hψ1, apply_eq_neg_of_sectionPrincipalSymbol_eq_smul b (he i) (t i) (ht i)
          (hθψ i) (hb' i) (hk' i) (hpq i) (heq i) hx hψx hξ hr]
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

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {κ : Type*} [Fintype κ] {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
  (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)

omit [DecidableEq ι] in
include hρ in
/-- **Seeley's chart quantization on smooth sections.** Read in `L²(ℂ ⊗ V, μ)`, the chart
quantization `Op_χ(c) : H^r(M; ℂ ⊗ V) → H^{r - m}(M; ℂ ⊗ V)` of classical matrix symbols `cᵢ` of
order `m ≤ r`, applied to a smooth section `u`, is the class of the smooth section `∑ᵢ Op(cᵢ) u`,
the sum of the chart quantizations (`OpenPartialHomeomorph.sectionChartQuantization`) of the
`cᵢ`. -/
theorem sectionChartSobolevToLpSection_sectionChartSobolevQuantization_smooth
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

end Quantization

end TauCeti
