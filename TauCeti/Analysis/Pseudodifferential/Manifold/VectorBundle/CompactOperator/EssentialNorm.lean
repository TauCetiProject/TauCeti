/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.EssentialNorm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.OrderReduction
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.UnitFrequency
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2

/-!
# The principal symbol and the distance to the compact operators on Sobolev spaces

Let `E` and `F` be smooth complex vector bundles of finite rank over a compact manifold `M`
modelled on `ℝⁿ`. A classical pseudodifferential operator `P : Γ(E) → Γ(F)` of real order `m`
extends to bounded operators `T_P : H^s(M; E) → H^{s - m}(M; F)` for every real `s`. This file shows
that the distance in operator norm from `T_P` to the compact operators is comparable to the size of
the principal symbol `σ_m(P)`, with constants independent of `P`:

* the readings of `σ_m(P)` over a compact set of positions and nonzero frequencies, in any chart of
  `M` and any trivializations of `E` and `F`, are bounded by `C ‖T_P - K‖` for every compact
  operator `K` (`TauCeti.exists_forall_norm_chartFrameReading_le_mul_norm_sub`);
* if the readings of `σ_m(P)` at the unit frequencies over the supports of a partition of unity are
  bounded by `r`, there is a compact operator `K` with `‖T_P - K‖ ≤ C r`
  (`TauCeti.exists_forall_exists_isCompactOperator_norm_sub_le`).

Neither statement involves a metric on `M`, `E` or `F`, or a measure on `M`. The norms of the
Sobolev spaces depend on the chart and frame data that define them, so only an estimate up to
constants can be expected. For `m = s = 0` and the `L²` norms of smooth Hermitian metrics the
distance is equal to the supremum of `‖σ₀(P)(x, ξ)‖`
(`TauCeti.infDist_sectionLpExtension_compactOperator_le_iff`).

The argument reduces to that case. Choose metrics on `M`, `E` and `F`, and invertible elliptic
operators `A` of order `-s` on `Γ(E)` and `B` of order `s - m` on `Γ(F)`
(`TauCeti.exists_monoidHom_sectionClassicalPrincipalSymbol_eq_norm_rpow_smul`). They extend to
isomorphisms `L²(M; E) ≃ H^s(M; E)` and `H^{s - m}(M; F) ≃ L²(M; F)`, which carry `T_P` to the
extension of the operator `B P A` of order `0`, and compact operators to compact operators. The
symbols of `A`, `B` and their inverses have bounded readings over compact sets, so the readings of
`σ_m(P)` and of `σ₀(B P A) = σ_{s - m}(B) σ_m(P) σ_{-s}(A)` bound each other.

## Main results

* `TauCeti.exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq`: an invertible operator of
  order `a` whose inverse has order `-a` extends to an isomorphism `H^s(M; E) ≃ H^{s - a}(M; E)`.
* `TauCeti.exists_forall_norm_chartFrameReading_le_mul_norm_sub`: the principal symbol is bounded by
  the distance to the compact operators.
* `TauCeti.exists_forall_exists_isCompactOperator_norm_sub_le`: a bound for the principal symbol
  gives a compact operator at a comparable distance.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.2).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

open Bundle.Trivialization (chartFrameDomain chartFrameReading chartFrameReading_apply
  chartFrameReading_comp frameReading_apply mem_chartFrameDomain
  tsupport_prod_sphere_subset_chartFrameDomain)

/-! ### Invertible operators as isomorphisms of Sobolev spaces -/

section Units

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}

/-- **Invertible operators shift the Sobolev scale.** Let `A` be an invertible operator on `Γ(E)`
such that `A` is a classical pseudodifferential operator of order `a` and `A⁻¹` one of order `-a`.
For every real `s`, `A` extends to an isomorphism `H^s(M; E) ≃ H^{s - a}(M; E)`. -/
theorem exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq
    {A : (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ} {a : ℝ}
    (hA : A.val ∈ sectionClassicalPseudodifferentialOperators a)
    (hA' : A⁻¹.val ∈ sectionClassicalPseudodifferentialOperators (-a))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q = s - a) :
    ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b q,
      ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
        toSectionChartSobolevSpace he ψ t ρ hρ b q (A.val u) := by
  -- The bounds of `A` and `A⁻¹` between the Sobolev norms of smooth sections.
  have h₁ := exists_norm_sectionChartReading_apply_le (t := t) (hρ := hρ) (b := b) (he' := he)
    (φ := ψ) (t' := t) (hχ := hρ) (b' := b) hA hψ hρψ hq.le
  have h₂ := exists_norm_sectionChartReading_apply_le (t := t) (hρ := hρ) (b := b) (he' := he)
    (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (s := q) (q := s) hA' hψ hρψ (by linarith)
  exact ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ _ A).extend
    (toSectionChartSobolevSpace he ψ t ρ hρ b s) (toSectionChartSobolevSpace he ψ t ρ hρ b q)
    (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s) (by simpa using h₁)
    (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b q)
    (by simpa only [LinearMap.norm_toRangeClosure] using! h₂),
    fun u ↦ LinearEquiv.extend_eq ..⟩

end Units

/-! ### Symbols of threefold compositions -/

section Composition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- Composing an operator `P` of order `m` with operators `A` of order `a` on `Γ(E)` and `B` of
order `b` on `Γ(F)` changes the readings of the principal symbol over a compact set by at most a
constant factor, which does not depend on `P`. -/
private theorem exists_forall_norm_chartFrameReading_comp_comp_le
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {a b : ℝ} (hA : A ∈ sectionClassicalPseudodifferentialOperators a)
    (hB : B ∈ sectionClassicalPseudodifferentialOperators b)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {Q : Set (CoordinateSpace n × CoordinateSpace n)} (hQ : IsCompact Q)
    (hQt : Q ⊆ chartFrameDomain t t' c) {m k : ℝ} (hk : b + (m + a) = k) :
    ∃ C, 0 ≤ C ∧
      ∀ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        P ∈ sectionClassicalPseudodifferentialOperators m → ∀ z ∈ Q,
          ‖chartFrameReading t t' c (sectionClassicalPrincipalSymbol k (B ∘ₗ P ∘ₗ A)) z‖ ≤
            C * ‖chartFrameReading t t' c (sectionClassicalPrincipalSymbol m P) z‖ := by
  subst hk
  have hQt' (z) (hz : z ∈ Q) := mem_chartFrameDomain.1 (hQt hz)
  obtain ⟨C₁, hC₁⟩ := hQ.exists_bound_of_continuousOn
    ((continuousOn_chartFrameReading_of_mem_sectionHomogeneousCotangentSymbols
      (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := A) (m := a))
      hc t t).mono fun z hz ↦ mem_chartFrameDomain.2
        ⟨⟨(hQt' z hz).1.1, (hQt' z hz).1.2.1, (hQt' z hz).1.2.1⟩, (hQt' z hz).2⟩)
  obtain ⟨C₂, hC₂⟩ := hQ.exists_bound_of_continuousOn
    ((continuousOn_chartFrameReading_of_mem_sectionHomogeneousCotangentSymbols
      (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := B) (m := b))
      hc t' t').mono fun z hz ↦ mem_chartFrameDomain.2
        ⟨⟨(hQt' z hz).1.1, (hQt' z hz).1.2.2, (hQt' z hz).1.2.2⟩, (hQt' z hz).2⟩)
  refine ⟨|C₂| * |C₁|, by positivity, fun P hP z hz ↦ ?_⟩
  have hσ : sectionClassicalPrincipalSymbol (b + (m + a)) (B ∘ₗ P ∘ₗ A) = fun x ξ ↦
      sectionClassicalPrincipalSymbol b B x ξ ∘ₗ
        (fun x ξ ↦ sectionClassicalPrincipalSymbol m P x ξ ∘ₗ
          sectionClassicalPrincipalSymbol a A x ξ) x ξ := by
    funext x ξ
    rw [sectionClassicalPrincipalSymbol_comp hB
      (comp_mem_sectionClassicalPseudodifferentialOperators hP hA),
      sectionClassicalPrincipalSymbol_comp hP hA]
  rw [hσ, t.chartFrameReading_comp t' t' _ _ (hQt' z hz).1.2.2,
    t.chartFrameReading_comp t t' _ _ (hQt' z hz).1.2.1]
  calc _ ≤ ‖chartFrameReading t' t' c (sectionClassicalPrincipalSymbol b B) z‖ *
        (‖chartFrameReading t t' c (sectionClassicalPrincipalSymbol m P) z‖ *
          ‖chartFrameReading t t c (sectionClassicalPrincipalSymbol a A) z‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ |C₂| * (‖chartFrameReading t t' c (sectionClassicalPrincipalSymbol m P) z‖ * |C₁|) := by
        gcongr
        · exact (hC₂ z hz).trans (le_abs_self _)
        · exact (hC₁ z hz).trans (le_abs_self _)
    _ = _ := by ring

end Composition

/-! ### Operators of order `0` on `L²` -/

section Hermitian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]

/-- The bound of the readings of the principal symbol of an operator of order `0` over a compact set
by the distance in `L²` to a compact operator. -/
private theorem exists_forall_norm_chartFrameReading_le_mul_norm_sectionLpExtension_sub
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {Q : Set (CoordinateSpace n × CoordinateSpace n)} (hQ : IsCompact Q)
    (hQt : Q ⊆ chartFrameDomain t t' c) :
    ∃ C, 0 ≤ C ∧
      ∀ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        P ∈ sectionClassicalPseudodifferentialOperators 0 →
        ∀ K : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ, IsCompactOperator K → ∀ z ∈ Q,
          ‖chartFrameReading t t' c (sectionClassicalPrincipalSymbol 0 P) z‖ ≤
            C * ‖sectionLpExtension 2 μ P - K‖ := by
  have hQt' (z) (hz : z ∈ Q) := (mem_chartFrameDomain.1 (hQt hz)).1
  have hK : IsCompact ((fun z : CoordinateSpace n × CoordinateSpace n ↦ c.symm z.1) '' Q) :=
    hQ.image_of_continuousOn
      (c.continuousOn_symm.comp continuousOn_fst fun z hz ↦ (hQt' z hz).1)
  obtain ⟨C, _, hC⟩ := t.exists_norm_symm_le_and_norm_le_of_isCompact ℂ hK
    (image_subset_iff.2 fun z hz ↦ (hQt' z hz).2.1)
  obtain ⟨_, C', hC'⟩ := t'.exists_norm_symm_le_and_norm_le_of_isCompact ℂ hK
    (image_subset_iff.2 fun z hz ↦ (hQt' z hz).2.2)
  refine ⟨C' * C, by positivity, fun P hP K hKc z hz ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  obtain ⟨-, hzt, hzt'⟩ := hQt' z hz
  have h₁ := (hC _ (mem_image_of_mem _ hz) v).1
  set w := sectionClassicalPrincipalSymbol 0 P (c.symm z.1)
    ((innerSL ℝ z.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm z.1)))
      (t.symm (c.symm z.1) v)
  have h₂ : ‖w‖ ≤ ‖sectionLpExtension 2 μ P - K‖ * ‖t.symm (c.symm z.1) v‖ :=
    norm_sectionClassicalPrincipalSymbol_apply_le_norm_sectionLpExtension_sub_mul hμ hE hF hP hKc
      _ _ _
  have h₃ := (hC' _ (mem_image_of_mem _ hz) (t'.continuousLinearMapAt ℂ (c.symm z.1) w)).2
  rw [← t'.symmL_apply (R := ℂ) hzt', t'.symmL_continuousLinearMapAt hzt'] at h₃
  rw [chartFrameReading_apply, frameReading_apply, t.symmL_apply hzt]
  calc _ ≤ C' * ‖w‖ := h₃
    _ ≤ C' * (‖sectionLpExtension 2 μ P - K‖ * (C * ‖v‖)) := by gcongr; exact h₂.trans (by gcongr)
    _ = _ := by ring

/-- A bound for the readings of the principal symbol of an operator of order `0` at the unit
frequencies over a partition of unity gives a compact operator on `L²` at a comparable distance. -/
private theorem exists_forall_exists_isCompactOperator_norm_sectionLpExtension_sub_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet) :
    ∃ C, 0 ≤ C ∧
      ∀ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        P ∈ sectionClassicalPseudodifferentialOperators 0 → ∀ r, 0 ≤ r →
        (∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
          ‖chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol 0 P) (y, u)‖ ≤
            r) →
        ∃ K : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ, IsCompactOperator K ∧
          ‖sectionLpExtension 2 μ P - K‖ ≤ C * r := by
  have hK (i : Fin N) : IsCompact ((c i).symm '' tsupport (θ i)) :=
    (θ i).hasCompactSupport.isCompact.image_of_continuousOn
      ((c i).continuousOn_symm.mono (θ i).tsupport_subset)
  choose _ C hC using fun i ↦ (T i).exists_norm_symm_le_and_norm_le_of_isCompact ℂ (hK i)
    ((hθT i).trans inter_subset_left)
  choose C' _ hC' using fun i ↦ (T' i).exists_norm_symm_le_and_norm_le_of_isCompact ℂ (hK i)
    ((hθT i).trans inter_subset_right)
  refine ⟨∑ i, (C' i * C i : ℝ), by positivity, fun P hP r hr h ↦
    exists_isCompactOperator_norm_sectionLpExtension_sub_le hμ hE hF hP (by positivity)
      fun x ξ v ↦ ?_⟩
  by_cases hξ : ξ = 0
  · rw [hξ, sectionClassicalPrincipalSymbol_zero_covector, LinearMap.zero_apply, norm_zero]
    positivity
  obtain ⟨i, y, hy, rfl, u, hu, r', hr', rfl⟩ :=
    exists_mem_tsupport_eq_smul_innerSL_comp_mvfderiv hc (hθ x) hξ
  have hx := mem_image_of_mem (c i).symm hy
  obtain ⟨hxT, hxT'⟩ := hθT i hx
  -- With `w` the coordinate of `v`, the symbol sends `v` to `T'⁻¹ (R w)` for its reading `R`.
  set w := (T i).continuousLinearMapAt ℂ ((c i).symm y) v
  have hw : (T i).symmL ℂ ((c i).symm y) w = v := (T i).symmL_continuousLinearMapAt hxT v
  have h₁ : ‖w‖ ≤ C i * ‖v‖ := by
    have h := (hC i _ hx w).2
    rwa [← (T i).symmL_apply (R := ℂ) hxT, hw] at h
  set R := chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol 0 P) (y, u)
    with hR
  have hσ : sectionClassicalPrincipalSymbol 0 P ((c i).symm y)
      ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))) v =
        (T' i).symm ((c i).symm y) (R w) := by
    rw [hR, chartFrameReading_apply, frameReading_apply, hw, ← (T' i).symmL_apply (R := ℂ) hxT',
      (T' i).symmL_continuousLinearMapAt hxT']
  rw [sectionClassicalPrincipalSymbol_smul_covector _ _ hr', Real.rpow_zero, Complex.ofReal_one,
    one_smul, hσ]
  calc _ ≤ C' i * ‖R w‖ := (hC' i _ hx _).1
    _ ≤ C' i * (r * (C i * ‖v‖)) := by
        gcongr
        exact R.le_of_opNorm_le_of_le (h i y hy u hu) h₁
    _ = C' i * C i * r * ‖v‖ := by ring
    _ ≤ (∑ i, (C' i * C i : ℝ)) * r * ‖v‖ := by
        gcongr
        exact Finset.single_le_sum (f := fun i ↦ (C' i * C i : ℝ)) (fun _ _ ↦ by positivity)
          (Finset.mem_univ i)

end Hermitian

/-! ### Order reduction -/

section Reduction

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν τ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis τ ℂ W}

/-- **Reduction to order `0` on `L²`.** There are invertible operators `A` of order `-s` on `Γ(E)`
and `B` of order `s - m` on `Γ(F)`, with inverses of the opposite orders, and isomorphisms
`Φ : L²(M; E) ≃ H^s(M; E)` and `Ψ : H^{s - m}(M; F) ≃ L²(M; F)` such that for every `P` of order `m`
the extension of `B P A` to `L²` is `Ψ T_P Φ`. -/
private theorem exists_sectionLpExtension_comp_comp_eq [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (m s : ℝ) :
    ∃ (A : (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ)
      (B : (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)ˣ),
      A.val ∈ sectionClassicalPseudodifferentialOperators (-s) ∧
      A⁻¹.val ∈ sectionClassicalPseudodifferentialOperators s ∧
      B.val ∈ sectionClassicalPseudodifferentialOperators (s - m) ∧
      B⁻¹.val ∈ sectionClassicalPseudodifferentialOperators (m - s) ∧
      ∃ (Φ : LpSection ℂ V E 2 μ ≃L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s)
        (Ψ : sectionChartSobolevSpace he' φ t' χ hχ b' (s - m) ≃L[ℂ] LpSection ℂ W F 2 μ),
        ∀ P ∈ sectionClassicalPseudodifferentialOperators m,
          sectionLpExtension 2 μ (B.val ∘ₗ P ∘ₗ A.val) =
            (Ψ : sectionChartSobolevSpace he' φ t' χ hχ b' (s - m) →L[ℂ] LpSection ℂ W F 2 μ) ∘L
              sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) ∘L
              (Φ : LpSection ℂ V E 2 μ →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s) := by
  obtain ⟨Λ, hΛ⟩ := exists_monoidHom_sectionClassicalPrincipalSymbol_eq_norm_rpow_smul n V E
  obtain ⟨Λ', hΛ'⟩ := exists_monoidHom_sectionClassicalPrincipalSymbol_eq_norm_rpow_smul n W F
  have hinv (z : ℝ) : (Λ (.ofAdd z))⁻¹ = Λ (.ofAdd (-z)) := by rw [ofAdd_neg, map_inv]
  have hinv' (z : ℝ) : (Λ' (.ofAdd z))⁻¹ = Λ' (.ofAdd (-z)) := by rw [ofAdd_neg, map_inv]
  have hA := (hΛ (-s)).1
  have hA' : (Λ (.ofAdd (-s)))⁻¹.val ∈ sectionClassicalPseudodifferentialOperators (- -s) := by
    rw [hinv]
    exact (hΛ _).1
  have hB := (hΛ' (s - m)).1
  have hB' : (Λ' (.ofAdd (s - m)))⁻¹.val ∈
      sectionClassicalPseudodifferentialOperators (-(s - m)) := by
    rw [hinv']
    exact (hΛ' _).1
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq (t := t) (hρ := hρ)
    (b := b) hA hA' hψ hρψ (s := 0) (q := s) (by ring)
  obtain ⟨L', hL'⟩ := exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq (t := t')
    (hρ := hχ) (b := b') hB hB' hφ hχφ (s := s - m) (q := 0) (by ring)
  refine ⟨Λ (.ofAdd (-s)), Λ' (.ofAdd (s - m)), hA, by simpa using hA', hB, by simpa using hB',
    (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ).symm.trans L,
    L'.trans (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ),
    fun P hP ↦ ?_⟩
  -- Both sides are `u ↦ B (P (A u))` on smooth sections, which determine the extension.
  have hBPA := comp_mem_sectionClassicalPseudodifferentialOperators hB
    (comp_mem_sectionClassicalPseudodifferentialOperators hP hA)
  rw [show s - m + (m + -s) = 0 by ring] at hBPA
  refine (eq_sectionLpExtension hμ hBPA le_rfl ENNReal.one_lt_two ENNReal.ofNat_ne_top _
    fun u ↦ ?_).symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, LinearMap.comp_apply]
  rw [sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp, hL,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl, hL',
    sectionChartSobolevSpaceZeroEquivLpSection_toSectionChartSobolevSpace]

/-- Composing two operators with fixed operators on both sides changes their distance by at most the
norms of these. -/
private theorem norm_comp_comp_sub_comp_comp_le {X₁ X₂ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℂ X₁] [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [NormedAddCommGroup Y₁]
    [NormedSpace ℂ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] (S : Y₁ →L[ℂ] Y₂)
    (T K : X₁ →L[ℂ] Y₁) (R : X₂ →L[ℂ] X₁) :
    ‖S ∘L T ∘L R - S ∘L K ∘L R‖ ≤ ‖S‖ * ‖R‖ * ‖T - K‖ := by
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  calc _ ≤ ‖S‖ * (‖T - K‖ * ‖R‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ = _ := by ring

/-- The bound of the principal symbol of an operator of order `m` by the distance to a compact
operator, for bundles with smooth Hermitian metrics over a Riemannian manifold. -/
private theorem exists_forall_norm_chartFrameReading_le_mul_norm_sub_of_hermitian
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsFiniteMeasure μ] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (m s : ℝ)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    {Q : Set (CoordinateSpace n × CoordinateSpace n)} (hQ : IsCompact Q)
    (hQt : Q ⊆ chartFrameDomain t₀ t₀' c) :
    ∃ C, 0 ≤ C ∧ ∀ P ∈ sectionClassicalPseudodifferentialOperators m,
      ∀ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' (s - m), IsCompactOperator K → ∀ z ∈ Q,
        ‖chartFrameReading t₀ t₀' c (sectionClassicalPrincipalSymbol m P) z‖ ≤
          C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) - K‖ := by
  obtain ⟨A, B, hA, hA', hB, hB', Φ, Ψ, hext⟩ :=
    exists_sectionLpExtension_comp_comp_eq (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ)
      (b' := b') hμ hψ hρψ hφ hχφ m s
  -- `P = B⁻¹ P₀ A⁻¹` with `P₀ = B P A` of order `0`, and `T_P - K` is carried to `Ψ T_P Φ - Ψ K Φ`.
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_norm_chartFrameReading_comp_comp_le hA' hB' hc t₀ t₀' hQ
    hQt (m := 0) (k := m) (by ring)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_norm_chartFrameReading_le_mul_norm_sectionLpExtension_sub
    hμ hE hF t₀ t₀' hQ hQt
  refine ⟨C₁ * (C₂ * (‖Ψ.toContinuousLinearMap‖ * ‖Φ.toContinuousLinearMap‖)), by positivity,
    fun P hP K hK z hz ↦ ?_⟩
  have hP₀ : B.val ∘ₗ P ∘ₗ A.val ∈ sectionClassicalPseudodifferentialOperators 0 :=
    (show s - m + (m + -s) = 0 by ring) ▸ comp_mem_sectionClassicalPseudodifferentialOperators hB
      (comp_mem_sectionClassicalPseudodifferentialOperators hP hA)
  have hPA : B⁻¹.val ∘ₗ (B.val ∘ₗ P ∘ₗ A.val) ∘ₗ A⁻¹.val = P := by
    ext1 u
    simp [← mul_apply_eq_comp]
  have h := h₁ _ hP₀ z hz
  rw [hPA] at h
  refine h.trans ?_
  rw [mul_assoc C₁, mul_assoc C₂]
  gcongr
  refine (h₂ _ hP₀ (Ψ.toContinuousLinearMap ∘L K ∘L Φ.toContinuousLinearMap)
    ((hK.comp_clm _).clm_comp _) z hz).trans ?_
  gcongr
  rw [hext P hP]
  exact norm_comp_comp_sub_comp_comp_le _ _ _ _

/-- A bound for the principal symbol of an operator of order `m` gives a compact operator at a
comparable distance, for bundles with smooth Hermitian metrics over a Riemannian manifold. -/
private theorem exists_forall_exists_isCompactOperator_norm_sub_le_of_hermitian
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsFiniteMeasure μ] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (m s : ℝ)
    {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet) :
    ∃ C, 0 ≤ C ∧ ∀ P ∈ sectionClassicalPseudodifferentialOperators m, ∀ r, 0 ≤ r →
      (∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        ‖chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol m P) (y, u)‖ ≤ r) →
      ∃ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' (s - m), IsCompactOperator K ∧
        ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) - K‖ ≤ C * r := by
  obtain ⟨A, B, hA, _, hB, _, Φ, Ψ, hext⟩ :=
    exists_sectionLpExtension_comp_comp_eq (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ)
      (b' := b') hμ hψ hρψ hφ hχφ m s
  have hord : s - m + (m + -s) = 0 := by ring
  choose C₁ hC₁ h₁ using fun i ↦ exists_forall_norm_chartFrameReading_comp_comp_le hA hB (hc i)
    (T i) (T' i) ((θ i).hasCompactSupport.isCompact.prod (isCompact_sphere 0 1))
    (tsupport_prod_sphere_subset_chartFrameDomain (hθT i)) hord
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_forall_exists_isCompactOperator_norm_sectionLpExtension_sub_le hμ hE hF hc T T' hθ hθT
  have hS : 0 ≤ ∑ i, C₁ i := Finset.sum_nonneg fun i _ ↦ hC₁ i
  refine ⟨‖Ψ.symm.toContinuousLinearMap‖ * ‖Φ.symm.toContinuousLinearMap‖ * (C₂ * ∑ i, C₁ i),
    by positivity, fun P hP r hr h ↦ ?_⟩
  have hP₀ : B.val ∘ₗ P ∘ₗ A.val ∈ sectionClassicalPseudodifferentialOperators 0 :=
    hord ▸ comp_mem_sectionClassicalPseudodifferentialOperators hB
      (comp_mem_sectionClassicalPseudodifferentialOperators hP hA)
  obtain ⟨K₀, hK₀, hK₀r⟩ := h₂ _ hP₀ ((∑ i, C₁ i) * r) (by positivity) fun i y hy u hu ↦
    (h₁ i P hP (y, u) ⟨hy, by simpa using hu⟩).trans (mul_le_mul
      (Finset.single_le_sum (fun i _ ↦ hC₁ i) (Finset.mem_univ i)) (h i y hy u hu)
      (norm_nonneg _) hS)
  -- `T_P = Ψ⁻¹ T₀ Φ⁻¹` for the extension `T₀` of `B P A` to `L²`.
  have hT : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) =
      Ψ.symm.toContinuousLinearMap ∘L sectionLpExtension 2 μ (B.val ∘ₗ P ∘ₗ A.val) ∘L
        Φ.symm.toContinuousLinearMap := by
    rw [hext P hP]
    ext1 x
    simp
  refine ⟨Ψ.symm.toContinuousLinearMap ∘L K₀ ∘L Φ.symm.toContinuousLinearMap,
    (hK₀.comp_clm Φ.symm.toContinuousLinearMap).clm_comp Ψ.symm.toContinuousLinearMap, ?_⟩
  rw [hT]
  refine (norm_comp_comp_sub_comp_comp_le _ _ _ _).trans ?_
  rw [mul_assoc _ _ r, mul_assoc C₂]
  gcongr

end Reduction

/-! ### The two estimates -/

section Metric

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  (E : M → Type*) [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [∀ x, ContinuousConstSMul ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-- A smooth complex vector bundle over a compact manifold has a smooth Hermitian metric, in the
form used here: a smooth Riemannian metric `g` invariant under multiplication by `i`, whose
Hermitian inner products make the fibre norm continuous. -/
private theorem exists_hermitian_metric :
    ∃ (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
      (hg : ∀ (x : M) (v w : E x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w),
      letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
      letI := g.complexInnerProductSpace hg
      ContinuousFiberNorm V E ∧
        (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
        IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) := by
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  refine ⟨g, hg, ?_⟩
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let := g.complexInnerProductSpace hg
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have h : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E :=
    g.isContMDiffRiemannianBundle_rclikeToReal hg
  have : IsContinuousRiemannianBundle V E :=
    h.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
  exact ⟨inferInstance, h⟩

end Metric

section Main

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [mE : ∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [mF : ∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν τ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis τ ℂ W}

/-- The two estimates in positive dimension: choose smooth metrics on `M`, `E` and `F`. -/
private theorem exists_essentialNorm_bounds [NeZero n]
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (m s : ℝ) :
    (∀ {c : OpenPartialHomeomorph M (CoordinateSpace n)}
      (_ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      {Q : Set (CoordinateSpace n × CoordinateSpace n)} (_ : IsCompact Q)
      (_ : Q ⊆ chartFrameDomain t₀ t₀' c),
      ∃ C, 0 ≤ C ∧ ∀ P ∈ sectionClassicalPseudodifferentialOperators m,
        ∀ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' (s - m), IsCompactOperator K → ∀ z ∈ Q,
          ‖chartFrameReading t₀ t₀' c (sectionClassicalPrincipalSymbol m P) z‖ ≤
            C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) - K‖) ∧
    (∀ {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
      (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
      (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
      (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
      (_ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
      (_ : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet),
      ∃ C, 0 ≤ C ∧ ∀ P ∈ sectionClassicalPseudodifferentialOperators m, ∀ r, 0 ≤ r →
        (∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
          ‖chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol m P) (y, u)‖ ≤ r) →
        ∃ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
            sectionChartSobolevSpace he' φ t' χ hχ b' (s - m), IsCompactOperator K ∧
          ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) - K‖ ≤
            C * r) := by
  borelize M
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  -- A Riemannian metric on `M`, whose volume has a smooth positive density.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤)
    (F := CoordinateSpace n) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have hμ : HasSmoothPositiveDensity (CoordinateSpace n)
      (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M) := hasSmoothPositiveDensity_riemannianVolume
  -- The real scalar multiplications of the fibres are the restrictions of the complex ones.
  obtain rfl : mE = fun x ↦ Module.complexToReal (E x) := by
    funext x
    ext r v
    exact (algebraMap_smul ℂ r v).symm
  obtain rfl : mF = fun x ↦ Module.complexToReal (F x) := by
    funext x
    ext r v
    exact (algebraMap_smul ℂ r v).symm
  have := VectorBundle.isTopologicalAddGroup ℝ V E
  have := VectorBundle.continuousSMul ℝ V E
  have := VectorBundle.continuousSMul ℂ V E
  have := VectorBundle.isTopologicalAddGroup ℝ W F
  have := VectorBundle.continuousSMul ℝ W F
  have := VectorBundle.continuousSMul ℂ W F
  obtain ⟨gE, hgE, _, hE⟩ := exists_hermitian_metric n V E
  obtain ⟨gF, hgF, _, hF⟩ := exists_hermitian_metric n W F
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let := gE.complexInnerProductSpace hgE
  let : RiemannianBundle F := ⟨gF.toRiemannianMetric⟩
  let := gF.complexInnerProductSpace hgF
  exact ⟨exists_forall_norm_chartFrameReading_le_mul_norm_sub_of_hermitian hμ hE hF hψ hρψ hφ hχφ
      m s,
    exists_forall_exists_isCompactOperator_norm_sub_le_of_hermitian hμ hE hF hψ hρψ hφ hχφ m s⟩

/-- **The principal symbol is bounded by the distance to the compact operators.** Let `c` be a chart
of a compact manifold, `t₀`, `t₀'` trivializations of `E`, `F`, and `Q` a compact set of positions
over their base sets and nonzero frequencies. There is a constant `C` such that for every classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, with extension
`T_P : H^s(M; E) → H^{s - m}(M; F)`, and every compact operator `K` between these Sobolev spaces,
the readings of `σ_m(P)` over `Q` are bounded by `C ‖T_P - K‖`. -/
theorem exists_forall_norm_chartFrameReading_le_mul_norm_sub
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (m s : ℝ)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    {Q : Set (CoordinateSpace n × CoordinateSpace n)} (hQ : IsCompact Q)
    (hQt : Q ⊆ chartFrameDomain t₀ t₀' c) :
    ∃ C, 0 ≤ C ∧ ∀ P ∈ sectionClassicalPseudodifferentialOperators m,
      ∀ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' (s - m), IsCompactOperator K → ∀ z ∈ Q,
        ‖chartFrameReading t₀ t₀' c (sectionClassicalPrincipalSymbol m P) z‖ ≤
          C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) - K‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- In dimension `0` there are no nonzero frequencies.
    exact ⟨0, le_rfl, fun P _ K _ z hz ↦
      absurd (Subsingleton.elim z.2 0) (mem_chartFrameDomain.1 (hQt hz)).2⟩
  · have : NeZero n := ⟨hn⟩
    exact (exists_essentialNorm_bounds hψ hρψ hφ hχφ m s).1 hc t₀ t₀' hQ hQt

/-- **A bound for the principal symbol bounds the distance to a compact operator.** Let `cᵢ` be
charts of a compact manifold with cutoffs `θᵢ` whose pullbacks add up to `1`, supported over
trivializations `Tᵢ`, `T'ᵢ` of `E`, `F`. There is a constant `C` such that for every classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, with extension
`T_P : H^s(M; E) → H^{s - m}(M; F)`, a bound `r` for the readings of `σ_m(P)` at the unit
frequencies over the supports of the `θᵢ` gives a compact operator `K` with `‖T_P - K‖ ≤ C r`. -/
theorem exists_forall_exists_isCompactOperator_norm_sub_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (m s : ℝ)
    {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
    (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
    (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet) :
    ∃ C, 0 ≤ C ∧ ∀ P ∈ sectionClassicalPseudodifferentialOperators m, ∀ r, 0 ≤ r →
      (∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
        ‖chartFrameReading (T i) (T' i) (c i) (sectionClassicalPrincipalSymbol m P) (y, u)‖ ≤ r) →
      ∃ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' (s - m), IsCompactOperator K ∧
        ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) - K‖ ≤ C * r := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- In dimension `0` all principal symbols vanish, so all extensions are compact.
    refine ⟨0, le_rfl, fun P hP r _ _ ↦ ⟨_,
      isCompactOperator_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq_zero hP
        hψ hρψ (fun x ξ ↦ ?_) s,
      ContinuousLinearMap.opNorm_le_bound _ (zero_mul r).ge fun x ↦ by simp⟩⟩
    have hξ : ξ = 0 := by
      ext v
      rw [show v = 0 from Subsingleton.elim (α := CoordinateSpace 0) v 0, map_zero, map_zero]
    rw [hξ, sectionClassicalPrincipalSymbol_zero_covector]
  · have : NeZero n := ⟨hn⟩
    exact (exists_essentialNorm_bounds hψ hρψ hφ hχφ m s).2 hc T T' hθ hθT

end Main

end TauCeti
