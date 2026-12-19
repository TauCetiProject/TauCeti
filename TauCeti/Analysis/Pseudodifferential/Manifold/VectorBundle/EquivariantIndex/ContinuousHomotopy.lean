/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Equivariant
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Positivity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Positivity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Approximation
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.MeasureTheory.Measure.Haar.Basic

/-!
# The equivariant index along continuous homotopies of invariant symbols

Let a compact Lie group `G` act on a compact manifold `M`, preserving a measure `μ` with a smooth
positive density, and on Hermitian bundles `E`, `F` over `M` by fibrewise linear isometries. The
equivariant index `[ker P] - [coker P]` of an equivariant elliptic classical pseudodifferential
operator `P : Γ(E) → Γ(F)` (`TauCeti.sectionChartSobolevEquivariantIndex`) is invariant along
jointly smooth homotopies of principal symbols
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_contDiffOn_homotopy`). This file shows that it
is invariant along homotopies `p ↦ H p` of invariant elliptic symbols that are merely continuous
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy`). For that theorem only the
ends `H 0` and `H 1` need to be principal symbols. Straight lines through symbols that are only
continuous, such as the homotopy from the uncut external product of two symbols to its cut-off
version, are homotopies of this kind. This is the equivariant form of
`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`.

The ends need not even be principal symbols: it suffices that the principal symbols of the two
operators are *positive relative to* `H 0` and `H 1` in the sense below
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos`). A
principal symbol `σ` is positive relative to `H 0` when `0 < re ⟪H 0 (x, ξ) v, σ(x, ξ) v⟫` for every
nonzero covector `ξ` and every `v ≠ 0`. This holds in particular when `σ` is closer to `H 0` than
`H 0` is to `0`, `‖σ(x, ξ) v - H 0 (x, ξ) v‖ < ‖H 0 (x, ξ) v‖` for `v ≠ 0`
(`TauCeti.re_inner_pos_of_norm_sub_lt`). So `H 0` may be a continuous symbol that is not smooth,
such as the uncut external product `A` of two symbols, and the operator at that end may be any
equivariant operator whose principal symbol is that close to it. Positivity relative to an invariant
family survives Haar averaging, so the operator at that end may also be the Haar average of an
operator that is not equivariant
(`TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral`). This is how
an equivariant elliptic operator is compared with the averages of non-equivariant approximations
whose principal symbols approach a continuous invariant symbol: the straight line from the averaged
principal symbol to `H 0`, followed by the homotopy `H`, consists of elliptic symbols.

## The argument

Without a group, the intermediate symbols are replaced by nearby smooth ones
(`TauCeti.exists_mem_forall_dist_chartFrameReading_lt`). These need not be invariant, and they
must be: every symbol compared along the way has to be the principal symbol of an equivariant
operator. Averaging over `G` makes them invariant, but an average of symbols close to `H p` need not
be close to `H p` in the chart readings, which the action of `G` moves around. Closeness is
replaced by a condition the action preserves. Call a family `S` *positive relative to* `H p` if

`0 < re ⟪H p (x, ξ) v, S (x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`,

for the Hermitian inner products of the fibres of `F`.

* **Positivity is open in the readings.** There are margins `δᵢ > 0`, one for each chart of a
  finite atlas with cutoffs `θᵢ`, such that a family whose readings at unit frequencies over the
  support of `θᵢ` are within `δᵢ` of those of `H p` is positive relative to `H p`, for every
  `p ∈ [0, 1]`. This compares the Hermitian norms of the fibres with the norms of the frames over
  the compact supports of the cutoffs
  (`TauCeti.exists_forall_dist_chartFrameReading_lt_re_inner_pos_of_abs_sub_lt`), and uses
  homogeneity to pass from unit frequencies to all covectors
  (`TauCeti.re_inner_pos_of_forall_norm_eq_one`).
* **Averaging keeps positivity.** If `H p` is invariant and `σ_m(B)` is positive relative to `H p`,
  then so is the principal symbol of the Haar average of `B`
  (`TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`): it is the
  average of the moved principal symbols of `B`, each of which is positive relative to the moved
  `H p`, that is to `H p` itself, since the action is isometric.
* **Positivity is convex.** If `S₀` and `S₁` are positive relative to `H p`, every point
  `(1 - τ) S₀ + τ S₁` of the segment between them is injective, hence bijective, at nonzero
  covectors (`TauCeti.bijective_smul_add_smul_of_forall_re_inner_pos`).

For each `p ∈ [0, 1]` take a classical operator `B p` with principal symbol within `δᵢ / 2` of
`H p` and its Haar average `Q p`, an equivariant classical operator. For `p` close to `p₀` the
readings of `H p` and `H p₀` are within `δᵢ / 2`, so the principal symbols of `Q p` and `Q p₀` are
both positive relative to `H p₀`. The segment between them consists of elliptic symbols, so `Q p`
and `Q p₀` have the same equivariant index
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_segment`). The equivariant index of `Q p` is
therefore locally constant on `[0, 1]`, hence constant, and the same comparison joins `P` to `Q 0`
and `R` to `Q 1`.

## Main results

* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy`: the equivariant index
  is invariant along continuous homotopies of invariant elliptic principal symbols.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos`: two
  equivariant operators whose principal symbols are positive relative to the ends of such a
  homotopy have the same equivariant index.
* `TauCeti.exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral`:
  the same holds for the Haar average of an operator whose principal symbol is positive relative to
  the start of the homotopy.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.5)–(5.6) (averaging over a compact group) and §6, (6.2) (homotopy invariance of
  the index in the symbol).
-/

public section

noncomputable section

open Bundle Set Metric Filter MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions Topology InnerProductSpace

namespace TauCeti

open Bundle.Trivialization (chartFrameReading chartFrameReading_apply frameReading_apply)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {m : ℝ}

/-! ### Averaging over a compact group -/

section Average

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν]
  {α : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {κF : ∀ (g : G) (x : M), F ((α g).symm x) →L[ℂ] F x}
  {κE : ∀ (g : G) (y : M), E y →L[ℂ] E ((α g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [FiniteDimensional ℂ W] [CompactSpace M] [NeZero n] [TopologicalSpace G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The fibre maps `κF g x`, which act on sections as the isometries `Ψ g x`, preserve the
Hermitian norms. -/
private theorem norm_apply_eq_of_forall_apply_eq [MulAction G M]
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x) (Ψ : IsometricBundleAction ℂ W F G)
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (g : G) (x : M) (f : F ((α g).symm x)) : ‖κF g x f‖ = ‖f‖ := by
  obtain ⟨s, hs, hsf⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, CoordinateSpace n) W ∞ f
  have h := hκFΨ g ⟨s, hs⟩ x
  simp only [ContMDiffSection.coeFn_mk] at h
  rw [← hsf, h, LinearIsometry.norm_map, hαG]

/-- **Equivariant operators positive relative to an invariant homotopy.** Let a compact group `G`
act as in `TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`, the
diffeomorphisms `α g` acting as `g` and the fibre maps `κF g x` as the isometries `Ψ g x`, and let
`p ↦ H p`, `p ∈ [0, 1]`, be a continuous homotopy of invariant elliptic families of linear maps.
Then there are `η > 0` and equivariant classical pseudodifferential operators `Q p`,
`p ∈ [0, 1]`, of order `m` such that the principal symbol of `Q p` is positive relative to `H p₀`
whenever `|p - p₀| < η`: `0 < re ⟪H p₀ (x, ξ) v, σ_m(Q p)(x, ξ) v⟫` for every nonzero covector `ξ`
and every `v ≠ 0`. Each `Q p` is the Haar average of an operator whose principal symbol is close
to `H p` in the readings of a finite atlas. -/
private theorem exists_forall_re_inner_sectionClassicalPrincipalSymbol_pos
    [ContinuousFiberNorm W F] [MulAction G M] [MeasurableMul G] [ν.IsMulLeftInvariant]
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
        (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
      H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
    (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
    (hHG : ∀ p ∈ Icc (0 : ℝ) 1, ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (w : E x), κF g x (H p ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = H p x ξ w) :
    ∃ η > 0, ∃ Q : Icc (0 : ℝ) 1 →
        (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ p, Q p ∈ sectionClassicalPseudodifferentialOperators m) ∧
      (∀ p (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q p v y = Ψ g y (Q p u (g⁻¹ • y))) ∧
      ∀ p₀ p : Icc (0 : ℝ) 1, |(p : ℝ) - p₀| < η →
        ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
          0 < RCLike.re ⟪H p₀ x ξ v, sectionClassicalPrincipalSymbol m (Q p) x ξ v⟫_ℂ := by
  have hκFn := norm_apply_eq_of_forall_apply_eq hαG Ψ hκFΨ
  -- Charts with cutoffs summing to `1`, each over the base sets of trivializations of `E`, `F`.
  obtain ⟨N, x₀, θ, hθU, hθ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one_of_mem_nhds
    (E := CoordinateSpace n) (M := M)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x _ ↦ inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  have hc (i : Fin N) : chartAt (CoordinateSpace n) (x₀ i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (x₀ i)
  have hθ' (x : M) := hθ x (mem_univ x)
  have hθT (i : Fin N) := (hθU i).2
  set T := fun i ↦ trivializationAt V E (x₀ i)
  set T' := fun i ↦ trivializationAt W F (x₀ i)
  -- The readings of `H` are continuous, with margins of positivity `δᵢ` along steps `η`.
  have hHc (i : Fin N) : ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading (T i) (T' i) (chartAt (CoordinateSpace n) (x₀ i)) (H q.1) q.2)
      (Icc 0 1 ×ˢ (tsupport (θ i) ×ˢ sphere 0 1)) :=
    (continuousOn_chartFrameReading (hc i) (T i) (T' i) (hθT i) hH).mono
      (prod_mono subset_rfl (prod_mono subset_rfl fun u hu ↦ ne_zero_of_mem_unit_sphere ⟨u, hu⟩))
  obtain ⟨δ, hδ, η, hη, hδη⟩ :=
    exists_forall_dist_chartFrameReading_lt_re_inner_pos_of_abs_sub_lt hc T T' hθT hHc hHb
  -- At each parameter, a classical operator `B p` with principal symbol within `δᵢ` of `H p`.
  choose B hB hBH using fun p : Icc (0 : ℝ) 1 ↦ exists_mem_forall_dist_chartFrameReading_lt hc T T'
    hθ' hθT (hHh p p.property)
    (fun i ↦ (hHc i).comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq ↦ ⟨p.property, hq⟩) hδ
  -- Its Haar average `Q p`, an equivariant classical operator.
  choose Q hQ hQint hQG using fun p : Icc (0 : ℝ) 1 ↦
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq
      ν hα hκF hκE σ hσ Φ Ψ hκFΨ hσΦ (hB p)
  have hQavg (p : Icc (0 : ℝ) 1) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (f : F x →L[ℂ] ℂ) :
      f (Q p s x) = ∫ g, f (κF g x (B p (σ g s) ((α g).symm x))) ∂ν := by
    simp only [hκFΨ]
    exact (hQint p s x f).2
  -- Near `p₀`, the principal symbol of `Q p` is positive relative to `H p₀`.
  have hpos (p₀ p : Icc (0 : ℝ) 1) (hp : |(p : ℝ) - p₀| < η) (x : M)
      (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x) (hv : v ≠ 0) :
      0 < RCLike.re ⟪H p₀ x ξ v, sectionClassicalPrincipalSymbol m (Q p) x ξ v⟫_ℂ := by
    refine re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral ν hα hκF hκE
      hσ (hB p) (hQavg p) hκFn (hHG p₀ p₀.property) (fun x ξ hξ ↦ (hHb p₀ p₀.property x ξ hξ).1)
      (fun x ξ hξ v hv ↦ ?_) x hξ hv
    exact re_inner_pos_of_forall_norm_eq_one hc (hHh p₀ p₀.property)
      (fun x ξ r hr ↦ sectionClassicalPrincipalSymbol_smul_covector x ξ hr)
      (fun i y hy u hu ↦ hδη p₀ p₀.property p p.property hp i y hy u hu _ (hBH p i y hy u hu))
      (hθ' x) hξ hv
  exact ⟨η, hη, Q, hQ, hQG, hpos⟩

end Average

/-! ### Homotopy invariance of the equivariant index -/

section Invariance

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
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
  (hm : 0 ≤ m)
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [MulAction G M] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G]
  (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
  (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)

section Homotopy

variable
  {α : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
    fun p : G × M ↦ (α p.1).symm p.2)
  (hαG : ∀ g x, (α g).symm x = g⁻¹ • x)
  {κF : ∀ (g : G) (x : M), F ((α g).symm x) →L[ℂ] F x}
  (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
          (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
        {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
  {κE : ∀ (g : G) (y : M), E y →L[ℂ] E ((α g).symm y)}
  (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
          (κE p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
  (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
  (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
  (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
    κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
  (hσΦ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
  (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
  {H : ℝ → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
  (hH : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
    (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
    (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
    ContinuousOn (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
        (H q.1 x ξ (t₀.symm x v)))) e₀ q.2)
      (Icc 0 1 ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
  (hHh : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ (r : ℝ), 0 < r →
    H p x (r • ξ) = ((r ^ m : ℝ) : ℂ) • H p x ξ)
  (hHb : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 → Function.Bijective (H p x ξ))
  (hHG : ∀ p ∈ Icc (0 : ℝ) 1, ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    (w : E x), κF g x (H p ((α g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
      (κE g x w)) = H p x ξ w)
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
  (hRe : IsSectionClassicalElliptic m R)
  (hRG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, R v y = Ψ g y (R u (g⁻¹ • y)))

include hα hαG hκF hκE hσ hκFΨ hσΦ hH hHh hHb hHG

/-- **The equivariant index of operators positive relative to the ends of a continuous homotopy of
invariant symbols** (Atiyah–Singer, (6.2), for a compact group). Let a compact Lie group `G` act on
a compact manifold `M` of positive dimension, preserving `μ`, through diffeomorphisms `α g` with
`(α g)⁻¹ x = g⁻¹ • x`, and on the Hermitian bundles `E`, `F` by fibrewise linear isometries `Φ`,
`Ψ`, with strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`. Read the actions
through fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and `κE g x : E_x → E_{(α g)⁻¹ x}` smooth in
trivializations jointly in `g` and the point, as for the Haar averages of operators
(`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq` in
`TauCeti`).

Let `p ↦ H p`, `p ∈ [0, 1]`, be a family of linear maps `H p (x, ξ) : E_x → F_x` indexed by
covectors, positively homogeneous of degree `m` and bijective at every nonzero covector, whose
readings in all trivializations, read in every chart of the maximal atlas, depend continuously on
the parameter, the position and the nonzero frequency, and which are invariant:
`κF g x ∘ H p ((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = H p (x, ξ)`. No smoothness is assumed. If
equivariant elliptic classical pseudodifferential operators `P, R : Γ(E) → Γ(F)` of order `m ≥ 0`
have principal symbols positive relative to `H 0` and `H 1`,

`0 < re ⟪H 0 (x, ξ) v, σ_m(P)(x, ξ) v⟫` and `0 < re ⟪H 1 (x, ξ) v, σ_m(R)(x, ξ) v⟫`

for every nonzero covector `ξ` and every `v ≠ 0`, then they have the same equivariant index. The
ends `H 0` and `H 1` need not be principal symbols. A principal symbol closer to `H 0` than `H 0`
is to `0`, `‖σ_m(P)(x, ξ) v - H 0 (x, ξ) v‖ < ‖H 0 (x, ξ) v‖` for `v ≠ 0`, is positive relative to
it (`TauCeti.re_inner_pos_of_norm_sub_lt`), and so is `H 0` itself. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hPH : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
      0 < RCLike.re ⟪H 0 x ξ v, sectionClassicalPrincipalSymbol m P x ξ v⟫_ℂ)
    (hRH : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
      0 < RCLike.re ⟪H 1 x ξ v, sectionClassicalPrincipalSymbol m R x ξ v⟫_ℂ) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG hR hRe hΦ hRG hcE hcF := by
  -- Average over the normalized Haar measure of `G`.
  borelize G
  obtain ⟨η, hη, Q, hQ, hQG, hpos⟩ := exists_forall_re_inner_sectionClassicalPrincipalSymbol_pos
    (Measure.haarMeasure ⊤) hα hαG hκF hκE hσ Φ Ψ hκFΨ hσΦ hH hHh hHb hHG
  -- Maps positive relative to `H p₀` are joined by straight lines of bijections.
  have (x : M) : FiniteDimensional ℂ (F x) := VectorBundle.finiteDimensional ℂ W F x
  have hseg (p₀ : Icc (0 : ℝ) 1)
      {S₀ S₁ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
      (h₀ : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪H p₀ x ξ v, S₀ x ξ v⟫_ℂ)
      (h₁ : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 → 0 < RCLike.re ⟪H p₀ x ξ v, S₁ x ξ v⟫_ℂ)
      (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
      (hξ : ξ ≠ 0) :=
    bijective_smul_add_smul_of_forall_re_inner_pos (hHb p₀ p₀.property) h₀ h₁ hτ x hξ
  have hself (p : Icc (0 : ℝ) 1) : |(p : ℝ) - p| < η := by simpa using hη
  have hQe (p : Icc (0 : ℝ) 1) : IsSectionClassicalElliptic m (Q p) :=
    isSectionClassicalElliptic_of_re_inner_pos (hHb p p.property) (hpos p p (hself p))
  -- The equivariant index of `Q p` is locally constant, hence constant, on `[0, 1]`.
  set f : Icc (0 : ℝ) 1 → contRepRing ℂ G := fun p ↦
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
      (hQ p) (hQe p) hΦ (hQG p) hcE hcF
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun p₀ ↦ ?_
    filter_upwards [Metric.ball_mem_nhds p₀ hη] with p hp
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hp
    exact (sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ hm Φ Ψ hμG (hQ p₀) (hQe p₀) (hQ p) (hQe p) hΦ (hQG p₀) (hQG p) hcE hcF
      (hseg p₀ (hpos p₀ p₀ (hself p₀)) (hpos p₀ p hp))).symm
  -- The ends: `P` and `Q 0`, and `R` and `Q 1`, are joined by straight lines of bijections.
  set p₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  set p₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hP₀ := sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hPe (hQ p₀) (hQe p₀) hΦ hPG (hQG p₀) hcE hcF
    (hseg p₀ hPH (hpos p₀ p₀ (hself p₀)))
  have hR₁ := sectionChartSobolevEquivariantIndex_eq_of_segment hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hR hRe (hQ p₁) (hQe p₁) hΦ hRG (hQG p₁) hcE hcF
    (hseg p₁ hRH (hpos p₁ p₁ (hself p₁)))
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  exact hP₀.trans ((hf.apply_eq_of_preconnectedSpace p₀ p₁).trans hR₁.symm)

/-- **Homotopy invariance of the equivariant index along continuous homotopies of invariant
principal symbols** (Atiyah–Singer, (6.2), for a compact group). In the setting of
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos`, let
`p ↦ H p`, `p ∈ [0, 1]`, be a continuous homotopy of invariant families of linear maps
`H p (x, ξ) : E_x → F_x`, positively homogeneous of degree `m` and bijective at every nonzero
covector; no smoothness is assumed. If equivariant elliptic classical pseudodifferential operators
`P, R : Γ(E) → Γ(F)` of order `m ≥ 0` have principal symbols `H 0` and `H 1` at nonzero
covectors, then they have the same equivariant index. This is the equivariant form of
`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hPH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m P x ξ = H 0 x ξ)
    (hRH : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol m R x ξ = H 1 x ξ) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP hPe hΦ hPG hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG hR hRe hΦ hRG hcE hcF := by
  -- A bijection is positive relative to itself.
  have hHpos (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (x : M)
      (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x) (hv : v ≠ 0) :
      0 < RCLike.re ⟪H p x ξ v, H p x ξ v⟫_ℂ :=
    re_inner_self_pos.2 fun h ↦ hv ((hHb p hp x ξ hξ).1 (h.trans (map_zero _).symm))
  exact sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos hμ he ψ t ρ hρ
    b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hα hαG hκF hκE σ hσ hκFΨ hσΦ hΦ hcE hcF hH hHh hHb
    hHG hR hRe hRG hP hPe hPG
    (fun x ξ hξ v hv ↦ by rw [hPH x ξ hξ]; exact hHpos 0 (left_mem_Icc.2 zero_le_one) x ξ hξ v hv)
    (fun x ξ hξ v hv ↦ by rw [hRH x ξ hξ]; exact hHpos 1 (right_mem_Icc.2 zero_le_one) x ξ hξ v hv)

/-- **The Haar average of an operator positive relative to the start of a continuous homotopy of
invariant symbols.** In the setting of
`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos`, let
`p ↦ H p`, `p ∈ [0, 1]`, be a continuous homotopy of invariant families of linear maps
`H p (x, ξ) : E_x → F_x`, positively homogeneous of degree `m` and bijective at every nonzero
covector. Let `P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m ≥ 0`, not
necessarily equivariant, whose principal symbol is positive relative to `H 0`:
`0 < re ⟪H 0 (x, ξ) v, σ_m(P)(x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`. Let `Q`
be an equivariant classical pseudodifferential operator of order `m` which is an average of `P` for
a probability measure `ν` on `G`,

`φ (Q s x) = ∫ φ (Ψ g x (P (σ g s) (g⁻¹ • x))) dν(g)`

for every smooth section `s` and every continuous linear functional `φ` on `F_x`, such as the Haar
average of `P`
(`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq` in
`TauCeti`). If an equivariant elliptic classical operator `R` of order `m` has principal symbol
positive relative to `H 1`, then `Q` is elliptic and has the equivariant index of `R`. -/
theorem exists_sectionChartSobolevEquivariantIndex_eq_of_forall_apply_eq_integral
    [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPH : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
      0 < RCLike.re ⟪H 0 x ξ v, sectionClassicalPrincipalSymbol m P x ξ v⟫_ℂ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQP : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    (hQG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, Q v y = Ψ g y (Q u (g⁻¹ • y)))
    (hRH : ∀ x ξ, ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
      0 < RCLike.re ⟪H 1 x ξ v, sectionClassicalPrincipalSymbol m R x ξ v⟫_ℂ) :
    ∃ hQe : IsSectionClassicalElliptic m Q,
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
        hμG hQ hQe hΦ hQG hcE hcF =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hR hRe hΦ hRG hcE hcF := by
  -- Averaging keeps positivity relative to the invariant bijections `H 0`.
  have hQH (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) (v : E x)
      (hv : v ≠ 0) :
      0 < RCLike.re ⟪H 0 x ξ v, sectionClassicalPrincipalSymbol m Q x ξ v⟫_ℂ := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    refine re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral ν hα hκF hκE
      hσ hP (fun s x φ ↦ ?_) (norm_apply_eq_of_forall_apply_eq hαG Ψ hκFΨ) (hHG 0 h0)
      (fun x ξ hξ ↦ (hHb 0 h0 x ξ hξ).1) hPH x hξ hv
    simp only [hκFΨ]
    exact hQP s x φ
  have hQe := isSectionClassicalElliptic_of_re_inner_pos
    (hHb 0 (left_mem_Icc.2 zero_le_one)) hQH
  exact ⟨hQe, sectionChartSobolevEquivariantIndex_eq_of_continuous_homotopy_of_re_inner_pos hμ he ψ
    t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG hα hαG hκF hκE σ hσ hκFΨ hσΦ hΦ hcE hcF hH
    hHh hHb hHG hR hRe hRG hQ hQe hQG hQH hRH⟩

end Homotopy

end Invariance

end TauCeti
