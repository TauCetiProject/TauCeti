/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Topology
public import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Reading
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Elliptic
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.UnitFrequency
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Ellipticity along continuous families of principal symbols

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`. The principal symbols of the classical
pseudodifferential operators `Γ(E) → Γ(F)` of order `m` are the smooth positively homogeneous
`Hom(E, F)`-valued symbols of degree `m` on the cotangent bundle
(`TauCeti.sectionHomogeneousCotangentSymbols`). A family `y ↦ a y` of them, indexed by a
topological space `X`, is *continuous* when all its readings
`θ(e x) χ(x) ψ(x) ℓ(t'ₓ (a_y(x, ξ) (t⁻¹ₓ v)))` in trivializations `t`, `t'`, read in a chart `e` of
the maximal atlas and localized by cutoffs `θ`, `χ`, `ψ`
(`OpenPartialHomeomorph.chartHomogeneousSymbol`), depend continuously on `y` as homogeneous symbols
on `ℝⁿ`. This is the continuity under which the index of elliptic operators is invariant
(`isLocallyConstant_index_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq` in
`TauCeti`).

This file shows that ellipticity propagates along such families.

* **Ellipticity is open in the parameter.** If `a y₀` is bijective at every nonzero covector at
  `x₀`, then `a y` is bijective at every nonzero covector at `x` for all `(y, x)` near `(y₀, x₀)`
  (`TauCeti.eventually_forall_bijective_of_continuous_chartHomogeneousSymbol`). In a chart at `x₀`
  and frames of `E` and `F` over it, the readings of `a y` assemble into a continuous family of
  matrix-valued homogeneous symbols on `ℝⁿ`, whose invertibility is open in the parameter and the
  position (`TauCeti.HomogeneousSymbol.eventually_forall_isInvertible_coefficient_of_continuousOn`).
* **Short segments are elliptic.** If `a y₀` is bijective at every nonzero covector over a compact
  set `K`, then for every `y` near `y₀` the whole straight-line homotopy
  `(1 - τ) a y₀ + τ a y`, `τ ∈ [0, 1]`, is bijective at every nonzero covector over `K`
  (`TauCeti.eventually_forall_bijective_smul_add_smul_of_isCompact`). This follows from the first
  statement applied to the family `(y, τ) ↦ (1 - τ) a y₀ + τ a y`, by compactness of
  `[0, 1] × K`.

On a compact manifold the second statement reduces the invariance of an index along a continuous
family of elliptic principal symbols to its invariance along straight-line homotopies. That is how
the equivariant index is shown to be locally constant along such families
(`isLocallyConstant_sectionChartSobolevEquivariantIndex_of_sectionClassicalPrincipalSymbol_eq` in
`TauCeti`), where the operators realizing the family must all be equivariant.

For families that are not smooth, ellipticity is read off a margin of invertibility instead: if the
readings of two positively homogeneous families at unit frequencies, in the charts and frames of a
partition of unity, are within margins `δᵢ` of those of one family `G` such that every matrix within
`δᵢ` of a reading of `G` is invertible, then the straight line between them is bijective at every
nonzero covector
(`TauCeti.bijective_smul_add_smul_of_dist_lt`).

## Main results

* `TauCeti.eventually_forall_bijective_of_continuous_chartHomogeneousSymbol`: ellipticity of a
  continuous family of principal symbols is open in the parameter and the point.
* `TauCeti.continuous_chartHomogeneousSymbol_smul_add_smul`: the straight-line homotopy
  `(y, τ) ↦ (1 - τ) a y₀ + τ a y` of a continuous family is a continuous family.
* `TauCeti.eventually_forall_bijective_smul_add_smul_of_isCompact`: over a compact set, the
  straight-line homotopy from an elliptic member of a continuous family to every nearby member is
  elliptic.
* `TauCeti.exists_forall_isInvertible_of_dist_chartFrameReading_lt`: the readings of an elliptic
  family over a compact set of parameters at unit frequencies have a uniform margin of
  invertibility.
* `TauCeti.bijective_smul_add_smul_of_dist_lt`: convex combinations of two families whose readings
  in charts and frames (`Bundle.Trivialization.chartFrameReading`) are within a margin of
  invertibility of an elliptic family are bijective at nonzero covectors.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (homotopies of elliptic symbols).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Distributions Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {m : ℝ} {X : Type*} [TopologicalSpace X] {a : X → sectionHomogeneousCotangentSymbols n V E W F m}

/-! ### Readings in a chart and frames -/

section Reading

variable (e : OpenPartialHomeomorph M (CoordinateSpace n))
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (t : Trivialization V (π V E))
  [MemTrivializationAtlas t] (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (σ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hσE : tsupport σ ⊆ t.baseSet)
  (hσF : tsupport σ ⊆ t'.baseSet)

/-- The matrix-valued homogeneous symbol on `ℝⁿ` assembled from the readings of a principal symbol
`s` in the chart `e` and the trivializations `t`, `t'`, localized by `θ` and `σ`: its entry in the
bases `Module.finBasis` is the reading `θ(y) σ(x)² ℓⱼ(t'ₓ (s(x, ξ) (t⁻¹ₓ bᵢ)))`, `x = e⁻¹ y`, for
the coordinate functionals `ℓⱼ`. -/
private def frameReading (s : sectionHomogeneousCotangentSymbols n V E W F m) :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m :=
  ∑ i, ∑ j, (e.chartHomogeneousSymbol he θ
      (mem_sectionHomogeneousCotangentSymbols_iff.1 s.property t σ hσE (Module.finBasis ℂ V i) t' σ
        hσF (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ W).coord j)))).map
    (((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).smulRight
      ((LinearMap.toContinuousLinearMap ((Module.finBasis ℂ V).coord i)).smulRight
        (Module.finBasis ℂ W j))).restrictScalars ℝ)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℂ V E] in
/-- The readings of a continuous family of principal symbols are jointly continuous in the
parameter, the position and the frequency at nonzero frequencies. -/
private theorem continuousOn_frameReading_coefficient
    (ha : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)),
      Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (a y).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀
          ℓ)) :
    ContinuousOn (fun p : X × (CoordinateSpace n × CoordinateSpace n) ↦
      (frameReading e he θ t t' σ hσE hσF (a p.1)).coefficient p.2) (univ ×ˢ {p | p.2 ≠ 0}) := by
  simp only [frameReading, HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
    HomogeneousSymbol.coefficient_map]
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
  have h := HomogeneousSymbol.continuous_iff_forall_continuousOn_iteratedFDeriv.1
    (ha t σ hσE (Module.finBasis ℂ V i) t' σ hσF
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ W).coord j)) e he θ) 0
  refine (ContinuousLinearMap.continuous _).comp_continuousOn
    (((continuousMultilinearCurryFin0 ℝ (CoordinateSpace n × CoordinateSpace n)
      (ℂ →L[ℂ] ℂ)).continuous.comp_continuousOn h).congr fun p _ ↦ ?_)
  simp

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Where the cutoffs are `1`, the reading of a principal symbol `s` at `(e x, η)` is `s` at the
covector `⟪η, ·⟫ ∘ de_x` between the frame isomorphisms. -/
private theorem coe_frameReading_coefficient (s : sectionHomogeneousCotangentSymbols n V E W F m)
    {x : M} (hx : x ∈ e.source) (hxE : x ∈ t.baseSet) (hxF : x ∈ t'.baseSet) (hθx : θ (e x) = 1)
    (hσx : σ x = 1) (η : CoordinateSpace n) :
    ((frameReading e he θ t t' σ hσE hσF s).coefficient (e x, η) : V → W) =
      t'.continuousLinearEquivAt ℂ x hxF ∘
        (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x
          ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x)) ∘
        (t.continuousLinearEquivAt ℂ x hxE).symm := by
  funext v
  -- Write `g` for `s` at `(x, ⟪η, ·⟫ ∘ de_x)` read in the frames, so that the right-hand side is
  -- `g v`.
  set g : V →ₗ[ℂ] W := (t'.continuousLinearEquivAt ℂ x hxF).toLinearMap ∘ₗ
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x
      ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x)) ∘ₗ
    (t.continuousLinearEquivAt ℂ x hxE).symm.toLinearMap
  refine Eq.trans (b := g v) ?_ (by
    simp only [g, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv])
  simp only [frameReading, HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
    HomogeneousSymbol.coefficient_map]
  -- The readings of `s` at `(e x, η)` are the matrix coefficients of `g`.
  have hrg (i j) : ContinuousLinearMap.apply ℂ ℂ (1 : ℂ) ((e.chartHomogeneousSymbol he θ
      (mem_sectionHomogeneousCotangentSymbols_iff.1 s.property t σ hσE (Module.finBasis ℂ V i) t' σ
        hσF (LinearMap.toContinuousLinearMap ((Module.finBasis ℂ W).coord j)))).coefficient
        (e x, η)) = (Module.finBasis ℂ W).repr (g (Module.finBasis ℂ V i)) j := by
    simp only [ContinuousLinearMap.apply_apply,
      OpenPartialHomeomorph.chartHomogeneousSymbol_coefficient, chartCotangentSymbol_apply]
    rw [e.left_inv hx]
    simp [g, hθx, hσx, t'.coe_continuousLinearEquivAt_eq, t.symm_continuousLinearEquivAt_eq,
      t.symmL_apply hxE]
  -- Expand `v` in the basis `bᵢ` of `V` and each `g bᵢ` in the basis of `W`.
  conv_rhs => rw [← (Module.finBasis ℂ V).sum_repr v, map_sum]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply, hrg]
  simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← (Module.finBasis ℂ W).sum_repr (g (Module.finBasis ℂ V i)), Finset.smul_sum]
  simp only [smul_smul, mul_comm]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Where the cutoffs are `1`, the reading of a principal symbol `s` at `(e x, η)` is invertible
exactly when `s` is bijective at the covector `⟪η, ·⟫ ∘ de_x`. -/
private theorem isInvertible_frameReading_coefficient_iff
    (s : sectionHomogeneousCotangentSymbols n V E W F m) {x : M} (hx : x ∈ e.source)
    (hxE : x ∈ t.baseSet) (hxF : x ∈ t'.baseSet) (hθx : θ (e x) = 1) (hσx : σ x = 1)
    (η : CoordinateSpace n) :
    ((frameReading e he θ t t' σ hσE hσF s).coefficient (e x, η)).IsInvertible ↔
      Function.Bijective
        ((s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x
          ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x))) := by
  have hA (v : V) : (frameReading e he θ t t' σ hσE hσF s).coefficient (e x, η) v =
      t'.continuousLinearMapAt ℂ x
        ((s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x
          ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x)) (t.symm x v)) := by
    simp [coe_frameReading_coefficient e he θ t t' σ hσE hσF s hx hxE hxF hθx hσx,
      t'.coe_continuousLinearEquivAt_eq, t.symm_continuousLinearEquivAt_eq, t.symmL_apply hxE]
  exact ⟨fun h ↦ t.bijective_of_isInvertible_conj hxE hxF h hA,
    fun h ↦ t.isInvertible_of_bijective_conj hxE hxF h hA⟩

end Reading

/-! ### Ellipticity along continuous families -/

/-- **Ellipticity is open along continuous families of principal symbols.** Let `y ↦ a y` be a
family of smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m` whose readings
`χ(x) ψ(x) ℓ(t'ₓ (a_y(x, ξ) (t⁻¹ₓ v)))` in all trivializations, read in every chart of the maximal
atlas and localized by every cutoff, depend continuously on `y` as homogeneous symbols. If `a y₀` is
bijective at every nonzero covector at `x₀`, then `a y` is bijective at every nonzero covector at
`x` for all `(y, x)` near `(y₀, x₀)`. -/
theorem eventually_forall_bijective_of_continuous_chartHomogeneousSymbol
    (ha : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)),
      Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (a y).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀
          ℓ))
    {y₀ : X} {x₀ : M}
    (h₀ : ∀ ξ, ξ ≠ 0 → Function.Bijective
      ((a y₀ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x₀ ξ)) :
    ∀ᶠ p in 𝓝 (y₀, x₀), ∀ ξ, ξ ≠ 0 → Function.Bijective
      ((a p.1 : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
        p.2 ξ) := by
  -- A chart `e` of the maximal atlas at `x₀` over which both bundles are trivial.
  obtain ⟨e, he, hx₀, hE, hF⟩ :=
    exists_mem_maximalAtlas_source_subset_baseSet 𝓘(ℝ, CoordinateSpace n) ∞ V E W F x₀
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  -- A cutoff `σ` on `M` equal to `1` near `x₀` and supported in the chart source, and a cutoff `θ`
  -- in the chart equal to `1` near `e x₀`.
  obtain ⟨σ, hσ, hσ1, -, hσs, -⟩ := isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset
    𝓘(ℝ, CoordinateSpace n) e.open_source (singleton_subset_iff.2 hx₀)
  rw [nhdsSet_singleton] at hσ1
  let σ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨σ, hσ⟩
  have hσE : tsupport σ' ⊆ (trivializationAt V E x₀).baseSet := hσs.trans hE
  have hσF : tsupport σ' ⊆ (trivializationAt W F x₀).baseSet := hσs.trans hF
  obtain ⟨θ, hθ⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) (e.map_source hx₀)
  -- Read in the chart and the frames, `a y₀` is invertible at `e x₀` at every nonzero frequency,
  -- hence `a y` is at `e x` for `(y, x)` near `(y₀, x₀)`.
  have h₀' (η : CoordinateSpace n) (hη : η ≠ 0) :
      ((frameReading e he θ _ _ σ' hσE hσF (a y₀)).coefficient (e x₀, η)).IsInvertible :=
    (isInvertible_frameReading_coefficient_iff e he θ _ _ σ' hσE hσF _ hx₀ (hE hx₀) (hF hx₀)
      hθ.self_of_nhds hσ1.self_of_nhds η).2
        (h₀ _ ((innerSL_comp_mvfderiv_eq_zero_iff he₁ hx₀).not.2 hη))
  have hev := HomogeneousSymbol.eventually_forall_isInvertible_coefficient_of_continuousOn
    (a := fun y ↦ frameReading e he θ _ _ σ' hσE hσF (a y))
    (continuousOn_frameReading_coefficient e he θ _ _ σ' hσE hσF ha) h₀'
  have hcont : ContinuousAt (fun p : X × M ↦ (p.1, e p.2)) (y₀, x₀) :=
    continuousAt_fst.prodMk ((e.continuousAt hx₀).comp continuousAt_snd)
  filter_upwards [hcont.eventually hev,
    continuousAt_snd.eventually (e.open_source.mem_nhds hx₀),
    continuousAt_snd.eventually ((e.continuousAt hx₀).eventually hθ),
    continuousAt_snd.eventually hσ1] with p hp hpe hpθ hpσ ξ hξ
  -- The covector `ξ` is `⟪η, ·⟫ ∘ de_x` for the frequency `η` dual to `ξ ∘ (de_x)⁻¹`.
  have h := (isInvertible_frameReading_coefficient_iff e he θ _ _ σ' hσE hσF _ hpe (hE hpe)
    (hF hpe) hpθ hpσ _).1 (hp _ (toDual_symm_comp_inverse_mvfderiv_ne_zero he₁ hpe hξ))
  rwa [innerSL_toDual_symm_comp_inverse_mvfderiv he₁ hpe ξ] at h

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [VectorBundle ℂ V E] [FiniteDimensional ℂ W] in
/-- **Straight-line homotopies of continuous families are continuous.** The readings of the family
`(y, τ) ↦ (1 - τ) a y₀ + τ a y` are continuous in `(y, τ)`: each reading is continuous in
`(y, τ)` as soon as the same reading of `a` is continuous in `y`, since the readings are linear in
the symbol (`OpenPartialHomeomorph.chartHomogeneousSymbol_add`,
`OpenPartialHomeomorph.chartHomogeneousSymbol_smul`). -/
theorem continuous_chartHomogeneousSymbol_smul_add_smul
    {y₀ : X} (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
    (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ))
    (ha : Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀
      (mem_sectionHomogeneousCotangentSymbols_iff.1 (a y).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ)) :
    Continuous fun q : X × ℝ ↦ e₀.chartHomogeneousSymbol he₀ θ₀
      (mem_sectionHomogeneousCotangentSymbols_iff.1
        ((1 - (q.2 : ℂ)) • a y₀ + (q.2 : ℂ) • a q.1).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ) := by
  simp only [OpenPartialHomeomorph.chartHomogeneousSymbol_add,
    OpenPartialHomeomorph.chartHomogeneousSymbol_smul, hψ₀, hχ₀]
  exact ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).smul
    continuous_const).add ((Complex.continuous_ofReal.comp continuous_snd).smul
      (ha.comp continuous_fst))

/-- **Short segments of a continuous family of principal symbols are elliptic.** Let `y ↦ a y` be a
family of smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m` whose readings in
all trivializations, read in every chart of the maximal atlas and localized by every cutoff, depend
continuously on `y` as homogeneous symbols. If `a y₀` is bijective at every nonzero covector over a
compact set `K`, then for every `y` near `y₀` the straight-line homotopy
`(1 - τ) a y₀ + τ a y`, `τ ∈ [0, 1]`, is bijective at every nonzero covector over `K`. -/
theorem eventually_forall_bijective_smul_add_smul_of_isCompact
    (ha : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)),
      Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (a y).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀
          ℓ))
    {K : Set M} (hK : IsCompact K) {y₀ : X}
    (h₀ : ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → Function.Bijective
      ((a y₀ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x ξ)) :
    ∀ᶠ y in 𝓝 y₀, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → Function.Bijective
      ((1 - τ : ℂ) •
          (a y₀ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x ξ +
        (τ : ℂ) •
          (a y : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
            x ξ) := by
  -- The family `(y, τ) ↦ (1 - τ) a y₀ + τ a y` of principal symbols is continuous.
  let c : X × ℝ → sectionHomogeneousCotangentSymbols n V E W F m :=
    fun q ↦ (1 - (q.2 : ℂ)) • a y₀ + (q.2 : ℂ) • a q.1
  have hc := fun t₀ [MemTrivializationAtlas t₀] ψ₀ hψ₀ v t₀' [MemTrivializationAtlas t₀'] χ₀ hχ₀ ℓ
      e₀ he₀ θ₀ ↦
    continuous_chartHomogeneousSymbol_smul_add_smul (y₀ := y₀) t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀ θ₀
      (ha t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀ θ₀)
  have hcoe (q : X × ℝ) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      (c q : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x ξ =
        (1 - (q.2 : ℂ)) •
            (a y₀ : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
              x ξ +
          (q.2 : ℂ) •
            (a q.1 : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
              x ξ := by
    simp only [c, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
  -- At `y = y₀` the family is `a y₀` for every `τ`, so it is elliptic near each `(y₀, τ, x)`.
  have hloc : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ K, ∀ᶠ q : X × (ℝ × M) in 𝓝 (y₀, z), ∀ ξ, ξ ≠ 0 →
      Function.Bijective
        ((c (q.1, q.2.1) : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →
          E x →ₗ[ℂ] F x) q.2.2 ξ) := by
    rintro ⟨τ, x⟩ ⟨-, hx⟩
    have h := eventually_forall_bijective_of_continuous_chartHomogeneousSymbol hc
      (y₀ := (y₀, τ)) (x₀ := x) fun ξ hξ ↦ by
        rw [hcoe, ← add_smul, sub_add_cancel, one_smul]
        exact h₀ x hx ξ hξ
    exact ((by fun_prop : Continuous fun q : X × (ℝ × M) ↦ ((q.1, q.2.1), q.2.2)).continuousAt
      (x := (y₀, (τ, x)))).eventually h
  filter_upwards [(isCompact_Icc.prod hK).eventually_forall_of_forall_eventually
    (P := fun y w ↦ ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) w.2 →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Bijective ((c (y, w.1) : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) →
        E x →ₗ[ℂ] F x) w.2 ξ)) hloc]
    with y hy τ hτ x hx ξ hξ
  rw [← hcoe (y, τ)]
  exact hy (τ, x) ⟨hτ, hx⟩ ξ hξ

/-! ### A margin of invertibility -/

section Margin

open Metric
open Bundle.Trivialization (chartFrameReading chartFrameReading_apply frameReading_apply)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℂ V E]
  [VectorBundle ℂ W F] in
/-- **A uniform margin of invertibility.** Let `p ↦ H p` be a family of linear maps
`H p (x, ξ) : E_x → F_x`, indexed by a compact set `K` of parameters, that is bijective at every
nonzero covector over the support of a cutoff `θ` in a chart `c`, and whose readings in `c` and
frames `t`, `t'` are continuous in the parameter, the position and the unit frequency over that
support. Then every map within some fixed distance `δ > 0` of such a reading is invertible. -/
theorem exists_forall_isInvertible_of_dist_chartFrameReading_lt
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [t.IsLinear ℂ] (t' : Trivialization W (π W F)) [t'.IsLinear ℂ]
    {θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)} (hθT : c.symm '' tsupport θ ⊆ t.baseSet ∩ t'.baseSet)
    {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K)
    {H : Y → (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hHc : ContinuousOn (fun q : Y × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) (K ×ˢ (tsupport θ ×ˢ sphere 0 1)))
    (hHb : ∀ p ∈ K, ∀ y ∈ tsupport θ, ∀ ξ, ξ ≠ 0 → Function.Bijective (H p (c.symm y) ξ)) :
    ∃ δ > 0, ∀ p ∈ K, ∀ y ∈ tsupport θ, ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      ∀ B : V →L[ℂ] W, dist B (chartFrameReading t t' c (H p) (y, u)) < δ → B.IsInvertible := by
  have hc₁ : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  -- The readings over the compact set form a compact set of invertible maps.
  have hKc := (hK.prod (θ.hasCompactSupport.isCompact.prod
    (isCompact_sphere 0 1))).image_of_continuousOn hHc
  have hKinv : (fun q : Y × CoordinateSpace n × CoordinateSpace n ↦
      chartFrameReading t t' c (H q.1) q.2) '' (K ×ˢ (tsupport θ ×ˢ
        sphere (0 : CoordinateSpace n) 1)) ⊆ {B : V →L[ℂ] W | B.IsInvertible} := by
    rintro _ ⟨⟨p, y, u⟩, ⟨hp, hy, hu⟩, rfl⟩
    have hb := hθT (mem_image_of_mem _ hy)
    have hx : c.symm y ∈ c.source := c.map_target (θ.tsupport_subset hy)
    refine t.isInvertible_of_bijective_conj hb.1 hb.2
      (hHb p hp y hy ((innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) c (c.symm y))) ?_)
      fun v ↦ by simp only [chartFrameReading_apply, frameReading_apply, t.symmL_apply hb.1]
    rw [Ne, innerSL_comp_mvfderiv_eq_zero_iff hc₁ hx]
    exact ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_thickening_subset_open
    ContinuousLinearMap.isOpen_setOfPred_isInvertible hKinv
  refine ⟨δ, hδ, fun p hp y hy u hu B hB ↦ hδK (mem_thickening_iff.2 ?_)⟩
  exact ⟨_, ⟨(p, y, u), ⟨hp, hy, by simpa using hu⟩, rfl⟩, hB⟩

end Margin

/-! ### Bijectivity near an elliptic family -/

section Bijective

open Metric
open Bundle.Trivialization (chartFrameReading chartFrameReading_apply)

variable {N : ℕ} {c : Fin N → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {θ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  (T : Fin N → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
  (T' : Fin N → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ W] in
include hc in
/-- **Convex combinations near an elliptic family are bijective.** Let `G` be a family of linear
maps `G(x, ξ) : E_x → F_x` whose readings at unit frequencies over the supports of the chart cutoffs
`θᵢ` have a margin of invertibility `δᵢ`. If two positively homogeneous families `s`, `s'` of
degree `m` are within `δᵢ` of `G` there, then every convex combination `(1 - τ) s + τ s'` is
bijective at every nonzero covector. -/
theorem bijective_smul_add_smul_of_dist_lt
    (hθ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (θ i) 1 x = 1)
    (hθT : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (T i).baseSet ∩ (T' i).baseSet)
    {G s s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    {δ : Fin N → ℝ}
    (hG : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 → ∀ B : V →L[ℂ] W,
      dist B (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i → B.IsInvertible)
    (hs : ∀ x ξ (r : ℝ), 0 < r → s x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s x ξ)
    (hs' : ∀ x ξ (r : ℝ), 0 < r → s' x (r • ξ) = ((r ^ m : ℝ) : ℂ) • s' x ξ)
    (hsG : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (chartFrameReading (T i) (T' i) (c i) s (y, u))
        (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i)
    (hs'G : ∀ i, ∀ y ∈ tsupport (θ i), ∀ u : CoordinateSpace n, ‖u‖ = 1 →
      dist (chartFrameReading (T i) (T' i) (c i) s' (y, u))
        (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : ξ ≠ 0) :
    Function.Bijective (((1 - τ : ℝ) : ℂ) • s x ξ + (τ : ℂ) • s' x ξ) := by
  obtain ⟨i, y, hy, rfl, u, hu, r, hr, hξξ₁⟩ :=
    exists_mem_tsupport_eq_smul_innerSL_comp_mvfderiv hc (hθ x) hξ
  have hxT := hθT i (mem_image_of_mem _ hy)
  set ξ₁ := (innerSL ℝ u).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (c i) ((c i).symm y))
  -- The reading at the unit frequency is within `δᵢ` of that of `G`, hence invertible.
  have h₁ : dist ((T i).frameReading ℂ (T' i) _ (s _ ξ₁))
      (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i := by
    have h := hsG i y hy u hu
    rwa [chartFrameReading_apply (T i) (T' i) s] at h
  have h₂ : dist ((T i).frameReading ℂ (T' i) _ (s' _ ξ₁))
      (chartFrameReading (T i) (T' i) (c i) G (y, u)) < δ i := by
    have h := hs'G i y hy u hu
    rwa [chartFrameReading_apply (T i) (T' i) s'] at h
  have hconv : ((1 - τ : ℝ) : ℂ) • (T i).frameReading ℂ (T' i) _ (s _ ξ₁) +
      (τ : ℂ) • (T i).frameReading ℂ (T' i) _ (s' _ ξ₁) ∈
        ball (chartFrameReading (T i) (T' i) (c i) G (y, u)) (δ i) := by
    rw [Complex.coe_smul, Complex.coe_smul]
    exact convex_ball _ _ (mem_ball.2 h₁) (mem_ball.2 h₂) (sub_nonneg.2 hτ.2) hτ.1
      (sub_add_cancel 1 τ)
  rw [← map_smul, ← map_smul, ← map_add, mem_ball] at hconv
  have hbij := (T i).bijective_of_isInvertible_conj hxT.1 hxT.2 (hG i y hy u hu _ hconv)
    fun v ↦ by rw [Bundle.Trivialization.frameReading_apply, (T i).symmL_apply hxT.1]
  -- Back to the covector `ξ` by homogeneity.
  have hscale : ((1 - τ : ℝ) : ℂ) • s _ ξ + (τ : ℂ) • s' _ ξ =
      ((r ^ m : ℝ) : ℂ) • ((((1 - τ : ℝ) : ℂ)) • s _ ξ₁ + (τ : ℂ) • s' _ ξ₁) := by
    rw [hξξ₁, hs _ ξ₁ _ hr, hs' _ ξ₁ _ hr, smul_add, smul_comm _ (((r ^ m : ℝ) : ℂ)),
      smul_comm (τ : ℂ) (((r ^ m : ℝ) : ℂ))]
  rw [hscale, LinearMap.coe_smul]
  exact (MulAction.bijective₀ (by exact_mod_cast (Real.rpow_pos_of_pos hr m).ne')).comp hbij

end Bijective

end TauCeti
