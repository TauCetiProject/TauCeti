/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.SeeleyParametrix
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.LowerBound
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Seeley's resolvent parametrix of an operator of Laplace type on a vector bundle, in a chart

Let `P : Γ(V) → Γ(V)` be a real differential operator of order at most `2` on the smooth sections
of a real vector bundle `V` over a manifold `M` modelled on `ℝⁿ`, in Grothendieck's sense, whose
geometric principal symbol is a negative scalar: `σ(P)(ζ) = q • id` with `q < 0` for every nonzero
covector `ζ`. Operators of Laplace type, `σ(P)(ζ) = -(c ‖ζ‖²) • id` for a Riemannian metric and
`c > 0` (`TauCeti.IsSectionLaplaceType`), such as rough Laplacians `∇*∇` and their shifts
`1 + ∇*∇`, are the main example. Seeley's construction of the complex powers of `P` integrates an
approximation of the resolvent `(P - z)⁻¹` along a contour of spectral parameters, so it needs a
parametrix of `P - z` whose remainder is bounded uniformly in `z`, down to `z = 0`. This file builds
it in one chart, the bundle form of
`TauCeti.exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add` for operators on
functions.

Let `e` be a chart of the maximal atlas, `t` a trivialization of `V` over its source and `b` a basis
of the model fibre. Read `P` in the chart and the frame along `b` and the dual basis of
coordinate functionals, compressed by a cutoff `θ` in the chart target
(`OpenPartialHomeomorph.sectionChartCompressionDifferentialOperators`). This is a matrix of
differential operators on `ℝⁿ`, whose classical symbol `p` is
`TauCeti.ClassicalSymbol.ofDifferentialOperatorMatrix`, and on Schwartz functions with values in
`ℂ^ι` its quantization is the reading of `P` on the sections with these frame coefficients
(`map_quantizeSchwartzValue_ofDifferentialOperatorMatrix_sectionChartCompression` in the
namespace `TauCeti.ClassicalSymbol`).

**Principal part.** Since the frame functionals are dual to the frame vectors, the principal
symbol of `p` at a point `x` of the chart target is the scalar `-θ(x)² q` times the identity
matrix, where `σ(P)(ξ ∘ de) = q • id` at `e⁻¹ x`. So the summands of order `2` of the coordinate
expression of `p` are of Laplace type near every compact set on which `θ = 1`, uniformly: they are
`q(x, ξ) • id` with `q(x, ξ) ≥ μ ‖ξ‖²` for some `μ > 0`
(`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_of_pos`).

**The parametrix**
(`TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`).
Let `φ`, `ψ`, `θ` be cutoffs in the chart target with `ψ = 1` near the support of `φ` and `θ = 1`
on the support of `ψ`. In the chart, `p` is replaced by a matrix differential operator `P'` of
Laplace type at every position of `ℝⁿ` with the same symbol near the support of `ψ`, its blend with
the flat Laplacian (`TauCeti.ParameterSymbol.exists_differentialSymbol_eq_smul_of_laplaceType`),
chosen once for every `N ≥ 1`. Seeley's parametrix `Bₙ(z)` of `P' - z`
(`TauCeti.ParameterSymbol.expansionRightParametrix` of `TauCeti.ParameterSymbol.cutoffExpansion`)
then gives, for every Schwartz function `u` with values in `ℂ^ι` and `w = ψ · Op(Bₙ(z)) (φ · u)`,

`Op(p) w - z w = φ · u + Op(T(z)) u`,

on every open set `Λ` of spectral parameters in a half plane `Re z ≤ r₀`, for some `r₀ > 0`
depending on `P` and the chart, with remainder symbols `T(z)` of order `-N` vanishing outside the
support of `ψ`, whose seminorms are bounded uniformly in `z ∈ Λ`. Such a `Λ` can be a neighbourhood
of the closed negative real axis, so the parametrix is defined and its remainder symbols are of
order `-N` uniformly in all `z = -t`, `t ≥ 0`, `t = 0` included: the path of Balakrishnan's
integral for the negative powers.

## Main results

* `TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`:
  Seeley's resolvent parametrix of `P - z`, read in a chart and a frame, with remainder symbols
  bounded uniformly in `z` on a neighbourhood of the closed negative real axis, `z = 0` included.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter II, §9 and §11.
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace
open scoped ContDiff Manifold Topology Distributions SchwartzMap LineDeriv

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2}

/-- The matrix of the compressions of `P` by `θ` to the chart `e`, in the frame `t` along the
basis `b` and the dual basis of coordinate functionals. -/
local notation "𝔭" θ => ClassicalSymbol.ofDifferentialOperatorMatrix fun i j ↦
  e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
    (LinearMap.toContinuousLinearMap (b.coord i)) (b j) 2 P

/-! ### The principal part in a chart -/

section Principal

variable (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))

/-- At a point `x` of the chart target, if the principal symbol of `P` at the covector `ξ ∘ de`
is `q • id`, the principal symbol of its matrix in the chart and the frame is the scalar
`-θ(x)² q` times the identity: the frame functionals are dual to the frame vectors. -/
private theorem coefficient_principal_sectionChartCompression_eq_smul
    {x : CoordinateSpace n} (hx : x ∈ e.target) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) {q : ℝ}
    (hq : sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := e.symm x)
      BoundarylessManifold.isInteriorPoint P ((innerSL ℝ ξ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) e (e.symm x))) =
      q • LinearMap.id) :
    (𝔭 θ).principal.coefficient (x, ξ) =
      ((-(θ x * θ x * q) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ) := by
  refine ContinuousLinearMap.ext fun u ↦ funext fun i ↦ ?_
  rw [ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix_sectionChartCompression
    he θ θ t ht t ht P _ _ hx hξ u i, hq]
  have hy : e.symm x ∈ t.baseSet := ht (e.map_target hx)
  simp [Trivialization.continuousLinearMapAt_symmL t hy, Module.Basis.coord_apply,
    Finsupp.single_apply, Complex.I_sq, apply_ite (fun r : ℝ ↦ (r : ℂ)), ite_mul]

/-- **The principal part of `P` in a chart is uniformly of Laplace type near a compact set.** Write
the symbol of the matrix of compressions of `P` by `θ` as the differential symbol of its coordinate
expression `∑_{|α| ≤ 2} c_α ∂^α`
(`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol`).
If the principal symbol of `P` is a negative scalar over the chart source and `θ = 1` on a compact
set `K`, there are an open set `U ⊇ K` and `μ > 0` such that at every `x ∈ U` the symbol of the
summands of order `2` is `q • id` for a real `q ≥ μ ‖ξ‖²`. This is the hypothesis of Seeley's
parametrix of an operator of Laplace type minus a spectral parameter
(`exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType` in the namespace
`TauCeti.ParameterSymbol`). -/
private theorem exists_isOpen_differentialSymbol_eq_smul_sectionChartCompression
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKθ : ∀ x ∈ K, θ x = 1)
    (hP : ∀ y ∈ e.source, ∀ ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ, ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id) :
    ∃ U : Set (CoordinateSpace n), IsOpen U ∧ K ⊆ U ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ U, ∀ ξ,
      ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
        differentialSymbol {α ∈ ClassicalSymbol.coordinateIndices n 2 | ∑ i, α i = 2}
          ClassicalSymbol.coordinateWord (ClassicalSymbol.coordinateCoeffMatrix fun i j ↦
            e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
              (LinearMap.toContinuousLinearMap (b.coord i)) (b j) 2 P) (x, ξ) =
          (q : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ) := by
  have hKt : K ⊆ e.target := fun x hx ↦
    θ.tsupport_subset (subset_tsupport _ (by simp [hKθ x hx]))
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  -- At a point of the chart target and a nonzero frequency, the principal symbol is `-θ² q • id`
  -- with `q < 0` read from the principal symbol of `P` at the nonzero covector `ξ ∘ de`.
  have hscalar : ∀ x ∈ e.target, ∀ ξ, ξ ≠ 0 → ∃ q : ℝ, q < 0 ∧
      (𝔭 θ).principal.coefficient (x, ξ) =
        ((-(θ x * θ x * q) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ) := fun x hx ξ hξ ↦ by
    have hcov := (innerSL_comp_mvfderiv_eq_zero_iff he₁ (e.map_target hx)).not.2 hξ
    obtain ⟨q, hq, hσ⟩ := hP _ (e.map_target hx) _ hcov
    exact ⟨q, hq, coefficient_principal_sectionChartCompression_eq_smul he t ht b θ hx hξ hσ⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · -- Without frame vectors every map of `ℂ^ι` is `q • id`.
    exact ⟨univ, isOpen_univ, subset_univ K, 1, one_pos, fun x _ ξ ↦
      ⟨1 * ‖ξ‖ ^ 2, le_rfl, Subsingleton.elim _ _⟩⟩
  -- The real part of the `(i₀, i₀)` entry of the principal symbol is `-θ² q`, positive on `K`.
  obtain ⟨U, hU, hKU, μ, hμ, hμU⟩ := (𝔭 θ).principal.exists_isOpen_mul_le_of_pos
    (Complex.reCLM.comp (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i₀).comp
      (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single i₀ 1))).restrictScalars ℝ)) hK
      fun x hx ξ hξ ↦ by
        obtain ⟨q, hq, hσ⟩ := hscalar x (hKt hx) ξ hξ
        simp [hσ, hKθ x hx, hq]
  refine ⟨U ∩ e.target, hU.inter e.open_target, subset_inter hKU hKt, μ, hμ, fun x hx ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · -- At `ξ = 0` the summands of order `2` vanish.
    refine ⟨0, by simp, ?_⟩
    have h0 := differentialSymbol_smul_snd
      {α ∈ ClassicalSymbol.coordinateIndices n 2 | ∑ i, α i = 2} ClassicalSymbol.coordinateWord
      (ClassicalSymbol.coordinateCoeffMatrix fun i j ↦
        e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
          (LinearMap.toContinuousLinearMap (b.coord i)) (b j) 2 P)
      (d := 2) (fun α hα ↦ (mem_filter.1 hα).2) x 0 0
    rw [Complex.ofReal_zero, zero_smul ℂ (ContinuousLinearMap.id ℂ (ι → ℂ))]
    simpa using h0
  -- Elsewhere they make up the principal symbol.
  obtain ⟨q, -, hσ⟩ := hscalar x hx.2 ξ hξ
  have hle := hμU x hx.1 ξ hξ
  rw [← ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix_eq_differentialSymbol _
    hξ, hσ]
  refine ⟨_, ?_, rfl⟩
  simpa [hσ] using hle

end Principal

/-! ### Seeley's resolvent parametrix in a chart -/

open ParameterSymbol in
/-- **Seeley's resolvent parametrix of `P - z` on a vector bundle, in a chart.** Let `P` be a real
differential operator of order at most `2` on the smooth sections of `V` whose geometric principal
symbol is a negative scalar `q • id`, `q < 0`, at every nonzero covector over the source of a chart
`e`, as for an operator of Laplace type. Let `t` be a trivialization of `V` over the chart source,
`b` a basis of the model fibre, and `p` the matrix-valued classical symbol of the compressions of
`P` to the chart in the frame along `b` and its dual basis, by a cutoff `θ`. Let `φ`, `ψ` be cutoffs
in the chart target with `ψ = 1` near the support of `φ` and `θ = 1` on the support of `ψ`. Then
there are `μ > 0` and a differential operator `P' = ∑ α ∈ s', b'_α(x) ∂^{v'_α}` of
order at most `2` on `ℝⁿ` with values in the matrices on `ℂ^ι`, of Laplace type at every position
with principal symbol `q(x, ξ) • id`, `q(x, ξ) ≥ μ ‖ξ‖²`, whose symbol near the support of `ψ` is
`p`, with the following property. On every open set `Λ` of spectral parameters in a half plane
`Re z ≤ r₀` with `8 r₀ ≤ 1` and `4 r₀ ≤ μ`, which for `r₀ > 0` is a neighbourhood of the closed
negative real axis, the leading term of the cut-off expansion of `P' - z` is elliptic with
parameter, and for every `N ≥ 1` there are symbols `T(z)` of order `-N`, vanishing outside the
support of `ψ`, with seminorms bounded uniformly in `z ∈ Λ`, such that for every
`z ∈ Λ` and all Schwartz functions `u` with values in `ℂ^ι`, with `w = ψ · Op(Bₙ(z)) (φ · u)`,

`Op(p) w - z w = φ · u + Op(T(z)) u`,

where `Bₙ(z)` is the sum of the first `N` terms of Seeley's parametrix of `P' - z`
(`TauCeti.ParameterSymbol.expansionRightParametrix` of `TauCeti.ParameterSymbol.cutoffExpansion`).
On `M`, the real and imaginary parts of `Op(p) w` at `x` are `θ(x)` times the frame coefficients
at `e⁻¹ x` of `P` applied to the sections whose frame coefficients in the chart are `θ` times the
real and imaginary parts of `w`
(`map_quantizeSchwartzValue_ofDifferentialOperatorMatrix_sectionChartCompression` in the namespace
`TauCeti.ClassicalSymbol`). -/
theorem exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1)
    (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    (hP : ∀ y ∈ e.source, ∀ ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ, ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : (Fin n → ℕ) ⊕ Fin n → ℕ) (s' : Finset ((Fin n → ℕ) ⊕ Fin n))
      (v' : ∀ α, Fin (k' α) → CoordinateSpace n)
      (b' : (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α)) (hk' : ∀ α ∈ s', k' α ≤ 2)
      (q : CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ x ξ, μ * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ,
        differentialSymbol s' v' b' (x, ξ) = (𝔭 θ).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic, ∀ {N : ℕ}, N ≠ 0 →
          ∃ T : ℂ → Symbol n (ι → ℂ) (ι → ℂ) (-N),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T z))) ∧
          ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, ι → ℂ), (∀ x, f x = φ x • u x) →
            ⇑w = quantizeSchwartzValue (((ofSpatial
              (fun x ↦ ψ x • ContinuousLinearMap.id ℂ (ι → ℂ))
                (ψ.contDiff.smul contDiff_const)).comp
                (expansionRightParametrix (cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol
                  z).coefficient f →
            ∀ x, quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w x - z • w x =
              f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨U, hU, hψU, μ, hμ, hprin⟩ :=
    exists_isOpen_differentialSymbol_eq_smul_sectionChartCompression he t ht b θ
      ψ.hasCompactSupport.isCompact hθψ hP
  obtain ⟨k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType
      (ClassicalSymbol.coordinateIndices n 2) ClassicalSymbol.coordinateWord
      (ClassicalSymbol.coordinateCoeffMatrix fun i j ↦
        e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
          (LinearMap.toContinuousLinearMap (b.coord i)) (b j) 2 P)
      (fun α _ ↦ ClassicalSymbol.contDiff_coordinateCoeffMatrix _ α)
      (fun α hα ↦ (ClassicalSymbol.mem_coordinateIndices (α := α)).1 hα) hU hμ hprin
      φ.contDiff φ.hasCompactSupport ψ.contDiff ψ.hasCompactSupport hψU hφψ
  refine ⟨min μ 1, lt_min hμ one_pos, k', s', v', b', hb', hk', q, hq, hpq, ?_,
    fun h₁ h₂ Λ hΛ ↦ ?_⟩
  · filter_upwards [heq] with x hx ξ
    rw [hx, ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol]
  obtain ⟨he', hR⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  obtain ⟨T, hTψ, hTb, hT⟩ := hR hN
  refine ⟨T, hTψ, hTb, fun z hz u f w hf hw x ↦ ?_⟩
  rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperatorMatrix_eq_sum,
    hT z hz u f w hf hw x]

end TauCeti
