/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.SeeleyParametrix
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.LowerBound
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Seeley's resolvent parametrix of an operator of Laplace type on a vector bundle

Let `P : Γ(V) → Γ(V)` be a real differential operator of order at most `2` on the smooth sections
of a real vector bundle `V` over a manifold `M` modelled on `ℝⁿ`, in Grothendieck's sense, whose
geometric principal symbol is a negative scalar: `σ(P)(ζ) = q • id` with `q < 0` for every nonzero
covector `ζ`. Operators of Laplace type, `σ(P)(ζ) = -(c ‖ζ‖²) • id` for a Riemannian metric and
`c > 0` (`TauCeti.IsSectionLaplaceType`), such as rough Laplacians `∇*∇` and their shifts
`1 + ∇*∇`, are the main example. Seeley's construction of the complex powers of `P` integrates an
approximation of the resolvent `(P - z)⁻¹` along a contour of spectral parameters, so it needs a
parametrix of `P - z` whose remainder is bounded uniformly in `z`, down to `z = 0`. This file builds
it in one chart, and then on a compact manifold by summing over a finite atlas: the bundle forms of
`TauCeti.exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add` and
`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add` for operators on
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
on the support of `ψ`, and `N ≥ 1`. In the chart, `p` is replaced by a matrix differential operator
`P'` of Laplace type at every position of `ℝⁿ` with the same symbol near the support of `ψ`, its
blend with the flat Laplacian
(`TauCeti.ParameterSymbol.exists_differentialSymbol_eq_smul_of_laplaceType`).
Seeley's parametrix `Bₙ(z)` of `P' - z` (`TauCeti.ParameterSymbol.expansionRightParametrix` of
`TauCeti.ParameterSymbol.cutoffExpansion`) then gives, for every Schwartz function `u` with values
in `ℂ^ι` and `w = ψ · Op(Bₙ(z)) (φ · u)`,

`Op(p) w - z w = φ · u + Op(T(z)) u`,

on every open set `Λ` of spectral parameters in a half plane `Re z ≤ r₀`, for some `r₀ > 0`
depending on `P` and the chart, with remainder symbols `T(z)` of order `-N` vanishing outside the
support of `ψ`, whose seminorms are bounded uniformly in `z ∈ Λ`. Such a `Λ` can be a neighbourhood
of the closed negative real axis, so the parametrix is defined and its remainder symbols are of
order `-N` uniformly in all `z = -t`, `t ≥ 0`, `t = 0` included: the path of Balakrishnan's
integral for the negative powers.

**On `M`**, by
`exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add`.
The spectral parameter is complex, so `P - z` acts on the sections of the complexification
`ℂ ⊗ V`, through the complexification of `P` (`ContMDiffSection.complexifyLinearMap`). A section
`u` of `ℂ ⊗ V` is read in the chart and the frame as the Schwartz function
`φ · t(u ∘ e⁻¹)` with values in `ℂ^ι` whose components are the frame coefficients of the real
and imaginary parts of `u` (`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`), and
a function `h : ℝⁿ → ℂ^ι` is pulled back through `θ` to the section of `ℂ ⊗ V` whose real and
imaginary parts have the frame coefficients `θ Re h` and `θ Im h`
(`OpenPartialHomeomorph.sectionComplexCutoffPullback`). Since the real and imaginary parts of
`Op(p) w` are `θ` times the frame coefficients of `P` applied to the real and imaginary parts of the
pullback of `w`, and `P` is local, the chart identity pulls back to `M`: with `g` the pullback
through `θ` of `ψ · Op(Bₙ(z)) (φ · t(u ∘ e⁻¹))`,

`P g - z g = (φ ∘ e) u + (the pullback through θ of Op(T(z)) (ψ · t(u ∘ e⁻¹)))`,

where `(φ ∘ e) u` is the pullback through `θ` of the reading of `u`, by
`OpenPartialHomeomorph.sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply`.

**On a compact manifold**, by
`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`.
For finitely many charts `eᵢ`, frames `tᵢ` and cutoffs `φᵢ` whose readings `φᵢ ∘ eᵢ` add up to `1`,
the readings of `u` pulled back and summed give back `u`
(`TauCeti.sum_sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz`), so the sum of
the local parametrices `gᵢ` is a right parametrix of `P - z`:

`(P - z) (∑ᵢ gᵢ) = u + ∑ᵢ (the pullback through θᵢ of Op(Tᵢ(z)) (ψᵢ · tᵢ(u ∘ eᵢ⁻¹)))`,

with remainder symbols `Tᵢ(z)` of order `-N` bounded uniformly in `z` on a neighbourhood of the
closed negative real axis. The extension of these operators to the Sobolev scale of the bundle is
not treated here.

## Main results

* `TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`:
  Seeley's resolvent parametrix of `P - z`, read in a chart and a frame, with remainder symbols
  bounded uniformly in `z` on a neighbourhood of the closed negative real axis, `z = 0` included.
* The same parametrix pulled back to the sections of `ℂ ⊗ V` on `M`, in the namespace `TauCeti`:
  `exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add`
* Seeley's resolvent parametrix of `P - z` on the sections of `ℂ ⊗ V` over a compact manifold, in
  the namespace `TauCeti`:
  `exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`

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
in the chart target with `ψ = 1` near the support of `φ` and `θ = 1` on the support of `ψ`, and
`N ≥ 1`. Then there are `μ > 0` and a differential operator `P' = ∑ α ∈ s', b'_α(x) ∂^{v'_α}` of
order at most `2` on `ℝⁿ` with values in the matrices on `ℂ^ι`, of Laplace type at every position
with principal symbol `q(x, ξ) • id`, `q(x, ξ) ≥ μ ‖ξ‖²`, whose symbol near the support of `ψ` is
`p`, with the following property. On every open set `Λ` of spectral parameters in a half plane
`Re z ≤ r₀` with `8 r₀ ≤ 1` and `4 r₀ ≤ μ`, which for `r₀ > 0` is a neighbourhood of the closed
negative real axis, the leading term of the cut-off expansion of `P' - z` is elliptic with
parameter, and there are symbols `T(z)` of order `-N`, vanishing outside the support of `ψ`, with
seminorms bounded uniformly in `z ∈ Λ`, such that for every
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
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {N : ℕ} (hN : N ≠ 0) :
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
        ∃ (he' : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic)
          (T : ℂ → Symbol n (ι → ℂ) (ι → ℂ) (-N)),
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
      φ.contDiff φ.hasCompactSupport ψ.contDiff ψ.hasCompactSupport hψU hφψ hN
  refine ⟨min μ 1, lt_min hμ one_pos, k', s', v', b', hb', hk', q, hq, hpq, ?_,
    fun h₁ h₂ Λ hΛ ↦ ?_⟩
  · filter_upwards [heq] with x hx ξ
    rw [hx, ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol]
  obtain ⟨he', T, hTψ, hTb, hT⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', T, hTψ, hTb, fun z hz u f w hf hw x ↦ ?_⟩
  rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperatorMatrix_eq_sum,
    hT z hz u f w hf hw x]

/-! ### The chart identity read in real sections of `V` -/

/-- The smooth functions on `ℝⁿ` with values in `ℂ^ι`. -/
local notation "𝒞ℂ" =>
  C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ι → ℂ), ι → ℂ⟯

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The chart identity read through `P`: the image under `ℓ` of the `i`-th component of
`Op(p) w` at `y`, for the matrix symbol `p` of the compressions of `P` by `θ`, is `θ(y)` times the
coefficient along `b i` of `P (sectionFrameCutoffPullback θ ℓ w)` at `e⁻¹ y`. -/
private theorem map_quantizeSchwartzValue_eq_sectionFrameCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) (w : 𝓢(CoordinateSpace n, ι → ℂ))
    (y : CoordinateSpace n) (i : ι) :
    ℓ (quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w y i) =
      θ y * b.coord i (t.continuousLinearMapAt ℝ (e.symm y) (P.val
        (e.sectionFrameCutoffPullback he t ht b θ ℓ (ContMDiffMap.ofContDiff w (w.smooth ⊤)))
          (e.symm y))) := by
  have h :=
    ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperatorMatrix_sectionChartCompression
    he θ θ t ht t ht P (fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)) b ℓ w y i
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  refine h.trans (congrArg (fun s ↦ θ y * b.coord i (t.continuousLinearMapAt ℝ (e.symm y)
    (P.val s (e.symm y)))) ?_)
  -- The component functions `y ↦ ℓ (w y j)` of the chart identity are the post-compositions of
  -- `w` with `ℓ ∘ proj j` in `sectionFrameCutoffPullback`.
  rw [e.sectionFrameCutoffPullback_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (ContMDiffMap.ext fun y ↦ ?_)
  rw [ContMDiffMap.compLeftLinearMap_apply, ContMDiffMap.coe_ofContDiff,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  -- The anonymous constructor of the chart identity elaborates to a bare subtype, whose coercion
  -- `ContMDiffMap.coeFn_mk` evaluates up to unfolding the coercion instance.
  exact congrFun (ContMDiffMap.coeFn_mk _ _) y

omit [FiniteDimensional ℝ F] [DecidableEq ι] in
/-- Off `e⁻¹(supp ψ)`, `sectionFrameCutoffPullback θ ℓ w` and its image under `P` vanish, if `w` is
supported in the support of `ψ`, since differential operators are local. -/
private theorem apply_sectionFrameCutoffPullback_eq_zero {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) {w : 𝓢(CoordinateSpace n, ι → ℂ)}
    (hwψ : tsupport w ⊆ tsupport ψ) {x : M} (hx : x ∉ e.symm '' tsupport ψ) :
    P.val (e.sectionFrameCutoffPullback he t ht b θ ℓ (ContMDiffMap.ofContDiff w (w.smooth ⊤))) x =
        0 ∧
      e.sectionFrameCutoffPullback he t ht b θ ℓ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) x =
        0 := by
  have h := e.eventually_sectionFrameCutoffPullback_apply_eq_zero he t ht b θ ℓ (ψ := ψ)
    (h := ContMDiffMap.ofContDiff w (w.smooth ⊤)) (fun y hy ↦ by
      simpa [ContMDiffMap.coe_ofContDiff] using
        image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hwψ h')) hx
  exact ⟨differentialOperators_section_apply_eq_zero_of_eventuallyEq P.property h, h.self_of_nhds⟩

/-- Off `e⁻¹(supp ψ)`, a local identity `Op(p) w - z w = h` in the chart, with `w` supported in
the support of `ψ`, forces `h = 0`: there `w = 0`, and `Op(p) w = 0` since `P` is local. -/
private theorem apply_eq_zero_of_quantizeSchwartzValue_sub_smul_eq
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {w : 𝓢(CoordinateSpace n, ι → ℂ)}
    (hwψ : tsupport w ⊆ tsupport ψ) {z : ℂ} {h : 𝒞ℂ}
    (hloc : ∀ x, quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w x - z • w x = h x) {x : M}
    (hx : x ∈ e.source) (hxK : x ∉ e.symm '' tsupport ψ) : h (e x) = 0 := by
  have hy : e x ∉ tsupport ψ := fun hy ↦ hxK ⟨e x, hy, e.left_inv hx⟩
  rw [← hloc, image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hwψ h'), smul_zero, sub_zero]
  -- Every real functional on `ℂ`, in particular the real and the imaginary part, kills the
  -- components of `Op(p) w` at `e x`.
  have hℓ (ℓ : ℂ →L[ℝ] ℝ) (i : ι) :
      ℓ (quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w (e x) i) = 0 := by
    rw [map_quantizeSchwartzValue_eq_sectionFrameCutoffPullback, e.left_inv hx,
      (apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ ℓ hwψ hxK).1]
    simp
  exact funext fun i ↦ Complex.ext (by simpa using hℓ Complex.reCLM i)
    (by simpa using hℓ Complex.imCLM i)

/-! ### Pulling functions on a chart back to sections of `ℂ ⊗ V` -/

section Complexification

open scoped TensorProduct

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)]
  [∀ x, IsComplexificationTopology (V x)]

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ F] [DecidableEq ι] in
open ContMDiffSection in
/-- `P - z` on the pullback of `h`, through the real sections `sectionFrameCutoffPullback θ Re h`
and `sectionFrameCutoffPullback θ Im h` of its real and imaginary parts. -/
private theorem complexifyLinearMap_sub_smul_sectionComplexCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (z : ℂ) (h : 𝒞ℂ) :
    complexifyLinearMap P.val (e.sectionComplexCutoffPullback he t ht b θ h) -
        z • e.sectionComplexCutoffPullback he t ht b θ h =
      oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
          (P.val (e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h) -
            (z.re • e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h -
              z.im • e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h)) +
        ITmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
          (P.val (e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h) -
            (z.re • e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h +
              z.im • e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h)) := by
  ext x
  refine complexification_ext ?_ ?_
  · simp [e.sectionComplexCutoffPullback_apply, complexifyLinearMap_apply, sub_eq_add_neg]
  · rw [add_comm (z.re • _)]
    simp [e.sectionComplexCutoffPullback_apply, complexifyLinearMap_apply]

/-- **A local identity in a chart, pulled back to `ℂ ⊗ V`.** Let `w` be a Schwartz function with
values in `ℂ^ι` supported in the support of `ψ`, with `θ = 1` on the support of `ψ`, and suppose
that in the chart `Op(p) w - z w = h` for the matrix symbol `p` of the compressions of `P` by `θ`.
Then the pullbacks through `θ` satisfy `P g - z g = (the pullback of h)` on `M`, with `g` the
pullback of `w` and `P` acting on `ℂ ⊗ V` by complexification. -/
private theorem complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    {w : 𝓢(CoordinateSpace n, ι → ℂ)} (hwψ : tsupport w ⊆ tsupport ψ) {z : ℂ} {h : 𝒞ℂ}
    (hloc : ∀ x, quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w x - z • w x = h x) :
    ContMDiffSection.complexifyLinearMap P.val
        (e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff w (w.smooth ⊤))) -
      z • e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) =
      e.sectionComplexCutoffPullback he t ht b θ h := by
  have hh := fun x hx hxK ↦ apply_eq_zero_of_quantizeSchwartzValue_sub_smul_eq he t ht b hwψ hloc
    (x := x) hx hxK
  -- On `e⁻¹(supp ψ)`, where `θ = 1`, the coefficients of both sides are those of `hloc`.
  have hcoef (y : CoordinateSpace n) (hy : y ∈ tsupport ψ) (i : ι) (ℓ : ℂ →L[ℝ] ℝ) :
      b.repr (t.continuousLinearMapAt ℝ (e.symm y) (P.val (e.sectionFrameCutoffPullback he t ht b
          θ ℓ (ContMDiffMap.ofContDiff w (w.smooth ⊤))) (e.symm y))) i =
        ℓ (h y i) + ℓ (z * w y i) ∧
      ∀ ℓ' : ℂ →L[ℝ] ℝ, b.repr (t.continuousLinearMapAt ℝ (e.symm y)
          (e.sectionFrameCutoffPullback he t ht b θ ℓ' (ContMDiffMap.ofContDiff w (w.smooth ⊤))
            (e.symm y))) i = ℓ' (w y i) := by
    have hx : e.symm y ∈ e.source := e.map_target (ψ.tsupport_subset hy)
    refine ⟨?_, fun ℓ' ↦ ?_⟩
    · have hA :=
        map_quantizeSchwartzValue_eq_sectionFrameCutoffPullback he t ht b (P := P) θ ℓ w y i
      rw [hθψ y hy, one_mul, Module.Basis.coord_apply] at hA
      rw [← hA, ← hloc y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub]
      ring
    · rw [e.repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply he t ht b θ ℓ' _ hx,
        e.right_inv (ψ.tsupport_subset hy), hθψ y hy, one_mul, ContMDiffMap.coe_ofContDiff]
  rw [complexifyLinearMap_sub_smul_sectionComplexCutoffPullback,
    e.sectionComplexCutoffPullback_apply]
  congr 2
  · refine e.eq_sectionFrameCutoffPullback he t ht b hθψ Complex.reCLM (fun y hy i ↦ ?_)
      (fun x hxK ↦ ?_) hh
    · simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.sub_apply, Pi.smul_apply,
        map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
        (hcoef y hy i _).1, (hcoef y hy i Complex.reCLM).2, Complex.reCLM_apply,
        Complex.imCLM_apply, Complex.mul_re]
      ring
    · simp [(apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ Complex.reCLM hwψ hxK).1,
        (apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ Complex.reCLM hwψ hxK).2,
        (apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ Complex.imCLM hwψ hxK).2]
  · refine e.eq_sectionFrameCutoffPullback he t ht b hθψ Complex.imCLM (fun y hy i ↦ ?_)
      (fun x hxK ↦ ?_) hh
    · simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_add, ContMDiffSection.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_sub, map_add, map_smul, Finsupp.sub_apply,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, (hcoef y hy i _).1,
        (hcoef y hy i Complex.reCLM).2, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_im]
      ring
    · simp [(apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ Complex.imCLM hwψ hxK).1,
        (apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ Complex.reCLM hwψ hxK).2,
        (apply_sectionFrameCutoffPullback_eq_zero he t ht b (P := P) θ Complex.imCLM hwψ hxK).2]

open ParameterSymbol in
/-- **Seeley's resolvent parametrix of `P - z` on a vector bundle, in a chart, on `M`.** Let `P` be
a real differential operator of order at most `2` on the smooth sections of `V` whose geometric
principal symbol is a negative scalar `q • id`, `q < 0`, at every nonzero covector over the source
of a chart `e`, and let `P` act on the sections of `ℂ ⊗ V` by complexification. Let `t` be a
trivialization of `V` over the chart source, `b` a basis of the model fibre, `φ`, `ψ`, `θ` cutoffs
in the chart target with `ψ = 1` near the support of `φ` and `θ = 1` on the support of `ψ`, and
`N ≥ 1`. With the matrix operator `P'` of Laplace type and the remainder symbols `T(z)` of
`TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`, on every open set
`Λ` of spectral parameters in a half plane `Re z ≤ r₀`, `8 r₀ ≤ 1`, `4 r₀ ≤ μ`, for every
`z ∈ Λ` and every smooth section `u` of `ℂ ⊗ V`, with `g` the pullback through `θ` of
`ψ · Op(Bₙ(z)) (φ · t(u ∘ e⁻¹))`,

`P g - z g = (φ ∘ e) u + (the pullback through θ of Op(T(z)) (ψ · t(u ∘ e⁻¹)))`,

where `Bₙ(z)` is the sum of the first `N` terms of Seeley's parametrix of `P' - z` and `(φ ∘ e) u`
is written as the pullback through `θ` of the reading `φ · t(u ∘ e⁻¹)`, by
`OpenPartialHomeomorph.sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply`.
This is the bundle form of
`TauCeti.exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add`. -/
theorem
    exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1)
    (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    (hP : ∀ y ∈ e.source, ∀ ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ, ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {N : ℕ} (hN : N ≠ 0) :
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
        ∃ (he' : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic)
          (T : ℂ → Symbol n (ι → ℂ) (ι → ℂ) (-N)),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T z))) ∧
          ∀ z ∈ Λ, ∀ u : Γℂ,
            ContMDiffSection.complexifyLinearMap P.val (e.sectionComplexCutoffPullback he t ht b θ
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue (((ofSpatial
                (fun x ↦ ψ x • ContinuousLinearMap.id ℂ (ι → ℂ))
                  (ψ.contDiff.smul contDiff_const)).comp
                  (expansionRightParametrix (cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol
                    z).coefficient (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u))
                (Symbol.contDiff_quantizeSchwartzValue _ _))) -
              z • e.sectionComplexCutoffPullback he t ht b θ
                (ContMDiffMap.ofContDiff (quantizeSchwartzValue (((ofSpatial
                  (fun x ↦ ψ x • ContinuousLinearMap.id ℂ (ι → ℂ))
                    (ψ.contDiff.smul contDiff_const)).comp
                    (expansionRightParametrix (cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol
                      z).coefficient (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u))
                  (Symbol.contDiff_quantizeSchwartzValue _ _)) =
            e.sectionComplexCutoffPullback he t ht b θ
                (ContMDiffMap.ofContDiff (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u)
                  ((e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u).smooth ⊤)) +
              e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff
                (quantizeSchwartzValue (T z).coefficient
                  (e.sectionComplexCutoffPushforwardSchwartz he t ht b ψ u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  have hψφ : ∀ x ∈ tsupport φ, ψ x = 1 := fun x hx ↦ hφψ.self_of_nhdsSet x hx
  obtain ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add he t ht b hφψ hθψ hP hN
  refine ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ ↦ ?_⟩
  obtain ⟨he', T, hTψ, hTb, hT⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', T, hTψ, hTb, fun z hz u ↦ ?_⟩
  -- The output `w = ψ · Op(Bₙ(z)) f` of the local parametrix, as a Schwartz function.
  set f := e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u
  set Q := ((ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ (ι → ℂ))
    (ψ.contDiff.smul contDiff_const)).comp
      (expansionRightParametrix (cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol z
  have hQ : Q.HasCompactSpatialSupport :=
    hasCompactSpatialSupport_toSymbol _ z ψ.hasCompactSupport.isCompact
      fun y hy ξ ↦ by simp [hz, image_eq_zero_of_notMem_tsupport hy]
  set w := (hQ.hasCompactSupport_quantizeSchwartzValue f).toSchwartzMap
    (Q.contDiff_quantizeSchwartzValue f)
  have hw : ⇑w = quantizeSchwartzValue Q.coefficient f :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hwψ : tsupport w ⊆ tsupport ψ :=
    tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp ψ.contDiff _ z hw
  have hgw : ContMDiffMap.ofContDiff (quantizeSchwartzValue Q.coefficient f)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext y
    simp [hw]
  -- The local identity `Op(p) w - z w = f + Op(T(z)) (ψ · t(u ∘ e⁻¹))` in the chart.
  have hloc := hT z hz (e.sectionComplexCutoffPushforwardSchwartz he t ht b ψ u) f w
    (fun y ↦ funext fun j ↦ by
      simp only [f, OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz_apply,
        Pi.smul_apply, Complex.real_smul]
      by_cases hy : φ y = 0
      · simp [hy]
      · rw [hψφ y (subset_tsupport _ hy)]
        push_cast
        ring) hw
  rw [hgw, ← map_add]
  exact complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq he t ht b hθψ hwψ
    fun x ↦ by simp [hloc x, ContMDiffMap.coe_ofContDiff]

open ParameterSymbol in
/-- **Seeley's resolvent parametrix of `P - z` on a vector bundle over a compact manifold.** Let
`P` be a real differential operator of order at most `2` on the smooth sections of `V` whose
geometric principal symbol is a negative scalar `q • id`, `q < 0`, at every nonzero covector, as
for an operator of Laplace type such as `1 + ∇*∇`, and let `P` act on the sections of `ℂ ⊗ V` by
complexification. Let `φᵢ` be finitely many cutoffs in charts `eᵢ`, over whose sources `V` has
frames `tᵢ`, such that the readings `φᵢ ∘ eᵢ` on `M` add up to `1`, which forces `M` to be compact,
let `ψᵢ`, `θᵢ` be cutoffs in the same charts with `ψᵢ = 1` near the support of `φᵢ` and `θᵢ = 1` on
the support of `ψᵢ`, let `b` be a basis of the model fibre, and `N ≥ 1`. Then there are `μ > 0`
and, in each chart, the matrix operator `P'ᵢ` of Laplace type of
`TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`, with principal
symbol at least `μ ‖ξ‖²`, such that on every open set `Λ` of spectral parameters in a half plane
`Re z ≤ r₀` with `8 r₀ ≤ 1` and `4 r₀ ≤ μ` the local Seeley parametrices add up to a right
parametrix of `P - z`: with `gᵢ` the pullback through `θᵢ` of
`ψᵢ · Op(Bₙ,ᵢ(z)) (φᵢ · tᵢ(u ∘ eᵢ⁻¹))`, `Bₙ,ᵢ(z)` the sum of the first `N` terms of Seeley's
parametrix of `P'ᵢ - z`,

`(P - z) (∑ᵢ gᵢ) = u + ∑ᵢ (the pullback through θᵢ of Op(Tᵢ(z)) (ψᵢ · tᵢ(u ∘ eᵢ⁻¹)))`

for every `z ∈ Λ` and every smooth section `u` of `ℂ ⊗ V`, with remainder symbols `Tᵢ(z)` of
order `-N` vanishing outside the support of `ψᵢ`, whose seminorms are bounded uniformly in `z ∈ Λ`.
For `r₀ > 0` the set `Λ` can be a neighbourhood of the closed negative real axis, `z = 0`
included, the path of Balakrishnan's integral for the negative powers. This is the bundle form of
`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`. -/
theorem
    exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : κ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
    (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) {N : ℕ} (hN : N ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : κ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : κ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : κ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : κ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic)
          (T : κ → ℂ → Symbol n (ι → ℂ) (ι → ℂ) (-N)),
          (∀ i, ∀ z ∈ Λ, ∀ x ∉ tsupport (ψ i), ∀ ξ, (T i z).coefficient (x, ξ) = 0) ∧
          (∀ i K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T i z))) ∧
          ∀ z ∈ Λ, ∀ u : Γℂ,
            ContMDiffSection.complexifyLinearMap P.val (∑ i, (e i).sectionComplexCutoffPullback
              (he i) (t i) (ht i) b (θ i) (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                (((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
                  ((ψ i).contDiff.smul contDiff_const)).comp
                  (expansionRightParametrix (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i))
                    (he' i) N)).toSymbol z).coefficient
                ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
                (Symbol.contDiff_quantizeSchwartzValue _ _))) -
              z • ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
                (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                  (((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
                    ((ψ i).contDiff.smul contDiff_const)).comp
                    (expansionRightParametrix (cutoffExpansion (s' i) (v' i) (b' i) (hb' i)
                      (hk' i)) (he' i) N)).toSymbol z).coefficient
                  ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
                  (Symbol.contDiff_quantizeSchwartzValue _ _)) =
            u + ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i z).coefficient
                ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (ψ i) u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  choose μ hμ k' s' v' b' hb' hk' q hq hpq heq hR using fun i ↦
    exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add
      (he i) (t i) (ht i) b (hφψ i) (hθψ i) (fun y _ ↦ hP y) hN
  -- A common lower bound `μ₀ = (1 + ∑ᵢ μᵢ⁻¹)⁻¹` of the constants of the charts.
  have hsum : 0 ≤ ∑ i, (μ i)⁻¹ := Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hμ i)).le
  have hle (i : κ) : (1 + ∑ i, (μ i)⁻¹)⁻¹ ≤ μ i := inv_le_of_inv_le₀ (hμ i) <| by
    linarith [Finset.single_le_sum (f := fun i ↦ (μ i)⁻¹) (fun j _ ↦ (inv_pos.2 (hμ j)).le)
      (Finset.mem_univ i)]
  refine ⟨(1 + ∑ i, (μ i)⁻¹)⁻¹, inv_pos.2 (by linarith), k', s', v', b', hb', hk', q,
    fun i x ξ ↦ (mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)).trans (hq i x ξ), hpq, heq,
    fun h₁ h₂ Λ hΛ ↦ ?_⟩
  choose he' T hTψ hTb hT using fun i ↦ hR i h₁ (h₂.trans (hle i)) Λ hΛ
  refine ⟨he', T, hTψ, hTb, fun z hz u ↦ ?_⟩
  -- Sum the identities of the charts; the readings `φᵢ ∘ eᵢ` add up to `1`.
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp_rw [hT _ z hz u]
  rw [Finset.sum_add_distrib,
    sum_sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz b he t ht hφ
      fun i x hx ↦ hθψ i x (subset_tsupport _ (by
        rw [Function.mem_support, (hφψ i).self_of_nhdsSet x hx]
        exact one_ne_zero))]

end Complexification

end TauCeti
