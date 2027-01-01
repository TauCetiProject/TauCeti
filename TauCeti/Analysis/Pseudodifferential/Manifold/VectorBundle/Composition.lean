/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.LinearAlgebra.Pi.Decomposition
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Principal symbols of compositions of pseudodifferential operators between vector bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F`, `G` smooth complex vector bundles over `M`
with finite-dimensional model fibres. If `P : Γ(E) → Γ(F)` and `R : Γ(F) → Γ(G)` are classical
pseudodifferential operators of orders `m` and `m'`, then `R ∘ P` has order `m' + m`
(`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`). This file shows that its
principal symbol is the composition of the principal symbols
(`TauCeti.sectionClassicalPrincipalSymbol_comp`):

`σ_{m'+m}(R ∘ P)(x, ξ) = σ_{m'}(R)(x, ξ) ∘ σ_m(P)(x, ξ) : E_x → G_x`.

This is the bundle form of the scalar `TauCeti.classicalPrincipalSymbol_comp`. In contrast with the
scalar case, the principal symbols are linear maps between the fibres, which need not commute, so
the order of the factors matters.

The file also computes the full symbol of a composition in a chart, beyond its principal part. In
a chart over whose source the bundles are trivial, let `a` and `b` be the symbols of the chart
compressions of `R` and `P`, and `X` a cutoff in the chart read on `M`, with the cutoff on the
input of `R` equal to `1` on the support of `X`. Then `a # b` is the symbol of the chart
compression of `R ∘ X P`
(`TauCeti.quantizeSchwartzValue_sharp_eq_apply_chartCutoffSection_comp_smul_comp`), the bundle
form of `TauCeti.quantizeSchwartzValue_sharp_eq_complexChartCompression_comp_mulLeft_comp`.

## The argument

The principal symbol is read off from the matrix entries `f ↦ χ ℓ(t'' (R (P (f ψ t⁻¹ v))))` of
`R ∘ P` (`TauCeti.sectionClassicalPrincipalSymbol_eq_iff`). Insert a frame of `F` near `x`: for a
trivialization `t'` of `F` at `x`, a cutoff `ρ` supported in its base set and a cutoff `θ` supported
where `ρ = 1`, every section `s` of `F` is

`s = ∑ⱼ θ ρ bⱼ*(t' s) · ρ t'⁻¹ bⱼ + (1 - θ) s`

(`Bundle.Trivialization.smul_eq_sum_smul_cutoffFrameSection_add`). Applied to `s = P (f ψ t⁻¹ v)`,
this writes the entry of `R ∘ P` as the sum over `j` of the compositions of an entry of `R`, the
multiplication by `θ` and an entry of `P`, plus the entry of `R (1 - θ) P`. The scalar composition
theorem computes the principal symbols of the first terms, and their sum over `j` is the matrix
product of the entries of `σ(R)` and `σ(P)`. Near `x`, where a cutoff `θ₀` with `θ = 1` near its
support equals `1`, the last entry agrees with that of `θ₀ R (1 - θ) P`, and `θ₀ R (1 - θ)` has
order `-∞` by pseudolocality
(`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`); so it does not
contribute to the principal symbol at `x`.

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_smul_left`,
  `TauCeti.sectionClassicalPrincipalSymbol_comp_smul`: multiplying an operator by a smooth function
  `g` on either side multiplies its principal symbol at `x` by `g(x)`.
* `TauCeti.sectionClassicalPrincipalSymbol_smul_comp_smul_inv`,
  `TauCeti.isSectionClassicalElliptic_smul_comp_smul_inv_iff`: conjugating an operator by a nowhere
  vanishing smooth function `g`, `s ↦ g P (g⁻¹ s)`, changes neither its principal symbol nor its
  ellipticity.
* `TauCeti.sectionClassicalPrincipalSymbol_comp`: the principal symbol of a composition is the
  composition of the principal symbols.
* `TauCeti.sectionClassicalPrincipalSymbol_pow`: the principal symbol of a power is the power of
  the principal symbol.
* `TauCeti.IsSectionClassicalEllipticAt.comp`, `TauCeti.IsSectionClassicalElliptic.comp`: a
  composition of elliptic operators is elliptic.
* `TauCeti.sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators`,
  `TauCeti.sectionClassicalPrincipalSymbol_sum_comp_comp`: the order and principal symbol of an
  operator `∑ₖ Lₖ Tₖ Rₖ` assembled from blocks `Tₖ` through operators `Lₖ`, `Rₖ` of order `0`.
* `LinearMap.IsPiDecomposition.sectionClassicalPrincipalSymbol`: the principal symbols of
  operators of order `0` decomposing the sections into a finite product decompose the fibres.
* `TauCeti.quantizeSchwartzValue_sharp_eq_apply_chartCutoffSection_comp_smul_comp`: in a chart
  over which the bundles are trivial, the composition `a # b` of the symbols of chart compressions
  of `R` and `P` is the symbol of the chart compression of `R ∘ X P`, where `X` is a cutoff in the
  chart.
* `TauCeti.sectionClassicalPrincipalSymbol_comp_eq_id_of_comp_sub_id_mem`: if `Q ∘ P - 1` has
  order `-1`, with orders adding up to `0`, then `σ(Q) ∘ σ(P) = 1` at nonzero covectors.
* `TauCeti.IsSectionClassicalEllipticAt.of_comp_sub_id_mem`: an operator which is invertible
  modulo order `-1`, with an inverse on both sides, is elliptic.
* `TauCeti.IsSectionClassicalElliptic.conj`: conjugating by a linear isomorphism `G` with `G` and
  `G⁻¹` of order `0` preserves ellipticity.
* `TauCeti.sectionClassicalPrincipalSymbol_conj_of_apply_eq`: conjugating by a smooth bundle
  isomorphism conjugates the principal symbol by its fibre maps.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the principal
  symbol of a composition of pseudodifferential operators between sections of vector bundles).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace TauCeti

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
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### Multiplication by smooth functions -/

/-- If every entry of `Q` has, at `ξ ∈ T*ₓM`, `c` times the principal symbol of the corresponding
entry of `P`, then `σ_m(Q)(x, ξ) = c σ_m(P)(x, ξ)`. -/
private theorem sectionClassicalPrincipalSymbol_eq_smul_of_forall
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) {x : M}
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (c : ℂ)
    (h : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
      classicalPrincipalSymbol m (sectionEntry t ψ hψ v t' χ hχ ℓ Q) x ξ =
        c * classicalPrincipalSymbol m (sectionEntry t ψ hψ v t' χ hχ ℓ P) x ξ) :
    sectionClassicalPrincipalSymbol m Q x ξ = c • sectionClassicalPrincipalSymbol m P x ξ := by
  set t := trivializationAt V E x
  set t' := trivializationAt W F x
  obtain ⟨ρ, hρ, hρx⟩ :=
    ContMDiffMap.exists_tsupport_subset_baseSet_trivializationAt_eventually_eq_one
      (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) V E W F x
  have hρ1 : ρ x = 1 := hρx.self_of_nhds
  refine (sectionClassicalPrincipalSymbol_eq_iff hQ t ρ (hρ.trans inter_subset_left) t' ρ
    (hρ.trans inter_subset_right) (by simp [hρ1]) (by simp [hρ1]) ξ _).2 fun v ℓ ↦ ?_
  rw [h, classicalPrincipalSymbol_sectionEntry hP]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

/-- **Multiplication on the left.** For a complex-valued smooth function `g`, the principal symbol
of `s ↦ g P s` is `σ_m(g P)(x, ξ) = g(x) σ_m(P)(x, ξ)`. -/
theorem sectionClassicalPrincipalSymbol_smul_left
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (g • P) x ξ =
      g x • sectionClassicalPrincipalSymbol m P x ξ := by
  refine sectionClassicalPrincipalSymbol_eq_smul_of_forall hP
    (smul_mem_sectionClassicalPseudodifferentialOperators hP g) ξ (g x)
    fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  -- The entries of `g P` are those of `P` multiplied by `g` on the left.
  rw [sectionEntry_smul, classicalPrincipalSymbol_mulLeft_comp
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ψ hψ v t' χ hχ ℓ)]

/-- **Multiplication on the right.** For a complex-valued smooth function `g`, the principal symbol
of `s ↦ P (g s)` is `σ_m(P g)(x, ξ) = g(x) σ_m(P)(x, ξ)`. -/
theorem sectionClassicalPrincipalSymbol_comp_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (P ∘ₗ (g • LinearMap.id)) x ξ =
      g x • sectionClassicalPrincipalSymbol m P x ξ := by
  refine sectionClassicalPrincipalSymbol_eq_smul_of_forall hP
    (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP g) ξ (g x)
    fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  -- The entries of `P g` are those of `P` composed with the multiplication by `g`.
  rw [sectionEntry_comp_smul, classicalPrincipalSymbol_comp_mulLeft
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ψ hψ v t' χ hχ ℓ), mul_comm]

/-- **Conjugation by a nowhere vanishing function.** For a unit `g` of the ring of complex smooth
functions, the conjugate `s ↦ g P (g⁻¹ s)` has the principal symbol of `P`. -/
theorem sectionClassicalPrincipalSymbol_smul_comp_smul_inv
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) •
        (P ∘ₗ (((g⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id))) x ξ =
      sectionClassicalPrincipalSymbol m P x ξ := by
  have hg : (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) x *
      ((g⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) x = 1 :=
    congr($(g.mul_inv) x)
  rw [sectionClassicalPrincipalSymbol_smul_left
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP _),
    sectionClassicalPrincipalSymbol_comp_smul hP, smul_smul, hg, one_smul]

/-- **Conjugation by a nowhere vanishing function preserves ellipticity.** For a unit `g` of the
ring of complex smooth functions, the conjugate `s ↦ g P (g⁻¹ s)` is elliptic exactly when `P`
is. -/
theorem isSectionClassicalElliptic_smul_comp_smul_inv_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
    IsSectionClassicalElliptic m ((g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) •
        (P ∘ₗ (((g⁻¹ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ˣ) :
          C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) • LinearMap.id))) ↔
      IsSectionClassicalElliptic m P := by
  simp only [isSectionClassicalElliptic_iff, isSectionClassicalEllipticAt_iff,
    sectionClassicalPrincipalSymbol_smul_comp_smul_inv hP g]

/-! ### Composition -/

section Composition

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {m' : ℝ}
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ U] in
/-- **Splitting an entry of a composition along a frame of the middle bundle.** Let `ρ` be a cutoff
supported in the base set of a trivialization `t'` of `F`, and `θ` a cutoff supported where `ρ = 1`.
Then the entry `f ↦ χ ℓ(t'' (R (P (f ψ t⁻¹ v))))` of `R ∘ P` is the sum over a basis `(bⱼ)` of `W`
of the compositions of the entry of `R` with input frame `ρ t'⁻¹ bⱼ`, the multiplication by `θ`
and the entry of `P` with output coordinate `ρ bⱼ*(t' ·)`, plus the entry of `R (1 - θ) P`. -/
private theorem sectionEntry_comp_eq_sum_add
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t'.baseSet)
    (θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hθ : tsupport θ ⊆ {y | ρ y = 1} ∩ t'.baseSet)
    (t'' : Trivialization U (π U G)) [MemTrivializationAtlas t'']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t''.baseSet) (ℓ : U →L[ℂ] ℂ)
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯) :
    sectionEntry t ψ hψ v t'' χ hχ ℓ (R ∘ₗ P) =
      ∑ j, sectionEntry t' ρ hρ (finBasis ℂ W j) t'' χ hχ ℓ R ∘ₗ
          (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal θ) ∘ₗ sectionEntry t ψ hψ v t' ρ hρ
            ((finBasis ℂ W).coord j).toContinuousLinearMap P) +
        sectionEntry t ψ hψ v t'' χ hχ ℓ
          ((R ∘ₗ ((1 - ContMDiffMap.ofReal θ) • LinearMap.id)) ∘ₗ P) := by
  refine LinearMap.ext fun f ↦ ?_
  have hs := t'.smul_eq_sum_smul_cutoffFrameSection_add ρ hρ (finBasis ℂ W) θ hθ
    (P (f • t.cutoffFrameSection ψ hψ v)) 1
  rw [one_smul] at hs
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, sectionEntry_apply_eq_cutoffFrameCoeff, LinearMap.smul_apply,
    LinearMap.id_apply]
  conv_lhs => rw [hs]
  simp only [map_add, map_sum, mul_one]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
/-- **The part of a composition away from a point.** If the cutoff `θ` equals `1` near `x`, then
every entry of `R (1 - θ) P` has principal symbol `0` of order `m' + m` at `x`: near `x` it agrees
with the corresponding entry of `θ₀ R (1 - θ) P` for a cutoff `θ₀` equal to `1` near `x` with
`θ = 1` near its support, and `θ₀ R (1 - θ)` has order `-∞` by pseudolocality. -/
private theorem classicalPrincipalSymbol_sectionEntry_comp_one_sub_comp_eq_zero
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t'' : Trivialization U (π U G)) [MemTrivializationAtlas t'']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t''.baseSet) (ℓ : U →L[ℂ] ℂ)
    {θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {x : M} (hθx : ∀ᶠ y in 𝓝 x, θ y = 1)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol (m' + m) (sectionEntry t ψ hψ v t'' χ hχ ℓ
      ((R ∘ₗ ((1 - ContMDiffMap.ofReal θ) • LinearMap.id)) ∘ₗ P)) x ξ = 0 := by
  obtain ⟨θ₀, hθ₀, hθ₀x⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (isOpen_setOfPred_eventually_nhds.mem_nhds hθx)
  set θc := ContMDiffMap.ofReal θ
  set θ₀c := ContMDiffMap.ofReal θ₀
  have hdisj : Disjoint (tsupport θ₀c) (tsupport ⇑(1 - θc)) := by
    refine disjoint_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.2 fun y hy ↦ ?_)
    have hsupp : Function.support θ₀c ⊆ Function.support θ₀ := fun z hz h ↦
      Function.mem_support.1 hz (by simp [θ₀c, ContMDiffMap.ofReal_apply, h])
    filter_upwards [hθ₀ (closure_mono hsupp hy)] with z hz
    simp [θc, ContMDiffMap.ofReal_apply, hz]
  set S := (R ∘ₗ ((1 - θc) • LinearMap.id)) ∘ₗ P
  set S' := (θ₀c • (R ∘ₗ ((1 - θc) • LinearMap.id))) ∘ₗ P
  have hS : S ∈ sectionClassicalPseudodifferentialOperators (m' + m) :=
    comp_mem_sectionClassicalPseudodifferentialOperators
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators hR _) hP
  have hS' : S' ∈ sectionClassicalPseudodifferentialOperators (m' + m - 1) := by
    have h := comp_mem_sectionClassicalPseudodifferentialOperators
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
        (m' - 1) (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hR hdisj)) hP
    rwa [sub_add_eq_add_sub] at h
  have hloc : ∀ᶠ y in 𝓝 x, ∀ f, sectionEntry t ψ hψ v t'' χ hχ ℓ S f y =
      sectionEntry t ψ hψ v t'' χ hχ ℓ S' f y := by
    filter_upwards [hθ₀x] with y hy f
    simp [S, S', θ₀c, ContMDiffMap.ofReal_apply, hy]
  have hS'e := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hS').2 t ψ hψ v t'' χ hχ ℓ
  rw [classicalPrincipalSymbol_eq_of_eventually_apply_eq
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hS).2 t ψ hψ v t'' χ hχ ℓ)
    (classicalPseudodifferentialOperators_le 1 (by norm_num) hS'e) hloc ξ,
    classicalPrincipalSymbol_eq_zero_of_mem_sub_one hS'e]

/-- **The principal symbol of a composition** is the composition of the principal symbols:
`σ_{m'+m}(R ∘ P)(x, ξ) = σ_{m'}(R)(x, ξ) ∘ σ_m(P)(x, ξ)` for classical pseudodifferential
operators `P : Γ(E) → Γ(F)` of order `m` and `R : Γ(F) → Γ(G)` of order `m'`. -/
theorem sectionClassicalPrincipalSymbol_comp
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (m' + m) (R ∘ₗ P) x ξ =
      sectionClassicalPrincipalSymbol m' R x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ := by
  set t := trivializationAt V E x
  set t' := trivializationAt W F x
  set t'' := trivializationAt U G x
  have hxF : x ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x
  -- Cutoffs at `x`: `ψ` and `χ` for the frames of `E` and `G`, `ρ` for the frame of `F`, and `θ`
  -- supported where `ρ = 1`.
  obtain ⟨ψ, hψ, hψx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt V E x))
  obtain ⟨χ, hχ, hχx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (t''.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt U G x))
  obtain ⟨ρ, hρ, hρx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (t'.open_baseSet.mem_nhds hxF)
  obtain ⟨θ, hθ, hθx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (inter_mem hρx (t'.open_baseSet.mem_nhds hxF))
  set b := finBasis ℂ W
  refine (sectionClassicalPrincipalSymbol_eq_iff
    (comp_mem_sectionClassicalPseudodifferentialOperators hR hP) t ψ hψ t'' χ hχ
    (by simp [hψx.self_of_nhds]) (by simp [hχx.self_of_nhds]) ξ _).2 fun v ℓ ↦ ?_
  have hRj (j : Fin (finrank ℂ W)) :=
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hR).2 t' ρ hρ (b j) t'' χ hχ ℓ
  have hPj (j : Fin (finrank ℂ W)) := (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2
    t ψ hψ v t' ρ hρ (b.coord j).toContinuousLinearMap
  have hθPj (j : Fin (finrank ℂ W)) :=
    mulLeft_comp_mem_classicalPseudodifferentialOperators (hPj j) (ContMDiffMap.ofReal θ)
  -- Split the entry of `R ∘ P` along the frame of `F`; the remainder `R (1 - θ) P` does not
  -- contribute, and the scalar composition theorem computes the other terms.
  rw [sectionEntry_comp_eq_sum_add t ψ hψ v t' ρ hρ θ hθ t'' χ hχ ℓ P R,
    classicalPrincipalSymbol_add
      (Submodule.sum_mem _ fun j _ ↦ comp_mem_classicalPseudodifferentialOperators (hRj j)
        (hθPj j))
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1
        (comp_mem_sectionClassicalPseudodifferentialOperators
          (comp_smul_mem_sectionClassicalPseudodifferentialOperators hR _) hP)).2
        t ψ hψ v t'' χ hχ ℓ),
    classicalPrincipalSymbol_sectionEntry_comp_one_sub_comp_eq_zero hR hP t ψ hψ v t'' χ hχ ℓ hθx,
    add_zero,
    classicalPrincipalSymbol_sum _ fun j _ ↦ comp_mem_classicalPseudodifferentialOperators (hRj j)
      (hθPj j)]
  simp_rw [classicalPrincipalSymbol_comp (hRj _) (hθPj _),
    classicalPrincipalSymbol_mulLeft_comp (hPj _), classicalPrincipalSymbol_sectionEntry hR,
    classicalPrincipalSymbol_sectionEntry hP]
  -- Expand `σ(P) (t⁻¹ v)` in the frame `t'⁻¹ bⱼ` of `F` at `x`.
  rw [LinearMap.comp_apply]
  conv_rhs => rw [← t'.sum_repr_smul_symmL b hxF
    (sectionClassicalPrincipalSymbol m P x ξ (t.symm x v))]
  simp only [map_sum, map_smul, Finset.mul_sum, smul_eq_mul, ContMDiffMap.ofReal_apply,
    hρx.self_of_nhds, hθx.self_of_nhds, t'.symmL_apply (R := ℂ) hxF, Basis.coord_apply,
    LinearMap.coe_toContinuousLinearMap']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- **Composing with operators of order `0` on both sides.** For `B : Γ(G) → Γ(E)` and
`A : Γ(F) → Γ(G')` of order `0` and `P : Γ(E) → Γ(F)` of order `m`,
`σ_m(A ∘ P ∘ B)(x, ξ) = σ₀(A)(x, ξ) ∘ σ_m(P)(x, ξ) ∘ σ₀(B)(x, ξ)`. This is the principal symbol
of an entry `prᵢ ∘ P ∘ inⱼ` of an operator between direct sums, and of a block `inᵢ ∘ Pᵢⱼ ∘ prⱼ`. -/
theorem sectionClassicalPrincipalSymbol_comp_comp {U' : Type*} [NormedAddCommGroup U']
    [NormedSpace ℂ U'] [FiniteDimensional ℂ U'] {G' : M → Type*}
    [TopologicalSpace (TotalSpace U' G')] [∀ x, AddCommGroup (G' x)] [∀ x, Module ℝ (G' x)]
    [∀ x, Module ℂ (G' x)] [∀ x, TopologicalSpace (G' x)] [FiberBundle U' G']
    [VectorBundle ℝ U' G'] [VectorBundle ℂ U' G']
    [ContMDiffVectorBundle ∞ U' G' 𝓘(ℝ, CoordinateSpace n)]
    {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U', G'⟯}
    (hA : A ∈ sectionClassicalPseudodifferentialOperators 0)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hB : B ∈ sectionClassicalPseudodifferentialOperators 0) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (A ∘ₗ P ∘ₗ B) x ξ =
      sectionClassicalPrincipalSymbol 0 A x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ ∘ₗ
        sectionClassicalPrincipalSymbol 0 B x ξ := by
  have h := sectionClassicalPrincipalSymbol_comp hA
    (comp_mem_sectionClassicalPseudodifferentialOperators hP hB) x ξ
  rw [sectionClassicalPrincipalSymbol_comp hP hB, add_zero, zero_add] at h
  exact h

omit [FiniteDimensional ℂ W] in
/-- **The principal symbol of a power** is the power of the principal symbol:
`σ_{k m}(P ^ k)(x, ξ) = σ_m(P)(x, ξ) ^ k` for a classical pseudodifferential operator
`P : Γ(E) → Γ(E)` of order `m` and a nonzero covector `ξ`. The covector must be nonzero for
`k = 0`, since the principal symbol of the identity vanishes at the zero covector. -/
theorem sectionClassicalPrincipalSymbol_pow
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (k : ℕ) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol (k * m) (P ^ k) x ξ =
      sectionClassicalPrincipalSymbol m P x ξ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul, Module.End.one_eq_id,
      sectionClassicalPrincipalSymbol_id x hξ, Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Nat.cast_succ, add_one_mul, add_comm,
      sectionClassicalPrincipalSymbol_comp hP
        (pow_mem_sectionClassicalPseudodifferentialOperators hP k), ih, pow_succ',
      Module.End.mul_eq_comp]

/-! ### Ellipticity -/

/-- **Compositions of elliptic operators are elliptic.** If `P : Γ(E) → Γ(F)` of order `m` and
`R : Γ(F) → Γ(G)` of order `m'` are elliptic at `x`, then so is `R ∘ P`, of order `m' + m`. -/
theorem IsSectionClassicalEllipticAt.comp
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x : M}
    (hRx : IsSectionClassicalEllipticAt m' R x) (hPx : IsSectionClassicalEllipticAt m P x) :
    IsSectionClassicalEllipticAt (m' + m) (R ∘ₗ P) x :=
  isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
    rw [sectionClassicalPrincipalSymbol_comp hR hP, LinearMap.coe_comp]
    exact (isSectionClassicalEllipticAt_iff.1 hRx ξ hξ).comp
      (isSectionClassicalEllipticAt_iff.1 hPx ξ hξ)

/-- **Compositions of elliptic operators are elliptic.** -/
theorem IsSectionClassicalElliptic.comp
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hRe : IsSectionClassicalElliptic m' R) (hPe : IsSectionClassicalElliptic m P) :
    IsSectionClassicalElliptic (m' + m) (R ∘ₗ P) :=
  isSectionClassicalElliptic_iff.2 fun x ↦
    (isSectionClassicalElliptic_iff.1 hRe x).comp hR hP (isSectionClassicalElliptic_iff.1 hPe x)

section Chart

open scoped Distributions SchwartzMap

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (tE : Trivialization V (π V E)) [MemTrivializationAtlas tE] (hE : e.source ⊆ tE.baseSet)
  (tF : Trivialization W (π W F)) [MemTrivializationAtlas tF] (hF : e.source ⊆ tF.baseSet)
  (tG : Trivialization U (π U G)) [MemTrivializationAtlas tG]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] in
/-- **The chart symbol of `R ∘ X P`.** Let `X` be a cutoff `χ` in the chart target read on `M`,
`χ ∘ e` on the chart source and `0` off it, and let `χ₂` equal `1` on the support of `χ`. If `a`
and `b` are the symbols of the chart compressions of `R : Γ(F) → Γ(G)` by `φ`, `χ₂` and of
`P : Γ(E) → Γ(F)` by `χ`, `ψ`, read in trivializations of `E`, `F` and `G` over the chart source,
then `a # b` is the symbol of the chart compression of `R ∘ X P` by `φ` and `ψ`: the factor `X`
keeps the output of `P` inside the chart, where it is read off by `Op(b)`. -/
theorem quantizeSchwartzValue_sharp_eq_apply_chartCutoffSection_comp_smul_comp
    {φ ψ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχ₂ : ∀ y ∈ tsupport χ, χ₂ y = 1)
    {a : ClassicalSymbol n W U m'} {b : ClassicalSymbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, W)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.toSymbol.coefficient u y =
        φ y • tG.continuousLinearMapAt ℂ (e.symm y)
          (R (tF.chartCutoffSection he hF χ₂ u) (e.symm y)))
    (hb : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue b.toSymbol.coefficient u y =
        χ y • tF.continuousLinearMapAt ℂ (e.symm y)
          (P (tE.chartCutoffSection he hE ψ u) (e.symm y)))
    (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n) :
    quantizeSchwartzValue (a.sharp b
        (hasCompactSpatialSupport_of_quantizeSchwartzValue_eq_apply_chartCutoffSection he tE hE tF
          hb)).toSymbol.coefficient u y =
      φ y • tG.continuousLinearMapAt ℂ (e.symm y)
        ((R ∘ₗ (e.complexCutoffPullback he χ 1 • LinearMap.id) ∘ₗ P)
          (tE.chartCutoffSection he hE ψ u) (e.symm y)) := by
  rw [ClassicalSymbol.toSymbol_sharp, Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue,
    ha, LinearMap.comp_apply, LinearMap.comp_apply]
  -- The section read off from `Op(b) u` by `χ₂` is `X · P (t⁻¹ ((ψ u) ∘ e))`.
  congr 4
  ext p
  rw [LinearMap.smul_apply, LinearMap.id_apply, ContMDiffSection.smul_apply_of_normedAlgebra]
  by_cases hp : p ∈ e.source
  · rw [tF.chartCutoffSection_apply_of_mem he hF _ _ hp, HasCompactSupport.toSchwartzMap_toFun,
      hb, e.left_inv hp, e.complexCutoffPullback_apply_of_mem he _ _ hp]
    by_cases hχp : χ (e p) = 0
    · simp [hχp, ← tF.symmL_apply (R := ℂ) (hF hp)]
    rw [hχ₂ _ (subset_tsupport _ hχp), one_smul, ← Complex.coe_smul (χ (e p)),
      tF.symm_apply_smul (hF hp),
      ← tF.symmL_apply (R := ℂ) (hF hp), tF.symmL_continuousLinearMapAt (hF hp)]
    simp [Complex.real_smul]
  · simp [tF.chartCutoffSection_apply_of_notMem he hF _ _ hp,
      e.complexCutoffPullback_apply_of_notMem he _ _ hp]

end Chart

end Composition

/-! ### Operators assembled from blocks -/

section Blocks

variable {ι : Type*} [Fintype ι]
  {UX : ι → Type*} [∀ k, NormedAddCommGroup (UX k)] [∀ k, NormedSpace ℂ (UX k)]
  [∀ k, FiniteDimensional ℂ (UX k)] {X : ι → M → Type*}
  [∀ k, TopologicalSpace (TotalSpace (UX k) (X k))] [∀ k x, AddCommGroup (X k x)]
  [∀ k x, Module ℝ (X k x)] [∀ k x, Module ℂ (X k x)] [∀ k x, TopologicalSpace (X k x)]
  [∀ k, FiberBundle (UX k) (X k)] [∀ k, VectorBundle ℝ (UX k) (X k)]
  [∀ k, VectorBundle ℂ (UX k) (X k)]
  [∀ k, ContMDiffVectorBundle ∞ (UX k) (X k) 𝓘(ℝ, CoordinateSpace n)]
  {UY : ι → Type*} [∀ k, NormedAddCommGroup (UY k)] [∀ k, NormedSpace ℂ (UY k)]
  [∀ k, FiniteDimensional ℂ (UY k)] {Y : ι → M → Type*}
  [∀ k, TopologicalSpace (TotalSpace (UY k) (Y k))] [∀ k x, AddCommGroup (Y k x)]
  [∀ k x, Module ℝ (Y k x)] [∀ k x, Module ℂ (Y k x)] [∀ k x, TopologicalSpace (Y k x)]
  [∀ k, FiberBundle (UY k) (Y k)] [∀ k, VectorBundle ℝ (UY k) (Y k)]
  [∀ k, VectorBundle ℂ (UY k) (Y k)]
  [∀ k, ContMDiffVectorBundle ∞ (UY k) (Y k) 𝓘(ℝ, CoordinateSpace n)]
  {L : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); UY k, Y k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {T : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); UX k, X k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); UY k, Y k⟯}
  {R : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); UX k, X k⟯}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- An operator `∑ₖ Lₖ Tₖ Rₖ : Γ(E) → Γ(F)` assembled from blocks `Tₖ : Γ(Xₖ) → Γ(Yₖ)` of order
`m`, through operators `Rₖ : Γ(E) → Γ(Xₖ)` and `Lₖ : Γ(Yₖ) → Γ(F)` of order `0`, has order `m`. -/
theorem sum_comp_comp_mem_sectionClassicalPseudodifferentialOperators
    (hL : ∀ k, L k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hT : ∀ k, T k ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : ∀ k, R k ∈ sectionClassicalPseudodifferentialOperators 0) :
    ∑ k, L k ∘ₗ T k ∘ₗ R k ∈ sectionClassicalPseudodifferentialOperators m :=
  Submodule.sum_mem _ fun k _ ↦
    comp_comp_mem_sectionClassicalPseudodifferentialOperators (hL k) (hT k) (hR k)

/-- The principal symbol of `∑ₖ Lₖ Tₖ Rₖ`, for `Tₖ` of order `m` and `Lₖ`, `Rₖ` of order `0`, is
`∑ₖ σ₀(Lₖ) σ_m(Tₖ) σ₀(Rₖ)`. -/
theorem sectionClassicalPrincipalSymbol_sum_comp_comp
    (hL : ∀ k, L k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hT : ∀ k, T k ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : ∀ k, R k ∈ sectionClassicalPseudodifferentialOperators 0) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (∑ k, L k ∘ₗ T k ∘ₗ R k) x ξ =
      ∑ k, sectionClassicalPrincipalSymbol 0 (L k) x ξ ∘ₗ
        sectionClassicalPrincipalSymbol m (T k) x ξ ∘ₗ
          sectionClassicalPrincipalSymbol 0 (R k) x ξ := by
  rw [sectionClassicalPrincipalSymbol_sum _ fun k _ ↦
    comp_comp_mem_sectionClassicalPseudodifferentialOperators (hL k) (hT k) (hR k)]
  exact Finset.sum_congr rfl fun k _ ↦
    sectionClassicalPrincipalSymbol_comp_comp (hL k) (hT k) (hR k) x ξ

variable {J : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); UX k, X k⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {p : ∀ k, Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); UX k, X k⟯}

/-- The principal symbols of order `0` of operators `Jₖ : Γ(Xₖ) → Γ(E)` and `pₖ : Γ(E) → Γ(Xₖ)`
that decompose `Γ(E)` into the `Γ(Xₖ)` decompose the fibre `E_x` into the `Xₖ x`, at every
nonzero covector. -/
theorem _root_.LinearMap.IsPiDecomposition.sectionClassicalPrincipalSymbol
    (h : LinearMap.IsPiDecomposition J p)
    (hJ : ∀ k, J k ∈ sectionClassicalPseudodifferentialOperators 0)
    (hp : ∀ k, p k ∈ sectionClassicalPseudodifferentialOperators 0) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    LinearMap.IsPiDecomposition (fun k ↦ TauCeti.sectionClassicalPrincipalSymbol 0 (J k) x ξ)
      (fun k ↦ TauCeti.sectionClassicalPrincipalSymbol 0 (p k) x ξ) := by
  -- The principal symbol of a composition of operators of order `0` is the composition.
  have hcomp {k l : ι} : TauCeti.sectionClassicalPrincipalSymbol 0 (p k) x ξ ∘ₗ
      TauCeti.sectionClassicalPrincipalSymbol 0 (J l) x ξ =
        TauCeti.sectionClassicalPrincipalSymbol 0 (p k ∘ₗ J l) x ξ := by
    simpa using (sectionClassicalPrincipalSymbol_comp (hp k) (hJ l) x ξ).symm
  refine ⟨fun k ↦ by rw [hcomp, h.comp_self k, sectionClassicalPrincipalSymbol_id x hξ],
    fun k l hkl ↦ by rw [hcomp, h.comp_of_ne k l hkl, sectionClassicalPrincipalSymbol_zero], ?_⟩
  have hsum := sectionClassicalPrincipalSymbol_sum (m := 0) Finset.univ
    (P := fun k ↦ J k ∘ₗ p k) (fun k _ ↦ by
      simpa using comp_mem_sectionClassicalPseudodifferentialOperators (hJ k) (hp k)) x ξ
  rw [h.sum_comp, sectionClassicalPrincipalSymbol_id x hξ] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa using (sectionClassicalPrincipalSymbol_comp (hJ k) (hp k) x ξ).symm

end Blocks

/-! ### Inverses modulo lower order -/

section Inverse

variable {m' : ℝ}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- **Left inverses modulo lower order.** Let `P : Γ(E) → Γ(F)` have order `m` and
`Q : Γ(F) → Γ(E)` order `m'`, with `m' + m = 0`. If `Q ∘ P - 1` has order `-1`, then
`σ_{m'}(Q)(x, ξ) ∘ σ_m(P)(x, ξ)` is the identity of `E_x` at every nonzero covector `ξ`. -/
theorem sectionClassicalPrincipalSymbol_comp_eq_id_of_comp_sub_id_mem
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m' + m = 0)
    (h : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-1)) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol m' Q x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ =
      LinearMap.id := by
  have hQP : Q ∘ₗ P = LinearMap.id + (Q ∘ₗ P - LinearMap.id) := by abel
  rw [← sectionClassicalPrincipalSymbol_comp hQ hP, hm, hQP,
    sectionClassicalPrincipalSymbol_add_of_mem_sub_one (by rwa [zero_sub]),
    sectionClassicalPrincipalSymbol_id x hξ]

/-- **Operators invertible modulo lower order are elliptic.** Let `P : Γ(E) → Γ(F)` have order `m`
and `Q : Γ(F) → Γ(E)` order `m'`, with `m' + m = 0`. If `Q ∘ P - 1` and `P ∘ Q - 1` have
order `-1`, then `P` is elliptic of order `m` at every point. -/
theorem IsSectionClassicalEllipticAt.of_comp_sub_id_mem
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m' + m = 0)
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-1))
    (hPQ : P ∘ₗ Q - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-1)) (x : M) :
    IsSectionClassicalEllipticAt m P x := isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
  have hl := sectionClassicalPrincipalSymbol_comp_eq_id_of_comp_sub_id_mem hQ hP hm hQP x hξ
  have hr := sectionClassicalPrincipalSymbol_comp_eq_id_of_comp_sub_id_mem hP hQ
    (by rw [add_comm, hm]) hPQ x hξ
  exact ⟨Function.LeftInverse.injective fun u ↦ LinearMap.congr_fun hl u,
    Function.RightInverse.surjective fun u ↦ LinearMap.congr_fun hr u⟩

/-- **Conjugation by an invertible operator of order `0` preserves ellipticity.** Let
`G : Γ(E) ≃ Γ(F)` be a linear isomorphism such that `G` and `G⁻¹` are classical pseudodifferential
operators of order `0`, for instance a smooth bundle isomorphism. If `R : Γ(E) → Γ(E)` is elliptic
of order `m`, then so is its conjugate `G R G⁻¹ : Γ(F) → Γ(F)`. -/
theorem IsSectionClassicalElliptic.conj
    {R : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) (hRe : IsSectionClassicalElliptic m R)
    (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (hG : (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      sectionClassicalPseudodifferentialOperators 0)
    (hG' : (G.symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0) :
    IsSectionClassicalElliptic m (G.conj R) := by
  -- `G` and `G⁻¹` are inverse to each other, so both are elliptic of order `0`.
  have hGe : IsSectionClassicalElliptic 0
      (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
    isSectionClassicalElliptic_iff.2 <| IsSectionClassicalEllipticAt.of_comp_sub_id_mem hG' hG
      (add_zero 0) (by simp [zero_mem]) (by simp [zero_mem])
  have hG'e : IsSectionClassicalElliptic 0
      (G.symm : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :=
    isSectionClassicalElliptic_iff.2 <| IsSectionClassicalEllipticAt.of_comp_sub_id_mem hG hG'
      (add_zero 0) (by simp [zero_mem]) (by simp [zero_mem])
  have h := (hGe.comp hG hR hRe).comp (comp_mem_sectionClassicalPseudodifferentialOperators hG hR)
    hG' hG'e
  rw [zero_add, add_zero] at h
  rwa [LinearEquiv.conj_apply]

/-- **The principal symbol under bundle isomorphisms.** Let `G : Γ(E) ≃ Γ(F)` act through linear
isomorphisms `L_x : E_x ≃ F_x` of the fibres, and let `R : Γ(E) → Γ(E)` be a classical
pseudodifferential operator of order `m`. Then `σ_m(G R G⁻¹)(x, ξ) = L_x ∘ σ_m(R)(x, ξ) ∘ L_x⁻¹`. In
particular the principal symbol does not depend on the model fibre of `E`. -/
theorem sectionClassicalPrincipalSymbol_conj_of_apply_eq
    {R : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    {G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {L : ∀ x, E x ≃ₗ[ℂ] F x} (hG : ∀ u x, G u x = L x (u x)) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (G.conj R) x ξ =
      (L x).conj (sectionClassicalPrincipalSymbol m R x ξ) := by
  have hG' u x : G.symm u x = (L x).symm (u x) := by
    rw [LinearEquiv.eq_symm_apply, ← hG, LinearEquiv.apply_symm_apply]
  have hGf := ContMDiffSection.map_smul_of_apply_eq (G := G.toLinearMap)
    (Φ := fun x ↦ (L x).toLinearMap) hG
  have hGf' := ContMDiffSection.map_smul_of_apply_eq (G := G.symm.toLinearMap)
    (Φ := fun x ↦ (L x).symm.toLinearMap) hG'
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, sectionClassicalPrincipalSymbol_comp_comp
    (mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul hGf) hR
    (mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul hGf')]
  obtain rfl | hξ := eq_or_ne ξ 0
  · simp
  rw [sectionClassicalPrincipalSymbol_eq_of_map_smul (L := (L x).toLinearMap) hGf hξ (hG · x),
    sectionClassicalPrincipalSymbol_eq_of_map_smul (L := (L x).symm.toLinearMap) hGf' hξ (hG' · x),
    LinearEquiv.conj_apply, LinearMap.comp_assoc]

end Inverse

end TauCeti
