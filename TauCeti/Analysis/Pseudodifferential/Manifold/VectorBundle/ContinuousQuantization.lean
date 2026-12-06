/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ContinuousQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SymbolQuantization
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Continuous quantization of principal symbols between vector bundles

Let `M` be a compact manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`. Every classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` extends to a bounded operator `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`
(`TauCeti.sectionChartSobolevExtension`), and its principal symbol is a smooth positively
homogeneous `Hom(E, F)`-valued symbol of degree `m` (`TauCeti.sectionHomogeneousCotangentSymbols`).
This file shows that there is a linear map `Q` from these symbols to the classical
pseudodifferential operators of order `m` with `σ_m(Q(a)) = a`, continuous for the `C^∞` topology of
the symbols on compact sets of positions times the unit sphere of frequencies, read in charts and
frames, and the operator norm of `H^s(M; E) → H^q(M; F)`. As a consequence, a continuous family
`a_y` of principal symbols, for instance a homotopy of elliptic symbols, lifts to a family of
classical pseudodifferential operators `P_y` with `σ_m(P_y) = a_y`, continuous in the operator norm,
which starts at any prescribed operator `P₀` with principal symbol `a_{y₀}`: take
`P_y = Q(a_y) + P₀ - Q(a_{y₀})`. This is the bundle form of
`TauCeti.exists_classicalPrincipalSymbol_eq_and_continuous_chartSobolevExtension`.

## The construction

Take a finite partition of unity `ρᵢ` on `M` subordinate to the common base sets of
trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, cutoffs `θᵢ` equal to `1` near the supports of the
`ρᵢ` and supported in these base sets, bases `(bₖ)` of `V` and `(cⱼ)` of `W`, and the continuous
linear quantization `Q₀` of scalar principal symbols
(`TauCeti.exists_linearMap_classicalPrincipalSymbol_eq_and_continuous`). Then

`Q(a) s = ∑ᵢ ∑ⱼ ∑ₖ Q₀(aᵢⱼₖ) (θᵢ bₖ*(tᵢ s)) θᵢ t'ᵢ⁻¹ cⱼ`,

where `aᵢⱼₖ(x, ξ) = ρᵢ(x) θᵢ(x) cⱼ*(t'ᵢ (a(x, ξ) (tᵢ⁻¹ bₖ)))` are the scalar readings of `a`. It has
principal symbol `∑ᵢ ρᵢ a = a`
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_toSpanSingleton_comp_comp_cutoffFrameCoeff`).

## Continuity

Each term is a scalar operator `A` tensored with cut-off frames, `s ↦ A (ρ ℓ(t s)) σ`. Its
extension to `H^s(M; E) → H^q(M; F)` factors as

`H^s(M; E) → H^s(M) → H^q(M) → H^q(M; F)`

through the extension of `A` to the scalar Sobolev spaces
(`TauCeti.sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff`): taking a
frame coefficient `s ↦ ρ ℓ(t s)` is bounded `H^s(M; E) → H^s(M)`
(`TauCeti.exists_norm_chartReading_cutoffFrameCoeff_le`), and so is multiplying a function by the
smooth section `σ`, from `H^q(M)` to `H^q(M; F)`
(`TauCeti.exists_norm_sectionChartReading_smul_le`): its readings are those of the function
multiplied by the smooth frame coefficients of `σ`, an operator of order `0`. Since composition
with fixed bounded operators is continuous, the continuity of `Q₀` in the operator norm of the
scalar Sobolev spaces passes to `Q`.

## Main results

* `TauCeti.exists_linearMap_sectionClassicalPrincipalSymbol_eq_and_continuous`: on a compact
  manifold there is a linear map `Q` from principal symbols to classical pseudodifferential
  operators between the bundles with `σ_m(Q(a)) = a`, continuous in the above sense.
* `TauCeti.continuous_sectionChartHomogeneousSymbol_of_contDiffOn`: families of principal symbols
  whose readings are jointly smooth in the parameter, the position and the nonzero frequency are
  continuous in this sense.
* `TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_continuous_sectionChartSobolevExtension`:
  continuous families of principal symbols lift to continuous families of operators with a
  prescribed initial value.

## References

* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.2 and its proof,
  (5.35)–(5.36) (the quantization of principal symbols by patching and its continuity).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5 (continuous families of symbols and operators).
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

open OpenPartialHomeomorph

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
  {m : ℝ} {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}
  {α : Type*} [Fintype α] {c : α → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₀ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)} {s q : ℝ}

variable (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ₀ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (φ₀ i) 1 x = 1)

/-! ### The quantization of principal symbols between bundles -/

variable (n V E W F m) in
/-- The reading `χ(x) ψ(x) ℓ(t'ₓ (a(x, ξ) (t⁻¹ₓ v)))` of a smooth homogeneous `Hom(E, F)`-valued
symbol `a`, as a linear map to the smooth homogeneous scalar symbols. -/
private def sectionSymbolReading (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
    (ℓ : W →L[ℂ] ℂ) :
    sectionHomogeneousCotangentSymbols n V E W F m →ₗ[ℂ] homogeneousCotangentSymbols n M m where
  toFun a := ⟨_, mem_sectionHomogeneousCotangentSymbols_iff.1 a.property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ⟩
  map_add' a a' := Subtype.ext <| funext₂ fun x ξ ↦ by simp [mul_add]
  map_smul' z a := Subtype.ext <| funext₂ fun x ξ ↦ by simp [mul_left_comm]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- The reading of `a` is the function `(x, ξ) ↦ χ(x) ψ(x) ℓ(t'ₓ (a(x, ξ) (t⁻¹ₓ v)))`. -/
private theorem coe_sectionSymbolReading_apply (t₀ : Trivialization V (π V E))
    [MemTrivializationAtlas t₀] (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V) (t₀' : Trivialization W (π W F))
    [MemTrivializationAtlas t₀'] (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (a : sectionHomogeneousCotangentSymbols n V E W F m) :
    (sectionSymbolReading n V E W F m t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ a :
        (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ) =
      fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) *
        ℓ (t₀'.continuousLinearMapAt ℂ x (a.val x ξ (t₀.symm x v))) :=
  rfl

section Quantization

variable {Q₀ : homogeneousCotangentSymbols n M m →ₗ[ℂ]
    (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)}
  {γ : Type*} [Fintype γ] {T : γ → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (T i)]
  {T' : γ → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (T' i)]
  {ϱ θ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hθE : ∀ i, tsupport (θ i) ⊆ (T i).baseSet} {hθF : ∀ i, tsupport (θ i) ⊆ (T' i).baseSet}
  {hϱF : ∀ i, tsupport (ϱ i) ⊆ (T' i).baseSet}

variable (Q₀ T T' ϱ θ hθE hθF hϱF) in
/-- The term `u ↦ Q₀(aᵢⱼₖ) (θᵢ bₖ*(Tᵢ u)) θᵢ T'ᵢ⁻¹ cⱼ` of the quantization of a smooth homogeneous
`Hom(E, F)`-valued symbol `a`, built from the quantization `Q₀` of its scalar reading
`aᵢⱼₖ(x, ξ) = ϱᵢ(x) θᵢ(x) cⱼ*(T'ᵢ (a(x, ξ) (Tᵢ⁻¹ bₖ)))`, for bases `(bₖ)` of `V` and `(cⱼ)` of
`W`. -/
private def sectionQuantizationTerm (i : γ) (j : Fin (finrank ℂ W)) (k : Fin (finrank ℂ V))
    (a : sectionHomogeneousCotangentSymbols n V E W F m) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
  (LinearMap.toSpanSingleton _ _
      ((T' i).cutoffFrameSection (θ i) (hθF i) (finBasis ℂ W j))).restrictScalars ℂ ∘ₗ
    Q₀ (sectionSymbolReading n V E W F m (T i) (θ i) (hθE i) (finBasis ℂ V k) (T' i) (ϱ i)
      (hϱF i) ((finBasis ℂ W).coord j).toContinuousLinearMap a) ∘ₗ
    (T i).cutoffFrameCoeff (θ i) (hθE i) ((finBasis ℂ V).coord k).toContinuousLinearMap

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [Fintype γ] in
/-- Each term of the quantization is a classical pseudodifferential operator of order `m`. -/
private theorem sectionQuantizationTerm_mem
    (hQ₀ : ∀ a, Q₀ a ∈ classicalPseudodifferentialOperators m) (i : γ) (j : Fin (finrank ℂ W))
    (k : Fin (finrank ℂ V)) (a : sectionHomogeneousCotangentSymbols n V E W F m) :
    sectionQuantizationTerm Q₀ T T' ϱ θ hθE hθF hϱF i j k a ∈
      sectionClassicalPseudodifferentialOperators m :=
  toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
    (hQ₀ _) _ _ _ _ _

variable (Q₀ T T' ϱ θ hθE hθF hϱF) in
/-- The quantization `Q(a) = ∑ᵢ ∑ⱼ ∑ₖ Qᵢⱼₖ(a)` of smooth homogeneous `Hom(E, F)`-valued symbols,
the sum of the terms `TauCeti.sectionQuantizationTerm`. -/
private def sectionQuantization :
    sectionHomogeneousCotangentSymbols n V E W F m →ₗ[ℂ]
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) where
  toFun a := ∑ i, ∑ j, ∑ k, sectionQuantizationTerm Q₀ T T' ϱ θ hθE hθF hϱF i j k a
  map_add' a a' := by
    simp only [sectionQuantizationTerm, map_add, LinearMap.add_comp, LinearMap.comp_add,
      Finset.sum_add_distrib]
  map_smul' z a := by
    simp only [sectionQuantizationTerm, map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      Finset.smul_sum, RingHom.id_apply]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The quantization is the sum of its terms. -/
private theorem sectionQuantization_apply (a : sectionHomogeneousCotangentSymbols n V E W F m) :
    sectionQuantization Q₀ T T' ϱ θ hθE hθF hϱF a =
      ∑ i, ∑ j, ∑ k, sectionQuantizationTerm Q₀ T T' ϱ θ hθE hθF hϱF i j k a :=
  rfl

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The quantization of every symbol is a classical pseudodifferential operator of order `m`. -/
private theorem sectionQuantization_mem (hQ₀ : ∀ a, Q₀ a ∈ classicalPseudodifferentialOperators m)
    (a : sectionHomogeneousCotangentSymbols n V E W F m) :
    sectionQuantization Q₀ T T' ϱ θ hθE hθF hϱF a ∈
      sectionClassicalPseudodifferentialOperators m := by
  rw [sectionQuantization_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦
    sectionQuantizationTerm_mem hQ₀ i j k a

/-- The quantization inverts the principal symbol map when `Q₀` does, the `ϱᵢ` add up to `1` and
`θᵢ = 1` on the support of `ϱᵢ`. -/
private theorem sectionClassicalPrincipalSymbol_sectionQuantization
    (hQ₀ : ∀ a, Q₀ a ∈ classicalPseudodifferentialOperators m)
    (hQ₀a : ∀ a, classicalPrincipalSymbol m (Q₀ a) = a) (hϱ : ∀ x, ∑ i, ϱ i x = 1)
    (hθϱ : ∀ i, ∀ x ∈ tsupport (ϱ i), θ i x = 1)
    (a : sectionHomogeneousCotangentSymbols n V E W F m) :
    sectionClassicalPrincipalSymbol m (sectionQuantization Q₀ T T' ϱ θ hθE hθF hϱF a) = a := by
  ext x ξ u
  rw [sectionQuantization_apply, sectionClassicalPrincipalSymbol_sum _ fun i _ ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦
      sectionQuantizationTerm_mem hQ₀ i j k a, LinearMap.sum_apply]
  -- Over the `i`-th trivializations the terms have principal symbol `ϱᵢ a`.
  simp only [sectionQuantizationTerm,
    sectionClassicalPrincipalSymbol_sum_sum_toSpanSingleton_comp_comp_cutoffFrameCoeff (T _)
      (T' _) (ϱ _) (θ _) (hθE _) (hθF _) (hθϱ _) (fun _ _ ↦ hQ₀ _)
      (fun _ _ ↦ (hQ₀a _).trans (coe_sectionSymbolReading_apply _ _ _ _ _ _ _ _ a)),
    LinearMap.smul_apply]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hϱ x, Complex.ofReal_one, one_smul]

include hψ hρψ hφ₀ in
/-- The quantization is continuous when `Q₀` is continuous for the chart partition `φ₀ᵢ` in the
charts `cᵢ`. -/
private theorem continuous_sectionChartSobolevExtension_sectionQuantization
    (hQ₀ : ∀ a, Q₀ a ∈ classicalPseudodifferentialOperators m) (hq : q ≤ s - m) {X : Type*}
    [TopologicalSpace X]
    (hQ₀c : ∀ {a : X → homogeneousCotangentSymbols n M m},
      (∀ (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
        (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)),
        Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀ (a y).property) →
      Continuous fun y ↦ chartSobolevExtension hc φ₀ hc φ₀ (Q₀ (a y)) s q)
    {a : X → sectionHomogeneousCotangentSymbols n V E W F m}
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
    Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      (sectionQuantization Q₀ T T' ϱ θ hθE hθF hϱF (a y)) s q := by
  have hmem := sectionQuantizationTerm_mem (T := T) (T' := T') (ϱ := ϱ) (θ := θ) (hθE := hθE)
    (hθF := hθF) (hϱF := hϱF) hQ₀
  simp_rw [sectionQuantization_apply,
    sectionChartSobolevExtension_sum_of_mem _ (fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.sum_mem _ fun k _ ↦ hmem i j k _) hψ hρψ hq,
    sectionChartSobolevExtension_sum_of_mem _ (fun j _ ↦ Submodule.sum_mem _ fun k _ ↦
      hmem _ j k _) hψ hρψ hq,
    sectionChartSobolevExtension_sum_of_mem _ (fun k _ ↦ hmem _ _ k _) hψ hρψ hq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun k _ ↦ ?_
  -- Each term is a scalar quantization tensored with cut-off frames.
  exact continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff hψ hρψ
    hφ₀ hφ₀ (fun _ ↦ hQ₀ _) hq (hQ₀c fun e₀ he₀ θ₀ ↦ ha (T i) (θ i) (hθE i) (finBasis ℂ V k)
      (T' i) (ϱ i) (hϱF i) ((finBasis ℂ W).coord j).toContinuousLinearMap e₀ he₀ θ₀) _ _ _ _ _

end Quantization

/-- **A continuous linear quantization of principal symbols between bundles.** On a compact
manifold there is a linear map `Q` from the smooth positively homogeneous `Hom(E, F)`-valued
symbols of degree `m` on the cotangent bundle to the classical pseudodifferential operators of order
`m` from `Γ(E)` to `Γ(F)` that inverts the principal symbol map, `σ_m(Q(a)) = a`, and is
continuous: for every family `y ↦ a y` whose readings `χ(x) ψ(x) ℓ(t'ₓ (a_y(x, ξ) (t⁻¹ₓ v)))` in all
trivializations, read in every chart of the maximal atlas and localized by every cutoff, depend
continuously on `y` as homogeneous symbols, the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`,
of the operators `Q(a y)` depend continuously on `y` in the operator norm, for the Sobolev spaces of
all chart and frame data. -/
theorem exists_linearMap_sectionClassicalPrincipalSymbol_eq_and_continuous [CompactSpace M] :
    ∃ Q : sectionHomogeneousCotangentSymbols n V E W F m →ₗ[ℂ]
        (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ a, Q a ∈ sectionClassicalPseudodifferentialOperators m) ∧
      (∀ a, sectionClassicalPrincipalSymbol m (Q a) = a) ∧
      ∀ {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
        {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
        {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
        {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
        [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
        {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
        {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
        {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
        {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
        {t' : ν → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
        {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
        {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W} {s q : ℝ},
        (∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) →
        (∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) → q ≤ s - m →
        ∀ {X : Type*} [TopologicalSpace X] {a : X → sectionHomogeneousCotangentSymbols n V E W F m},
          (∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
            (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
            (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
            (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
            (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
            (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
            (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)),
            Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀
              (mem_sectionHomogeneousCotangentSymbols_iff.1 (a y).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀
                ℓ)) →
          Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
            (Q (a y)) s q := by
  obtain ⟨Q₀, hQ₀, hQ₀a, hQ₀c⟩ :=
    exists_linearMap_classicalPrincipalSymbol_eq_and_continuous (n := n) (M := M) (m := m)
  -- A finite partition of unity `ϱᵢ` subordinate to the common base sets of the trivializations
  -- of `E` and `F` at points `xᵢ`, and cutoffs `θᵢ` equal to `1` near the supports of the `ϱᵢ`.
  obtain ⟨γ, _, f, hf⟩ := (isCompact_univ (X := M)).exists_smoothBumpCovering_isSubordinate
    𝓘(ℝ, CoordinateSpace n)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x _ ↦ Filter.inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  set ϱ := f.toSmoothPartitionOfUnity
  have hϱc (i : γ) : IsCompact (tsupport (ϱ i)) :=
    (f i).hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (f.support_toSmoothPartitionOfUnity_subset i))
  choose θ hθ hθ₁ _ hθt _ using fun i ↦ (hϱc i).exists_contMDiff_one_nhds_tsupport_subset
    𝓘(ℝ, CoordinateSpace n) ((trivializationAt V E (f.c i)).open_baseSet.inter
      (trivializationAt W F (f.c i)).open_baseSet) (hf.toSmoothPartitionOfUnity i)
  refine ⟨sectionQuantization Q₀ (fun i ↦ trivializationAt V E (f.c i))
    (fun i ↦ trivializationAt W F (f.c i)) (fun i ↦ ϱ i) (fun i ↦ ⟨θ i, hθ i⟩)
    (fun i ↦ (hθt i).trans inter_subset_left) (fun i ↦ (hθt i).trans inter_subset_right)
    (fun i ↦ (hf.toSmoothPartitionOfUnity i).trans inter_subset_right),
    sectionQuantization_mem hQ₀, sectionClassicalPrincipalSymbol_sectionQuantization hQ₀ hQ₀a
      (fun x ↦ by simpa [← finsum_eq_sum_of_fintype] using ϱ.sum_eq_one (mem_univ x))
      (fun i x hx ↦ (hθ₁ i).self_of_nhdsSet x hx),
    fun hψ hρψ hq _ _ _ ha ↦ ?_⟩
  -- Continuity, through the continuity of `Q₀` for a chart partition of `M`.
  obtain ⟨N, x₀, φ₀, hφ₀⟩ := (isCompact_univ (X := M)).exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n)
  have hφ₀' (x : M) := hφ₀ x (mem_univ x)
  exact continuous_sectionChartSobolevExtension_sectionQuantization hψ hρψ hφ₀' hQ₀ hq
    (fun ha₀ ↦ hQ₀c hφ₀' hq ha₀) ha

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **Jointly smooth families of bundle symbols have continuous localized chart readings.** Let
`p ↦ c p` be a family of smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m`,
indexed by a real normed space, whose readings `χ(x) ψ(x) ℓ(t'ₓ (c_p(x, ξ) (t⁻¹ₓ v)))` in all
trivializations, read in every chart of the maximal atlas, are jointly smooth in the parameter `p`,
the position and the nonzero frequency. Then each such reading, localized by a cutoff `θ₀` in the
chart target, depends continuously on `p` as a homogeneous symbol. This is the continuity
hypothesis of
`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_continuous_sectionChartSobolevExtension`,
and the bundle form of `OpenPartialHomeomorph.continuous_chartHomogeneousSymbol_of_contDiffOn`. -/
theorem continuous_sectionChartHomogeneousSymbol_of_contDiffOn {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : Y → sectionHomogeneousCotangentSymbols n V E W F m}
    (hc : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContDiffOn ℝ ∞ (fun q : Y × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          ((c q.1 : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
            x ξ (t₀.symm x v)))) e₀ q.2)
        (Set.univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
    (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)) :
    Continuous fun p ↦ e₀.chartHomogeneousSymbol he₀ θ₀
      (mem_sectionHomogeneousCotangentSymbols_iff.1 (c p).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ) :=
  e₀.continuous_chartHomogeneousSymbol_of_contDiffOn he₀
    (fun p ↦ mem_sectionHomogeneousCotangentSymbols_iff.1 (c p).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ)
    (hc t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀) θ₀

/-- **Continuous lifts of families of principal symbols between bundles, with a prescribed initial
value.** On a compact manifold, let `y ↦ a y` be a family of smooth positively homogeneous
`Hom(E, F)`-valued symbols of degree `m` on the cotangent bundle whose readings
`χ(x) ψ(x) ℓ(t'ₓ (a_y(x, ξ) (t⁻¹ₓ v)))` in all trivializations, read in every chart of the maximal
atlas and localized by every cutoff, depend continuously on `y` as homogeneous symbols, and let
`P₀ : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` with principal symbol
`a y₀`. Then there are classical pseudodifferential operators `P y` of order `m` with principal
symbols `a y` and `P y₀ = P₀`, whose extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, depend
continuously on `y` in the operator norm, for the Sobolev spaces of all chart and frame data. They
are `P y = Q(a y) + P₀ - Q(a y₀)` for the continuous linear quantization `Q` of
`TauCeti.exists_linearMap_sectionClassicalPrincipalSymbol_eq_and_continuous`. -/
theorem exists_sectionClassicalPrincipalSymbol_eq_and_continuous_sectionChartSobolevExtension
    [CompactSpace M] {X : Type*} [TopologicalSpace X]
    {a : X → sectionHomogeneousCotangentSymbols n V E W F m}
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
    (y₀ : X)
    {P₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP₀ : P₀ ∈ sectionClassicalPseudodifferentialOperators m)
    (hP₀a : sectionClassicalPrincipalSymbol m P₀ = a y₀) :
    ∃ P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      (∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m) ∧
      (∀ y, sectionClassicalPrincipalSymbol m (P y) = a y) ∧ P y₀ = P₀ ∧
      ∀ {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
        {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
        {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
        {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
        [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
        {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
        {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
        {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
        {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
        {t' : ν → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
        {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
        {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W} {s q : ℝ},
        (∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) →
        (∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) → q ≤ s - m →
          Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
            (P y) s q := by
  obtain ⟨Q, hQ, hQa, hQc⟩ := exists_linearMap_sectionClassicalPrincipalSymbol_eq_and_continuous
    (n := n) (V := V) (E := E) (W := W) (F := F) (m := m)
  have hmem (y : X) : Q (a y) + P₀ - Q (a y₀) ∈ sectionClassicalPseudodifferentialOperators m :=
    sub_mem (add_mem (hQ _) hP₀) (hQ _)
  refine ⟨fun y ↦ Q (a y) + P₀ - Q (a y₀), hmem, fun y ↦ ?_, add_sub_cancel_left _ _,
    fun hψ hρψ hq ↦ ?_⟩
  · ext x ξ
    rw [sectionClassicalPrincipalSymbol_sub (add_mem (hQ _) hP₀) (hQ _),
      sectionClassicalPrincipalSymbol_add (hQ _) hP₀, hQa, hQa, hP₀a, add_sub_cancel_right]
  · simp_rw [sectionChartSobolevExtension_sub_of_mem (add_mem (hQ _) hP₀) (hQ _) hψ hρψ hq hq,
      sectionChartSobolevExtension_add_of_mem (hQ _) hP₀ hψ hρψ hq hq, sub_eq_add_neg]
    exact ((hQc hψ hρψ hq ha).add continuous_const).add continuous_const

end TauCeti
