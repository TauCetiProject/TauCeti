/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Map
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Weakly parametric pseudodifferential operators between vector bundles

Let `E` and `F` be smooth complex vector bundles with model fibres `V` and `W` over a manifold `M`
modelled on `ℝⁿ`, and let `R` be an open set of reciprocal spectral parameters `r = 1 / λ`. This
file defines the weakly parametric pseudodifferential operators of frequency order `m` and
anisotropy `d` from the sections of `E` to those of `F`
(`TauCeti.sectionWeakParameterPseudodifferentialOperators`): the families `(P(r))`, `r ∈ R`, of
operators such that

* the family is uniformly properly supported (`TauCeti.IsSectionUniformlyProperlySupported`);
* every matrix entry `f ↦ χ · ℓ(t' (P(r) (f · ψ t⁻¹ v)))` of the family in cut-off frames of `E` and
  `F` (`TauCeti.sectionEntry`) is a weakly parametric pseudodifferential operator of frequency order
  `m` and anisotropy `d` on the functions on `M`
  (`TauCeti.weakParameterPseudodifferentialOperators`).

So the entries are holomorphic in `r`, their symbol estimates in every chart are uniform in
`r ∈ R`, and each parameter derivative costs at most `d` frequency orders. The definition uses all
charts of the maximal atlas and all trivializations in the atlases of the bundles, so it does not
depend on any choice of these. It is the parameter-dependent form of
`TauCeti.sectionClassicalPseudodifferentialOperators`.

If `E` and `F` have finite-dimensional fibres, then in a chart `e` over whose source `E` and `F`
are trivialized by `t` and `t'`, the entries assemble into one matrix-valued symbol: the
compression

`u ↦ φ · t' (P(r) (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹`

is the quantization of `a(·, ·, r)` for a weakly parameter-dependent symbol `a` of frequency order
`m` and anisotropy `d` with values in `V →L[ℂ] W`
(`TauCeti.exists_quantizeSchwartzValue_toSymbol_eq_apply_chartCutoffSection`).

## Main definitions

* `TauCeti.sectionWeakParameterPseudodifferentialOperators`: the weakly parametric
  pseudodifferential operators from `Γ(E)` to `Γ(F)`, a submodule of the families of operators
  indexed by `R`.

## Main results

* `TauCeti.sectionWeakParameterPseudodifferentialOperators_mono`: larger frequency orders and
  anisotropies give larger classes.
* `TauCeti.restrict_mem_sectionWeakParameterPseudodifferentialOperators`: restriction to a smaller
  open set of parameters.
* `TauCeti.const_mem_sectionWeakParameterPseudodifferentialOperators`: a classical
  pseudodifferential operator of order `m` is a constant family of frequency order `m`.
* `TauCeti.smul_mem_sectionWeakParameterPseudodifferentialOperators` and
  `TauCeti.comp_smul_mem_sectionWeakParameterPseudodifferentialOperators`: multiplying by a smooth
  function on either side.
* `TauCeti.smul_comp_smul_mem_sectionWeakParameterPseudodifferentialOperators`: uniform
  pseudolocality. Between functions with disjoint supports, the family has every frequency order.
* `TauCeti.mem_sectionWeakParameterPseudodifferentialOperators_of_forall_smul_mem`: the class is
  local.
* `toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionWeakParameterPseudodifferentialOperators`:
  scalar families tensored with cut-off frames.
* `TauCeti.exists_quantizeSchwartzValue_toSymbol_eq_apply_chartCutoffSection`: the matrix-valued
  symbol in a chart, for bundles with finite-dimensional fibres.
* `cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_weakParameterPseudodifferentialOperators`: if `E`
  has finite-dimensional fibres, reading a family along an arbitrary smooth section of `E` gives a
  weakly parametric pseudodifferential operator on functions.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), Definition 2.1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.32 (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-! ### Weakly parametric pseudodifferential operators -/

/-- The **weakly parametric pseudodifferential operators of frequency order `m` and anisotropy `d`**
from the smooth sections of `E` to those of `F`, for an open set `R` of reciprocal spectral
parameters: the families `(P(r))`, `r ∈ R`, of complex-linear operators such that

* the family is uniformly properly supported (`TauCeti.IsSectionUniformlyProperlySupported`);
* for all trivializations `t` of `E` and `t'` of `F` in their atlases, real smooth functions `ψ`
  and `χ` supported in their base sets, vectors `v` of the model fibre of `E` and complex-linear
  functionals `ℓ` on the model fibre of `F`, the family of matrix entries
  `f ↦ χ · ℓ(t' (P(r) (f · ψ t⁻¹ v)))` (`TauCeti.sectionEntry`) is a weakly parametric
  pseudodifferential operator of frequency order `m` and anisotropy `d` on `M`
  (`TauCeti.weakParameterPseudodifferentialOperators`). -/
def sectionWeakParameterPseudodifferentialOperators (R : Opens ℂ) (d m : ℝ) :
    Submodule ℂ (R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) where
  carrier := {P | IsSectionUniformlyProperlySupported P ∧
    ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
      (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
      (fun r ↦ sectionEntry t ψ hψ v t' χ hχ ℓ (P r)) ∈
        weakParameterPseudodifferentialOperators R d m}
  zero_mem' := ⟨isSectionProperlySupported_zero.isSectionUniformlyProperlySupported_const,
    fun t _ ψ hψ v t' _ χ hχ ℓ ↦ by
      simp only [Pi.zero_apply, map_zero]
      exact zero_mem _⟩
  add_mem' {P Q} hP hQ := ⟨hP.1.add hQ.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ by
    simp only [Pi.add_apply, map_add]
    exact add_mem (hP.2 t ψ hψ v t' χ hχ ℓ) (hQ.2 t ψ hψ v t' χ hχ ℓ)⟩
  smul_mem' c P hP := ⟨hP.1.smul c, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ by
    simp only [Pi.smul_apply, map_smul]
    exact Submodule.smul_mem _ c (hP.2 t ψ hψ v t' χ hχ ℓ)⟩

variable {R : Opens ℂ} {d d' m m' : ℝ}
  {P : R → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem mem_sectionWeakParameterPseudodifferentialOperators_iff :
    P ∈ sectionWeakParameterPseudodifferentialOperators R d m ↔
      IsSectionUniformlyProperlySupported P ∧
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
        (fun r ↦ sectionEntry t ψ hψ v t' χ hχ ℓ (P r)) ∈
          weakParameterPseudodifferentialOperators R d m :=
  Iff.rfl

/-- **Inclusion of orders.** A weakly parametric pseudodifferential operator between bundles of
frequency order `m` and anisotropy `d` has every frequency order `m' ≥ m` and every anisotropy
`d' ≥ d`. -/
theorem sectionWeakParameterPseudodifferentialOperators_mono (hd : d ≤ d') (hm : m ≤ m') :
    sectionWeakParameterPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      R d m ≤ sectionWeakParameterPseudodifferentialOperators R d' m' :=
  fun _ hP ↦ ⟨hP.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    weakParameterPseudodifferentialOperators_mono hd hm (hP.2 t ψ hψ v t' χ hχ ℓ)⟩

/-- **Restricting the parameters.** The restriction of a weakly parametric pseudodifferential
operator between bundles to a smaller open set of parameters is one, of the same orders. -/
theorem restrict_mem_sectionWeakParameterPseudodifferentialOperators {R' : Opens ℂ} (h : R' ≤ R)
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m) :
    (fun r : R' ↦ P ⟨r, h r.property⟩) ∈
      sectionWeakParameterPseudodifferentialOperators R' d m :=
  ⟨hP.1.comp_index _, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    restrict_mem_weakParameterPseudodifferentialOperators h (hP.2 t ψ hψ v t' χ hχ ℓ)⟩

/-- **Classical operators as constant families.** A classical pseudodifferential operator of order
`m` between bundles, viewed as a family that does not depend on the parameter, is a weakly
parametric pseudodifferential operator of frequency order `m`, for every anisotropy. -/
theorem const_mem_sectionWeakParameterPseudodifferentialOperators
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (fun _ : R ↦ P) ∈ sectionWeakParameterPseudodifferentialOperators R d m := by
  rw [mem_sectionClassicalPseudodifferentialOperators_iff] at hP
  exact ⟨hP.1.isSectionUniformlyProperlySupported_const, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    const_mem_weakParameterPseudodifferentialOperators (hP.2 t ψ hψ v t' χ hχ ℓ)⟩

/-! ### Multiplication by smooth functions -/

/-- **Multiplication on the left.** If `P` is a weakly parametric pseudodifferential operator
between bundles, then so is `s ↦ g · P(r) s` for every complex-valued smooth function `g`, with the
same orders. -/
theorem smul_mem_sectionWeakParameterPseudodifferentialOperators
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ g • P r) ∈ sectionWeakParameterPseudodifferentialOperators R d m := by
  refine ⟨hP.1.smul_left g, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  simp only [sectionEntry_smul]
  exact mulLeft_comp_mem_weakParameterPseudodifferentialOperators (hP.2 t ψ hψ v t' χ hχ ℓ) g

/-- **Multiplication on the right.** If `P` is a weakly parametric pseudodifferential operator
between bundles, then so is `s ↦ P(r) (g s)` for every complex-valued smooth function `g`, with the
same orders. -/
theorem comp_smul_mem_sectionWeakParameterPseudodifferentialOperators
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (fun r ↦ P r ∘ₗ (g • LinearMap.id)) ∈
      sectionWeakParameterPseudodifferentialOperators R d m := by
  refine ⟨hP.1.comp_smul g, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  simp only [sectionEntry_comp_smul]
  exact comp_mulLeft_mem_weakParameterPseudodifferentialOperators (hP.2 t ψ hψ v t' χ hχ ℓ) g

/-- **Uniform pseudolocality.** If `P` is a weakly parametric pseudodifferential operator between
bundles and `f`, `g` are smooth functions with disjoint supports, then the family
`s ↦ f · P(r) (g s)` is a weakly parametric pseudodifferential operator of every frequency order
`m'`, with the same anisotropy. -/
theorem smul_comp_smul_mem_sectionWeakParameterPseudodifferentialOperators
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : Disjoint (tsupport f) (tsupport g)) (m' : ℝ) :
    (fun r ↦ f • (P r ∘ₗ (g • LinearMap.id))) ∈
      sectionWeakParameterPseudodifferentialOperators R d m' := by
  refine ⟨(hP.1.comp_smul g).smul_left f, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  simp only [sectionEntry_smul, sectionEntry_comp_smul]
  exact mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators
    (hP.2 t ψ hψ v t' χ hχ ℓ) hfg m'

/-- **The class is local.** A uniformly properly supported family `P` of operators between bundles
is a weakly parametric pseudodifferential operator as soon as for every compact set `K` there is a
smooth function `g` equal to `1` on `K` such that `s ↦ g · P(r) s` is one. -/
theorem mem_sectionWeakParameterPseudodifferentialOperators_of_forall_smul_mem
    (hP : IsSectionUniformlyProperlySupported P)
    (h : ∀ K : Set M, IsCompact K → ∃ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      EqOn (⇑g) 1 K ∧ (fun r ↦ g • P r) ∈ sectionWeakParameterPseudodifferentialOperators R d m) :
    P ∈ sectionWeakParameterPseudodifferentialOperators R d m := by
  refine ⟨hP, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    mem_weakParameterPseudodifferentialOperators_of_forall_mulLeft_comp_mem
      (hP.sectionEntry t ψ hψ v t' χ hχ ℓ) fun K hK ↦ ?_⟩
  obtain ⟨g, hg, hgP⟩ := h K hK
  refine ⟨g, hg, ?_⟩
  simp only [← sectionEntry_smul]
  exact hgP.2 t ψ hψ v t' χ hχ ℓ

/-! ### Scalar families tensored with cut-off frames -/

/-- **Scalar families tensored with cut-off frames.** Let `A` be a weakly parametric
pseudodifferential operator on the functions on `M`, let `ρ ℓ(t s)` be a cut-off frame coefficient
of the sections `s` of `E`, and let `σ` be a smooth section of `F`. Then `s ↦ A(r) (ρ ℓ(t s)) σ` is
a weakly parametric pseudodifferential operator of the same orders from the sections of `E` to those
of `F`: its entries are those of `A` multiplied on both sides by smooth functions. -/
theorem
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionWeakParameterPseudodifferentialOperators
    {A : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ weakParameterPseudodifferentialOperators R d m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (fun r ↦ (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A r ∘ₗ
        t.cutoffFrameCoeff ρ hρ ℓ) ∈ sectionWeakParameterPseudodifferentialOperators R d m := by
  refine ⟨(mem_weakParameterPseudodifferentialOperators_iff.1
    hA).1.toSpanSingleton_comp_comp_cutoffFrameCoeff t ρ hρ ℓ σ,
    fun T _ ψ hψ v T' _ χ hχ ℓ' ↦ ?_⟩
  simp only [sectionEntry_toSpanSingleton_comp_comp_cutoffFrameCoeff]
  exact mulLeft_comp_mem_weakParameterPseudodifferentialOperators
    (comp_mulLeft_mem_weakParameterPseudodifferentialOperators hA _) _

/-! ### The matrix-valued symbol in a chart -/

/-- **Chart compressions of weakly parametric operators between bundles.** Let `E` and `F` have
finite-dimensional fibres, let `P` be a weakly parametric pseudodifferential operator of frequency
order `m` and anisotropy `d` from `E` to `F`, `e` a chart of the maximal atlas whose source lies in
the base sets of trivializations `t` of `E` and `t'` of `F`, and `φ`, `ψ` cutoffs with compact
supports in the chart target. Then there is one weakly parameter-dependent symbol `a` of frequency
order `m` and anisotropy `d`, with values in `V →L[ℂ] W`, such that for every `r ∈ R` the
compression

`u ↦ φ · t' (P(r) (t⁻¹ ((ψ u) ∘ e))) ∘ e⁻¹`

agrees on Schwartz functions `u : ℝⁿ → V` with the quantization of `a(·, ·, r)`. -/
theorem exists_quantizeSchwartzValue_toSymbol_eq_apply_chartCutoffSection
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ a : WeakParameterSymbol n R V W d m,
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue (a.toSymbol r.property).coefficient u y =
          φ y • t'.continuousLinearMapAt ℂ (e.symm y)
            (P r (t.chartCutoffSection he hE ψ u) (e.symm y)) := by
  have := FiniteDimensional.completeSpace ℂ V
  have := FiniteDimensional.completeSpace ℂ W
  -- A cutoff `ρ` on `M`, supported in the chart source and equal to `1` over the supports of `φ`
  -- and `ψ`, gives cut-off frames which are frames there.
  obtain ⟨ρ, hρs, hρ⟩ := e.exists_tsupport_subset_source_and_eq_one he φ ψ
  set bV := Module.finBasis ℂ V
  set bW := Module.finBasis ℂ W
  -- The entries of `P` in these frames have symbols `a i j` in the chart.
  choose a ha using fun i j ↦ (mem_weakParameterPseudodifferentialOperators_iff.1
    (hP.2 t ρ (hρs.trans hE) (bV i) t' ρ (hρs.trans hF) (bW.coord j).toContinuousLinearMap)).2
      e he φ ψ
  refine ⟨∑ i, ∑ j,
    (a i j).map (Symbol.singleEntryMapL (bV.coord i).toContinuousLinearMap (bW j)),
    fun r u y ↦ ?_⟩
  simp only [WeakParameterSymbol.toSymbol_sum, Symbol.quantizeSchwartzValue_sum_left,
    WeakParameterSymbol.toSymbol_map, ← Symbol.singleEntryMap_eq_restrictScalars,
    Symbol.quantizeSchwartzValue_map_singleEntryMap, ha]
  exact (smul_continuousLinearMapAt_apply_chartCutoffSection_eq_sum he t hE t' φ ψ bV bW
    (hρs.trans hE) (hρs.trans hF) hρ (P r) u y).symm

/-! ### Reading a family along a section -/

/-- **Reading a weakly parametric operator along a section.** If `E` has finite-dimensional fibres
and `P` is a weakly parametric pseudodifferential operator from `E` to `F`, then for every smooth
section `s` of `E`, every trivialization `t'` of `F` in its atlas, every real smooth function `χ`
supported in its base set and every complex-linear functional `ℓ` on the model fibre of `F`, the
family `f ↦ χ · ℓ(t' (P(r) (f · s)))` is a weakly parametric pseudodifferential operator on
functions, of the same orders. The matrix entries of `P` are the case of cut-off frame sections
`s = ψ t⁻¹ v`. -/
theorem cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_weakParameterPseudodifferentialOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
    (hP : P ∈ sectionWeakParameterPseudodifferentialOperators R d m)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    (fun r ↦ t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ P r ∘ₗ
        (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) ∈
      weakParameterPseudodifferentialOperators R d m := by
  refine mem_weakParameterPseudodifferentialOperators_iff_forall_isCompact.2
    ⟨hP.1.cutoffFrameCoeff_comp_comp_toSpanSingleton t' χ hχ ℓ s, fun K hK ↦ ?_⟩
  -- On functions supported in `K`, `s` may be replaced by a compactly supported section, which is
  -- a finite sum of cut-off frame sections `ψᵢ tᵢ⁻¹ bⱼ` with coefficients `aᵢⱼ`.
  obtain ⟨s', hs', hss'⟩ := hK.exists_isCompact_tsupport_forall_smul_eq ℂ s
  obtain ⟨ι, _, c, ψ, hψ, a, rfl⟩ :=
    ContMDiffSection.exists_eq_sum_sum_smul_cutoffFrameSection hs' (Module.finBasis ℂ V)
  refine ⟨∑ i, ∑ j, fun r ↦ sectionEntry (trivializationAt V E (c i)) (ψ i) (hψ i)
      (Module.finBasis ℂ V j) t' χ hχ ℓ (P r) ∘ₗ LinearMap.mulLeft ℂ (a i j),
    sum_mem fun i _ ↦ sum_mem fun j _ ↦
      comp_mulLeft_mem_weakParameterPseudodifferentialOperators (hP.2 _ _ _ _ _ _ _ _) _,
    fun r f hf ↦ ?_⟩
  have h := LinearMap.congr_fun
    (cutoffFrameCoeff_comp_comp_toSpanSingleton_sum_smul_eq_sum_sectionEntry t' χ hχ ℓ
      (fun i ↦ trivializationAt V E (c i)) ψ hψ (Module.finBasis ℂ V) a (P r)) f
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply] at h ⊢
  rw [hss' f hf, h]
  simp only [Finset.sum_apply, LinearMap.sum_apply]

end TauCeti
