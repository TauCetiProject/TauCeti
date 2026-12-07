/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# The full symbol of a composition of operators between bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E`, `F`, `G` be smooth complex vector bundles over `M`
with finite-dimensional model fibres `V`, `W`, `U`, and let `e` be a chart of the maximal atlas
whose source lies in the base sets of trivializations `t` of `E`, `t'` of `F` and `t''` of `G`. A
classical symbol `a` with values in `W →L[ℂ] U` is a full symbol of an operator `P : Γ(F) → Γ(G)`
in `e` and the frames `t'`, `t''` (`TauCeti.HasSectionChartFullSymbol`) when every compression
`φ P ψ` by cutoffs in the chart agrees with the chart quantization `φ Op_e(a) ψ` modulo order `-∞`.

This file shows that if `a` and `b` are full symbols of classical pseudodifferential operators
`P : Γ(F) → Γ(G)` and `Q : Γ(E) → Γ(F)` in `e`, in the frames `t'`, `t''` and `t`, `t'`, then every
classical symbol `c ∼ ∑ₖ sharpTerm a b k`, an asymptotic sum of the terms of the composition
expansion of `a` and `b`, is a full symbol of `P ∘ Q` in `e` and the frames `t`, `t''`
(`TauCeti.HasSectionChartFullSymbol.comp`). The frame `t'` of the middle bundle enters only
through the two factors, and the composition of the matrix-valued symbols is the composition of
linear maps `W →L[ℂ] U` and `V →L[ℂ] W`. This is the bundle version of
`TauCeti.HasChartFullSymbol.comp`: taking full symbols in a chart and frames turns the composition
of operators between bundles into the composition `#` of symbols, modulo order `-∞` on both sides,
with all the lower order terms of the composition.

## Proof outline

Fix cutoffs `φ`, `ψ` in the chart target, a cutoff `χ` equal to `1` near the support of `φ` and a
cutoff `χ₂` equal to `1` on the support of `χ`, all read on `M` through the chart. Up to order
`-∞`, `φ P Q ψ` is `(φ P χ₂) (χ Q ψ)` by pseudolocality
(`TauCeti.smul_comp_comp_smul_sub_comp_mem_sectionSmoothingPseudodifferentialOperators`), and the
factors of this product are the chart quantizations of `a` by `φ`, `χ₂` and of `b` by `χ`, `ψ`.
Their composition is the chart quantization of `a # (χ b)` by `φ`, `ψ`
(`OpenPartialHomeomorph.sectionChartQuantization_comp_sectionChartQuantization`): reading the
output `t'⁻¹ (χ Op(b) w)` of the right factor back in the frame `t'` with the cutoff `χ₂` gives
`χ Op(b) w`, since `t'` is a trivialization over the image of the support of `χ`. Finally, for a
smooth `θ` equal to `1` on the support of `φ` and with `χ = 1` near the support of `θ`, the symbol
`a # (χ b)` may be replaced by `(θ a) # (χ b)` where `φ ≠ 0`, and this is `θ c` up to a smoothing
symbol (`TauCeti.Symbol.isSmoothing_sharp_sub_of_isAsymptoticSum`). Chart quantizations of
smoothing symbols have order `-∞`
(`OpenPartialHomeomorph.sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`).

## Main results

* `OpenPartialHomeomorph.sectionChartQuantization_comp_sectionChartQuantization`: the composition
  of the chart quantizations of `a` by `φ`, `χ₂` and of `b` by `χ`, `ψ`, through the same frame of
  the middle bundle, is the chart quantization of `a # (χ b)` by `φ`, `ψ`, when `χ₂ = 1` on the
  support of `χ`.
* `sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators`,
  in the namespace `OpenPartialHomeomorph`: for `χ = 1` near the
  support of `φ` and `c ∼ ∑ₖ sharpTerm a b k`, the chart quantizations of `a # (χ b)` and of `c`
  by `φ`, `ψ` differ by an operator of order `-∞`.
* `TauCeti.HasSectionChartFullSymbol.comp`: the full symbol of a composition in a chart and
  frames is an asymptotic sum of the terms of the composition expansion of the full symbols of the
  factors.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.8
  and Definition 18.1.20 (pseudodifferential operators between sections of vector bundles).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §2 and §8.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (t'' : Trivialization U (π U G)) [MemTrivializationAtlas t'']

include he

/-- **The composition of two chart quantizations between bundles.** Let `χ₂` be equal to `1` on
the support of `χ`. The composition of the chart quantization of `a` by `φ` and `χ₂`, in the frames
`t'` and `t''`, with that of `b` by `χ` and `ψ`, in the frames `t` and `t'`, is the chart
quantization by `φ` and `ψ`, in the frames `t` and `t''`, of the composition symbol `a # (χ b)`,
the symbol of `Op(a) χ Op(b)`. -/
theorem sectionChartQuantization_comp_sectionChartQuantization
    {φ ψ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t''.baseSet)
    (hχ₂ : e.symm '' tsupport χ₂ ⊆ t'.baseSet) (hχ : e.symm '' tsupport χ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1)
    (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m) :
    e.sectionChartQuantization he t' t'' φ χ₂ hφ hχ₂ a ∘ₗ
        e.sectionChartQuantization he t t' χ ψ hχ hψ b =
      e.sectionChartQuantization he t t'' φ ψ hφ hψ (a.sharp (ClassicalSymbol.smulLeft
          (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
        (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
          (χ.hasCompactSupport.comp_left Complex.ofReal_zero))) := by
  set w := e.sectionCutoffPushforwardSchwartz he t ψ hψ
  have hcs : (Symbol.smulLeft (Complex.ofRealCLM.contDiff.comp χ.contDiff)
      b.toSymbol).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_smulLeft _
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero) _
  -- Read in the chart and the frame `t'`, the input of `Op(a)` is
  -- `χ₂ · t'(t'⁻¹ (χ Op(b) w)) = χ Op(b) w = Op(χ b) w`, for the reading `w` of the section.
  have hv (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      e.sectionCutoffPushforwardSchwartz he t' χ₂ hχ₂
          (e.sectionChartQuantization he t t' χ ψ hχ hψ b s) =
        (hcs.hasCompactSupport_quantizeSchwartzValue (w s)).toSchwartzMap
          ((Symbol.smulLeft _ b.toSymbol).contDiff_quantizeSchwartzValue (w s)) := by
    ext y
    rw [HasCompactSupport.toSchwartzMap_toFun, Symbol.quantizeSchwartzValue_smulLeft,
      sectionCutoffPushforwardSchwartz_apply]
    by_cases hy : y ∈ e.target
    · rw [sectionChartQuantization_apply_of_mem he t t' χ ψ hχ hψ b s (e.map_target hy),
        e.right_inv hy]
      by_cases hχy : χ y = 0
      · simp [hχy]
      · have hyχ : y ∈ tsupport χ := subset_tsupport _ hχy
        rw [Trivialization.continuousLinearMapAt_symmL _ (hχ ⟨y, hyχ, rfl⟩), hχ₂χ y hyχ,
          one_smul, Function.comp_apply, Complex.ofRealCLM_apply, Complex.coe_smul]
    · rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport fun h ↦ hy (χ.tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (χ₂.tsupport_subset h)]
      simp
  ext s x
  rw [LinearMap.comp_apply]
  by_cases hx : x ∈ e.source
  · rw [sectionChartQuantization_apply_of_mem he t' t'' φ χ₂ hφ hχ₂ a _ hx,
      sectionChartQuantization_apply_of_mem he t t'' φ ψ hφ hψ _ s hx, hv,
      ClassicalSymbol.toSymbol_sharp, Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue]
    simp only [ClassicalSymbol.toSymbol_smulLeft, w]
  · rw [sectionChartQuantization_apply_of_notMem he t' t'' φ χ₂ hφ hχ₂ a _ hx,
      sectionChartQuantization_apply_of_notMem he t t'' φ ψ hφ hψ _ s hx]

/-- **Localized chart quantizations of a composition symbol.** Let `χ` be equal to `1` near the
support of `φ`, and let `c ∼ ∑ₖ sharpTerm a b k` be a classical symbol with the composition
expansion of `a` and `b`. Then the chart quantizations in the frames `t` and `t''` of `a # (χ b)`
and of `c` by `φ` and `ψ` differ by an operator of order `-∞`: where `φ ≠ 0`, the factor `χ` is
invisible to the terms of the expansion. -/
theorem sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators
    {φ ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hφ : e.symm '' tsupport φ ⊆ t''.baseSet) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) (a : ClassicalSymbol n W U m')
    (b : ClassicalSymbol n V W m) {c : ClassicalSymbol n V U (m' + m)}
    (hc : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) c.toSymbol) (a.toSymbol.sharpTerm b.toSymbol)) :
    e.sectionChartQuantization he t t'' φ ψ hφ hψ (a.sharp (ClassicalSymbol.smulLeft
        (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
        (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
          (χ.hasCompactSupport.comp_left Complex.ofReal_zero))) -
        e.sectionChartQuantization he t t'' φ ψ hφ hψ c ∈
      sectionSmoothingPseudodifferentialOperators := by
  -- A smooth `θ` equal to `1` near the support of `φ`, with `χ = 1` near the support of `θ`.
  obtain ⟨N, hN, hφN, hNχ⟩ := mem_nhdsSet_iff_exists.1 hχφ
  obtain ⟨θ, hθ, -, hθφ, -, hθN⟩ :=
    IsCompact.exists_contDiff_cutoff_eventuallyEq_one φ.hasCompactSupport.isCompact hN hφN
  have hθc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ θ) := Complex.ofRealCLM.contDiff.comp hθ
  have hχc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ⇑χ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hcs := ClassicalSymbol.hasCompactSpatialSupport_smulLeft hχc b
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
  set d := a.sharp (ClassicalSymbol.smulLeft hχc b) hcs
  -- Since `θ = 1` on the support of `φ`, the difference is the chart quantization of `θ (d - c)`.
  rw [show e.sectionChartQuantization he t t'' φ ψ hφ hψ d -
        e.sectionChartQuantization he t t'' φ ψ hφ hψ c =
      e.sectionChartQuantization he t t'' φ ψ hφ hψ (ClassicalSymbol.smulLeft hθc (d - c)) by
    rw [e.sectionChartQuantization_smulLeft he t t'' φ ψ hφ hψ _ hθc
        fun y hy ↦ by simp [(hθφ y hy).self_of_nhds],
      e.sectionChartQuantization_eq_add he t t'' φ ψ hφ hψ _ (b := c) (c := d - c)
        (by rw [ClassicalSymbol.toSymbol_sub, Symbol.coefficient_sub, add_sub_cancel]),
      add_sub_cancel_left]]
  refine e.sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators he t t'' φ ψ
    hφ hψ ?_
  -- `(θ a) # (χ b)` is `θ c` up to a smoothing symbol, since `χ b = b` near the support of `θ`.
  have hχθ : ∀ᶠ y in 𝓝ˢ (tsupport (Complex.ofRealCLM ∘ θ)), (Complex.ofRealCLM ∘ χ) y = 1 :=
    mem_nhdsSet_iff_exists.2 ⟨N, hN, (tsupport_comp_subset Complex.ofReal_zero _).trans hθN,
      fun y hy ↦ by simp [hNχ hy]⟩
  have hs := Symbol.isSmoothing_sharp_sub_of_isAsymptoticSum le_rfl hc hθc
    (q := Symbol.smulLeft hθc a.toSymbol) (fun x ξ ↦ Symbol.coefficient_smulLeft hθc _ (x, ξ)) hcs
    (hχθ.mono fun y hy ξ ↦ by
      rw [ClassicalSymbol.toSymbol_smulLeft, Symbol.coefficient_smulLeft, hy, one_smul])
    (e := Symbol.smulLeft hθc c.toSymbol) fun x ξ ↦ Symbol.coefficient_smulLeft hθc _ (x, ξ)
  refine hs.of_coefficient_eq (funext fun ⟨x, ξ⟩ ↦ ?_).symm
  rw [Symbol.coefficient_sub, Pi.sub_apply, Symbol.inclusion_self,
    Symbol.coefficient_sharp_of_coefficient_eq_smul (t := (Complex.ofRealCLM ∘ θ) x) _
      fun η ↦ Symbol.coefficient_smulLeft hθc a.toSymbol (x, η)]
  simp [d, ClassicalSymbol.toSymbol_sharp, smul_sub]

end OpenPartialHomeomorph

namespace TauCeti

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {μ μ' : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t] {hE : e.source ⊆ t.baseSet}
  {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] {hF : e.source ⊆ t'.baseSet}
  {t'' : Trivialization U (π U G)} [MemTrivializationAtlas t''] {hG : e.source ⊆ t''.baseSet}

/-- **The full symbol of a composition of operators between bundles.** Let `P : Γ(F) → Γ(G)` and
`Q : Γ(E) → Γ(F)` be classical pseudodifferential operators with full symbols `a` and `b` in the
chart `e`, in the frames `t'`, `t''` and `t`, `t'` respectively. Then every classical symbol `c`
with `c ∼ ∑ₖ sharpTerm a b k`, an asymptotic sum of the terms
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` of the composition expansion of `a` and `b`, is a full
symbol of `P ∘ Q` in `e` and the frames `t`, `t''`. -/
theorem HasSectionChartFullSymbol.comp (hP : P ∈ sectionClassicalPseudodifferentialOperators μ')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators μ) {a : ClassicalSymbol n W U m'}
    {b : ClassicalSymbol n V W m} {c : ClassicalSymbol n V U (m' + m)}
    (ha : HasSectionChartFullSymbol P he t' hF t'' hG a)
    (hb : HasSectionChartFullSymbol Q he t hE t' hF b)
    (hc : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) c.toSymbol) (a.toSymbol.sharpTerm b.toSymbol)) :
    HasSectionChartFullSymbol (P ∘ₗ Q) he t hE t'' hG c := by
  refine hasSectionChartFullSymbol_iff.2 fun φ ψ ↦ ?_
  -- Cutoffs `χ` equal to `1` near the support of `φ` and `χ₂` equal to `1` on the support of `χ`.
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨χ₂, hχ₂, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) χ.hasCompactSupport.isCompact χ.tsupport_subset
  have hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1 := fun y hy ↦ hχ₂.self_of_nhdsSet y hy
  have hφG := (e.symm_image_tsupport_subset_source φ).trans hG
  have hψE := (e.symm_image_tsupport_subset_source ψ).trans hE
  have hχ₂F := (e.symm_image_tsupport_subset_source χ₂).trans hF
  have hχF := (e.symm_image_tsupport_subset_source χ).trans hF
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  set X := e.complexCutoffPullback he χ 1
  set X₂ := e.complexCutoffPullback he χ₂ 1
  set A := e.sectionChartQuantization he t' t'' φ χ₂ hφG hχ₂F a
  set B := e.sectionChartQuantization he t t' χ ψ hχF hψE b
  -- Up to order `-∞`, `φ P Q ψ` is `(φ P χ₂) (χ Q ψ)`, whose factors are `A` and `B` up to order
  -- `-∞`, and `A B` is the chart quantization of `a # (χ b)`.
  have key : Φ • ((P ∘ₗ Q) ∘ₗ (Ψ • LinearMap.id)) -
        e.sectionChartQuantization he t t'' φ ψ hφG hψE c =
      (Φ • ((P ∘ₗ Q) ∘ₗ (Ψ • LinearMap.id)) -
          (Φ • (P ∘ₗ (X₂ • LinearMap.id))) ∘ₗ (X • (Q ∘ₗ (Ψ • LinearMap.id)))) +
        (Φ • (P ∘ₗ (X₂ • LinearMap.id)) - A) ∘ₗ (X • (Q ∘ₗ (Ψ • LinearMap.id))) +
        A ∘ₗ (X • (Q ∘ₗ (Ψ • LinearMap.id)) - B) +
        (A ∘ₗ B - e.sectionChartQuantization he t t'' φ ψ hφG hψE c) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub]
    abel
  rw [key, e.sectionChartQuantization_comp_sectionChartQuantization he t t' t'' hφG hχ₂F hχF hψE
    hχ₂χ a b]
  exact add_mem (add_mem (add_mem
    (smul_comp_comp_smul_sub_comp_mem_sectionSmoothingPseudodifferentialOperators hP hQ hχ hχ₂χ)
    (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left
      (hasSectionChartFullSymbol_iff.1 ha φ χ₂)
      (smul_mem_sectionClassicalPseudodifferentialOperators
        (comp_smul_mem_sectionClassicalPseudodifferentialOperators hQ Ψ) X)))
    (comp_mem_sectionSmoothingPseudodifferentialOperators_of_right
      (e.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators he _ _ _ _ _ _ a)
      (hasSectionChartFullSymbol_iff.1 hb χ ψ)))
    (e.sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators
      he t t'' hφG hψE hχ a b hc)

end TauCeti
