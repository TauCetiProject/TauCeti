/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The principal symbol of a full symbol between bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`. Let `e` be a chart whose source lies in the base sets
of trivializations `t` of `E` and `t'` of `F`. A classical symbol `a` with values in `V →L[ℂ] W` is
a full symbol of an operator `P : Γ(E) → Γ(F)` in the chart and the frames
(`TauCeti.HasSectionChartFullSymbol`) when the compressions `φ P ψ` by cutoffs in the chart agree
with the chart quantizations of `a` modulo order `-∞`.

This file shows that the leading homogeneous term of a full symbol is the principal symbol of the
operator read in the chart and the frames. If `P` is classical of order `m` and `a` is a full
symbol of `P` of order `m`, then at every point `x` of the chart source and every covector
`ξ ∈ T*ₓM`,

`σ_m(P)(x, ξ) = t'⁻¹ₓ ∘ σ(a)(e x, η) ∘ tₓ`,

where `η` is the frequency dual to `ξ ∘ (de_x)⁻¹`
(`TauCeti.HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_apply`). Equivalently, at a
point `y` of the chart target, `σ(a)(y, η) = t'_z ∘ σ_m(P)(z, ⟪η, ·⟫ ∘ de_z) ∘ t⁻¹_z` for
`z = e⁻¹ y` (`TauCeti.HasSectionChartFullSymbol.coefficient_principal_apply`). So two full
symbols of `P` in the same chart and frames have the same principal symbol on the chart target,
although their lower order terms are only determined modulo order `-∞`, and the principal symbols of
full symbols in different charts and frames are related by the transformation law of the intrinsic
principal symbol.

Both follow from a statement about one compression
(`TauCeti.smul_sectionClassicalPrincipalSymbol_apply_of_smul_comp_comp_smul_sub_mem`): if `φ P ψ`
differs from the chart quantization of `a` by cutoffs `φ`, `ψ` by an operator of order `m - 1`,
then `φ(e x) ψ(e x) σ_m(P)(x, ξ) = φ(e x) ψ(e x) t'⁻¹ₓ ∘ σ(a)(e x, η) ∘ tₓ`. The principal symbol of
`φ P ψ` is `φ(e x) ψ(e x) σ_m(P)(x, ξ)` (`TauCeti.sectionClassicalPrincipalSymbol_smul_left`,
`TauCeti.sectionClassicalPrincipalSymbol_comp_smul`), that of the chart quantization is
`φ(e x) ψ(e x) t'⁻¹ₓ ∘ σ(a)(e x, η) ∘ tₓ`
(`OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization`), and operators
differing by order `m - 1` have the same principal symbol of order `m`.

## Main results

* `TauCeti.smul_sectionClassicalPrincipalSymbol_apply_of_smul_comp_comp_smul_sub_mem`: the principal
  symbol of an operator, times the cutoffs, from that of one chart symbol of a compression.
* `TauCeti.HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_apply`: the principal symbol
  of an operator from the principal symbol of a full symbol.
* `TauCeti.HasSectionChartFullSymbol.coefficient_principal_apply`: the principal symbol of a full
  symbol from that of the operator.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles and their principal symbols).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Distributions Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ} {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
  {t' : Trivialization W (π W F)} [MemTrivializationAtlas t']

/-- **The principal symbol from one compression.** Let `P` be a classical pseudodifferential
operator of order `m` between bundles, and let the compression `φ P ψ` by cutoffs in the chart `e`
differ from the chart quantization of the classical symbol `a` by `φ`, `ψ` in the frames `t`, `t'`
by an operator of order `m - 1`. Then at every point `x` of the chart source and every covector
`ξ ∈ T*ₓM`, with `η` the frequency dual to `ξ ∘ (de_x)⁻¹`,

`φ(e x) ψ(e x) σ_m(P)(x, ξ) = φ(e x) ψ(e x) t'⁻¹ₓ ∘ σ(a)(e x, η) ∘ tₓ`. -/
theorem smul_sectionClassicalPrincipalSymbol_apply_of_smul_comp_comp_smul_sub_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) {a : ClassicalSymbol n V W m}
    (h : e.complexCutoffPullback he φ 1 • (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
        e.sectionChartQuantization he t t' φ ψ hφ hψ a ∈
      sectionClassicalPseudodifferentialOperators (m - 1))
    {x : M} (hx : x ∈ e.source) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E x) :
    ((φ (e x) * ψ (e x) : ℝ) : ℂ) • sectionClassicalPrincipalSymbol m P x ξ u =
      ((φ (e x) * ψ (e x) : ℝ) : ℂ) • t'.symm x (a.principal.coefficient (e x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse))
          (t.continuousLinearMapAt ℂ x u)) := by
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  set A := e.sectionChartQuantization he t t' φ ψ hφ hψ a
  -- The compression and the chart quantization differ by order `m - 1`, so they have the same
  -- principal symbol of order `m`.
  have hσ : sectionClassicalPrincipalSymbol m (Φ • (P ∘ₗ (Ψ • LinearMap.id))) x ξ =
      sectionClassicalPrincipalSymbol m A x ξ := by
    conv_lhs => rw [← add_sub_cancel A (Φ • (P ∘ₗ (Ψ • LinearMap.id)))]
    exact sectionClassicalPrincipalSymbol_add_of_mem_sub_one h x ξ
  rw [sectionClassicalPrincipalSymbol_smul_left
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP Ψ),
    sectionClassicalPrincipalSymbol_comp_smul hP] at hσ
  have hu := congrArg (fun L ↦ L u) hσ
  simp only [LinearMap.smul_apply] at hu
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization he t t' φ ψ hφ
    hψ a hx ξ u, smul_smul] at hu
  simpa [Φ, Ψ, OpenPartialHomeomorph.complexCutoffPullback_one_apply,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hx, mul_comm] using hu

variable {hE : e.source ⊆ t.baseSet} {hF : e.source ⊆ t'.baseSet} {a : ClassicalSymbol n V W m}

/-- **The principal symbol of an operator from a full symbol.** If `a` is a full symbol of order
`m` of a classical pseudodifferential operator `P` of order `m` in the chart `e` and the frames
`t`, `t'`, then at every point `x` of the chart source and every covector `ξ ∈ T*ₓM`,

`σ_m(P)(x, ξ) = t'⁻¹ₓ ∘ σ(a)(e x, η) ∘ tₓ`,

where `η` is the frequency dual to `ξ ∘ (de_x)⁻¹`. -/
theorem HasSectionChartFullSymbol.sectionClassicalPrincipalSymbol_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : HasSectionChartFullSymbol P he t hE t' hF a) {x : M} (hx : x ∈ e.source)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E x) :
    sectionClassicalPrincipalSymbol m P x ξ u = t'.symm x (a.principal.coefficient (e x,
      (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse))
        (t.continuousLinearMapAt ℂ x u)) := by
  -- Compress by a cutoff `φ` equal to `1` near `e x`.
  obtain ⟨φ, hφ⟩ := TestFunction.exists_eventually_eq_one_nhds (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) (e.map_source hx)
  have h := smul_sectionClassicalPrincipalSymbol_apply_of_smul_comp_comp_smul_sub_mem hP
    ((e.symm_image_tsupport_subset_source φ).trans hF)
    ((e.symm_image_tsupport_subset_source φ).trans hE)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (m - 1) (hasSectionChartFullSymbol_iff.1 ha φ φ)) hx ξ u
  simpa [hφ.self_of_nhds] using h

/-- **The principal symbol of a full symbol.** If `a` is a full symbol of order `m` of a classical
pseudodifferential operator `P` of order `m` in the chart `e` and the frames `t`, `t'`, then at
every point `y` of the chart target and every frequency `η`, with `z = e⁻¹ y`,

`σ(a)(y, η) = t'_z ∘ σ_m(P)(z, ⟪η, ·⟫ ∘ de_z) ∘ t⁻¹_z`.

So the principal symbol of a full symbol is determined by the operator on the chart target. -/
theorem HasSectionChartFullSymbol.coefficient_principal_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : HasSectionChartFullSymbol P he t hE t' hF a) {y : CoordinateSpace n} (hy : y ∈ e.target)
    (η : CoordinateSpace n) (v : V) :
    a.principal.coefficient (y, η) v = t'.continuousLinearMapAt ℂ (e.symm y)
      (sectionClassicalPrincipalSymbol m P (e.symm y)
        ((innerSL ℝ η).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm y)))
        (t.symmL ℂ (e.symm y) v)) := by
  have hz := e.map_target hy
  rw [ha.sectionClassicalPrincipalSymbol_apply hP hz, toDual_symm_innerSL_comp_mvfderiv_comp_inverse
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) hz, e.right_inv hy,
    t.continuousLinearMapAt_symmL (hE hz), ← t'.symmL_apply (R := ℂ) (hF hz),
    t'.continuousLinearMapAt_symmL (hF hz)]

end TauCeti
