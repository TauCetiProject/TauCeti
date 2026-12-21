/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Quantization
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.ChartQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart.Frequency

/-!
# The principal symbol of a chart quantization between bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E` and `F` be smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`, let `e` be a chart of the maximal atlas, and let
`t` and `t'` be trivializations of `E` and `F`. The chart quantization `Op_e(a)` of a classical
symbol `a` of order `m` with values in `V →L[ℂ] W`, localized by cutoffs `φ` and `ψ`
(`OpenPartialHomeomorph.sectionChartQuantization`), is a classical pseudodifferential operator of
order `m` between the bundles. This file computes its principal symbol: for `x` in the chart
source and a covector `ξ ∈ T*ₓM`,

`σ_m(Op_e(a))(x, ξ) = φ(e x) ψ(e x) · t'⁻¹ₓ ∘ σ(a)(e x, η) ∘ tₓ`,

where `η` is the frequency dual to `ξ ∘ (de_x)⁻¹`
(`OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization`), and it
vanishes off the chart source
(`OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem`), and
indeed off the image `e⁻¹(supp φ)` of the support of the output cutoff
(`OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem_symm_image`).
So a chart principal symbol, read back on the cotangent bundle through the chart and the frames,
is the principal symbol of its quantization: principal symbols of operators between bundles
transform as `Hom(E, F)`-valued functions on the cotangent bundle (Hörmander III, §18.1; Taylor,
Lecture I, §8). This is the converse of
`TauCeti.coefficient_principal_apply_eq_sectionClassicalPrincipalSymbol`, which reads the principal
symbol of an operator off the symbols of its chart compressions, and the bundle version of the
scalar `OpenPartialHomeomorph.classicalPrincipalSymbol_chartQuantization`.

The proof expands the chart quantization in bases `(bᵢ)` of `V` and `(cⱼ)` of `W` into the scalar
chart quantizations of the entries `cⱼ* ∘ a ∘ bᵢ`, tensored with cut-off frames
(`OpenPartialHomeomorph.sectionChartQuantization_eq_sum`). Each term has a rank-one principal symbol
(`TauCeti.sectionClassicalPrincipalSymbol_toSpanSingleton_comp_comp_cutoffFrameCoeff`) built from
the scalar chart principal symbol `φ(e x) ψ(e x) cⱼ*(σ(a)(e x, η) bᵢ)`, and the matrix entries
reassemble the linear map `σ(a)(e x, η)` between the frames.

Consequences:

* where `φ ψ` does not vanish, `Op_e(a)` is elliptic at `x` exactly when `σ(a)(e x, η)` is
  invertible at every nonzero frequency
  (`OpenPartialHomeomorph.isSectionClassicalEllipticAt_sectionChartQuantization_iff`), so chart
  quantizations of elliptic symbols are elliptic there
  (`OpenPartialHomeomorph.isSectionClassicalEllipticAt_sectionChartQuantization`);
* the principal symbol of a patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)`
  (`TauCeti.sectionPatchedQuantization`) is the locally finite sum of the chart principal symbols
  read back through the charts and frames
  (`TauCeti.sectionClassicalPrincipalSymbol_sectionPatchedQuantization_apply`);
* if the cutoffs `φᵢ` of a finite sum `∑ᵢ Op_{eᵢ}(cᵢ)`, localized by `θᵢ` and `φᵢ`, add up to `1`
  on `M`, and its chart principal symbols, weighted by `θᵢ`, read a positively homogeneous
  `Hom(E, F)`-valued function `s` of degree `m` at large frequencies wherever `φᵢ` does not
  vanish, then the sum has principal symbol `s` off the zero section
  (`TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq`, with the pointwise
  form `TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_of_forall_eq`). This
  is the bundle form of `TauCeti.classicalPrincipalSymbol_sum_chartQuantization_eq`, and applies to
  Seeley's chart descriptions `∑ᵢ θᵢ Op(cᵢ) φᵢ` once the chart principal symbols are known at large
  frequencies.

## Main results

* `OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization`,
  `OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem`: the
  principal symbol of a chart quantization between bundles.
* `OpenPartialHomeomorph.isSectionClassicalEllipticAt_sectionChartQuantization_iff`: ellipticity of
  a chart quantization.
* `TauCeti.sectionClassicalPrincipalSymbol_sectionPatchedQuantization_apply`: the principal symbol
  of a patched quantization between bundles.
* `TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_of_forall_eq`,
  `TauCeti.sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq`: the principal symbol
  of a finite sum of chart quantizations whose cutoffs `φᵢ` add up to `1`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles and their principal symbols).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti Module
open scoped ContDiff Distributions Manifold SchwartzMap Topology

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

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
  (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)

include he

/-- **The principal symbol of a chart quantization in bases.** Expanding the chart quantization of
`a` into scalar chart quantizations of its entries (`sectionChartQuantization_eq_sum`), its
principal symbol at `(x, ξ)` is the sum over the bases `(bᵢ)` of `V` and `(cⱼ)` of `W` of the
rank-one maps `u ↦ σ(Op_e(cⱼ* ∘ a ∘ bᵢ))(x, ξ) ρ(x) bᵢ*(tₓ u) ρ'(x) t'⁻¹ₓ cⱼ`. -/
private theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_eq_sum
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1)
    {ρ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ' : tsupport ρ' ⊆ t'.baseSet)
    (hρ'φ : ∀ y ∈ tsupport φ, ρ' (e.symm y) = 1) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E x) :
    sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t t' φ ψ hφ hψ a) x ξ u =
      ∑ i, ∑ j, (classicalPrincipalSymbol m (e.chartQuantization he φ ψ
          (a.map (Symbol.entryMap ((finBasis ℂ W).coord j).toContinuousLinearMap
            (finBasis ℂ V i)))) x ξ *
        ((ρ x : ℂ) * (finBasis ℂ V).coord i (t.continuousLinearMapAt ℂ x u))) •
          ρ' x • t'.symm x (finBasis ℂ W j) := by
  have hmem (i : Fin (finrank ℂ V)) (j : Fin (finrank ℂ W)) :=
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
      (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ
        (a.map (Symbol.entryMap ((finBasis ℂ W).coord j).toContinuousLinearMap
          (finBasis ℂ V i)))) t ρ hρ
      ((finBasis ℂ V).coord i).toContinuousLinearMap (t'.cutoffFrameSection ρ' hρ' (finBasis ℂ W j))
  rw [sectionChartQuantization_eq_sum he t t' φ ψ hφ hψ a (finBasis ℂ V) (finBasis ℂ W) hρ hρψ
      hρ' hρ'φ,
    sectionClassicalPrincipalSymbol_sum _ (fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ hmem i j),
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sum _ (fun j _ ↦ hmem i j), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_toSpanSingleton_comp_comp_cutoffFrameCoeff
    (e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ _),
    Trivialization.cutoffFrameSection_apply, LinearMap.coe_toContinuousLinearMap']

/-- **The principal symbol of a chart quantization between bundles.** At a point `x` of the chart
source and a covector `ξ ∈ T*ₓM`, the principal symbol of the chart quantization `Op_e(a)` of a
classical symbol `a` with values in `V →L[ℂ] W`, in the frames `t` of `E` and `t'` of `F` and
localized by `φ` and `ψ`, is

`σ_m(Op_e(a))(x, ξ) = φ(e x) ψ(e x) · t'⁻¹ₓ ∘ σ(a)(e x, η) ∘ tₓ`,

where `η` is the frequency dual to `ξ ∘ (de_x)⁻¹`. So the chart principal symbol `σ(a)`, read back
on the cotangent bundle through the chart and the frames, is the principal symbol of the operator:
principal symbols transform as `Hom(E, F)`-valued functions on the cotangent bundle. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization {x : M} (hx : x ∈ e.source)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E x) :
    sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t t' φ ψ hφ hψ a) x ξ u =
      ((φ (e x) * ψ (e x) : ℝ) : ℂ) • t'.symm x (a.principal.coefficient (e x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse))
          (t.continuousLinearMapAt ℂ x u)) := by
  obtain ⟨ρ, hρ, hρψ⟩ := e.exists_tsupport_subset_eq_one he ψ
    (t.open_baseSet.mem_nhdsSet.2 hψ)
  obtain ⟨ρ', hρ', hρ'φ⟩ := e.exists_tsupport_subset_eq_one he φ
    (t'.open_baseSet.mem_nhdsSet.2 hφ)
  set bV := finBasis ℂ V
  set bW := finBasis ℂ W
  set A := a.principal.coefficient (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
    (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse))
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_eq_sum he t t' φ ψ hφ hψ a hρ hρψ
    hρ' hρ'φ]
  simp only [classicalPrincipalSymbol_chartQuantization he φ ψ _ hx ξ,
    ClassicalSymbol.principal_map, HomogeneousSymbol.coefficient_map, Symbol.entryMap_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  by_cases hφψ : φ (e x) * ψ (e x) = 0
  · simp [hφψ]
  -- Where `φ ψ` does not vanish, the cutoffs `ρ` and `ρ'` are `1` and `x` lies in the base sets.
  have hρx : ρ x = 1 := by
    simpa [e.left_inv hx] using hρψ (e x) (subset_tsupport _ (right_ne_zero_of_mul hφψ))
  have hρ'x : ρ' x = 1 := by
    simpa [e.left_inv hx] using hρ'φ (e x) (subset_tsupport _ (left_ne_zero_of_mul hφψ))
  have hxt' : x ∈ t'.baseSet := hρ' (subset_tsupport _ (by simp [hρ'x]))
  have hxt : x ∈ t.baseSet := hρ (subset_tsupport _ (by simp [hρx]))
  -- The matrix entries `bW.coord j (A (bV i))` reassemble `t'⁻¹ₓ ∘ A ∘ tₓ` between the frames.
  have hL := t.sum_sum_coord_smul_symm t' bV bW hxt hxt'
    ((t'.symmL ℂ x).toLinearMap ∘ₗ A.toLinearMap ∘ₗ (t.continuousLinearMapAt ℂ x).toLinearMap) u
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ← t.symmL_apply (R := ℂ) hxt,
    t.continuousLinearMapAt_symmL hxt, t'.continuousLinearMapAt_symmL hxt'] at hL
  rw [t'.symmL_apply hxt'] at hL
  simp only [hρx, hρ'x, Complex.ofReal_one, one_mul, one_smul]
  rw [← hL, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_assoc, LinearMap.coe_toContinuousLinearMap']

/-- Off the chart source, the principal symbol of a chart quantization between bundles vanishes. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem {x : M}
    (hx : x ∉ e.source) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t t' φ ψ hφ hψ a) x ξ = 0 := by
  obtain ⟨ρ, hρ, hρψ⟩ := e.exists_tsupport_subset_eq_one he ψ
    (t.open_baseSet.mem_nhdsSet.2 hψ)
  obtain ⟨ρ', hρ', hρ'φ⟩ := e.exists_tsupport_subset_eq_one he φ
    (t'.open_baseSet.mem_nhdsSet.2 hφ)
  ext u
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_eq_sum he t t' φ ψ hφ hψ a hρ hρψ
    hρ' hρ'φ]
  simp [classicalPrincipalSymbol_chartQuantization_of_notMem he φ ψ _ hx ξ]

/-- Off the image `e⁻¹(supp φ)` of the support of the output cutoff, the principal symbol of a
chart quantization between bundles vanishes. This strengthens
`sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem`, since `e⁻¹(supp φ)` lies in
the chart source. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem_symm_image {x : M}
    (hx : x ∉ e.symm '' tsupport φ) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t t' φ ψ hφ hψ a) x ξ = 0 := by
  by_cases hxe : x ∈ e.source
  · have hφx : φ (e x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨e x, h, e.left_inv hxe⟩
    ext u
    simp [sectionClassicalPrincipalSymbol_sectionChartQuantization he t t' φ ψ hφ hψ a hxe, hφx]
  · exact sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem he t t' φ ψ hφ hψ a
      hxe ξ

/-- **Ellipticity of a chart quantization between bundles.** At a point `x` of the chart source
where `φ ψ` does not vanish, the chart quantization of `a` is elliptic exactly when the principal
symbol of `a` is invertible at `e x` at every nonzero frequency. -/
theorem isSectionClassicalEllipticAt_sectionChartQuantization_iff {x : M} (hx : x ∈ e.source)
    (hφψ : φ (e x) * ψ (e x) ≠ 0) :
    IsSectionClassicalEllipticAt m (e.sectionChartQuantization he t t' φ ψ hφ hψ a) x ↔
      ∀ η : CoordinateSpace n, η ≠ 0 → (a.principal.coefficient (e x, η)).IsInvertible := by
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hxt : x ∈ t.baseSet :=
    hψ ⟨e x, subset_tsupport _ (right_ne_zero_of_mul hφψ), e.left_inv hx⟩
  have hxt' : x ∈ t'.baseSet :=
    hφ ⟨e x, subset_tsupport _ (left_ne_zero_of_mul hφψ), e.left_inv hx⟩
  have hc : ((φ (e x) * ψ (e x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hφψ
  set T := (t'.continuousLinearEquivAt ℂ x hxt').symm
  set S := t.continuousLinearEquivAt ℂ x hxt
  -- The principal symbol at `(x, ξ)` is the chart principal symbol between the frame isomorphisms.
  have key (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      Function.Bijective
          (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t t' φ ψ hφ hψ a) x ξ) ↔
        (a.principal.coefficient (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse))).IsInvertible := by
    have h : (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t t' φ ψ hφ hψ a)
        x ξ : E x → F x) = (((φ (e x) * ψ (e x) : ℝ) : ℂ) • ·) ∘ T ∘
          a.principal.coefficient (e x, (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e x).inverse)) ∘ S := by
      funext u
      rw [sectionClassicalPrincipalSymbol_sectionChartQuantization he t t' φ ψ hφ hψ a hx]
      simp [T, S, t'.symm_continuousLinearEquivAt_eq, t.coe_continuousLinearEquivAt_eq,
        t'.symmL_apply hxt']
    rw [ContinuousLinearMap.isInvertible_iff_bijective, h, (MulAction.bijective₀ hc).of_comp_iff',
      T.bijective.of_comp_iff', Function.Bijective.of_comp_iff _ S.bijective]
  rw [isSectionClassicalEllipticAt_iff]
  refine ⟨fun h η hη ↦ ?_, fun h ξ hξ ↦ (key ξ).2 (h _
    (toDual_symm_comp_inverse_mvfderiv_ne_zero he₁ hx hξ))⟩
  -- The frequency `η` is dual to `ξ ∘ (de_x)⁻¹` for the covector `ξ = ⟪η, ·⟫ ∘ de_x`.
  have hη' := (key _).1 (h _ ((innerSL_comp_mvfderiv_eq_zero_iff he₁ hx).not.2 hη))
  rwa [toDual_symm_innerSL_comp_mvfderiv_comp_inverse he₁ hx] at hη'

/-- **Chart quantizations of elliptic symbols are elliptic** at the points of the chart source
where the cutoffs `φ` and `ψ` do not vanish. -/
theorem isSectionClassicalEllipticAt_sectionChartQuantization (ha : a.IsElliptic) {x : M}
    (hx : x ∈ e.source) (hφψ : φ (e x) * ψ (e x) ≠ 0) :
    IsSectionClassicalEllipticAt m (e.sectionChartQuantization he t t' φ ψ hφ hψ a) x :=
  (isSectionClassicalEllipticAt_sectionChartQuantization_iff he t t' φ ψ hφ hψ a hx hφψ).2
    fun η hη ↦ ClassicalSymbol.isElliptic_iff.1 ha (e x) η hη

end OpenPartialHomeomorph

namespace TauCeti

section PatchedQuantization

variable {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (t' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t' i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
  (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V W m)

/-- **The principal symbol of a patched quantization between bundles.** The principal symbol of
the patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)` at `(x, ξ)` is the locally finite sum of the chart
principal symbols read back through the charts and frames,

`σ_m(∑ᵢ Op_{eᵢ}(aᵢ))(x, ξ) = ∑ᵢ φᵢ(eᵢ x) ψᵢ(eᵢ x) · t'ᵢ⁻¹ₓ ∘ σ(aᵢ)(eᵢ x, ηᵢ) ∘ tᵢₓ`,

where `ηᵢ` is the frequency dual to `ξ ∘ (deᵢ)ₓ⁻¹` and the cutoffs `φᵢ ∘ eᵢ`, `ψᵢ ∘ eᵢ` are
extended by `0` off the chart sources (`OpenPartialHomeomorph.cutoffPullback`). -/
theorem sectionClassicalPrincipalSymbol_sectionPatchedQuantization_apply
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i))) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E x) :
    sectionClassicalPrincipalSymbol m (sectionPatchedQuantization he t t' hE hF φ ψ a hS) x ξ u =
      ∑ᶠ i, (((e i).cutoffPullback (he i) (φ i) 1 x *
          (e i).cutoffPullback (he i) (ψ i) 1 x : ℝ) : ℂ) •
        (t' i).symm x ((a i).principal.coefficient (e i x,
          (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
            (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse))
          ((t i).continuousLinearMapAt ℂ x u)) := by
  rw [sectionClassicalPrincipalSymbol_sectionPatchedQuantization he t t' hE hF φ ψ a hS x ξ]
  -- Only the charts with `x ∈ eᵢ⁻¹(supp φᵢ)` contribute.
  have hfin : (Function.support fun i ↦ sectionClassicalPrincipalSymbol m
      ((e i).sectionChartQuantization (he i) (t i) (t' i) (φ i) (ψ i)
        (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
        (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i)) x ξ).Finite := by
    refine (hS.point_finite x).subset fun i hi ↦ ?_
    by_contra hxi
    by_cases hx : x ∈ (e i).source
    · have hφx : φ i (e i x) = 0 := by
        by_contra h
        exact hxi ⟨e i x, Or.inl (subset_tsupport _ h), (e i).left_inv hx⟩
      refine hi (LinearMap.ext fun u ↦ ?_)
      rw [(e i).sectionClassicalPrincipalSymbol_sectionChartQuantization (he i) _ _ _ _ _ _ _ hx]
      simp [hφx]
    · exact hi ((e i).sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem (he i)
        _ _ _ _ _ _ _ hx ξ)
  rw [← LinearMap.applyₗ_apply_apply (R := ℂ) u, map_finsum _ hfin]
  refine finsum_congr fun i ↦ ?_
  rw [LinearMap.applyₗ_apply_apply]
  by_cases hx : x ∈ (e i).source
  · rw [(e i).sectionClassicalPrincipalSymbol_sectionChartQuantization (he i) _ _ _ _ _ _ _ hx,
      (e i).cutoffPullback_one_apply_of_mem (he i) _ hx,
      (e i).cutoffPullback_one_apply_of_mem (he i) _ hx]
  · rw [(e i).sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem (he i)
      _ _ _ _ _ _ _ hx, (e i).cutoffPullback_apply_of_notMem (he i) _ _ hx]
    simp

end PatchedQuantization

/-! ### Sums of chart quantizations -/

section ChartQuantizationSum

variable {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (t' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t' i)]
  {θ φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hθ : ∀ i, (e i).symm '' tsupport (θ i) ⊆ (t' i).baseSet)
  (hφt : ∀ i, (e i).symm '' tsupport (φ i) ⊆ (t i).baseSet)
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (c : ι → ClassicalSymbol n V W m)

include hφ

/-- **The principal symbol of a sum of chart quantizations between bundles at one covector.** Let
the cutoffs `φᵢ`, read on `M`, add up to `1`. Suppose that in every chart `eᵢ` whose source
contains `x` and where `φᵢ(eᵢ x) ≠ 0`, the principal symbol of `cᵢ` at the frequency of `ξ`, read
between the frames `tᵢ` and `t'ᵢ` and weighted by `θᵢ(eᵢ x)`, is `S`. Then the sum
`∑ᵢ Op_{eᵢ}(cᵢ)` of the chart quantizations localized by `θᵢ` and `φᵢ` has principal symbol `S`
at `(x, ξ)`. This is the bundle form of
`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_of_forall_eq`. -/
theorem sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_of_forall_eq {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {S : E x →ₗ[ℂ] F x}
    (hc : ∀ i, x ∈ (e i).source → φ i (e i x) ≠ 0 → ∀ u : E x,
      (θ i (e i x) : ℂ) • (t' i).symm x ((c i).principal.coefficient (e i x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse))
          ((t i).continuousLinearMapAt ℂ x u)) = S u) :
    sectionClassicalPrincipalSymbol m (∑ i, (e i).sectionChartQuantization (he i) (t i) (t' i)
      (θ i) (φ i) (hθ i) (hφt i) (c i)) x ξ = S := by
  -- The `i`-th chart contributes `φᵢ(eᵢ x) S`, and the `φᵢ` add up to `1`.
  have hterm (i : ι) (u : E x) : sectionClassicalPrincipalSymbol m
      ((e i).sectionChartQuantization (he i) (t i) (t' i) (θ i) (φ i) (hθ i) (hφt i) (c i)) x ξ u =
      ((e i).cutoffPullback (he i) (φ i) 1 x : ℂ) • S u := by
    by_cases hx : x ∈ (e i).source
    · rw [(e i).sectionClassicalPrincipalSymbol_sectionChartQuantization (he i) _ _ _ _ _ _ _ hx,
        (e i).cutoffPullback_one_apply_of_mem (he i) _ hx]
      by_cases hφx : φ i (e i x) = 0
      · simp [hφx]
      rw [← hc i hx hφx u, smul_smul]
      congr 1
      push_cast
      ring
    · rw [(e i).sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem (he i) _ _ _ _
        _ _ _ hx, (e i).cutoffPullback_apply_of_notMem (he i) _ _ hx]
      simp
  have hsum := sectionClassicalPrincipalSymbol_sum Finset.univ (fun i _ ↦
    (e i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (he i) (t i)
      (t' i) (θ i) (φ i) (hθ i) (hφt i) (c i)) x ξ
  refine LinearMap.ext fun u ↦ (LinearMap.congr_fun hsum u).trans ?_
  rw [LinearMap.sum_apply, Finset.sum_congr rfl fun i _ ↦ hterm i u, ← Finset.sum_smul,
    ← Complex.ofReal_sum, hφ x, Complex.ofReal_one, one_smul]

/-- **The principal symbol of a sum of chart quantizations between bundles.** Let the cutoffs
`φᵢ`, read on `M`, add up to `1`, and let `s` be a positively homogeneous `Hom(E, F)`-valued
function of degree `m` on the nonzero covectors of `M`. Suppose that at frequencies of norm greater
than `R`, in every chart `eᵢ` at a point `x` with `φᵢ(eᵢ x) ≠ 0`, the principal symbol of `cᵢ`, read
between the frames `tᵢ` and `t'ᵢ` and weighted by `θᵢ(eᵢ x)`, is `s`. Then the sum
`∑ᵢ Op_{eᵢ}(cᵢ)` of the chart quantizations localized by `θᵢ` and `φᵢ` has principal symbol `s` at
every nonzero covector. This is the bundle form of
`TauCeti.classicalPrincipalSymbol_sum_chartQuantization_eq`. -/
theorem sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_eq
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ τ : ℝ, 0 < τ →
      s x (τ • ξ) = ((τ ^ m : ℝ) : ℂ) • s x ξ) {R : ℝ}
    (hc : ∀ i x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), x ∈ (e i).source →
      φ i (e i x) ≠ 0 → R < ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
        (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse)‖ → ∀ u : E x,
      (θ i (e i x) : ℂ) • (t' i).symm x ((c i).principal.coefficient (e i x,
        (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          (ξ.comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) x).inverse))
          ((t i).continuousLinearMapAt ℂ x u)) = s x ξ u)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol m (∑ i, (e i).sectionChartQuantization (he i) (t i) (t' i)
      (θ i) (φ i) (hθ i) (hφt i) (c i)) x ξ = s x ξ := by
  -- Scale `ξ` by `τ > 0` so that its frequencies in all charts at `x` exceed `R`; both sides are
  -- homogeneous of degree `m` in `ξ`.
  obtain ⟨τ, hτ, hτR⟩ := exists_pos_forall_lt_norm_toDual_symm_comp_inverse_mvfderiv_smul
    (fun i ↦ IsManifold.maximalAtlas_subset_of_le (by simp) (he i)) hξ R
  have h := sectionClassicalPrincipalSymbol_sum_sectionChartQuantization_of_forall_eq he t t' hθ
    hφt hφ c fun i hx hφx ↦ hc i x (τ • ξ) hx hφx (hτR i hx)
  rw [sectionClassicalPrincipalSymbol_smul_covector x ξ hτ, hs x ξ hξ τ hτ] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ m).ne') h

end ChartQuantizationSum

end TauCeti
