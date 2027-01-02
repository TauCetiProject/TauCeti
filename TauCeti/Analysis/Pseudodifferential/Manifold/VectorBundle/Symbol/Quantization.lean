/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.LocallyFiniteSum
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.PartitionOfUnity.EnlargedCutoff
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Quantization of principal symbols between vector bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`. The principal symbol `σ_m(P)` of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`
(`TauCeti.sectionClassicalPrincipalSymbol`) assigns a linear map `E_x → F_x` to every covector
`ξ ∈ T*ₓM`. This file identifies the space of such principal symbols and shows that, on a
σ-compact manifold, the principal symbol map completes the **principal symbol exact sequence**

`0 → Ψ^{m-1}(E, F) → Ψ^m(E, F) → S^m_hom(T*M \ 0; Hom(E, F)) → 0`.

The target is the space of **smooth positively homogeneous `Hom(E, F)`-valued symbols of degree
`m`** (`TauCeti.sectionHomogeneousCotangentSymbols`): the families `s(x, ξ) : E_x → F_x` whose
readings

`(x, ξ) ↦ χ(x) ψ(x) ℓ(t'ₓ (s(x, ξ) (t⁻¹ₓ v)))`

in all trivializations `t` of `E` and `t'` of `F`, for cutoffs `ψ` and `χ` supported in their base
sets, vectors `v ∈ V` and functionals `ℓ` on `W`, are smooth positively homogeneous functions of
degree `m` on the cotangent bundle (`TauCeti.homogeneousCotangentSymbols`). The principal symbol
of every operator is such a symbol, since by the transformation law
`TauCeti.classicalPrincipalSymbol_sectionEntry` its readings are the principal symbols of the
matrix entries of the operator
(`TauCeti.sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols`). This gives the
principal symbol map `TauCeti.sectionClassicalPrincipalSymbolLinearMap`, whose kernel is the
operators of order `m - 1` (`TauCeti.ker_sectionClassicalPrincipalSymbolLinearMap`).

The fibrewise inverse of a smooth homogeneous symbol `s` of degree `m` that is bijective at every
nonzero covector is a smooth homogeneous `Hom(F, E)`-valued symbol of degree `-m`
(`TauCeti.exists_mem_sectionHomogeneousCotangentSymbols_comp_eq_id`), the bundle counterpart of
`TauCeti.inv_mem_homogeneousCotangentSymbols`. Homogeneity of the inverse follows from that of `s`
at points where the cutoffs of a reading do not vanish. For smoothness near a point `x` of the
support of a reading, take a cutoff `φ` equal to `1` near `x` and supported in the common base set
of the trivializations. The readings of `s` through `φ` in bases of `V` and `W` are smooth, and
near `x` they are the entries of the matrix `A(x, ξ) = t'ₓ ∘ s(x, ξ) ∘ tₓ⁻¹ : V → W`. The reading
of the inverse is read off from `A(x, ξ)⁻¹`
(`Bundle.Trivialization.inverse_apply_of_bijective_conj`), and inversion is smooth on the
invertible maps `V → W` (`ContDiffWithinAt.clm_inverse`).

Conversely every such symbol vanishing over the complement of a compact set is a principal symbol
(`exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq`),
and on a σ-compact manifold every such symbol is one
(`TauCeti.sectionClassicalPrincipalSymbolLinearMap_surjective`). The operator is assembled from
scalar operators tensored with cut-off frames. For a scalar classical pseudodifferential operator
`A` of order `m`, a cut-off frame coefficient `ρ ℓ(t s)` of the sections `s` of `E` and a smooth
section `σ` of `F`, the operator `s ↦ A (ρ ℓ(t s)) σ` has the rank-one principal symbol

`σ_m(x, ξ) u = σ_m(A)(x, ξ) ρ(x) ℓ(tₓ u) σ(x)`

(`TauCeti.sectionClassicalPrincipalSymbol_toSpanSingleton_comp_comp_cutoffFrameCoeff`). Take a
finite partition of unity `ρᵢ` on the compact set, subordinate to the common base sets of
trivializations `tᵢ` of `E` and `t'ᵢ` of `F`, cutoffs `θᵢ` equal to `1` near the supports of the
`ρᵢ`, and bases `(bₖ)` of `V` and `(cⱼ)` of `W`. The scalar readings
`ρᵢ(x) cⱼ*(t'ᵢ (s(x, ξ) (tᵢ⁻¹ bₖ)))` of `s` are the principal symbols of scalar operators `Aᵢⱼₖ`
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_eq`), and

`P s = ∑ᵢ ∑ⱼ ∑ₖ Aᵢⱼₖ (θᵢ bₖ*(tᵢ s)) θᵢ t'ᵢ⁻¹ cⱼ`

has principal symbol `∑ᵢ ρᵢ(x) s(x, ξ) = s(x, ξ)`: in the frames `tᵢ` and `t'ᵢ` the matrix
entries of `s(x, ξ)` reassemble the linear map
(`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_toSpanSingleton_comp_comp_cutoffFrameCoeff`, for
any scalar operators `Aᵢⱼₖ` with these principal symbols).

On a σ-compact manifold the partition of unity `ρᵢ` is infinite but locally finite, and the cutoffs
`θᵢ` have compact supports forming a locally finite family
(`TauCeti.exists_smoothPartitionOfUnity_cutoff_eq_one_nhds_tsupport`). With `Aᵢⱼₖ = Q₀(sᵢⱼₖ)` for a
linear quantization `Q₀` of the scalar readings `sᵢⱼₖ`, the operator over the `i`-th base sets
(`TauCeti.frameSymbolQuantization`) has its outputs in the support of `θᵢ` and kills the sections
vanishing there, so the locally finite sum `TauCeti.patchedSectionSymbolQuantization` is a classical
pseudodifferential operator, linear in `s`, with principal symbol `∑ᵢ ρᵢ(x) s(x, ξ) = s(x, ξ)`
(`TauCeti.locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators`,
`TauCeti.sectionClassicalPrincipalSymbol_locallyFiniteSum`).

The quantization of principal symbols is how parametrices of elliptic operators between bundles
start: the inverse of the principal symbol is quantized, and the error is then removed by a
Neumann series.

## Main definitions

* `TauCeti.sectionHomogeneousCotangentSymbols n V E W F m`: the smooth positively homogeneous
  `Hom(E, F)`-valued symbols of degree `m` on the cotangent bundle.
* `TauCeti.sectionClassicalPrincipalSymbolLinearMap n V E W F m`: the principal symbol map
  `Ψ^m(E, F) → S^m_hom(T*M \ 0; Hom(E, F))`.
* `TauCeti.sectionSymbolReading n V E W F m t ψ hψ v t' χ hχ ℓ`: the scalar reading of a symbol in
  a pair of trivializations, as a linear map.
* `TauCeti.frameSymbolQuantization`, `TauCeti.patchedSectionSymbolQuantization`: the linear
  quantization of `Hom(E, F)`-valued symbols over one common base set, and its locally finite
  patching, for a linear quantization of scalar symbols.
* `TauCeti.sectionSymbolInverse s`: the fibrewise inverse of a family `s(x, ξ) : E_x → F_x` at the
  nonzero covectors where it is bijective.

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols`: principal
  symbols are smooth homogeneous symbols.
* `TauCeti.ker_sectionClassicalPrincipalSymbolLinearMap`: the kernel of the principal symbol map
  is the operators of order `m - 1`.
* `TauCeti.smul_mem_sectionHomogeneousCotangentSymbols`,
  `TauCeti.smul_id_mem_sectionHomogeneousCotangentSymbols`: a smooth homogeneous scalar function
  `a` of degree `m` times a smooth homogeneous symbol of degree `m'` is one of degree `m + m'`; in
  particular `a • 1_E` is a smooth homogeneous `Hom(E, E)`-valued symbol of degree `m`.
* `TauCeti.mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt`: a homogeneous family of
  linear maps vanishing at the zero covector is a smooth homogeneous symbol once its cut-off chart
  readings are smooth over the support of the cutoff.
* `TauCeti.continuousOn_chartCotangentSymbol_of_continuousAt`: the cut-off chart readings of a
  family of linear maps are continuous once they are continuous over the support of the cutoff.
* `TauCeti.mem_sectionHomogeneousCotangentSymbols_of_contDiffOn_frameMatrix`: a homogeneous family
  of linear maps vanishing at the zero covector is a smooth homogeneous symbol once, near every
  point, its matrix in the preferred trivializations there is smooth.
* `TauCeti.contDiffOn_chartCotangentSymbol_add_sum_smul`: a finite combination of fixed smooth
  symbols with coefficients smooth in a real parameter has jointly smooth readings.
* `OpenPartialHomeomorph.chartHomogeneousSymbol_add`,
  `OpenPartialHomeomorph.chartHomogeneousSymbol_smul`: the readings of a smooth homogeneous symbol
  in a chart and trivializations are linear in the symbol.
* `TauCeti.apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols`: a smooth homogeneous
  symbol of degree `m` satisfies `s(x, c ξ) = c ^ m s(x, ξ)` for `c > 0`.
* `TauCeti.apply_zero_of_mem_sectionHomogeneousCotangentSymbols`: a smooth homogeneous symbol
  vanishes at the zero covector.
* `TauCeti.comp_mem_sectionHomogeneousCotangentSymbols`: the fibrewise composite of smooth
  homogeneous symbols of degrees `m` and `m'` is one of degree `m + m'`.
* `TauCeti.exists_contDiffOn_frameMatrix`: in a chart, a smooth homogeneous symbol is read in a
  pair of frames by a smooth family of matrices.
* `TauCeti.sectionSymbolInverse_mem_sectionHomogeneousCotangentSymbols`,
  `TauCeti.exists_mem_sectionHomogeneousCotangentSymbols_comp_eq_id`: the fibrewise inverse of a
  smooth homogeneous symbol bijective at nonzero covectors is a smooth homogeneous symbol.
* `TauCeti.sectionClassicalPrincipalSymbol_toSpanSingleton_comp_comp_cutoffFrameCoeff`: the
  principal symbol of a scalar operator tensored with cut-off frames.
* `TauCeti.sectionClassicalPrincipalSymbol_sum_sum_toSpanSingleton_comp_comp_cutoffFrameCoeff`:
  scalar operators quantizing the readings of a symbol `s` over a common base set, tensored with
  cut-off frames, add up to an operator with principal symbol `ρ s`.
* `exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq`:
  every smooth homogeneous symbol vanishing over the complement of a compact set is the principal
  symbol of a classical pseudodifferential operator between the bundles.
* `TauCeti.sectionClassicalPrincipalSymbolLinearMap_patchedSectionSymbolQuantization`,
  `TauCeti.exists_finsum_eq_one_cutoff_eq_one_on_tsupport_subset_baseSet`: the patched
  quantization inverts the principal symbol map when the functions `ρᵢ` add up to `1`, and such
  data exist on every σ-compact manifold.
* `TauCeti.sectionClassicalPrincipalSymbolLinearMap_surjective`: on a σ-compact manifold the
  principal symbol map is surjective.
* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isSectionClassicalElliptic`: on a
  σ-compact manifold every bundle carries elliptic operators of every real order.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.17
  and the discussion after Definition 18.1.20.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.2.
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {m : ℝ}

/-! ### Smooth homogeneous symbols with values in `Hom(E, F)` -/

variable (n V E W F m) in
/-- The **smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m`** on the
cotangent bundle, where the principal symbols of the classical pseudodifferential operators of
order `m` from `Γ(E)` to `Γ(F)` live: the families of linear maps `s(x, ξ) : E_x → F_x`, for
`x ∈ M` and `ξ ∈ T*ₓM`, whose readings `χ(x) ψ(x) ℓ(t'ₓ (s(x, ξ) (t⁻¹ₓ v)))` in all trivializations
`t` of `E` and `t'` of `F` in their atlases, for real smooth functions `ψ`, `χ` supported in their
base sets, `v ∈ V` and complex-linear `ℓ : W → ℂ`, lie in `TauCeti.homogeneousCotangentSymbols`. -/
def sectionHomogeneousCotangentSymbols :
    Submodule ℂ ((x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) where
  carrier := {s | ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
      (fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) * ℓ (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x v)))) ∈
        homogeneousCotangentSymbols n M m}
  zero_mem' _ _ _ _ _ _ _ _ _ _ := by
    convert zero_mem (homogeneousCotangentSymbols n M m) using 1
    ext x ξ
    simp
  add_mem' {s s'} hs hs' t _ ψ hψ v t' _ χ hχ ℓ := by
    convert add_mem (hs t ψ hψ v t' χ hχ ℓ) (hs' t ψ hψ v t' χ hχ ℓ) using 1
    ext x ξ
    simp [mul_add]
  smul_mem' c s hs t _ ψ hψ v t' _ χ hχ ℓ := by
    convert Submodule.smul_mem _ c (hs t ψ hψ v t' χ hχ ℓ) using 1
    ext x ξ
    simp [mul_left_comm]

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] in
theorem mem_sectionHomogeneousCotangentSymbols_iff
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x} :
    s ∈ sectionHomogeneousCotangentSymbols n V E W F m ↔
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ ⊆ t.baseSet) (v : V)
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
        (fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) *
          ℓ (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x v)))) ∈
            homogeneousCotangentSymbols n M m :=
  Iff.rfl

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] in
/-- **Scalar multiples of homogeneous symbols.** If `a` is a smooth positively homogeneous function
of degree `m` on the cotangent bundle and `s` a smooth positively homogeneous `Hom(E, F)`-valued
symbol of degree `m'`, then `(x, ξ) ↦ a(x, ξ) s(x, ξ)` is a smooth positively homogeneous
`Hom(E, F)`-valued symbol of degree `m + m'`. -/
theorem smul_mem_sectionHomogeneousCotangentSymbols {m' : ℝ}
    {a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (ha : a ∈ homogeneousCotangentSymbols n M m)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m') :
    (fun x ξ ↦ a x ξ • s x ξ) ∈ sectionHomogeneousCotangentSymbols n V E W F (m + m') :=
  fun t _ ψ hψ v t' _ χ hχ ℓ ↦ by
    convert mul_mem_homogeneousCotangentSymbols ha (hs t ψ hψ v t' χ hχ ℓ) using 1
    ext x ξ
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] in
/-- **Smooth homogeneous symbols from smoothness over the cutoff support.** A family `s` of linear
maps `s(x, ξ) : E_x → F_x` is a smooth positively homogeneous `Hom(E, F)`-valued symbol of degree
`m` once it vanishes at the zero covector, satisfies `s(x, c ξ) = c ^ m s(x, ξ)` for `c > 0`, and,
for every smooth real `g` supported in the common base set of trivializations `t` of `E` and `t'`
of `F`, its reading `(y, η) ↦ g(x) ℓ(t'ₓ (s(x, ξ) (tₓ⁻¹ v)))`, with `x = e⁻¹ y` and
`ξ = ⟪η, ·⟫ ∘ de_x`, is smooth at every point of `e.target × {η ≠ 0}` lying over the support of
`g`. Off that support the reading vanishes near the point, so it is smooth there as well. -/
theorem mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (h0 : ∀ x, s x 0 = 0)
    (hhom : ∀ x ξ (c : ℝ), 0 < c → s x (c • ξ) = ((c ^ m : ℝ) : ℂ) • s x ξ)
    (hsmooth : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] {g : M → ℝ},
      ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ g → tsupport g ⊆ t'.baseSet ∩ t.baseSet →
      ∀ (v : V) (ℓ : W →L[ℂ] ℂ) {e : OpenPartialHomeomorph M (CoordinateSpace n)},
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
      ∀ p ∈ e.target ×ˢ {η | η ≠ 0}, e.symm p.1 ∈ tsupport g →
      ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (g (e.symm q.1) : ℂ) * ℓ (t'.continuousLinearMapAt ℂ (e.symm q.1)
          (s (e.symm q.1) ((innerSL ℝ q.2).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))) (t.symm (e.symm q.1) v))))
        (e.target ×ˢ {η | η ≠ 0}) p) :
    s ∈ sectionHomogeneousCotangentSymbols n V E W F m := by
  refine mem_sectionHomogeneousCotangentSymbols_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  refine mem_homogeneousCotangentSymbols_iff.2 ⟨fun x ↦ ?_, fun x ξ c hc ↦ ?_, fun e he p hp ↦ ?_⟩
  · simp [h0]
  · rw [hhom x ξ c hc, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul]
    ring
  have hgt : tsupport (fun y ↦ χ y * ψ y) ⊆ t'.baseSet ∩ t.baseSet := fun y hy ↦
    ⟨hχ (tsupport_mul_subset_left hy), hψ (tsupport_mul_subset_right hy)⟩
  by_cases hpg : e.symm p.1 ∈ tsupport (fun y ↦ χ y * ψ y)
  · exact (hsmooth t t' (χ.contMDiff.mul ψ.contMDiff) hgt v ℓ he p hp hpg).congr
      (fun q _ ↦ chartCotangentSymbol_apply _ e q) (chartCotangentSymbol_apply _ e p)
  · -- Off the support of `χ ψ`, the reading vanishes near `p`.
    have hc : ∀ᶠ q in 𝓝 p, χ (e.symm (q : CoordinateSpace n × CoordinateSpace n).1) *
        ψ (e.symm q.1) = 0 := by
      filter_upwards [((e.continuousAt_symm hp.1).comp continuousAt_fst).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hpg)] with q hq
      exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ χ y * ψ y) hq
    exact (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds
        (hc.mono fun q hq ↦ by rw [chartCotangentSymbol_apply]; simp [hq]))
      (by rw [chartCotangentSymbol_apply]; simp [image_eq_zero_of_notMem_tsupport hpg])

omit [NormedSpace ℂ V] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E] in
/-- **Continuous readings from continuity over the cutoff support.** Let `s` be a family of linear
maps `s(x, ξ) : E_x → F_x`, and let `t` and `t'` be trivializations of `E` and `F` with smooth
cutoffs `ψ`, `χ` supported in their base sets. If, for every continuous real `g` supported in the
common base set, the reading `(y, η) ↦ g(x) ℓ(t'ₓ (s(x, ξ) (tₓ⁻¹ v)))`, with `x = e⁻¹ y` and
`ξ = ⟪η, ·⟫ ∘ de_x`, is continuous at every point over `e.target ∩ e(tsupport g)`, then the reading
of `s` through `χ ψ` is continuous on `e.target` times all frequencies. Off the support of `χ ψ`
the reading vanishes near the point. This is the continuity counterpart of
`TauCeti.mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt`. -/
theorem continuousOn_chartCotangentSymbol_of_continuousAt
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (t : Trivialization V (π V E)) (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hψ : tsupport ψ ⊆ t.baseSet) (v : V) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hcont : ∀ {g : M → ℝ}, Continuous g → tsupport g ⊆ t'.baseSet ∩ t.baseSet →
      ∀ {p : CoordinateSpace n × CoordinateSpace n}, p.1 ∈ e.target → e.symm p.1 ∈ tsupport g →
      ContinuousAt (fun q : CoordinateSpace n × CoordinateSpace n ↦
        (g (e.symm q.1) : ℂ) * ℓ (t'.continuousLinearMapAt ℂ (e.symm q.1)
          (s (e.symm q.1) ((innerSL ℝ q.2).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))) (t.symm (e.symm q.1) v)))) p) :
    ContinuousOn (chartCotangentSymbol (fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) *
        ℓ (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x v)))) e) (e.target ×ˢ univ) := by
  have hgt : tsupport (fun y ↦ χ y * ψ y) ⊆ t'.baseSet ∩ t.baseSet := fun y hy ↦
    ⟨hχ (tsupport_mul_subset_left hy), hψ (tsupport_mul_subset_right hy)⟩
  intro p hp
  by_cases hpg : e.symm p.1 ∈ tsupport (fun y ↦ χ y * ψ y)
  · exact ((hcont (g := fun y ↦ χ y * ψ y) (χ.contMDiff.continuous.mul ψ.contMDiff.continuous)
      hgt hp.1 hpg).congr (Filter.Eventually.of_forall fun q ↦ by
        rw [chartCotangentSymbol_apply])).continuousWithinAt
  · -- Off the support of `χ ψ`, the reading vanishes near `p`.
    refine (continuousAt_const (y := (0 : ℂ)).congr ?_).continuousWithinAt
    filter_upwards [((e.continuousAt_symm hp.1).comp continuousAt_fst).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hpg)] with q hq
    have h0 : χ (e.symm q.1) * ψ (e.symm q.1) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y ↦ χ y * ψ y) hq
    rw [chartCotangentSymbol_apply, h0, Complex.ofReal_zero, zero_mul]

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] in
/-- **Smooth combinations of symbols.** For smooth homogeneous symbols `a` and `sᵢ` and smooth real
functions `wᵢ`, the readings of `p ↦ a + ∑ᵢ wᵢ(p) sᵢ` in all trivializations, read in every chart
of the maximal atlas, are jointly smooth in the parameter, the position and the nonzero
frequency. -/
theorem contDiffOn_chartCotangentSymbol_add_sum_smul {ι : Type*} (I : Finset ι)
    (a : sectionHomogeneousCotangentSymbols n V E W F m)
    (s : ι → sectionHomogeneousCotangentSymbols n V E W F m) {w : ι → ℝ → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
    (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
      chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
        ((a + ∑ i ∈ I, ((w i q.1 : ℝ) : ℂ) • s i :
          sectionHomogeneousCotangentSymbols n V E W F m).val x ξ (t₀.symm x v)))) e₀ q.2)
      (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0})) := by
  -- The reading of a smooth homogeneous symbol is smooth over the chart target.
  have hr (s : sectionHomogeneousCotangentSymbols n V E W F m) :
      ContDiffOn ℝ ∞ (fun q : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          (s.val x ξ (t₀.symm x v)))) e₀ q.2)
        (univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0})) :=
    ((mem_homogeneousCotangentSymbols_iff.1
      (mem_sectionHomogeneousCotangentSymbols_iff.1 s.property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ)).2.2 e₀
        he₀).comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
  -- The reading is linear in the symbol.
  refine ((hr a).add (ContDiffOn.sum (s := I) fun i _ ↦
    (Complex.ofRealCLM.contDiff.comp ((hw i).comp contDiff_fst)).contDiffOn.mul (hr (s i)))).congr
    fun q _ ↦ ?_
  simp only [chartCotangentSymbol_apply, Submodule.coe_add, Submodule.coe_sum,
    Submodule.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, smul_eq_mul, mul_add,
    Finset.mul_sum, Function.comp_apply, Complex.ofRealCLM_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-! ### Chart readings of symbols -/

section Reading

open scoped Distributions

variable (e : OpenPartialHomeomorph M (CoordinateSpace n))
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] in
/-- **Chart readings are additive in the symbol.** The reading
`θ(y) χ(x) ψ(x) ℓ(t'ₓ (s(x, ξ) (t⁻¹ₓ v)))`, `x = e⁻¹ y`, of a sum of smooth homogeneous
`Hom(E, F)`-valued symbols as a homogeneous symbol on `ℝⁿ` is the sum of their readings. -/
theorem _root_.OpenPartialHomeomorph.chartHomogeneousSymbol_add
    (s s' : sectionHomogeneousCotangentSymbols n V E W F m) :
    e.chartHomogeneousSymbol he θ
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (s + s').property t ψ hψ v t' χ hχ ℓ) =
      e.chartHomogeneousSymbol he θ
          (mem_sectionHomogeneousCotangentSymbols_iff.1 s.property t ψ hψ v t' χ hχ ℓ) +
        e.chartHomogeneousSymbol he θ
          (mem_sectionHomogeneousCotangentSymbols_iff.1 s'.property t ψ hψ v t' χ hχ ℓ) := by
  ext1
  funext ⟨z, η⟩
  refine ContinuousLinearMap.ext_ring ?_
  simp only [Complex.ofReal_mul, Submodule.coe_add, Pi.add_apply, LinearMap.add_apply,
    Trivialization.continuousLinearMapAt_apply, map_add,
    OpenPartialHomeomorph.chartHomogeneousSymbol_coefficient, chartCotangentSymbol_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    HomogeneousSymbol.coefficient_add, add_apply]
  ring

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] in
/-- **Chart readings are homogeneous in the symbol.** The reading
`θ(y) χ(x) ψ(x) ℓ(t'ₓ (s(x, ξ) (t⁻¹ₓ v)))`, `x = e⁻¹ y`, of `c • s` as a homogeneous symbol on
`ℝⁿ` is `c` times the reading of `s`. -/
theorem _root_.OpenPartialHomeomorph.chartHomogeneousSymbol_smul
    (c : ℂ) (s : sectionHomogeneousCotangentSymbols n V E W F m) :
    e.chartHomogeneousSymbol he θ
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (c • s).property t ψ hψ v t' χ hχ ℓ) =
      c • e.chartHomogeneousSymbol he θ
        (mem_sectionHomogeneousCotangentSymbols_iff.1 s.property t ψ hψ v t' χ hχ ℓ) := by
  ext1
  funext ⟨z, η⟩
  refine ContinuousLinearMap.ext_ring ?_
  simp only [Complex.ofReal_mul, SetLike.val_smul, Pi.smul_apply, LinearMap.smul_apply, map_smul,
    Trivialization.continuousLinearMapAt_apply, smul_eq_mul,
    OpenPartialHomeomorph.chartHomogeneousSymbol_coefficient, chartCotangentSymbol_apply,
    smul_apply, ContinuousLinearMap.id_apply, mul_one, HomogeneousSymbol.coefficient_smul]
  ring

variable (n V E W F m) in
/-- The **scalar reading** `χ(x) ψ(x) ℓ(t'ₓ (s(x, ξ) (t⁻¹ₓ v)))` of a smooth homogeneous
`Hom(E, F)`-valued symbol `s` of degree `m`, as a linear map to the smooth homogeneous scalar
symbols. The readings define the class `TauCeti.sectionHomogeneousCotangentSymbols`. -/
def sectionSymbolReading :
    sectionHomogeneousCotangentSymbols n V E W F m →ₗ[ℂ] homogeneousCotangentSymbols n M m where
  toFun s := ⟨_, mem_sectionHomogeneousCotangentSymbols_iff.1 s.property t ψ hψ v t' χ hχ ℓ⟩
  map_add' s s' := Subtype.ext <| funext₂ fun x ξ ↦ by simp [mul_add]
  map_smul' z s := Subtype.ext <| funext₂ fun x ξ ↦ by simp [mul_left_comm]

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] in
/-- The reading of `s` is the function `(x, ξ) ↦ χ(x) ψ(x) ℓ(t'ₓ (s(x, ξ) (t⁻¹ₓ v)))`. -/
theorem coe_sectionSymbolReading_apply (s : sectionHomogeneousCotangentSymbols n V E W F m) :
    (sectionSymbolReading n V E W F m t ψ hψ v t' χ hχ ℓ s :
        (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ) =
      fun x ξ ↦ ((χ x * ψ x : ℝ) : ℂ) *
        ℓ (t'.continuousLinearMapAt ℂ x (s.val x ξ (t.symm x v))) :=
  (rfl)

omit [NormedSpace ℂ V] [VectorBundle ℂ V E] in
/-- The reading of `s` in a chart and a pair of trivializations as a homogeneous symbol on `ℝⁿ` is
the chart reading of its scalar reading. -/
@[simp]
theorem _root_.OpenPartialHomeomorph.chartHomogeneousSymbol_sectionSymbolReading
    (s : sectionHomogeneousCotangentSymbols n V E W F m) :
    e.chartHomogeneousSymbol he θ (sectionSymbolReading n V E W F m t ψ hψ v t' χ hχ ℓ s).property =
      e.chartHomogeneousSymbol he θ
        (mem_sectionHomogeneousCotangentSymbols_iff.1 s.property t ψ hψ v t' χ hχ ℓ) :=
  (rfl)

end Reading

/-! ### The inverse of a bijective symbol -/

section Inverse

variable {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}

/-- The fibrewise inverse `s(x, ξ)⁻¹ : F_x → E_x` of a family of linear maps
`s(x, ξ) : E_x → F_x`, at the nonzero covectors where it is bijective, and `0` elsewhere. -/
def sectionSymbolInverse
    (s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) : F x →ₗ[ℂ] E x :=
  open Classical in
  if h : ξ ≠ 0 ∧ Function.Bijective (s x ξ) then
    (LinearEquiv.ofBijective _ h.2).symm.toLinearMap
  else 0

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] in
/-- The fibrewise inverse of `s` at the zero covector is `0`. -/
@[simp]
theorem sectionSymbolInverse_zero_covector (x : M) : sectionSymbolInverse s x 0 = 0 := by
  simp [sectionSymbolInverse]

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] in
/-- At a covector where `s(x, ξ)` is not bijective, the fibrewise inverse of `s` is `0`. -/
@[simp]
theorem sectionSymbolInverse_of_not_bijective {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (h : ¬ Function.Bijective (s x ξ)) :
    sectionSymbolInverse s x ξ = 0 := by
  simp [sectionSymbolInverse, h]

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] in
/-- At a nonzero covector where `s(x, ξ)` is bijective, its fibrewise inverse is a right inverse. -/
@[simp]
theorem apply_sectionSymbolInverse_apply {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : Function.Bijective (s x ξ)) (y : F x) : s x ξ (sectionSymbolInverse s x ξ y) = y := by
  simp only [sectionSymbolInverse, hξ, h, ne_eq, not_false_eq_true, and_self, ↓reduceDIte,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_ofBijective_symm_apply]

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] in
/-- At a nonzero covector where `s(x, ξ)` is bijective, its fibrewise inverse is a left inverse. -/
@[simp]
theorem sectionSymbolInverse_apply_apply {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : Function.Bijective (s x ξ)) (u : E x) : sectionSymbolInverse s x ξ (s x ξ u) = u := by
  simp only [sectionSymbolInverse, hξ, h, ne_eq, not_false_eq_true, and_self, ↓reduceDIte,
    LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_symm_apply_apply]

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] in
/-- At a nonzero covector where `s(x, ξ)` is bijective, its fibrewise inverse composed with
`s(x, ξ)` is the identity of `E_x`. -/
@[simp]
theorem sectionSymbolInverse_comp_self {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : Function.Bijective (s x ξ)) : sectionSymbolInverse s x ξ ∘ₗ s x ξ = LinearMap.id :=
  LinearMap.ext (sectionSymbolInverse_apply_apply hξ h)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] in
/-- At a nonzero covector where `s(x, ξ)` is bijective, `s(x, ξ)` composed with its fibrewise
inverse is the identity of `F_x`. -/
@[simp]
theorem self_comp_sectionSymbolInverse {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (h : Function.Bijective (s x ξ)) : s x ξ ∘ₗ sectionSymbolInverse s x ξ = LinearMap.id :=
  LinearMap.ext (apply_sectionSymbolInverse_apply hξ h)

omit [∀ x, TopologicalSpace (E x)] [∀ x, TopologicalSpace (F x)] in
/-- Where `s` is positively homogeneous of degree `m` at `ξ`, its fibrewise inverse is positively
homogeneous of degree `-m` at `ξ`. -/
theorem sectionSymbolInverse_smul_covector {x : M}
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hsc : s x (c • ξ) = ((c ^ m : ℝ) : ℂ) • s x ξ) :
    sectionSymbolInverse s x (c • ξ) = (((c ^ m : ℝ) : ℂ))⁻¹ • sectionSymbolInverse s x ξ := by
  have hcm : ((c ^ m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hc m).ne'
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hcξ : c • ξ ≠ 0 := smul_ne_zero hc.ne' hξ
  by_cases h : Function.Bijective (s x ξ)
  · have h' : Function.Bijective (s x (c • ξ)) := by
      rw [hsc, LinearMap.coe_smul]
      exact (MulAction.bijective (Units.mk0 _ hcm)).comp h
    refine LinearMap.ext fun y ↦ h'.1 ?_
    rw [apply_sectionSymbolInverse_apply hcξ h', LinearMap.smul_apply, map_smul, hsc,
      LinearMap.smul_apply, apply_sectionSymbolInverse_apply hξ h, smul_smul, inv_mul_cancel₀ hcm,
      one_smul]
  · have h' : ¬ Function.Bijective (s x (c • ξ)) := by
      rw [hsc, LinearMap.coe_smul]
      exact fun h' ↦ h ((MulAction.bijective (Units.mk0 _ hcm)).of_comp_iff' _ |>.1 h')
    rw [sectionSymbolInverse_of_not_bijective h, sectionSymbolInverse_of_not_bijective h',
      smul_zero]

variable [FiniteDimensional ℂ W]

/-! ### Pointwise homogeneity and frame matrices -/

/-- **Pointwise homogeneity.** At a point `x` where cutoffs `ψ` and `χ`, supported in the base sets
of trivializations `t` of `E` and `t'` of `F`, do not vanish, a smooth homogeneous symbol `s` of
degree `m` satisfies `s(x, c ξ) = c ^ m s(x, ξ)` for `c > 0`: its readings in `t` and `t'` are. -/
private theorem apply_smul_covector_of_mul_ne_zero
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
    {ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hψ : tsupport ψ ⊆ t.baseSet)
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet) {x : M}
    (hx : χ x * ψ x ≠ 0) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) {c : ℝ}
    (hc : 0 < c) :
    s x (c • ξ) = ((c ^ m : ℝ) : ℂ) • s x ξ := by
  have hxψ : x ∈ t.baseSet := hψ (subset_tsupport _ (right_ne_zero_of_mul hx))
  have hxχ : x ∈ t'.baseSet := hχ (subset_tsupport _ (left_ne_zero_of_mul hx))
  have hx' : ((χ x * ψ x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  refine t.linearMap_ext ℂ t' hxψ hxχ fun v ↦ (finBasis ℂ W).ext_elem fun j ↦ ?_
  have h := (mem_homogeneousCotangentSymbols_iff.1 (hs t ψ hψ v t' χ hχ
    ((finBasis ℂ W).coord j).toContinuousLinearMap)).2.1 x ξ c hc
  simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] at h
  rw [LinearMap.smul_apply, map_smul, map_smul, smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ hx' (by rw [h]; ring)

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- **Homogeneity of a smooth homogeneous symbol.** A smooth homogeneous symbol `s` of degree `m`
satisfies `s(x, c ξ) = c ^ m s(x, ξ)` at every point `x` and for every `c > 0`: its readings
through a cutoff equal to `1` at `x` and supported in the base sets of the preferred
trivializations at `x` are positively homogeneous. -/
theorem apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    s x (c • ξ) = ((c ^ m : ℝ) : ℂ) • s x ξ := by
  obtain ⟨φ, hφU, hφ1⟩ :=
    ContMDiffMap.exists_tsupport_subset_baseSet_trivializationAt_eventually_eq_one
      (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) V E W F x
  exact apply_smul_covector_of_mul_ne_zero hs (hφU.trans inter_subset_left)
    (hφU.trans inter_subset_right) (by simp [hφ1.self_of_nhds]) ξ hc

omit [FiniteDimensional ℂ V] in
/-- **Smooth homogeneous symbols vanish at the zero covector.** A smooth homogeneous symbol `s`
satisfies `s(x, 0) = 0` at every point `x`. -/
theorem apply_zero_of_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m) (x : M) : s x 0 = 0 := by
  obtain ⟨φ, hφU, hφ1⟩ :=
    ContMDiffMap.exists_tsupport_subset_baseSet_trivializationAt_eventually_eq_one
      (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) V E W F x
  refine (trivializationAt V E x).linearMap_ext ℂ (trivializationAt W F x)
    (FiberBundle.mem_baseSet_trivializationAt' x) (FiberBundle.mem_baseSet_trivializationAt' x)
    fun v ↦ (finBasis ℂ W).ext_elem fun j ↦ ?_
  have h := (mem_homogeneousCotangentSymbols_iff.1 (mem_sectionHomogeneousCotangentSymbols_iff.1 hs
    _ φ (hφU.trans inter_subset_left) v _ φ (hφU.trans inter_subset_right)
    ((finBasis ℂ W).coord j).toContinuousLinearMap)).1 x
  simpa [hφ1.self_of_nhds] using h

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The matrix of a symbol in a pair of frames.** Let `s` be a smooth homogeneous symbol. In a
chart `e` of the maximal atlas, let `φ` be a smooth function supported in the common base set of
trivializations `t'` of `E` and `t` of `F`. There is a smooth family `A(y, η) : V → W` over
`e.target × {η ≠ 0}` which, wherever `φ(x) = 1` with `x = e⁻¹ y` and `ξ = ⟪η, ·⟫ ∘ de_x`, reads
`s(x, ξ)` in these frames: `A(y, η) v = tₓ (s(x, ξ) (t'ₓ⁻¹ v))`.

Its entries are the readings of `s` through `φ`, which are smooth since `s` is a smooth homogeneous
symbol. -/
theorem exists_contDiffOn_frameMatrix
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t' : Trivialization V (π V E)} [MemTrivializationAtlas t']
    {t : Trivialization W (π W F)} [MemTrivializationAtlas t]
    {φ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hφU : tsupport φ ⊆ t'.baseSet ∩ t.baseSet) :
    ∃ A : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W,
      ContDiffOn ℝ ∞ A (e.target ×ˢ {η | η ≠ 0}) ∧
      ∀ q : CoordinateSpace n × CoordinateSpace n, φ (e.symm q.1) = 1 → ∀ v,
        A q v = t.continuousLinearMapAt ℂ (e.symm q.1) (s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))
          (t'.symm (e.symm q.1) v)) := by
  set b := finBasis ℂ V
  set c := finBasis ℂ W
  set G := fun (j : Fin (finrank ℂ W)) (k : Fin (finrank ℂ V))
      (q : CoordinateSpace n × CoordinateSpace n) ↦
    ((φ (e.symm q.1) * φ (e.symm q.1) : ℝ) : ℂ) * (c.coord j).toContinuousLinearMap
      (t.continuousLinearMapAt ℂ (e.symm q.1) (s (e.symm q.1)
        ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))
        (t'.symm (e.symm q.1) (b k))))
  refine ⟨fun q ↦ ∑ j, ∑ k, G j k q • (b.coord k).toContinuousLinearMap.smulRight (c j),
    ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun k _ ↦ ContDiffOn.smul (f := G j k)
      (((mem_homogeneousCotangentSymbols_iff.1 (mem_sectionHomogeneousCotangentSymbols_iff.1 hs
          t' φ (hφU.trans inter_subset_left) (b k) t φ (hφU.trans inter_subset_right)
          (c.coord j).toContinuousLinearMap)).2.2 e he).congr
        fun q _ ↦ by rw [chartCotangentSymbol_apply]) contDiffOn_const,
    fun q hφq v ↦ ?_⟩
  have hqU : e.symm q.1 ∈ t'.baseSet ∩ t.baseSet :=
    hφU (subset_tsupport _ (by simp [hφq]))
  -- Where `φ = 1`, the matrix entries are those of `s` read in the frames.
  rw [← t'.symmL_apply (R := ℂ) hqU.1]
  set L : V →ₗ[ℂ] W := (t.continuousLinearMapAt ℂ (e.symm q.1)).toLinearMap ∘ₗ
    s (e.symm q.1) ((innerSL ℝ q.2).comp
      (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))) ∘ₗ
    (t'.symmL ℂ (e.symm q.1)).toLinearMap
  have hL : ((∑ j, ∑ k, G j k q • (b.coord k).toContinuousLinearMap.smulRight (c j) :
      V →L[ℂ] W) : V →ₗ[ℂ] W) = L := b.ext fun k ↦ by
    simp [G, hφq, L, t'.symmL_apply hqU.1, Finsupp.single_apply, c.sum_repr]
  exact congr($hL v)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The matrix of a bijective symbol is invertible.** In the situation of
`TauCeti.exists_contDiffOn_frameMatrix`, if `s` is bijective at nonzero covectors, then wherever
`φ(x) = 1` the matrix `A(y, η)` is invertible and its inverse reads `s(x, ξ)⁻¹`. -/
private theorem exists_contDiffOn_inverse_frameMatrix
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hb : ∀ x ξ, ξ ≠ 0 → Function.Bijective (s x ξ))
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t' : Trivialization V (π V E)} [MemTrivializationAtlas t']
    {t : Trivialization W (π W F)} [MemTrivializationAtlas t]
    {φ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hφU : tsupport φ ⊆ t'.baseSet ∩ t.baseSet) :
    ∃ A : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W,
      ContDiffOn ℝ ∞ A (e.target ×ˢ {η | η ≠ 0}) ∧
      ∀ q ∈ e.target ×ˢ {η | η ≠ 0}, φ (e.symm q.1) = 1 → (A q).IsInvertible ∧ ∀ w,
        (A q).inverse w = t'.continuousLinearMapAt ℂ (e.symm q.1)
          (sectionSymbolInverse s (e.symm q.1) ((innerSL ℝ q.2).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))) (t.symm (e.symm q.1) w)) := by
  obtain ⟨A, hA, hAs⟩ := exists_contDiffOn_frameMatrix hs he hφU
  refine ⟨A, hA, fun q hq hφq ↦ ?_⟩
  have hqU : e.symm q.1 ∈ t'.baseSet ∩ t.baseSet :=
    hφU (subset_tsupport _ (by simp [hφq]))
  have hξ := (innerSL_comp_mvfderiv_eq_zero_iff
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) (e.map_target hq.1)).not.2 hq.2
  have hbq := hb _ _ hξ
  exact ⟨t'.isInvertible_of_bijective_conj hqU.1 hqU.2 hbq (hAs q hφq),
    t'.inverse_apply_of_bijective_conj hqU.1 hqU.2 hbq (apply_sectionSymbolInverse_apply hξ hbq)
      (hAs q hφq)⟩

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Smoothness of a weighted reading from a local model.** In a chart `e` of the maximal atlas,
let `p` be a point of `e.target × {η ≠ 0}` and `φ` a function equal to `1` near `e⁻¹ p.1`. If a
function `f`, smooth at `p`, agrees with `R` at the points `(y, η)` of `e.target × {η ≠ 0}` with
`φ(e⁻¹ y) = 1`, then `(y, η) ↦ g(e⁻¹ y) ℓ(R(y, η))` is smooth at `p` for every smooth real `g` on
`M` and every functional `ℓ`. -/
private theorem contDiffWithinAt_ofReal_mul_of_eqOn_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {p : CoordinateSpace n × CoordinateSpace n} (hp : p ∈ e.target ×ˢ {η | η ≠ 0})
    {φ : M → ℝ} (hφ1 : ∀ᶠ x in 𝓝 (e.symm p.1), φ x = 1)
    {f R : CoordinateSpace n × CoordinateSpace n → X}
    (hf : ContDiffWithinAt ℝ ∞ f (e.target ×ˢ {η | η ≠ 0}) p)
    (hfR : ∀ q ∈ e.target ×ˢ {η | η ≠ 0}, φ (e.symm q.1) = 1 → f q = R q)
    {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ g) (ℓ : X →L[ℂ] ℂ) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (g (e.symm q.1) : ℂ) * ℓ (R q)) (e.target ×ˢ {η | η ≠ 0}) p := by
  have hev : ∀ᶠ q in 𝓝 p, φ (e.symm q.1) = 1 :=
    Filter.Tendsto.eventually ((e.continuousAt_symm hp.1).comp continuousAt_fst) hφ1
  have hge : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp_contDiffWithinAt p
      ((hge.comp contDiffOn_fst mapsTo_fst_prod) p hp)).mul
    ((ℓ.restrictScalars ℝ).contDiff.contDiffAt.comp_contDiffWithinAt p hf))
    |>.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hev]
    with q hq hqφ
  simp [hfR q hq hqφ]

/-- **Smoothness of the inverse reading at a point of the support.** Let `s` be a smooth
homogeneous symbol that is bijective at nonzero covectors. In a chart `e` of the maximal atlas, let
`g` be a smooth function supported in the common base set of trivializations `t'` of `E` and `t`
of `F`. The reading `(y, η) ↦ g(x) ℓ(t'ₓ (s(x, ξ)⁻¹ (tₓ⁻¹ w)))`, with `x = e⁻¹ y` and
`ξ = ⟪η, ·⟫ ∘ de_x`, is smooth near every point of `e.target × {η ≠ 0}` over the support of `g`:
near such a point it is read from the inverse of the matrix of `s`, and inversion is smooth on the
invertible maps `V → W`. -/
private theorem contDiffWithinAt_sectionSymbolInverse_reading
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hb : ∀ x ξ, ξ ≠ 0 → Function.Bijective (s x ξ))
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t' : Trivialization V (π V E)} [MemTrivializationAtlas t']
    {t : Trivialization W (π W F)} [MemTrivializationAtlas t]
    {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ g)
    (hgt : tsupport g ⊆ t'.baseSet ∩ t.baseSet) (w : W) (ℓ : V →L[ℂ] ℂ)
    {p : CoordinateSpace n × CoordinateSpace n} (hp : p ∈ e.target ×ˢ {η | η ≠ 0})
    (hpg : e.symm p.1 ∈ tsupport g) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (g (e.symm q.1) : ℂ) * ℓ (t'.continuousLinearMapAt ℂ (e.symm q.1)
        (sectionSymbolInverse s (e.symm q.1) ((innerSL ℝ q.2).comp
          (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))) (t.symm (e.symm q.1) w))))
      (e.target ×ˢ {η | η ≠ 0}) p := by
  -- A cutoff `φ` equal to `1` near `e⁻¹ p.1`, and the matrix `A` of `s` read through it.
  obtain ⟨φ, hφU, hφ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    ((t'.open_baseSet.inter t.open_baseSet).mem_nhds (hgt hpg))
  obtain ⟨A, hA, hAinv⟩ := exists_contDiffOn_inverse_frameMatrix hs hb he hφU
  -- So the reading agrees near `p` with `g(x) ℓ(A⁻¹ w)`, which is smooth at `p`.
  have hp1 : φ (e.symm p.1) = 1 := hφ1.self_of_nhds
  exact contDiffWithinAt_ofReal_mul_of_eqOn_eq_one he hp hφ1
    (((ContinuousLinearMap.apply ℂ V w).restrictScalars ℝ).contDiff.contDiffAt
      |>.comp_contDiffWithinAt p ((hA p hp).clm_inverse (hAinv p hp hp1).1))
    (fun q hq hqφ ↦ by simp [(hAinv q hq hqφ).2 w]) hg ℓ

/-- **The inverse of a bijective symbol is a smooth homogeneous symbol.** If a smooth positively
homogeneous symbol `s(x, ξ) : E_x → F_x` of degree `m` is bijective at every nonzero covector, its
fibrewise inverse `TauCeti.sectionSymbolInverse s` is a smooth positively homogeneous symbol of
degree `-m`. -/
theorem sectionSymbolInverse_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hb : ∀ x ξ, ξ ≠ 0 → Function.Bijective (s x ξ)) :
    sectionSymbolInverse s ∈ sectionHomogeneousCotangentSymbols n W F V E (-m) :=
  mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt
    (fun x ↦ sectionSymbolInverse_zero_covector x)
    (fun x ξ c hc ↦ by
      rw [sectionSymbolInverse_smul_covector ξ hc
          (apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs x ξ hc),
        Real.rpow_neg hc.le, Complex.ofReal_inv])
    fun _ _ _ _ _ hg hgt w ℓ _ he _ hp hpg ↦
      contDiffWithinAt_sectionSymbolInverse_reading hs hb he hg hgt w ℓ hp hpg

/-- **The inverse of a bijective symbol.** If a smooth positively homogeneous `Hom(E, F)`-valued
symbol `s` of degree `m` is bijective at every nonzero covector, its fibrewise inverses
`s(x, ξ)⁻¹ : F_x → E_x` form a smooth positively homogeneous `Hom(F, E)`-valued symbol of degree
`-m`: there is `s'` in `TauCeti.sectionHomogeneousCotangentSymbols n W F V E (-m)` with
`s'(x, ξ) ∘ s(x, ξ) = 1` and `s(x, ξ) ∘ s'(x, ξ) = 1` for every nonzero covector `ξ ∈ T*ₓM`. This
is the bundle counterpart of `TauCeti.inv_mem_homogeneousCotangentSymbols`. -/
theorem exists_mem_sectionHomogeneousCotangentSymbols_comp_eq_id
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hb : ∀ x ξ, ξ ≠ 0 → Function.Bijective (s x ξ)) :
    ∃ s' ∈ sectionHomogeneousCotangentSymbols n W F V E (-m), ∀ x ξ, ξ ≠ 0 →
      s' x ξ ∘ₗ s x ξ = LinearMap.id ∧ s x ξ ∘ₗ s' x ξ = LinearMap.id :=
  ⟨sectionSymbolInverse s, sectionSymbolInverse_mem_sectionHomogeneousCotangentSymbols hs hb,
    fun x ξ hξ ↦ ⟨sectionSymbolInverse_comp_self hξ (hb x ξ hξ),
      self_comp_sectionSymbolInverse hξ (hb x ξ hξ)⟩⟩

end Inverse

/-! ### Composition of smooth homogeneous symbols -/

section Composition

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℂ U G]
  {m' : ℝ}

/-- **Smoothness of the reading of a composite at a point of the support.** In a chart `e` of the
maximal atlas, let `g` be a smooth function supported in the common base set of trivializations
`t` of `E` and `t''` of `G`. Near a point of `e.target × {η ≠ 0}` over the support of `g`, the
reading of `s ∘ s'` is that of the product `A A'` of the frame matrices of `s` and `s'` through
the preferred trivialization of `F` there, which is smooth. -/
private theorem contDiffWithinAt_comp_reading
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → F x →ₗ[ℂ] G x}
    {s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n W F U G m)
    (hs' : s' ∈ sectionHomogeneousCotangentSymbols n V E W F m')
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
    {t'' : Trivialization U (π U G)} [MemTrivializationAtlas t'']
    {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ g)
    (hgt : tsupport g ⊆ t''.baseSet ∩ t.baseSet) (v : V) (ℓ : U →L[ℂ] ℂ)
    {p : CoordinateSpace n × CoordinateSpace n} (hp : p ∈ e.target ×ˢ {η | η ≠ 0})
    (hpg : e.symm p.1 ∈ tsupport g) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (g (e.symm q.1) : ℂ) * ℓ (t''.continuousLinearMapAt ℂ (e.symm q.1)
        (s (e.symm q.1) ((innerSL ℝ q.2).comp
          (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))
          (s' (e.symm q.1) ((innerSL ℝ q.2).comp
            (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))) (t.symm (e.symm q.1) v)))))
      (e.target ×ˢ {η | η ≠ 0}) p := by
  -- A cutoff `φ` equal to `1` near `e⁻¹ p.1`, supported in the base sets of `t`, of `t''` and of
  -- the preferred trivialization `t₀` of `F` there, and the frame matrices read through it.
  set t₀ := trivializationAt W F (e.symm p.1)
  obtain ⟨φ, hφU, hφ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (((t.open_baseSet.inter t₀.open_baseSet).inter
      t''.open_baseSet).mem_nhds ⟨⟨(hgt hpg).2, FiberBundle.mem_baseSet_trivializationAt' _⟩,
        (hgt hpg).1⟩)
  obtain ⟨A', hA', hA's⟩ := exists_contDiffOn_frameMatrix hs' he (t' := t) (t := t₀)
    (hφU.trans inter_subset_left)
  obtain ⟨A, hA, hAs⟩ := exists_contDiffOn_frameMatrix hs he (t' := t₀) (t := t'')
    (hφU.trans fun x hx ↦ ⟨hx.1.2, hx.2⟩)
  -- Where `φ = 1`, the reading of `s ∘ s'` is `g(x) ℓ(A (A' v))`, which is smooth.
  refine contDiffWithinAt_ofReal_mul_of_eqOn_eq_one he hp hφ1
    (((ContinuousLinearMap.restrictScalarsL ℂ W U ℝ ℝ).contDiff.contDiffAt.comp_contDiffWithinAt p
      (hA p hp)).clm_apply
      (((ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).contDiff.contDiffAt.comp_contDiffWithinAt
        p (hA' p hp)).clm_apply (contDiffWithinAt_const (c := v)))) (fun q _ hqφ ↦ ?_) hg ℓ
  have hq₀ : e.symm q.1 ∈ t₀.baseSet := (hφU (subset_tsupport _ (by simp [hqφ]))).1.2
  simp [hAs q hqφ, hA's q hqφ, hq₀]

/-- **Composition of smooth homogeneous symbols.** If `s'` is a smooth positively homogeneous
`Hom(E, F)`-valued symbol of degree `m'` and `s` a smooth positively homogeneous `Hom(F, G)`-valued
symbol of degree `m`, their fibrewise composite `(x, ξ) ↦ s(x, ξ) ∘ s'(x, ξ)` is a smooth positively
homogeneous `Hom(E, G)`-valued symbol of degree `m + m'`. -/
theorem comp_mem_sectionHomogeneousCotangentSymbols
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → F x →ₗ[ℂ] G x}
    {s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n W F U G m)
    (hs' : s' ∈ sectionHomogeneousCotangentSymbols n V E W F m') :
    (fun x ξ ↦ s x ξ ∘ₗ s' x ξ) ∈ sectionHomogeneousCotangentSymbols n V E U G (m + m') :=
  mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt
    (fun x ↦ by simp [apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs x])
    -- Both factors scale by a power of `c`, and the powers multiply: `c ^ m c ^ m' = c ^ (m + m')`.
    (fun x ξ c hc ↦ by
      simp only [apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs x ξ hc,
        apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs' x ξ hc,
        LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, Real.rpow_add hc,
        Complex.ofReal_mul, mul_comm])
    fun _ _ _ _ _ hg hgt v ℓ _ he _ hp hpg ↦
      contDiffWithinAt_comp_reading hs hs' he hg hgt v ℓ hp hpg

end Composition

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [FiniteDimensional ℂ V] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ W] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

omit [VectorBundle ℂ V E] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **Smooth homogeneous symbols from smooth frame matrices.** A family `s` of linear maps
`s(x, ξ) : E_x → F_x` that vanishes at the zero covector and satisfies `s(x, c ξ) = c ^ m s(x, ξ)`
for `c > 0` is a smooth positively homogeneous `Hom(E, F)`-valued symbol of degree `m` once, near
every point `x₀` and in every chart `e` of the maximal atlas, its matrix in the preferred
trivializations of `E` and `F` at `x₀` is smooth: there is a smooth family `C(y, η) : V → W` over
the points of `e.target × {η ≠ 0}` lying over a neighbourhood `U` of `x₀` with
`C(y, η) v = t'ₓ (s(x, ξ) (tₓ⁻¹ v))`, where `x = e⁻¹ y` and `ξ = ⟪η, ·⟫ ∘ de_x`. The readings of
`s` in any other trivializations differ from this matrix by the smooth transition maps. -/
theorem mem_sectionHomogeneousCotangentSymbols_of_contDiffOn_frameMatrix
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (h0 : ∀ x, s x 0 = 0)
    (hhom : ∀ x ξ (c : ℝ), 0 < c → s x (c • ξ) = ((c ^ m : ℝ) : ℂ) • s x ξ)
    (hframe : ∀ (x₀ : M) {e : OpenPartialHomeomorph M (CoordinateSpace n)},
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
      ∃ U ∈ 𝓝 x₀, ∃ C : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W,
        ContDiffOn ℝ ∞ C ((e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}) ∧
        ∀ q ∈ (e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}, ∀ v,
          C q v = (trivializationAt W F x₀).continuousLinearMapAt ℂ (e.symm q.1)
            (s (e.symm q.1) ((innerSL ℝ q.2).comp
              (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))
              ((trivializationAt V E x₀).symm (e.symm q.1) v))) :
    s ∈ sectionHomogeneousCotangentSymbols n V E W F m := by
  refine mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt h0 hhom
    fun t _ t' _ g hg hgt v ℓ e he p hp hpg ↦ ?_
  obtain ⟨U, hU, C, hC, hCs⟩ := hframe (e.symm p.1) he
  set x₀ := e.symm p.1
  set t₀ := trivializationAt V E x₀
  set t₀' := trivializationAt W F x₀
  -- An open neighbourhood `O'` of `x₀` inside `U` and the base sets of the four trivializations.
  obtain ⟨O', hO'U, hO'o, hx₀O'⟩ := mem_nhds_iff.1 (Filter.inter_mem hU
    (((t'.open_baseSet.inter t.open_baseSet).inter
      (t₀.open_baseSet.inter t₀'.open_baseSet)).mem_nhds
      ⟨hgt hpg, FiberBundle.mem_baseSet_trivializationAt' _,
        FiberBundle.mem_baseSet_trivializationAt' _⟩))
  set O := (e.target ∩ e.symm ⁻¹' O') ×ˢ {η : CoordinateSpace n | η ≠ 0}
  have hOU : O ⊆ (e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0} :=
    prod_mono (inter_subset_inter_right _ (preimage_mono fun x hx ↦ (hO'U hx).1)) subset_rfl
  refine (ContDiffOn.contDiffAt ?_ (((e.isOpen_inter_preimage_symm hO'o).prod isOpen_ne).mem_nhds
    ⟨⟨hp.1, hx₀O'⟩, hp.2⟩)).contDiffWithinAt
  -- The transition maps between trivializations are smooth over `O'`.
  have hsymm := (contMDiffOn_symm_of_mem_maximalAtlas he).mono
    (inter_subset_left : e.target ∩ e.symm ⁻¹' O' ⊆ e.target)
  have hccE : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (t.coordChangeL ℝ t₀ (e.symm q.1) : V →L[ℝ] V)) O :=
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_coordChangeL t t₀).comp hsymm
      fun y hy ↦ ⟨(hO'U hy.2).2.1.2, (hO'U hy.2).2.2.1⟩)).comp contDiffOn_fst fun q hq ↦ hq.1
  have hccF : ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (t₀'.coordChangeL ℝ t' (e.symm q.1) : W →L[ℝ] W)) O :=
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_coordChangeL t₀' t').comp hsymm
      fun y hy ↦ ⟨(hO'U hy.2).2.2.2, (hO'U hy.2).2.1.1⟩)).comp contDiffOn_fst fun q hq ↦ hq.1
  have hge : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hin := hccE.clm_apply (contDiffOn_const (c := v))
  have hmid := ((ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).contDiff.comp_contDiffOn
    (hC.mono hOU)).clm_apply hin
  have hout := hccF.clm_apply hmid
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hge.comp contDiffOn_fst fun q (hq : q ∈ O) ↦ hq.1.1)).mul
    ((ℓ.restrictScalars ℝ).contDiff.comp_contDiffOn hout)).congr fun q hq ↦ ?_
  -- On `O`, the reading is the matrix `C` between transition maps.
  obtain ⟨⟨hxt', hxt⟩, hxt₀, hxt₀'⟩ := (hO'U hq.1.2).2
  simp only [Function.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrict_scalarsL',
    ContinuousLinearEquiv.coe_coe, hCs q (hOU hq)]
  rw [t.coordChangeL_apply t₀ ⟨hxt, hxt₀⟩, t₀'.coordChangeL_apply t' ⟨hxt₀', hxt'⟩,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) t₀' hxt₀',
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) t' hxt']
  simp only [t₀.symm_apply_apply_mk hxt₀, t₀'.symm_apply_apply_mk hxt₀']

/-- **Principal symbols are smooth homogeneous symbols.** The principal symbol of order `m` of an
operator `P : Γ(E) → Γ(F)` is a smooth positively homogeneous `Hom(E, F)`-valued symbol of degree
`m`: its readings in frames are the principal symbols of the matrix entries of `P`. -/
theorem sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols :
    sectionClassicalPrincipalSymbol m P ∈ sectionHomogeneousCotangentSymbols n V E W F m := by
  by_cases hP : P ∈ sectionClassicalPseudodifferentialOperators m
  · intro t _ ψ hψ v t' _ χ hχ ℓ
    convert classicalPrincipalSymbol_mem_homogeneousCotangentSymbols
      (P := sectionEntry t ψ hψ v t' χ hχ ℓ P) using 1
    ext x ξ
    exact (classicalPrincipalSymbol_sectionEntry hP t ψ hψ v t' χ hχ ℓ x ξ).symm
  · have h0 : sectionClassicalPrincipalSymbol m P = 0 :=
      funext fun x ↦ funext fun ξ ↦ sectionClassicalPrincipalSymbol_of_notMem hP x ξ
    rw [h0]
    exact zero_mem _

omit [FiniteDimensional ℂ W] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **Scalar symbols act on every bundle.** If `a` is a smooth positively homogeneous function of
degree `m` on the cotangent bundle, then `(x, ξ) ↦ a(x, ξ) • 1_{E_x}` is a smooth positively
homogeneous `Hom(E, E)`-valued symbol of degree `m`: it is `a` times the principal symbol of the
identity, which is `1` at nonzero covectors, while `a` vanishes at the zero covector. -/
theorem smul_id_mem_sectionHomogeneousCotangentSymbols
    {a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (ha : a ∈ homogeneousCotangentSymbols n M m) :
    (fun x ξ ↦ a x ξ • (LinearMap.id : E x →ₗ[ℂ] E x)) ∈
      sectionHomogeneousCotangentSymbols n V E V E m := by
  have h := smul_mem_sectionHomogeneousCotangentSymbols ha
    (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (m := 0)
      (P := (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)))
  rw [add_zero] at h
  convert h using 1
  ext x ξ : 2
  by_cases hξ : ξ = 0
  · simp [hξ, (mem_homogeneousCotangentSymbols_iff.1 ha).1 x]
  · rw [sectionClassicalPrincipalSymbol_id x hξ]

/-! ### The principal symbol map -/

variable (n V E W F m) in
/-- **The principal symbol map** `σ_m` from the classical pseudodifferential operators of order
`m` from `Γ(E)` to `Γ(F)` to the smooth positively homogeneous `Hom(E, F)`-valued symbols of
degree `m`. Its kernel is the operators of order `m - 1`
(`TauCeti.ker_sectionClassicalPrincipalSymbolLinearMap`). -/
def sectionClassicalPrincipalSymbolLinearMap :
    sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F) m
      →ₗ[ℂ] sectionHomogeneousCotangentSymbols n V E W F m where
  toFun P := ⟨sectionClassicalPrincipalSymbol (V := V) (W := W) m P,
    sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols⟩
  map_add' P Q := Subtype.ext <| funext fun x ↦ funext fun ξ ↦
    sectionClassicalPrincipalSymbol_add P.property Q.property x ξ
  map_smul' c _ := Subtype.ext <| funext fun x ↦ funext fun ξ ↦
    sectionClassicalPrincipalSymbol_smul c x ξ

@[simp]
theorem coe_sectionClassicalPrincipalSymbolLinearMap_apply
    (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
      m) :
    (sectionClassicalPrincipalSymbolLinearMap n V E W F m P :
      (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) =
      sectionClassicalPrincipalSymbol (V := V) (W := W) m P :=
  (rfl)

variable (n V E W F m) in
/-- **The kernel of the principal symbol map** is the classical pseudodifferential operators of
order `m - 1`. -/
theorem ker_sectionClassicalPrincipalSymbolLinearMap :
    LinearMap.ker (sectionClassicalPrincipalSymbolLinearMap n V E W F m) =
      (sectionClassicalPseudodifferentialOperators (m - 1)).comap
        (sectionClassicalPseudodifferentialOperators m).subtype := by
  ext P
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    ← sectionClassicalPrincipalSymbol_eq_zero_iff P.property, ← Submodule.coe_eq_zero,
    coe_sectionClassicalPrincipalSymbolLinearMap_apply]
  simp only [funext_iff, Pi.zero_apply]

/-! ### Scalar operators tensored with cut-off frames -/

/-- **The principal symbol of a scalar operator tensored with cut-off frames.** Let `A` be a
classical pseudodifferential operator of order `m` on the complex-valued smooth functions on `M`,
`ρ ℓ(t s)` a cut-off frame coefficient of the sections `s` of `E` and `σ` a smooth section of `F`.
The principal symbol of `s ↦ A (ρ ℓ(t s)) σ` at `ξ ∈ T*ₓM` is the rank-one map
`u ↦ σ_m(A)(x, ξ) ρ(x) ℓ(tₓ u) σ(x)`. -/
theorem sectionClassicalPrincipalSymbol_toSpanSingleton_comp_comp_cutoffFrameCoeff
    {A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ classicalPseudodifferentialOperators m)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E x) :
    sectionClassicalPrincipalSymbol m
        ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A ∘ₗ t.cutoffFrameCoeff ρ hρ ℓ)
        x ξ u =
      (classicalPrincipalSymbol m A x ξ * ((ρ x : ℂ) * ℓ (t.continuousLinearMapAt ℂ x u))) •
        σ x := by
  have hP :=
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
      hA t ρ hρ ℓ σ
  -- Read the principal symbol in the preferred frames at `x`, through cutoffs equal to `1` at `x`.
  set t₀ := trivializationAt V E x
  set t₀' := trivializationAt W F x
  obtain ⟨ψ₀, hψ₀, hψ₁, -, hψ, -⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, CoordinateSpace n)
      t₀.open_baseSet (singleton_subset_iff.2 (FiberBundle.mem_baseSet_trivializationAt V E x))
  obtain ⟨χ₀, hχ₀, hχ₁, -, hχ, -⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, CoordinateSpace n)
      t₀'.open_baseSet (singleton_subset_iff.2 (FiberBundle.mem_baseSet_trivializationAt W F x))
  set ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨ψ₀, hψ₀⟩
  set χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨χ₀, hχ₀⟩
  have hψx : ψ x = 1 := hψ₁.self_of_nhdsSet x rfl
  have hχx : χ x = 1 := hχ₁.self_of_nhdsSet x rfl
  -- The candidate rank-one map.
  set B : E x →ₗ[ℂ] F x := LinearMap.toSpanSingleton ℂ (F x) (σ x) ∘ₗ
    ((classicalPrincipalSymbol m A x ξ * ρ x) • (ℓ ∘L t.continuousLinearMapAt ℂ x).toLinearMap)
  suffices h : sectionClassicalPrincipalSymbol m
      ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A ∘ₗ t.cutoffFrameCoeff ρ hρ ℓ)
      x ξ = B by
    rw [h]
    simp [B, mul_assoc]
  refine (sectionClassicalPrincipalSymbol_eq_iff hP t₀ ψ hψ t₀' χ hχ (by simp [hψx])
    (by simp [hχx]) ξ B).2 fun v ℓ' ↦ ?_
  -- The matrix entry is `A` multiplied on both sides by smooth functions.
  rw [sectionEntry_toSpanSingleton_comp_comp_cutoffFrameCoeff, classicalPrincipalSymbol_mulLeft_comp
      (comp_mulLeft_mem_classicalPseudodifferentialOperators hA _),
    classicalPrincipalSymbol_comp_mulLeft hA]
  simp only [B, Bundle.Trivialization.cutoffFrameCoeff_apply,
    Bundle.Trivialization.cutoffFrameSection_apply, hψx, hχx, one_smul, mul_one,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, LinearMap.toSpanSingleton_apply,
    map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_one, one_mul]
  ring

/-! ### Quantization of principal symbols -/

/-- **The principal symbol of scalar quantizations tensored with frames over a common base set.**
Let `t` and `t'` be trivializations of `E` and `F` in their atlases, `θ` a real smooth function
supported in both base sets and `ρ` a real smooth function with `θ = 1` on the support of `ρ`. If
scalar classical pseudodifferential operators `Aⱼₖ` of order `m` have principal symbols the
readings `ρ(x) θ(x) cⱼ*(t'ₓ (s(x, ξ) (t⁻¹ₓ bₖ)))` of a family `s(x, ξ) : E_x → F_x` of linear maps,
for the bases `(bₖ)` of `V` and `(cⱼ)` of `W`, then the operator
`u ↦ ∑ⱼ ∑ₖ Aⱼₖ (θ bₖ*(t u)) θ t'⁻¹ cⱼ` has principal symbol `ρ s`. -/
theorem sectionClassicalPrincipalSymbol_sum_sum_toSpanSingleton_comp_comp_cutoffFrameCoeff
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (ρ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hθE : tsupport θ ⊆ t.baseSet) (hθF : tsupport θ ⊆ t'.baseSet)
    (hθρ : ∀ x ∈ tsupport ρ, θ x = 1)
    {A : Fin (finrank ℂ W) → Fin (finrank ℂ V) →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ j k, A j k ∈ classicalPseudodifferentialOperators m)
    (hAs : ∀ j k, classicalPrincipalSymbol m (A j k) = fun x ξ ↦ ((ρ x * θ x : ℝ) : ℂ) *
      ((finBasis ℂ W).coord j).toContinuousLinearMap
        (t'.continuousLinearMapAt ℂ x (s x ξ (t.symm x (finBasis ℂ V k)))))
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (∑ j, ∑ k,
        (LinearMap.toSpanSingleton _ _
          (t'.cutoffFrameSection θ hθF (finBasis ℂ W j))).restrictScalars ℂ ∘ₗ
          A j k ∘ₗ t.cutoffFrameCoeff θ hθE ((finBasis ℂ V).coord k).toContinuousLinearMap) x ξ =
      (ρ x : ℂ) • s x ξ := by
  set Q := fun (j : Fin (finrank ℂ W)) (k : Fin (finrank ℂ V)) ↦
    (LinearMap.toSpanSingleton _ _ (t'.cutoffFrameSection θ hθF (finBasis ℂ W j))).restrictScalars
      ℂ ∘ₗ A j k ∘ₗ t.cutoffFrameCoeff θ hθE ((finBasis ℂ V).coord k).toContinuousLinearMap
  have hQ (j : Fin (finrank ℂ W)) (k : Fin (finrank ℂ V)) :
      Q j k ∈ sectionClassicalPseudodifferentialOperators m :=
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
      (hA j k) _ _ _ _ _
  have hQs (j : Fin (finrank ℂ W)) : ∑ k, Q j k ∈ sectionClassicalPseudodifferentialOperators m :=
    Submodule.sum_mem _ fun k _ ↦ hQ j k
  refine LinearMap.ext fun u ↦ ?_
  have hsum (j : Fin (finrank ℂ W)) :=
    sectionClassicalPrincipalSymbol_sum Finset.univ (fun k _ ↦ hQ j k) x ξ
  have hQ' (j : Fin (finrank ℂ W)) (k : Fin (finrank ℂ V)) :
      sectionClassicalPrincipalSymbol m (Q j k) x ξ u =
        (classicalPrincipalSymbol m (A j k) x ξ *
          ((θ x : ℂ) * (finBasis ℂ V).coord k (t.continuousLinearMapAt ℂ x u))) •
          t'.cutoffFrameSection θ hθF (finBasis ℂ W j) x :=
    sectionClassicalPrincipalSymbol_toSpanSingleton_comp_comp_cutoffFrameCoeff (hA j k) _ _ _ _ _
      x ξ u
  rw [sectionClassicalPrincipalSymbol_sum _ fun j _ ↦ hQs j, LinearMap.sum_apply]
  simp only [hsum, LinearMap.sum_apply, hQ', hAs, Bundle.Trivialization.cutoffFrameSection_apply,
    LinearMap.smul_apply]
  by_cases hx : ρ x = 0
  · simp [hx]
  -- At a point of the support of `ρ`, `θ = 1` and the matrix entries reassemble `s(x, ξ)`.
  have hθx : θ x = 1 := hθρ x (subset_tsupport _ hx)
  have hxθ : x ∈ tsupport θ := subset_tsupport _ (by simp [hθx])
  rw [hθx, ← t.sum_sum_coord_smul_symm t' (finBasis ℂ V) (finBasis ℂ W) (hθE hxθ) (hθF hxθ)
    (s x ξ) u, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_smul, smul_smul]
  congr 1
  simp only [LinearMap.coe_toContinuousLinearMap', Complex.ofReal_one, mul_one]
  ring

/-- **Quantization over a common base set.** Let `t` and `t'` be trivializations of `E` and `F` in
their atlases and `ρ` a real smooth function whose support is compact and contained in both base
sets. For a smooth positively homogeneous `Hom(E, F)`-valued
symbol `s` of degree `m`, the symbol `ρ s` is the principal symbol of the operator
`s ↦ ∑ⱼ ∑ₖ Aⱼₖ (θ bₖ*(t s)) θ t'⁻¹ cⱼ` built from scalar operators `Aⱼₖ` quantizing the readings
`ρ(x) cⱼ*(t'ₓ (s(x, ξ) (t⁻¹ₓ bₖ)))` of `s`, for bases `(bₖ)` of `V` and `(cⱼ)` of `W` and a cutoff
`θ` equal to `1` near the support of `ρ` and supported in both base sets. -/
private theorem exists_mem_sectionClassicalPseudodifferentialOperators_eq_smul
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m) (t : Trivialization V (π V E))
    [MemTrivializationAtlas t] (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρc : IsCompact (tsupport ρ))
    (hρt : tsupport ρ ⊆ t.baseSet ∩ t'.baseSet) :
    ∃ P ∈ sectionClassicalPseudodifferentialOperators (V := V) (W := W) m,
      ∀ x ξ, sectionClassicalPrincipalSymbol m P x ξ = (ρ x : ℂ) • s x ξ := by
  obtain ⟨θ₀, hθ₀, hθ₁, -, hθt, -⟩ :=
    hρc.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, CoordinateSpace n)
      (t.open_baseSet.inter t'.open_baseSet) hρt
  set θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := ⟨θ₀, hθ₀⟩
  have hθE : tsupport θ ⊆ t.baseSet := hθt.trans inter_subset_left
  have hθF : tsupport θ ⊆ t'.baseSet := hθt.trans inter_subset_right
  -- The scalar readings `ρ θ cⱼ*(t' (s (t⁻¹ bₖ)))` of `s` are principal symbols of scalar
  -- operators `Aⱼₖ`.
  choose A hA hAs using fun (j : Fin (finrank ℂ W)) (k : Fin (finrank ℂ V)) ↦
    exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_eq
      (hs t θ hθE (finBasis ℂ V k) t' ρ (hρt.trans inter_subset_right)
        ((finBasis ℂ W).coord j).toContinuousLinearMap) hρc
      fun x hx ↦ funext fun ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨_, Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
        (hA j k) _ _ _ _ _,
    sectionClassicalPrincipalSymbol_sum_sum_toSpanSingleton_comp_comp_cutoffFrameCoeff t t' ρ θ
      hθE hθF (fun x hx ↦ hθ₁.self_of_nhdsSet x hx) hA hAs⟩

/-- **Quantization of principal symbols between bundles.** Every smooth positively homogeneous
`Hom(E, F)`-valued symbol `s` of degree `m` on the cotangent bundle of `M` that vanishes over the
complement of a compact set is the principal symbol of a classical pseudodifferential operator of
order `m` from `Γ(E)` to `Γ(F)`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m) {K : Set M} (hK : IsCompact K)
    (hsK : ∀ x ∉ K, s x = 0) :
    ∃ P ∈ sectionClassicalPseudodifferentialOperators (V := V) (W := W) m,
      sectionClassicalPrincipalSymbol m P = s := by
  -- A finite partition of unity `ρᵢ` on `K` subordinate to the common base sets of the
  -- trivializations of `E` and `F` at points `cᵢ`; each `ρᵢ s` is a principal symbol.
  obtain ⟨ι, _, f, hf⟩ := hK.exists_smoothBumpCovering_isSubordinate 𝓘(ℝ, CoordinateSpace n)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x _ ↦ Filter.inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  set ρ := f.toSmoothPartitionOfUnity
  choose P hP hPs using fun i ↦
    exists_mem_sectionClassicalPseudodifferentialOperators_eq_smul hs
      (trivializationAt V E (f.c i)) (trivializationAt W F (f.c i)) (ρ i)
      ((f i).hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_mono (f.support_toSmoothPartitionOfUnity_subset i)))
      (hf.toSmoothPartitionOfUnity i)
  refine ⟨∑ i, P i, Submodule.sum_mem _ fun i _ ↦ hP i, ?_⟩
  ext x ξ u
  rw [sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ hP i, LinearMap.sum_apply]
  simp only [hPs, LinearMap.smul_apply]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum]
  by_cases hxK : x ∈ K
  · rw [show ∑ i, ρ i x = 1 by simpa [← finsum_eq_sum_of_fintype] using ρ.sum_eq_one hxK,
      Complex.ofReal_one, one_smul]
  · simp [hsK x hxK]

section Patched

variable (Q₀ : homogeneousCotangentSymbols n M m →ₗ[ℂ]
    classicalPseudodifferentialOperators (n := n) (M := M) m)

/-- **Quantization of the symbols between bundles over a common base set.** For trivializations `t`
of `E` and `t'` of `F`, real smooth functions `ρ` and `θ` supported in their base sets and a linear
quantization `Q₀` of scalar principal symbols, the operator

`u ↦ ∑ⱼ ∑ₖ Q₀(sⱼₖ) (θ bₖ*(t u)) θ t'⁻¹ cⱼ`

built from the scalar readings `sⱼₖ(x, ξ) = ρ(x) θ(x) cⱼ*(t'ₓ (s(x, ξ) (t⁻¹ₓ bₖ)))` of a smooth
homogeneous `Hom(E, F)`-valued symbol `s`, for bases `(bₖ)` of `V` and `(cⱼ)` of `W`. It is linear
in `s`. -/
def frameSymbolQuantization (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (ρ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρF : tsupport ρ ⊆ t'.baseSet)
    (hθE : tsupport θ ⊆ t.baseSet) (hθF : tsupport θ ⊆ t'.baseSet) :
    sectionHomogeneousCotangentSymbols n V E W F m →ₗ[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m where
  toFun s := ⟨∑ j, ∑ k, (LinearMap.toSpanSingleton _ _
        (t'.cutoffFrameSection θ hθF (finBasis ℂ W j))).restrictScalars ℂ ∘ₗ
      (Q₀ (sectionSymbolReading n V E W F m t θ hθE (finBasis ℂ V k) t' ρ hρF
        ((finBasis ℂ W).coord j).toContinuousLinearMap s)).val ∘ₗ
      t.cutoffFrameCoeff θ hθE ((finBasis ℂ V).coord k).toContinuousLinearMap,
    Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
        (Q₀ _).property _ _ _ _ _⟩
  map_add' s s' := Subtype.ext <| by
    simp only [map_add, Submodule.coe_add, LinearMap.add_comp, LinearMap.comp_add,
      Finset.sum_add_distrib]
  map_smul' z s := Subtype.ext <| by
    simp only [map_smul, SetLike.val_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      Finset.smul_sum, RingHom.id_apply]

section Frame

variable (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
  (ρ θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρF : tsupport ρ ⊆ t'.baseSet)
  (hθE : tsupport θ ⊆ t.baseSet) (hθF : tsupport θ ⊆ t'.baseSet)
  (s : sectionHomogeneousCotangentSymbols n V E W F m)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The quantization over a common base set is a sum of scalar quantizations tensored with cut-off
frames. -/
theorem coe_frameSymbolQuantization_apply :
    (frameSymbolQuantization Q₀ t t' ρ θ hρF hθE hθF s).val =
      ∑ j, ∑ k, (LinearMap.toSpanSingleton _ _
          (t'.cutoffFrameSection θ hθF (finBasis ℂ W j))).restrictScalars ℂ ∘ₗ
        (Q₀ (sectionSymbolReading n V E W F m t θ hθE (finBasis ℂ V k) t' ρ hρF
          ((finBasis ℂ W).coord j).toContinuousLinearMap s)).val ∘ₗ
        t.cutoffFrameCoeff θ hθE ((finBasis ℂ V).coord k).toContinuousLinearMap :=
  (rfl)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The outputs of the quantization over a common base set are supported in the support of the
cutoff `θ`. -/
theorem tsupport_frameSymbolQuantization_apply_subset (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ((frameSymbolQuantization Q₀ t t' ρ θ hρF hθE hθF s).val u).tsupport ⊆ tsupport θ :=
  -- The outputs are combinations of the cut-off frames `θ t'⁻¹ cⱼ`, which vanish off `supp θ`.
  (ContMDiffSection.tsupport_subset_iff (isClosed_tsupport θ)).2 fun x hx ↦ by
    simp [coe_frameSymbolQuantization_apply, image_eq_zero_of_notMem_tsupport hx]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The quantization over a common base set kills the sections vanishing on the support of the
cutoff `θ`. -/
theorem frameSymbolQuantization_apply_eq_zero {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : ∀ y ∈ tsupport θ, u y = 0) :
    (frameSymbolQuantization Q₀ t t' ρ θ hρF hθE hθF s).val u = 0 := by
  -- The input is only read through the coefficients `θ bₖ*(t u)`.
  have h0 (k : Fin (finrank ℂ V)) :
      t.cutoffFrameCoeff θ hθE ((finBasis ℂ V).coord k).toContinuousLinearMap u = 0 := by
    ext x
    by_cases hx : θ x = 0
    · simp [hx]
    · simp [hu x (subset_tsupport _ hx)]
  simp [coe_frameSymbolQuantization_apply, h0]

/-- If `Q₀` inverts the scalar principal symbol map and `θ = 1` on the support of `ρ`, the
quantization of `s` over a common base set has principal symbol `ρ s`. -/
theorem sectionClassicalPrincipalSymbol_frameSymbolQuantization
    (hQ₀ : ∀ a, classicalPrincipalSymbolLinearMap n M m (Q₀ a) = a)
    (hθρ : ∀ x ∈ tsupport ρ, θ x = 1) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m (frameSymbolQuantization Q₀ t t' ρ θ hρF hθE hθF s).val x ξ =
      (ρ x : ℂ) • s.val x ξ := by
  rw [coe_frameSymbolQuantization_apply]
  refine sectionClassicalPrincipalSymbol_sum_sum_toSpanSingleton_comp_comp_cutoffFrameCoeff t t' ρ θ
    hθE hθF hθρ (fun _ _ ↦ (Q₀ _).property) (fun j k ↦ ?_) x ξ
  rw [← coe_classicalPrincipalSymbolLinearMap_apply, hQ₀, coe_sectionSymbolReading_apply]

end Frame

variable {ι : Type*} (T : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (T i)]
  (T' : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (T' i)]
  (ρ θ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρF : ∀ i, tsupport (ρ i) ⊆ (T' i).baseSet)
  (hθE : ∀ i, tsupport (θ i) ⊆ (T i).baseSet) (hθF : ∀ i, tsupport (θ i) ⊆ (T' i).baseSet)
  (hθc : ∀ i, HasCompactSupport (θ i)) (hθf : LocallyFinite fun i ↦ tsupport (θ i))

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
include hθf in
/-- The quantizations over the base sets of a locally finite family have locally finite sum. -/
private theorem locallyFinite_frameSymbolQuantization
    (s : sectionHomogeneousCotangentSymbols n V E W F m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    LocallyFinite fun i ↦ {x | (frameSymbolQuantization Q₀ (T i) (T' i) (ρ i) (θ i) (hρF i) (hθE i)
      (hθF i) s).val u x ≠ 0} :=
  hθf.subset fun _ _ hy ↦ tsupport_frameSymbolQuantization_apply_subset Q₀ _ _ _ _ _ _ _ s u
    (ContMDiffSection.mem_tsupport_of_ne_zero _ hy)

/-- The **patched quantization of principal symbols between bundles**
`Q(s) u = ∑ᵢ ∑ⱼ ∑ₖ Q₀(sᵢⱼₖ) (θᵢ bₖ*(tᵢ u)) θᵢ t'ᵢ⁻¹ cⱼ`, the locally finite sum of the quantizations
`TauCeti.frameSymbolQuantization` over the common base sets of trivializations `tᵢ` of `E` and `t'ᵢ`
of `F`, for a linear quantization `Q₀` of scalar principal symbols and cutoffs `θᵢ` with compact
supports forming a locally finite family. It is linear in `s`, and `Q(s)` is a properly supported
operator of order `m` also when `M` is not compact. -/
def patchedSectionSymbolQuantization :
    sectionHomogeneousCotangentSymbols n V E W F m →ₗ[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m where
  toFun s := ⟨ContMDiffSection.locallyFiniteSum
      (fun i ↦ (frameSymbolQuantization Q₀ (T i) (T' i) (ρ i) (θ i) (hρF i) (hθE i) (hθF i) s).val)
      (locallyFinite_frameSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθf s),
    locallyFiniteSum_mem_sectionClassicalPseudodifferentialOperators hθf
      (fun i ↦ (hθc i).isCompact) (fun _ ↦ Subtype.property _)
      (fun _ ↦ tsupport_frameSymbolQuantization_apply_subset Q₀ _ _ _ _ _ _ _ s)
      fun _ _ hu ↦ frameSymbolQuantization_apply_eq_zero Q₀ _ _ _ _ _ _ _ s fun y hy ↦
        hu.self_of_nhdsSet y hy⟩
  map_add' s s' := Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ by
    simp only [map_add, Submodule.coe_add, LinearMap.add_apply, ContMDiffSection.coe_add,
      Pi.add_apply, ContMDiffSection.locallyFiniteSum_apply]
    exact finsum_add_distrib
      ((locallyFinite_frameSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθf s u).point_finite x)
      ((locallyFinite_frameSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθf s' u).point_finite x)
  map_smul' z s := Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ by
    simp only [map_smul, SetLike.val_smul, LinearMap.smul_apply, RingHom.id_apply,
      ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply,
      ContMDiffSection.locallyFiniteSum_apply]
    exact (smul_finsum' z
      ((locallyFinite_frameSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθf s u).point_finite x)).symm

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The patched quantization is, pointwise, the locally finite sum of the quantizations over the
common base sets. -/
@[simp]
theorem patchedSectionSymbolQuantization_apply_apply
    (s : sectionHomogeneousCotangentSymbols n V E W F m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    (patchedSectionSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθc hθf s).val u x =
      ∑ᶠ i, (frameSymbolQuantization Q₀ (T i) (T' i) (ρ i) (θ i) (hρF i) (hθE i) (hθF i) s).val
        u x :=
  ContMDiffSection.locallyFiniteSum_apply
    (hP := locallyFinite_frameSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθf s) u x

/-- **The patched quantization between bundles inverts the principal symbol map**: if `Q₀` inverts
the scalar principal symbol map, `θᵢ = 1` on the support of `ρᵢ` and the functions `ρᵢ` add up to
`1`, then `σ_m(Q(s)) = s`. -/
theorem sectionClassicalPrincipalSymbolLinearMap_patchedSectionSymbolQuantization
    (hQ₀ : ∀ a, classicalPrincipalSymbolLinearMap n M m (Q₀ a) = a)
    (hθρ : ∀ i, ∀ x ∈ tsupport (ρ i), θ i x = 1) (hρ : ∀ x, ∑ᶠ i, ρ i x = 1)
    (s : sectionHomogeneousCotangentSymbols n V E W F m) :
    sectionClassicalPrincipalSymbolLinearMap n V E W F m
      (patchedSectionSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθc hθf s) = s := by
  refine Subtype.ext (funext fun x ↦ funext fun ξ ↦ ?_)
  -- The principal symbol of the sum is `∑ᵢ ρᵢ s = s`.
  have hfin : (Function.support fun i ↦ ρ i x).Finite :=
    (hθf.point_finite x).subset fun i hi ↦ subset_tsupport _ <| Function.mem_support.2 <| by
      simp [hθρ i x (subset_tsupport _ hi)]
  have h1 : ∑ᶠ i, ((ρ i x : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_one, ← hρ x]
    exact (map_finsum Complex.ofRealHom hfin).symm
  rw [coe_sectionClassicalPrincipalSymbolLinearMap_apply]
  refine (sectionClassicalPrincipalSymbol_locallyFiniteSum hθf
    (fun _ ↦ tsupport_frameSymbolQuantization_apply_subset Q₀ _ _ _ _ _ _ _ s)
    (fun _ ↦ Subtype.property _)
    (patchedSectionSymbolQuantization Q₀ T T' ρ θ hρF hθE hθF hθc hθf s).property x ξ).trans ?_
  rw [finsum_congr fun i ↦ sectionClassicalPrincipalSymbol_frameSymbolQuantization Q₀ _ _ _ _ _ _ _
      s hQ₀ (hθρ i) x ξ,
    ← finsum_smul' (hfin.subset fun i hi h ↦ hi (by simp [h])), h1, one_smul]

end Patched

omit [NormedSpace ℂ V] [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [VectorBundle ℂ V E]
  [FiniteDimensional ℂ V] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [NormedSpace ℂ W]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] [VectorBundle ℂ W F] [FiniteDimensional ℂ W]
  [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
variable (V E W F) in
/-- **A partition of unity subordinate to the trivializations, with enlarged cutoffs.** On a
σ-compact manifold there are smooth functions `ρₓ` adding up to `1` and cutoffs `θₓ` equal to `1`
on the support of `ρₓ`, with compact supports forming a locally finite family and contained in the
common base sets of the preferred trivializations of `E` and `F` at the points `x`. -/
theorem exists_finsum_eq_one_cutoff_eq_one_on_tsupport_subset_baseSet [SigmaCompactSpace M] :
    ∃ ρ θ : M → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯,
      (∀ x, tsupport (ρ x) ⊆ (trivializationAt W F x).baseSet) ∧
        (∀ x, tsupport (θ x) ⊆ (trivializationAt V E x).baseSet) ∧
        (∀ x, tsupport (θ x) ⊆ (trivializationAt W F x).baseSet) ∧
        (∀ x, HasCompactSupport (θ x)) ∧ (LocallyFinite fun x ↦ tsupport (θ x)) ∧
        (∀ x, ∀ y ∈ tsupport (ρ x), θ x y = 1) ∧ ∀ y, ∑ᶠ x, ρ x y = 1 := by
  obtain ⟨ρ, θ, hθρ, hθc, hθt, hθf⟩ := exists_smoothPartitionOfUnity_cutoff_eq_one_nhds_tsupport
    𝓘(ℝ, CoordinateSpace n) (M := M)
    (U := fun x ↦ (trivializationAt V E x).baseSet ∩ (trivializationAt W F x).baseSet)
    fun x ↦ Filter.inter_mem ((trivializationAt V E x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt V E x))
      ((trivializationAt W F x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt W F x))
  refine ⟨fun x ↦ ρ x, θ, fun x y hy ↦ (hθt x (subset_tsupport _ ?_)).2,
    fun x ↦ (hθt x).trans inter_subset_left, fun x ↦ (hθt x).trans inter_subset_right, hθc, hθf,
    fun x y hy ↦ (hθρ x).self_of_nhdsSet y hy, fun y ↦ ρ.sum_eq_one (mem_univ y)⟩
  simp [(hθρ x).self_of_nhdsSet y hy]

/-- **The principal symbol map is surjective on a σ-compact manifold**: every smooth positively
homogeneous `Hom(E, F)`-valued symbol of degree `m` on the cotangent bundle is the principal
symbol of a classical pseudodifferential operator of order `m` from `Γ(E)` to `Γ(F)`. With
`TauCeti.ker_sectionClassicalPrincipalSymbolLinearMap`, this is the exactness of
`0 → Ψ^{m-1}(E, F) → Ψ^m(E, F) → S^m_hom(T*M \ 0; Hom(E, F)) → 0`. The operator is a patched
quantization `TauCeti.patchedSectionSymbolQuantization`, for a partition of unity subordinate to the
common base sets of trivializations of the bundles. -/
theorem sectionClassicalPrincipalSymbolLinearMap_surjective [SigmaCompactSpace M] :
    Function.Surjective (sectionClassicalPrincipalSymbolLinearMap n V E W F m) := by
  obtain ⟨Q₀, hQ₀⟩ := (classicalPrincipalSymbolLinearMap n M m).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 classicalPrincipalSymbolLinearMap_surjective)
  obtain ⟨ρ, θ, hρF, hθE, hθF, hθc, hθf, hθρ, hρ⟩ :=
    exists_finsum_eq_one_cutoff_eq_one_on_tsupport_subset_baseSet (n := n) V E W F
  exact fun s ↦ ⟨patchedSectionSymbolQuantization Q₀ (trivializationAt V E) (trivializationAt W F)
      ρ θ hρF hθE hθF hθc hθf s,
    sectionClassicalPrincipalSymbolLinearMap_patchedSectionSymbolQuantization Q₀ _ _ ρ θ hρF hθE hθF
      hθc hθf (LinearMap.congr_fun hQ₀) hθρ hρ s⟩

omit [FiniteDimensional ℂ W] [∀ x, Module ℝ (F x)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
open scoped ComplexOrder in
/-- **Elliptic operators of every order.** On a σ-compact manifold, every bundle `E` carries, for
every real `m`, an elliptic classical pseudodifferential operator `Λ : Γ(E) → Γ(E)` of order `m`.
Composing with such an operator changes the order of an operator without changing its
characteristic set. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_isSectionClassicalElliptic
    [SigmaCompactSpace M] (m : ℝ) :
    ∃ Λ ∈ sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V) (F := E)
      m, IsSectionClassicalElliptic m Λ := by
  obtain ⟨A, -, hA⟩ :=
    exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_pos (n := n) (M := M)
      m
  obtain ⟨⟨Λ, hΛ⟩, hΛs⟩ := sectionClassicalPrincipalSymbolLinearMap_surjective
    (n := n) (V := V) (E := E) (W := V) (F := E) (m := m)
    ⟨_, smul_id_mem_sectionHomogeneousCotangentSymbols
      (classicalPrincipalSymbol_mem_homogeneousCotangentSymbols (P := A))⟩
  refine ⟨Λ, hΛ, isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id
    (fun x ξ ↦ ?_) fun x ξ hξ ↦ (hA x ξ hξ).ne'⟩
  have hσ := congrArg Subtype.val hΛs
  rw [coe_sectionClassicalPrincipalSymbolLinearMap_apply] at hσ
  exact congrFun (congrFun hσ x) ξ

end TauCeti
