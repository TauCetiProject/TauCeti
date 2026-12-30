/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Diffeomorphism.Action
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Action
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Square
import TauCeti.Topology.VectorBundle.Dual

/-!
# Averaging classical pseudodifferential operators between bundles over a compact group

Let `M` be a manifold of positive dimension modelled on `ℝⁿ`, not necessarily compact, `E` and `F`
smooth complex vector bundles of finite rank over `M`, and let a compact boundaryless manifold `G`
with a group structure, for instance a compact Lie group, act on `M` by diffeomorphisms `ρ g`, with
`(g, x) ↦ (ρ g)⁻¹ x` smooth on `G × M`. Let `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be continuous linear fibre maps which, read in trivializations, are
smooth jointly in `g` and the base point. They move an operator `P : Γ(E) → Γ(F)` to

`(g • P) s (x) = Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))`,

where `σ_g s` is the section with `(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For a smooth action of `G`
on `E` and `F` by linear maps of the fibres covering `ρ`, `Φ_g` is the action of `g` on `F` and
`Ψ_g` that of `g⁻¹` on `E`, so that `g • P = g ∘ P ∘ g⁻¹`, and for the normalized Haar measure `ν`
the average `∫ g • P dν(g)` is the Haar average of `P`.

* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral`:
  **the average of a classical pseudodifferential operator of order `m` between bundles is a
  classical pseudodifferential operator of order `m`**: there is such an operator `Q` with
  `φ (Q s x) = ∫ φ ((g • P) s x) dν(g)` for every smooth section `s` and every continuous linear
  functional `φ` on `F_x`, the integrand being integrable. The fibres of `F` carry no norm, so the
  average is read weakly; it determines `Q`, since such functionals separate the points of a fibre.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`: every
  operator `Q` that is an average of `P` in this sense is classical of order `m`.
* `TauCeti.IsSectionProperlySupported.exists_isCompact_superset_forall_apply_symm_eq`: for a
  properly supported `P`, the values of `P u` along the orbits of a compact set only depend on `u`
  on an invariant compact set. This is what makes the average computable on a noncompact `M`.

This is the bundle form of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`
for operators on functions, and the classical counterpart of
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral` for
operators of order `-∞`. It is the statement about orders behind making an operator between
bundles equivariant by averaging it over a compact group; the principal symbol of the average is
computed in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol`.

## The argument

The average is first computed over a compact set. Since `G` is compact, every compact set lies in
one invariant under the action (`Diffeomorph.exists_isCompact_superset_forall_apply_mem_iff`), and
the outputs of the moved operators over a compact set `K₁` only depend on inputs on an invariant
compact set `K₂ ⊇ K₁`
(`TauCeti.IsSectionProperlySupported.exists_isCompact_superset_forall_apply_symm_eq`).
Choose finitely many trivializations `tₖ` of `F`, smooth functions `gₖ` supported in their base sets
with `∑ₖ gₖ² = 1` on `K₂` (`IsCompact.exists_sum_sq_eq_one_trivializationAt`), and a basis `(bⱼ)` of
the model fibre; likewise for `E`. Over `K₂` every section `h` of `F` is
`∑ₖⱼ gₖ bⱼ*(tₖ h) · gₖ tₖ⁻¹ bⱼ` (`TauCeti.apply_eq_sum_cutoffFrameCoord_smul_cutoffFrame`), and
every vector of a fibre has the same expansion
(`Bundle.Trivialization.eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply`). Expand the output of
`g • P` in the frames of `F` at `x`, its input `σ_g s` in the frames of `E`, and `P` applied to a
frame section of `E` in the frames of `F` at `(ρ g)⁻¹ x`. Then every frame coefficient of
`(g • P) s` at `x` is a finite sum of terms

`c(g, x) ((ρ g)_* A) (D(g, ·) u) (x)`,

where `A` is a matrix entry of `P` (`TauCeti.sectionEntry`), a classical scalar operator of order
`m`, `u` is a frame coefficient of `s`, and the weights `c` and `D` are frame coefficients of
`Φ_g` and `Ψ_g` multiplied by cutoffs (`TauCeti.movedCutoffFrameCoeff` and
`TauCeti.movedCutoffFrameCoord`), smooth jointly in `g` and the base point. In the namespace
`TauCeti`, the weighted Haar average of each such term is a classical scalar operator of order `m`
(`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`),
and the operator `s ↦ A' (u) · gₖ tₖ⁻¹ bⱼ` built from a scalar classical operator `A'` is a
classical operator between the bundles
(`toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators`).
Their sum is the average over `K₁`. The average is properly supported, again by invariant compact
sets, so the operators found over the compact sets patch to `Q`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}

/-! ### The moved operator in cut-off frames -/

section Expansion

variable [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {ιE κE : Type*} [Fintype ιE] [Fintype κE] {tE : ιE → Trivialization V (π V E)}
  [∀ a, MemTrivializationAtlas (tE a)] {χE : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχE : ∀ a, tsupport (χE a) ⊆ (tE a).baseSet} {bE : Module.Basis κE ℂ V}
  {ιF κF : Type*} [Fintype ιF] [Fintype κF] {tF : ιF → Trivialization W (π W F)}
  [∀ k, MemTrivializationAtlas (tF k)] {χF : ιF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχF : ∀ k, tsupport (χF k) ⊆ (tF k).baseSet} {bF : Module.Basis κF ℂ W}

/-- At `x`, a functional `φ` of the moved value `Φ_g(x) (h ((ρ g)⁻¹ x))` of a section `h` of `F` is
the combination of the frame coefficients of `h` at `(ρ g)⁻¹ x` with the output weights and the
values of `φ` on the cut-off frame vectors at `x`, the output weights being the cut-off frame
coefficients of the moved cut-off frame sections (`TauCeti.movedCutoffFrameCoeff`). -/
private theorem apply_apply_eq_sum_movedCutoffFrameCoeff (g : G) {x : M}
    (hx : ∑ k, χF k x ^ 2 = 1) (hgx : ∑ k, χF k ((ρ g).symm x) ^ 2 = 1)
    (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (φ : F x →L[ℂ] ℂ) :
    φ (Φ g x (h ((ρ g).symm x))) = ∑ q₂, ∑ qo, cutoffFrameCoord tF hχF bF q₂ h ((ρ g).symm x) *
      movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1) (bF.coord qo.2).toContinuousLinearMap
        (cutoffFrame tF hχF bF q₂) g x * φ (cutoffFrame tF hχF bF qo x) := by
  rw [apply_eq_sum_cutoffFrameCoord_smul_cutoffFrame hχF bF h hgx]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  conv_lhs => rw [Bundle.Trivialization.eq_sum_sum_smul_coord_smul_cutoffFrameSection_apply tF χF
    hχF bF (Φ g x (cutoffFrame tF hχF bF q₂ ((ρ g).symm x))) fun _ ↦ hx]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, movedCutoffFrameCoeff_def,
    cutoffFrame_apply, Fintype.sum_prod_type, mul_assoc]

omit [FiniteDimensional ℂ V] [Fintype ιF] [Fintype κF] in
/-- The frame coefficients of `P` applied to a combination of cut-off frame sections are the sums of
the matrix entries of `P` applied to the coefficients. -/
private theorem frameCoeff_apply_sum_eq_sum_sectionEntry
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (q₂ : ιF × κF) (u : ιE × κE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    cutoffFrameCoord tF hχF bF q₂ (P (∑ q, u q • cutoffFrame tE hχE bE q)) =
      ∑ q, sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2)
        (tF q₂.1) (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P (u q) := by
  simp only [map_sum, sectionEntry_apply_eq_cutoffFrameCoeff, cutoffFrameCoord_apply,
    cutoffFrame_def]

variable [TopologicalSpace G] [ChartedSpace HG G]
  (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
    fun p : G × M ↦ (ρ p.1).symm p.2)
  (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
          (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
  (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) {K : Set M}
  (hK : ∀ g x, ρ g x ∈ K ↔ x ∈ K) (hχE1 : ∀ x ∈ K, ∑ a, χE a x ^ 2 = 1)
  (hχF1 : ∀ x ∈ K, ∑ k, χF k x ^ 2 = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
include hσ hK hχE1 hχF1

/-- **The moved operator in cut-off frames.** At `x`, a functional `φ` of the moved value
`Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))` is a finite sum of the terms
`c(g, x) ((ρ g)_* A) (D(g) u) (x) φ(e(x))`, where `A` is a matrix entry of `P`, `u` a frame
coefficient of `s`, `e` a cut-off frame section of `F`, and `c` and `D` the output and input
weights (`TauCeti.movedCutoffFrameCoeff` and `TauCeti.movedCutoffFrameCoord`). The cut-off frames
only need to be complete over an invariant set `K` containing `x` such that the outputs of `P` at
`(ρ g)⁻¹ x` only depend on its inputs on `K`. -/
private theorem apply_apply_eq_sum (g : G) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {x : M}
    (hx : x ∈ K) (hP : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, (∀ y ∈ K, u y = v y) →
      P u ((ρ g).symm x) = P v ((ρ g).symm x)) (φ : F x →L[ℂ] ℂ) :
    φ (Φ g x (P (σ g s) ((ρ g).symm x))) = ∑ q₂, ∑ q, ∑ q₃, ∑ qo,
      movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1) (bF.coord qo.2).toContinuousLinearMap
        (cutoffFrame tF hχF bF q₂) g x * (ρ g).pushforwardOperator
          (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1) (χF q₂.1) (hχF q₂.1)
            (bF.coord q₂.2).toContinuousLinearMap P)
          (movedCutoffFrameCoord hρ hΨ tE hχE bE q q₃ g * cutoffFrameCoord tE hχE bE q₃ s) x *
            φ (cutoffFrame tF hχF bF qo x) := by
  have hsymm (g : G) (y : M) (hy : y ∈ K) : (ρ g).symm y ∈ K := by
    rwa [← hK g, (ρ g).apply_symm_apply]
  -- On `K`, the input `σ_g s` is the combination of the cut-off frame sections of `E` whose
  -- coefficients are the frame coefficients of `s` multiplied by the input weights.
  have hin := hP (σ g s) (∑ q, (ρ g).compRightComplexAlgEquiv (∑ q₃,
      movedCutoffFrameCoord hρ hΨ tE hχE bE q q₃ g * cutoffFrameCoord tE hχE bE q₃ s) •
        cutoffFrame tE hχE bE q) fun _ ↦
    apply_eq_sum_compRightComplexAlgEquiv_smul_of_forall_apply_symm_eq_sum
      (fun y hy ↦ (hK g y).2 hy) fun z hz ↦ by
        simpa only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
          using apply_symm_eq_sum_movedCutoffFrameCoord_mul_smul_cutoffFrame hρ hΨ tE hχE bE hσ g s
            (hχE1 z hz) (hχE1 _ (hsymm g z hz))
  rw [hin, apply_apply_eq_sum_movedCutoffFrameCoeff (hχF := hχF) (bF := bF) g (hχF1 x hx)
    (hχF1 _ (hsymm g x hx))]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [frameCoeff_apply_sum_eq_sum_sectionEntry]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply,
    ← Diffeomorph.pushforwardOperator_apply_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q₃ _ ↦ Finset.sum_congr rfl fun qo _ ↦ by ring

/-- **Integrating the moved operator term by term.** If the scalar operators `A` are the weighted
Haar averages of the terms of the expansion of the moved operators in cut-off frames
(`apply_apply_eq_sum`), then the moved values `φ ((g • P) s x)` are integrable in `g`, with
integral `φ (Q s x)` for the operator `Q` assembled from the `A` and the cut-off frames. -/
private theorem integrable_and_apply_eq_integral [MeasurableSpace G] (ν : Measure G)
    {A : ιF × κF → ιE × κE → ιE × κE → ιF × κF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ q₂ q q₃ qo u x, Integrable (fun g ↦ movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1)
        (bF.coord qo.2).toContinuousLinearMap (cutoffFrame tF hχF bF q₂) g x *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1)
          (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P)
          (movedCutoffFrameCoord hρ hΨ tE hχE bE q q₃ g * u) x) ν ∧
      A q₂ q q₃ qo u x = ∫ g, movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1)
        (bF.coord qo.2).toContinuousLinearMap (cutoffFrame tF hχF bF q₂) g x *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1)
          (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P)
          (movedCutoffFrameCoord hρ hΨ tE hχE bE q q₃ g * u) x ∂ν)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {x : M} (hx : x ∈ K)
    (hP : ∀ g, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, (∀ y ∈ K, u y = v y) →
      P u ((ρ g).symm x) = P v ((ρ g).symm x)) (φ : F x →L[ℂ] ℂ) :
    Integrable (fun g ↦ φ (Φ g x (P (σ g s) ((ρ g).symm x)))) ν ∧
      φ ((∑ q₂, ∑ q, ∑ q₃, ∑ qo,
        (LinearMap.toSpanSingleton _ _ (cutoffFrame tF hχF bF qo)).restrictScalars ℂ ∘ₗ
          A q₂ q q₃ qo ∘ₗ cutoffFrameCoord tE hχE bE q₃) s x) =
        ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν := by
  have hint (q₂ q q₃ qo) := (hA q₂ q q₃ qo (cutoffFrameCoord tE hχE bE q₃ s) x).1.mul_const
    (φ (cutoffFrame tF hχF bF qo x))
  have hint₃ (q₂ q q₃) := integrable_finsetSum Finset.univ fun qo _ ↦ hint q₂ q q₃ qo
  have hint₂ (q₂ q) := integrable_finsetSum Finset.univ fun q₃ _ ↦ hint₃ q₂ q q₃
  have hint₁ (q₂) := integrable_finsetSum Finset.univ fun q _ ↦ hint₂ q₂ q
  rw [funext fun g ↦ apply_apply_eq_sum (hχE := hχE) (bE := bE) (hχF := hχF) (bF := bF) hρ hΨ
    hσ hK hχE1 hχF1 g s hx (hP g) φ]
  refine ⟨integrable_finsetSum _ fun q₂ _ ↦ hint₁ q₂, ?_⟩
  rw [integral_finsetSum _ fun q₂ _ ↦ hint₁ q₂]
  simp only [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint₂ q₂ q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ fun q₃ _ ↦ hint₃ q₂ q q₃]
  refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
  rw [integral_finsetSum _ fun qo _ ↦ hint q₂ q q₃ qo]
  refine Finset.sum_congr rfl fun qo _ ↦ ?_
  rw [integral_mul_const, ← (hA q₂ q q₃ qo _ x).2]
  simp [ContMDiffSection.smul_apply_of_normedAlgebra]

end Expansion

/-! ### The average -/

section Average

variable [TopologicalSpace G] [ChartedSpace HG G]

omit [ChartedSpace HG G] in
/-- **Moved outputs over a compact set only see inputs on an invariant compact set.** Let a compact
space `G` with a group structure act on `M` by diffeomorphisms `ρ g` with continuous inverse action,
and let `P` be properly supported. Every compact set `K` lies in an invariant compact set `K'` such
that the values of `P u` at the points `(ρ g)⁻¹ x` with `x ∈ K` only depend on `u` on `K'`. -/
theorem IsSectionProperlySupported.exists_isCompact_superset_forall_apply_symm_eq [CompactSpace G]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : IsSectionProperlySupported P) (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧ (∀ g x, ρ g x ∈ K' ↔ x ∈ K') ∧
      ∀ x ∈ K, ∀ g, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, (∀ y ∈ K', u y = v y) →
        P u ((ρ g).symm x) = P v ((ρ g).symm x) := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁ρ⟩ :=
    Diffeomorph.exists_isCompact_superset_forall_apply_mem_iff hρ hK
  obtain ⟨L, hL, hPL⟩ := hP.exists_isCompact_forall_eqOn hK₁
  obtain ⟨K₂, hK₂, hLK₂, hK₂ρ⟩ :=
    Diffeomorph.exists_isCompact_superset_forall_apply_mem_iff hρ (hL.union hK₁)
  exact ⟨K₂, hK₂, fun x hx ↦ hLK₂ (.inr (hKK₁ hx)), hK₂ρ, fun x hx g u v huv ↦
    hPL u v (fun y hy ↦ huv y (hLK₂ (.inl hy))) _ ((hK₁ρ g _).1 (by simpa using hKK₁ hx))⟩

/-- **The average over a compact set.** In the setting of
`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral`, for every
compact set `K` there is a classical pseudodifferential operator of order `m` that agrees on `K`
with the average of `P`. The outputs over `K` of the moved operators only depend on inputs on an
invariant compact set `K' ⊇ K`
(`TauCeti.IsSectionProperlySupported.exists_isCompact_superset_forall_apply_symm_eq`), so they can
be read in finitely many cut-off frames that are complete over `K'`. -/
private theorem exists_mem_sectionClassicalPseudodifferentialOperators_of_isCompact
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [NeZero n]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ EG]
    [IG.Boundaryless] [IsManifold IG ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {K : Set M} (hK : IsCompact K) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧ ∀ s, ∀ x ∈ K, ∀ φ : F x →L[ℂ] ℂ,
      Integrable (fun g ↦ φ (Φ g x (P (σ g s) ((ρ g).symm x)))) ν ∧
        φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν := by
  obtain ⟨K', hK', hKK', hK'ρ, hPK⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1
    hP).1.exists_isCompact_superset_forall_apply_symm_eq hρ.continuous hK
  -- Cut-off frames of `E` and `F` over `K'` from square partitions of unity subordinate to the base
  -- sets of trivializations.
  obtain ⟨ιE, _, cE, χE, hχE, hχE1⟩ :=
    hK'.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) V E
  obtain ⟨ιF, _, cF, χF, hχF, hχF1⟩ :=
    hK'.exists_sum_sq_eq_one_trivializationAt 𝓘(ℝ, CoordinateSpace n) W F
  set tE : ιE → Trivialization V (π V E) := fun a ↦ trivializationAt V E (cE a)
  set tF : ιF → Trivialization W (π W F) := fun k ↦ trivializationAt W F (cF k)
  have hχE' (a : ιE) : tsupport (χE a) ⊆ (tE a).baseSet := (hχE a).2
  have hχF' (k : ιF) : tsupport (χF k) ⊆ (tF k).baseSet := (hχF k).2
  set bE := Module.finBasis ℂ V
  set bF := Module.finBasis ℂ W
  -- The weighted Haar average of each term of the expansion of the moved operators.
  choose A hA hAeq using fun (q₂ : ιF × Fin (Module.finrank ℂ W))
      (q q₃ : ιE × Fin (Module.finrank ℂ V)) (qo : ιF × Fin (Module.finrank ℂ W)) ↦
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
      (c := movedCutoffFrameCoeff Φ (tF qo.1) (χF qo.1) (bF.coord qo.2).toContinuousLinearMap
        (cutoffFrame tF hχF' bF q₂))
      (contMDiff_movedCutoffFrameCoeff_cutoffFrame hρ hΦ (tF qo.1) (hχF' qo.1)
        (bF.coord qo.2).toContinuousLinearMap tF hχF' bF q₂)
      (D := movedCutoffFrameCoord hρ hΨ tE hχE' bE q q₃)
      (contMDiff_movedCutoffFrameCoord hρ hΨ tE hχE' bE q q₃)
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 (tE q.1) (χE q.1) (hχE' q.1)
        (bE q.2) (tF q₂.1) (χF q₂.1) (hχF' q₂.1) (bF.coord q₂.2).toContinuousLinearMap)
  refine ⟨∑ q₂, ∑ q, ∑ q₃, ∑ qo,
    (LinearMap.toSpanSingleton _ _ (cutoffFrame tF hχF' bF qo)).restrictScalars ℂ ∘ₗ
      A q₂ q q₃ qo ∘ₗ cutoffFrameCoord tE hχE' bE q₃,
    Submodule.sum_mem _ fun q₂ _ ↦ Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun q₃ _ ↦
      Submodule.sum_mem _ fun qo _ ↦ cutoffFrameCoord_def hχE' bE q₃ ▸
        toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
          (hA q₂ q q₃ qo) (tE q₃.1) (χE q₃.1) (hχE' q₃.1) _ _,
    fun s x hx φ ↦ integrable_and_apply_eq_integral hρ hΨ hσ hK'ρ hχE1 hχF1 ν hAeq s
      (hKK' hx) (hPK x hx) φ⟩

omit [ChartedSpace HG G] in
/-- **The average is properly supported.** Let `P` be properly supported, and let `T s` be the
average of the moved operators `g • P` applied to `s`, read through linear functionals. For a
compact set `K`, let `K₁` be an invariant compact set containing `K`. If `K₂` controls the supports
of `P` for `K₁`, then an invariant compact set `K'` containing `K₂` controls those of `T` for
`K`. -/
private theorem exists_isCompact_forall_apply_eq_zero [T2Space M] [CompactSpace G]
    [MeasurableSpace G] {ν : Measure G} {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {T : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → ∀ x, F x}
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) (hP : IsSectionProperlySupported P)
    (hT : ∀ s x (φ : F x →L[ℂ] ℂ), φ (T s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν)
    {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧
      (∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, s.tsupport ⊆ K → ∀ x ∉ K', T s x = 0) ∧
        ∀ s, (∀ᶠ y in 𝓝ˢ K', s y = 0) → ∀ x ∈ K, T s x = 0 := by
  obtain ⟨K₁, hK₁, hKK₁, hK₁ρ⟩ :=
    Diffeomorph.exists_isCompact_superset_forall_apply_mem_iff hρ hK
  obtain ⟨K₂, hK₂, hP₁, hP₂⟩ := isSectionProperlySupported_iff.1 hP K₁ hK₁
  obtain ⟨K', hK', hK₂K', hK'ρ⟩ :=
    Diffeomorph.exists_isCompact_superset_forall_apply_mem_iff hρ hK₂
  -- `T s` vanishes at `x` when all the `P (σ_g s)` vanish at `(ρ g)⁻¹ x`.
  have hT0 (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
      (h : ∀ g, P (σ g s) ((ρ g).symm x) = 0) : T s x = 0 := by
    have := separatingDual_fiber (𝕜 := ℂ) (F := W) F x
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ by simp [hT, h]
  -- `σ_g s` vanishes at `y` when `s` vanishes at `ρ g y`.
  have hσ0 (g : G) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : M) (h : s (ρ g y) = 0) :
      σ g s y = 0 := by
    obtain ⟨z, rfl⟩ : ∃ z, (ρ g).symm z = y := ⟨ρ g y, (ρ g).symm_apply_apply y⟩
    rw [(ρ g).apply_symm_apply] at h
    rw [hσ, h, map_zero]
  refine ⟨K', hK', fun s hs x hx ↦ hT0 s x fun g ↦ ?_, fun s hs x hx ↦ hT0 s x fun g ↦ ?_⟩
  · refine (ContMDiffSection.tsupport_subset_iff hK₂.isClosed).1 (hP₁ (σ g s)
      ((ContMDiffSection.tsupport_subset_iff hK₁.isClosed).2 fun y hy ↦ hσ0 g s y ?_)) _
      fun h ↦ hx ?_
    · exact (ContMDiffSection.tsupport_subset_iff hK.isClosed).1 hs _
        fun h ↦ hy ((hK₁ρ g y).1 (hKK₁ h))
    · simpa using (hK'ρ g _).2 (hK₂K' h)
  · exact hP₂ _ ((((ρ g).continuous.tendsto_nhdsSet fun y hy ↦ (hK'ρ g y).2 (hK₂K' hy)).eventually
      hs).mono fun y hy ↦ hσ0 g s y hy) _ ((hK₁ρ g _).1 (by simpa using hKK₁ hx))

/-- **The average of a classical pseudodifferential operator between bundles over a compact group is
classical.** Let `M` be a manifold of positive dimension, not necessarily compact, `E` and `F`
smooth complex vector bundles of finite rank over `M`, and let a compact boundaryless manifold `G`
with a group structure act on `M` by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x` smooth. Let
`Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be fibre maps that are smooth in
trivializations jointly in `g` and the base point, and let `σ_g` move sections of `E` by
`(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For every finite measure `ν` on `G` and every classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, the average
`s ↦ (x ↦ ∫ Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x)) dν(g))`, read through every continuous linear functional
`φ` on `F_x` and with integrable integrand, is a classical pseudodifferential operator of order `m`.
For a smooth linear action of a compact Lie group on the bundles and its Haar measure, this is the
Haar average `∫ g ∘ P ∘ g⁻¹ dν(g)`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [NeZero n]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ EG]
    [IG.Boundaryless] [IsManifold IG ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧ ∀ s x (φ : F x →L[ℂ] ℂ),
      Integrable (fun g ↦ φ (Φ g x (P (σ g s) ((ρ g).symm x)))) ν ∧
        φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν := by
  -- The average over a point defines a section `T s`, which is classical over every compact set.
  choose T _ hT using fun x : M ↦
    exists_mem_sectionClassicalPseudodifferentialOperators_of_isCompact ν hρ hΦ hΨ σ hσ hP
      (isCompact_singleton (x := x))
  obtain ⟨Q, hQ, hQT⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq
    (T := fun s x ↦ T x s x) (fun K hK ↦ exists_isCompact_forall_apply_eq_zero hρ.continuous hσ
      (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1
      (fun s x φ ↦ (hT x s x rfl φ).2) hK) fun K hK ↦ by
      obtain ⟨Q, hQ, hQeq⟩ :=
        exists_mem_sectionClassicalPseudodifferentialOperators_of_isCompact ν hρ hΦ hΨ σ hσ hP hK
      refine ⟨Q, hQ, fun s x hx ↦ ?_⟩
      have := separatingDual_fiber (𝕜 := ℂ) (F := W) F x
      exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ by
        rw [(hQeq s x hx φ).2, (hT x s x rfl φ).2]
  exact ⟨Q, hQ, fun s x φ ↦ by simpa only [hQT] using hT x s x rfl φ⟩

/-- **The average of a classical pseudodifferential operator between bundles is classical.** Let `M`
be a manifold of positive dimension, not necessarily compact, and `G` a compact boundaryless
manifold with a group structure acting on `M` by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x`
smooth. Let `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be fibre maps that are
smooth in trivializations jointly in `g` and the base point, and let `σ_g` move sections of `E` by
`(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. If `P` is a classical pseudodifferential operator of order `m`
and `Q` is its average for a finite measure `ν` on `G`, read through every continuous linear
functional `φ` on `F_x`,

`φ (Q s x) = ∫ φ (Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))) dν(g)`,

then `Q` is a classical pseudodifferential operator of order `m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [NeZero n]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ EG]
    [IG.Boundaryless] [IsManifold IG ∞ G] [T2Space G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν]
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) {m : ℝ}
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν) :
    Q ∈ sectionClassicalPseudodifferentialOperators m := by
  -- `Q` is the average constructed before, since linear functionals separate the points of `F_x`.
  obtain ⟨Q₀, hQ₀, hQ₀eq⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral ν hρ hΦ hΨ σ hσ
      hP
  convert hQ₀
  ext s x
  have := separatingDual_fiber (𝕜 := ℂ) (F := W) F x
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ by rw [hQ, (hQ₀eq s x φ).2]

end Average

end TauCeti
