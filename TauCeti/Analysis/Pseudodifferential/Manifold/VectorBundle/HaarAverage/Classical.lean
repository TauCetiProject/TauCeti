/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square

/-!
# Averaging classical pseudodifferential operators between bundles over a compact group

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `E` and `F` smooth complex
vector bundles of finite rank over `M`, and let a compact boundaryless manifold `G` with a group
structure, for instance a compact Lie group, act on `M` by diffeomorphisms `ρ g`, with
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

This is the bundle form of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator`
for operators on functions, and the classical counterpart of
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral` for
operators of order `-∞`. It is the statement about orders behind making an operator between
bundles equivariant by averaging it over a compact group; the principal symbol of the average is
not computed here.

## The argument

Choose finitely many trivializations `tₖ` of `F`, smooth functions `gₖ` supported in their base
sets with `∑ₖ gₖ² = 1` (`IsCompact.exists_sum_sq_eq_one`), and a basis `(bⱼ)` of the model fibre;
likewise for `E`. Every section `h` of `F` is `∑ₖⱼ gₖ bⱼ*(tₖ h) · gₖ tₖ⁻¹ bⱼ`
(`ContMDiffSection.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`), and every vector of a fibre
has the same expansion (`Bundle.Trivialization.sum_smul_coord_smul_cutoffFrameSection_apply`).
Expand the output of `g • P` in the frames of `F` at `x`, its input `σ_g s` in the frames of `E`,
and `P` applied to a frame section of `E` in the frames of `F` at `(ρ g)⁻¹ x`. Then every frame
coefficient of `(g • P) s` at `x` is a finite sum of terms

`c(g, x) ((ρ g)_* A) (D(g, ·) u) (x)`,

where `A` is a matrix entry of `P` (`TauCeti.sectionEntry`), a classical scalar operator of order
`m`, `u` is a frame coefficient of `s`, and the weights `c` and `D` are frame coefficients of
`Φ_g` and `Ψ_g` multiplied by cutoffs, smooth jointly in `g` and the base point. In the namespace
`TauCeti`, the weighted Haar average of each such term is a classical scalar operator of order `m`
(`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`),
and the operator `s ↦ A' (u) · gₖ tₖ⁻¹ bⱼ` built from a scalar classical operator `A'` is a
classical operator between the bundles
(`toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators`).
Their sum is `Q`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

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

/-! ### The weights -/

section Weight

variable [TopologicalSpace G] [ChartedSpace HG G]

/-- A function smooth where `x` lies in an open set `U` and `(ρ g)⁻¹ x` in an open set `U'`,
multiplied by the cutoffs `χ x` and `χ' ((ρ g)⁻¹ x)` supported in `U` and `U'`, is smooth on all
of `G × M`. -/
private theorem contMDiff_mul_smul_of_contMDiffOn
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {U U' : Set M} (hU : IsOpen U) (hU' : IsOpen U') {f : G × M → ℂ}
    (hf : ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ f
      {p | p.2 ∈ U ∧ (ρ p.1).symm p.2 ∈ U'})
    {χ χ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ : tsupport χ ⊆ U)
    (hχ' : tsupport χ' ⊆ U') :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : G × M ↦ (χ p.2 * χ' ((ρ p.1).symm p.2)) • f p := by
  have hc : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞
      fun p : G × M ↦ χ p.2 * χ' ((ρ p.1).symm p.2) :=
    (χ.contMDiff.comp contMDiff_snd).mul (χ'.contMDiff.comp hρ)
  refine hf.contMDiff_smul_of_tsupport_subset
    ((hU.preimage continuous_snd).inter (hU'.preimage hρ.continuous)) hc.contMDiffOn ?_
  -- The product vanishes unless both cutoffs are nonzero, a closed condition inside the set.
  have hcl : IsClosed {p : G × M | p.2 ∈ tsupport χ ∧ (ρ p.1).symm p.2 ∈ tsupport χ'} :=
    ((isClosed_tsupport _).preimage continuous_snd).inter
      ((isClosed_tsupport _).preimage hρ.continuous)
  refine (closure_minimal (fun p hp ↦ ?_) hcl).trans fun p hp ↦ ⟨hχ hp.1, hχ' hp.2⟩
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hp
  exact ⟨subset_tsupport _ h₁, subset_tsupport _ h₂⟩

/-- **The output weights are smooth.** If the fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` are smooth
in trivializations jointly in `g` and `x`, then the coefficient `χ(x) ℓ(t'ₓ (Φ_g(x) e((ρ g)⁻¹ x)))`
of the moved cut-off frame section `e = χ' t⁻¹ w` is smooth on `G × M`. -/
private theorem contMDiff_smul_continuousLinearMapAt_cutoffFrameSection
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    {χ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ' : tsupport χ' ⊆ t.baseSet) (w : W) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦
      χ p.2 • ℓ (t'.continuousLinearMapAt ℂ p.2
        (Φ p.1 p.2 (t.cutoffFrameSection χ' hχ' w ((ρ p.1).symm p.2)))) := by
  refine (contMDiff_mul_smul_of_contMDiffOn hρ t'.open_baseSet t.open_baseSet
    ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn (hΦ t t' w)) hχ hχ').congr fun p ↦ ?_
  have h := t.apply_cutoffFrameSection χ' hχ' w
    ((ℓ.comp (t'.continuousLinearMapAt ℂ p.2)).comp (Φ p.1 p.2))
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [h, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', Complex.real_smul,
    Complex.ofReal_mul]
  ring

/-- **The input weights are smooth.** If the fibre maps `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` are smooth
in trivializations jointly in `g` and `y`, then the coefficient
`χ((ρ g)⁻¹ y) ℓ(t'_{(ρ g)⁻¹ y} (Ψ_g(y) e(y)))` of the image of the cut-off frame section
`e = χ' t⁻¹ v` is smooth on `G × M`. -/
private theorem contMDiff_smul_continuousLinearMapAt_symm_cutoffFrameSection
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    {χ' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hχ' : tsupport χ' ⊆ t.baseSet) (v : V) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦
      χ ((ρ p.1).symm p.2) • ℓ (t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
        (Ψ p.1 p.2 (t.cutoffFrameSection χ' hχ' v p.2))) := by
  refine (contMDiff_mul_smul_of_contMDiffOn hρ t.open_baseSet t'.open_baseSet
    ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn (hΨ t t' v)) hχ' hχ).congr fun p ↦ ?_
  have h := t.apply_cutoffFrameSection χ' hχ' v
    ((ℓ.comp (t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2))).comp (Ψ p.1 p.2))
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [h, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', Complex.real_smul,
    Complex.ofReal_mul]
  ring

end Weight

/-! ### Expansions in cut-off frames -/

section Frame

variable [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] {ι κ : Type*} [Fintype ι]
  [Fintype κ] {t : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t i)]
  {χ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}

variable (t) in
/-- The cut-off frame section `χᵢ tᵢ⁻¹ bⱼ` for the index `q = (i, j)`. -/
private def frameSection (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ W)
    (q : ι × κ) : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
  (t q.1).cutoffFrameSection (χ q.1) (hχ q.1) (b q.2)

variable (t) in
/-- The cut-off frame coefficient `χᵢ bⱼ*(tᵢ ·)` for the index `q = (i, j)`. -/
private def frameCoeff [FiniteDimensional ℂ W] (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet)
    (b : Module.Basis κ ℂ W) (q : ι × κ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (t q.1).cutoffFrameCoeff (χ q.1) (hχ q.1) (b.coord q.2).toContinuousLinearMap

variable [FiniteDimensional ℂ W] (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet)
  (hχ1 : ∀ x, ∑ i, χ i x ^ 2 = 1) (b : Module.Basis κ ℂ W)

include hχ1 in
/-- A vector of a fibre is the sum of the cut-off frame vectors times its coefficients. -/
private theorem eq_sum_smul_frameSection {x : M} (v : F x) :
    v = ∑ q, ((χ q.1 x • (b.coord q.2).toContinuousLinearMap
      ((t q.1).continuousLinearMapAt ℂ x v)) • frameSection t hχ b q x) := by
  simp only [frameSection, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun i _ ↦ (t i).sum_smul_coord_smul_cutoffFrameSection_apply (χ i) (hχ i)
    b v, ← Finset.sum_smul, ← Complex.ofReal_sum, hχ1 x, Complex.ofReal_one, one_smul]

include hχ1 in
/-- A smooth section is the sum of the cut-off frame sections times its coefficients. -/
private theorem eq_sum_frameCoeff_smul (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    h = ∑ q, frameCoeff t hχ b q h • frameSection t hχ b q := by
  simpa [frameCoeff, frameSection, Fintype.sum_prod_type] using
    h.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection t χ hχ (fun x _ ↦ hχ1 x) b

include hχ1 in
/-- The value of a smooth section is the sum of the cut-off frame vectors times its coefficients. -/
private theorem apply_eq_sum_frameCoeff_smul (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (x : M) :
    h x = ∑ q, frameCoeff t hχ b q h x • frameSection t hχ b q x := by
  conv_lhs => rw [eq_sum_frameCoeff_smul hχ hχ1 b h]
  simp [ContMDiffSection.coe_sum, ContMDiffSection.smul_apply_of_normedAlgebra]

end Frame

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

variable (Φ hχF bF) in
/-- The output weight `χₖ(x) bⱼ*(tₖ,ₓ (Φ_g(x) e((ρ g)⁻¹ x)))` for the index `qo = (k, j)` and the
cut-off frame section `e` of index `q₂`: the coefficient of `Φ_g(x) e((ρ g)⁻¹ x)` on the cut-off
frame vector of index `qo` at `x`. -/
private def outputWeight (qo q₂ : ιF × κF) (g : G) (x : M) : ℂ :=
  χF qo.1 x • (bF.coord qo.2).toContinuousLinearMap ((tF qo.1).continuousLinearMapAt ℂ x
    (Φ g x (frameSection tF hχF bF q₂ ((ρ g).symm x))))

/-- The frame coefficients of a moved section `σ_g s` are, read at `(ρ g)⁻¹ y`, combinations of
those of `s` at `y` whose coefficients `D` are the frame coefficients of the moved cut-off frame
vectors. -/
private theorem frameCoeff_eq_compRightComplexAlgEquiv (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    {D : ιE × κE → ιE × κE → G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ∀ q q₃ g y, D q q₃ g y = χE q.1 ((ρ g).symm y) • (bE.coord q.2).toContinuousLinearMap
      ((tE q.1).continuousLinearMapAt ℂ ((ρ g).symm y) (Ψ g y (frameSection tE hχE bE q₃ y))))
    (q : ιE × κE) (g : G) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    frameCoeff tE hχE bE q (σ g s) =
      (ρ g).compRightComplexAlgEquiv (∑ q₃, D q q₃ g * frameCoeff tE hχE bE q₃ s) := by
  ext y
  obtain ⟨z, rfl⟩ : ∃ z, (ρ g).symm z = y := ⟨ρ g y, (ρ g).symm_apply_apply y⟩
  rw [Diffeomorph.compRightComplexAlgEquiv_apply, (ρ g).apply_symm_apply]
  simp only [frameCoeff, Bundle.Trivialization.cutoffFrameCoeff_apply, hσ]
  rw [apply_eq_sum_frameCoeff_smul hχE hχE1 bE s z]
  simp only [map_sum, map_smul, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, hD, frameCoeff, Bundle.Trivialization.cutoffFrameCoeff_apply, Finset.smul_sum,
    smul_eq_mul, Complex.real_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At `x`, a functional `φ` of the moved value `Φ_g(x) (h ((ρ g)⁻¹ x))` of a section `h` of `F` is
the combination of the frame coefficients of `h` at `(ρ g)⁻¹ x` with the output weights and the
values of `φ` on the cut-off frame vectors at `x`. -/
private theorem apply_apply_eq_sum_outputWeight (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1) (g : G) (x : M)
    (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (φ : F x →L[ℂ] ℂ) :
    φ (Φ g x (h ((ρ g).symm x))) = ∑ q₂, ∑ qo, frameCoeff tF hχF bF q₂ h ((ρ g).symm x) *
      outputWeight Φ hχF bF qo q₂ g x * φ (frameSection tF hχF bF qo x) := by
  rw [apply_eq_sum_frameCoeff_smul hχF hχF1 bF h ((ρ g).symm x)]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  conv_lhs => rw [eq_sum_smul_frameSection hχF hχF1 bF
    (Φ g x (frameSection tF hχF bF q₂ ((ρ g).symm x)))]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, outputWeight, mul_assoc]

omit [Fintype ιF] [Fintype κF] in
/-- The frame coefficients of `P h` are the sums of the matrix entries of `P` applied to the frame
coefficients of `h`. -/
private theorem frameCoeff_apply_eq_sum_sectionEntry (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (q₂ : ιF × κF) (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    frameCoeff tF hχF bF q₂ (P h) = ∑ q, sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2)
      (tF q₂.1) (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P
        (frameCoeff tE hχE bE q h) := by
  conv_lhs => rw [eq_sum_frameCoeff_smul hχE hχE1 bE h]
  simp only [map_sum, sectionEntry_apply_eq_cutoffFrameCoeff, frameCoeff, frameSection]

/-- **The moved operator in cut-off frames.** At `x`, a functional `φ` of the moved value
`Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))` is a finite sum of the terms
`c(g, x) ((ρ g)_* A) (D(g) u) (x) φ(e(x))`, where `A` is a matrix entry of `P`, `u` a frame
coefficient of `s`, `e` a cut-off frame section of `F`, and `c` and `D` the output and input
weights. -/
private theorem apply_apply_eq_sum (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1) (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    {D : ιE × κE → ιE × κE → G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ∀ q q₃ g y, D q q₃ g y = χE q.1 ((ρ g).symm y) • (bE.coord q.2).toContinuousLinearMap
      ((tE q.1).continuousLinearMapAt ℂ ((ρ g).symm y) (Ψ g y (frameSection tE hχE bE q₃ y))))
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g : G) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
    φ (Φ g x (P (σ g s) ((ρ g).symm x))) = ∑ q₂, ∑ q, ∑ q₃, ∑ qo,
      outputWeight Φ hχF bF qo q₂ g x * (ρ g).pushforwardOperator
        (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1) (χF q₂.1) (hχF q₂.1)
          (bF.coord q₂.2).toContinuousLinearMap P) (D q q₃ g * frameCoeff tE hχE bE q₃ s) x *
        φ (frameSection tF hχF bF qo x) := by
  rw [apply_apply_eq_sum_outputWeight (hχF := hχF) (bF := bF) hχF1 g x (P (σ g s)) φ]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [frameCoeff_apply_eq_sum_sectionEntry (hχE := hχE) (bE := bE) hχE1 P q₂ (σ g s),
    frameCoeff_eq_compRightComplexAlgEquiv hχE1 hσ hD, ContMDiffMap.coe_sum, Finset.sum_apply,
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
    (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1) (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    {D : ιE × κE → ιE × κE → G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ∀ q q₃ g y, D q q₃ g y = χE q.1 ((ρ g).symm y) • (bE.coord q.2).toContinuousLinearMap
      ((tE q.1).continuousLinearMapAt ℂ ((ρ g).symm y) (Ψ g y (frameSection tE hχE bE q₃ y))))
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    {A : ιF × κF → ιE × κE → ιE × κE → ιF × κF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ q₂ q q₃ qo u x, Integrable (fun g ↦ outputWeight Φ hχF bF qo q₂ g x *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1)
          (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P) (D q q₃ g * u) x) ν ∧
      A q₂ q q₃ qo u x = ∫ g, outputWeight Φ hχF bF qo q₂ g x *
        (ρ g).pushforwardOperator (sectionEntry (tE q.1) (χE q.1) (hχE q.1) (bE q.2) (tF q₂.1)
          (χF q₂.1) (hχF q₂.1) (bF.coord q₂.2).toContinuousLinearMap P) (D q q₃ g * u) x ∂ν)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
    Integrable (fun g ↦ φ (Φ g x (P (σ g s) ((ρ g).symm x)))) ν ∧
      φ ((∑ q₂, ∑ q, ∑ q₃, ∑ qo,
        (LinearMap.toSpanSingleton _ _ (frameSection tF hχF bF qo)).restrictScalars ℂ ∘ₗ
          A q₂ q q₃ qo ∘ₗ frameCoeff tE hχE bE q₃) s x) =
        ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν := by
  have hint (q₂ q q₃ qo) := (hA q₂ q q₃ qo (frameCoeff tE hχE bE q₃ s) x).1.mul_const
    (φ (frameSection tF hχF bF qo x))
  rw [funext fun g ↦ apply_apply_eq_sum (hχF := hχF) (bF := bF) hχE1 hχF1 hσ hD P g s x φ]
  refine ⟨integrable_finsetSum _ fun q₂ _ ↦ integrable_finsetSum _ fun q _ ↦
    integrable_finsetSum _ fun q₃ _ ↦ integrable_finsetSum _ fun qo _ ↦ hint q₂ q q₃ qo, ?_⟩
  rw [integral_finsetSum _ fun q₂ _ ↦ integrable_finsetSum _ fun q _ ↦
    integrable_finsetSum _ fun q₃ _ ↦ integrable_finsetSum _ fun qo _ ↦ hint q₂ q q₃ qo]
  simp only [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun q₃ _ ↦
    integrable_finsetSum _ fun qo _ ↦ hint q₂ q q₃ qo]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ fun q₃ _ ↦ integrable_finsetSum _ fun qo _ ↦ hint q₂ q q₃ qo]
  refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
  rw [integral_finsetSum _ fun qo _ ↦ hint q₂ q q₃ qo]
  refine Finset.sum_congr rfl fun qo _ ↦ ?_
  rw [integral_mul_const, ← (hA q₂ q q₃ qo _ x).2]
  simp [ContMDiffSection.smul_apply_of_normedAlgebra]

end Expansion

/-! ### The average -/

section Average

variable [TopologicalSpace G] [ChartedSpace HG G]

/-- **The average of a classical pseudodifferential operator between bundles over a compact group
is classical.** Let `M` be a compact manifold of positive dimension, `E` and `F` smooth complex
vector bundles of finite rank over `M`, and let a compact boundaryless manifold `G` with a group
structure act on `M` by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x` smooth. Let
`Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be fibre maps that are smooth in
trivializations jointly in `g` and the base point, and let `σ_g` move sections of `E` by
`(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For every finite measure `ν` on `G` and every classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m`, the average
`s ↦ (x ↦ ∫ Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x)) dν(g))`, read through every continuous linear
functional `φ` on `F_x` and with integrable integrand, is a classical pseudodifferential operator
of order `m`. For a smooth linear action of a compact Lie group on the bundles and its Haar
measure, this is the Haar average `∫ g ∘ P ∘ g⁻¹ dν(g)`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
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
  -- Cut-off frames of `E` and `F` from square partitions of unity subordinate to the base sets of
  -- trivializations.
  obtain ⟨ιE, _, cE, χE, hχE, hχE1⟩ := isCompact_univ.exists_sum_sq_eq_one
    𝓘(ℝ, CoordinateSpace n) (U := fun x ↦ (trivializationAt V E x).baseSet) fun x _ ↦
      (trivializationAt V E x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  obtain ⟨ιF, _, cF, χF, hχF, hχF1⟩ := isCompact_univ.exists_sum_sq_eq_one
    𝓘(ℝ, CoordinateSpace n) (U := fun x ↦ (trivializationAt W F x).baseSet) fun x _ ↦
      (trivializationAt W F x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  set tE : ιE → Trivialization V (π V E) := fun a ↦ trivializationAt V E (cE a)
  set tF : ιF → Trivialization W (π W F) := fun k ↦ trivializationAt W F (cF k)
  have hχE' (a : ιE) : tsupport (χE a) ⊆ (tE a).baseSet := (hχE a).2
  have hχF' (k : ιF) : tsupport (χF k) ⊆ (tF k).baseSet := (hχF k).2
  set bE := Module.finBasis ℂ V
  set bF := Module.finBasis ℂ W
  -- The input weights, smooth jointly in `g` and the base point.
  have hD (q q₃ : ιE × Fin (Module.finrank ℂ V)) :=
    contMDiff_smul_continuousLinearMapAt_symm_cutoffFrameSection hρ hΨ (tE q.1) (hχE' q.1)
      (bE.coord q.2).toContinuousLinearMap (tE q₃.1) (hχE' q₃.1) (bE q₃.2)
  set D : ιE × Fin (Module.finrank ℂ V) → ιE × Fin (Module.finrank ℂ V) → G →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun q q₃ g ↦
    ⟨_, (hD q q₃).comp ((contMDiff_const (c := g)).prodMk contMDiff_id)⟩
  -- The weighted Haar average of each term of the expansion of the moved operators.
  choose A hA hAeq using fun (q₂ : ιF × Fin (Module.finrank ℂ W))
      (q q₃ : ιE × Fin (Module.finrank ℂ V)) (qo : ιF × Fin (Module.finrank ℂ W)) ↦
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
      (c := outputWeight Φ hχF' bF qo q₂)
      (contMDiff_smul_continuousLinearMapAt_cutoffFrameSection hρ hΦ (tF qo.1) (hχF' qo.1)
        (bF.coord qo.2).toContinuousLinearMap (tF q₂.1) (hχF' q₂.1) (bF q₂.2))
      (D := D q q₃) ((hD q q₃).congr fun _ ↦ by simp [D, ContMDiffMap.coeFn_mk])
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 (tE q.1) (χE q.1) (hχE' q.1)
        (bE q.2) (tF q₂.1) (χF q₂.1) (hχF' q₂.1) (bF.coord q₂.2).toContinuousLinearMap)
  refine ⟨∑ q₂, ∑ q, ∑ q₃, ∑ qo,
    (LinearMap.toSpanSingleton _ _ (frameSection tF hχF' bF qo)).restrictScalars ℂ ∘ₗ
      A q₂ q q₃ qo ∘ₗ frameCoeff tE hχE' bE q₃,
    Submodule.sum_mem _ fun q₂ _ ↦ Submodule.sum_mem _ fun q _ ↦ Submodule.sum_mem _ fun q₃ _ ↦
      Submodule.sum_mem _ fun qo _ ↦
        toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
          (hA q₂ q q₃ qo) (tE q₃.1) (χE q₃.1) (hχE' q₃.1) _ _,
    integrable_and_apply_eq_integral ν (fun x ↦ hχE1 x (mem_univ x))
      (fun x ↦ hχF1 x (mem_univ x)) hσ (D := D) (fun _ _ _ _ ↦ by simp [D, frameSection]) P
      hAeq⟩

end Average

end TauCeti
