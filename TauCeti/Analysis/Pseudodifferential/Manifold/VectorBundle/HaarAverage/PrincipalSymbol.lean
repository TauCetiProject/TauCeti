/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The principal symbol of an average of operators between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, and `E`, `F` smooth complex vector bundles
of finite rank over `M`. Let `G` be a compact boundaryless manifold with a group structure, for
instance a compact Lie group, acting on `M` by diffeomorphisms `ρ g` with `(g, x) ↦ (ρ g)⁻¹ x`
smooth, and let `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be fibre maps
that are smooth in trivializations jointly in `g` and the base point. They move an operator
`P : Γ(E) → Γ(F)` to

`(g • P) s (x) = Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))`,

where `(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For a smooth action of `G` on `E` and `F` by linear
maps of the fibres covering `ρ`, `Φ_g` is the action of `g` on `F` and `Ψ_g` that of `g⁻¹` on `E`,
so that `g • P = g ∘ P ∘ g⁻¹`. For a finite measure `ν` on `G`, an operator `Q` is an **average**
of `P` when `φ (Q s x) = ∫ φ ((g • P) s x) dν(g)` for every smooth section `s` and every continuous
linear functional `φ` on `F_x`; for a Haar measure `ν` it is the Haar average, an equivariant
operator.

This file shows that the average of a classical pseudodifferential operator `P` of order `m` is
classical of order `m`, and that its principal symbol is the average of the principal symbol of
`P` moved by the action of `G` on the cotangent bundle and on the fibres:

`σ_m(Q)(x, ξ) = ∫ Φ_g(x) ∘ σ_m(P)((ρ g)⁻¹ x, ξ ∘ dρ_g) ∘ Ψ_g(x) dν(g)`,

read through linear functionals on `F_x`, since the fibres carry no norm. In particular averaging
fixes invariant principal symbols, up to the total mass `ν(G)`, and changes an operator with
invariant principal symbol only by an operator of order `m - 1`. So for the normalized Haar
measure, averaging makes an operator with invariant principal symbol equivariant without changing
its principal symbol. These are the bundle forms of the scalar statements, in the namespace
`TauCeti`, `integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`
and `sub_smul_mem_classicalPseudodifferentialOperators_of_apply_eq_integral_pushforwardOperator`.
For finite groups, where the average is a finite sum, the corresponding statements are in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Averaging`; the average of an operator
of order `-∞` between bundles over a compact group is constructed in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage`.

## Main results

* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`: the
  average of a classical pseudodifferential operator of order `m` is one.
* `integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral`,
  in the namespace `TauCeti`: its principal symbol is the average of the moved principal symbols.
* `TauCeti.sectionClassicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_eq`: averaging fixes
  invariant principal symbols, up to the factor `ν(G)`.
* `TauCeti.sub_smul_mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`:
  if the principal symbol of `P` is invariant, the average `Q` differs from `ν(G) P` by an operator
  of order `m - 1`.

## The argument

Fix cut-off frames `e_q` of `E` and `e'_p` of `F`, with coefficients `c_q` and `c'_p`, from square
partitions of unity, so that every section `h` of `E` is `∑ c_q(h) e_q`, and likewise for `F`. The
frame coefficients of a moved section are `c_q(σ_g (f s)) = (f ∘ ρ g) c_q(σ_g s)`. So, read through
a cut-off frame coefficient `χ ℓ(t' ·)` of `F`, the moved operator applied to `f s` is a finite sum

`χ(y) ℓ(t'_y ((g • P) (f s) y)) = ∑ c_p(g, y) ((ρ g)_* B_{pq}) (D_q(g) f) (y)`

of pushforwards of the scalar operators `B_{pq} = c'_p ∘ P ∘ (· e_q)`, classical of order `m`,
with the output weights `c_p(g, y) = χ(y) ℓ(t'_y (Φ_g(y) e'_p((ρ g)⁻¹ y)))` and the input weights
`D_q(g)(y) = c_q(σ_g s)((ρ g)⁻¹ y)`, both smooth on `G × M` by the hypotheses on `Φ` and `Ψ`. The
scalar operator `f ↦ χ ℓ(t' (Q (f s)))` is therefore a finite sum of weighted Haar averages of the
`B_{pq}`, which are classical of order `m` with the averaged principal symbols, by
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`
and `TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`.
The first fact makes `Q` classical by its scalar readings
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum`). For
the second, the principal symbol of `B_{pq}` at `(z, η)` is the frame coefficient `c'_p` of
`σ_m(P)(z, η) e_q(z)`, by
`TauCeti.classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton`, and summing the
frame expansions back at `z = (ρ g)⁻¹ x`, where `∑ D_q(g)(x) e_q(z) = Ψ_g(x) (s x)`, gives the
reading of `Φ_g(x) (σ_m(P)(z, ξ ∘ dρ_g) (Ψ_g(x) (s x)))`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles and their principal symbols).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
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
  {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- On a compact manifold, there are finitely many trivializations `tᵢ` of a fibre bundle and
smooth cutoffs `χᵢ` supported in their base sets with `∑ χᵢ² = 1`. -/
private theorem exists_sum_sq_eq_one_trivialization [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    [T2Space M] [CompactSpace M] (W₀ : Type*) [TopologicalSpace W₀] (F₀ : M → Type*)
    [TopologicalSpace (TotalSpace W₀ F₀)] [∀ x, TopologicalSpace (F₀ x)] [FiberBundle W₀ F₀] :
    ∃ (ι : Type u) (_ : Fintype ι) (t : ι → Trivialization W₀ (π W₀ F₀))
      (_ : ∀ i, MemTrivializationAtlas (t i)) (χ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯),
      (∀ i, tsupport (χ i) ⊆ (t i).baseSet) ∧ ∀ x, ∑ i, χ i x ^ 2 = 1 := by
  obtain ⟨ι, _, c, χ, hχ, hχ1⟩ := isCompact_univ.exists_sum_sq_eq_one
    𝓘(ℝ, CoordinateSpace n) (U := fun x ↦ (trivializationAt W₀ F₀ x).baseSet) fun x _ ↦
      (trivializationAt W₀ F₀ x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x)
  exact ⟨ι, inferInstance, fun i ↦ trivializationAt W₀ F₀ (c i), fun _ ↦ inferInstance, χ,
    fun i ↦ (hχ i).2, fun x ↦ hχ1 x (mem_univ x)⟩

/-! ### Smoothness of the weights -/

section Weight

variable [TopologicalSpace G] [ChartedSpace HG G]

/-- A function smooth where `x` lies in an open set `U` and `(ρ g)⁻¹ x` in an open set `U'`,
multiplied by cutoffs `χ x` and `χ' ((ρ g)⁻¹ x)` supported in `U` and `U'`, is smooth on all of
`G × M`. -/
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

variable [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] (t : ι → Trivialization W (π W F))
  [∀ i, MemTrivializationAtlas (t i)] {χ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ W)

/-- The cut-off frame section `χᵢ tᵢ⁻¹ bⱼ` for the index `q = (i, j)`. -/
private def frameSection (q : ι × κ) : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
  (t q.1).cutoffFrameSection (χ q.1) (hχ q.1) (b q.2)

/-- The cut-off frame coefficient `χᵢ bⱼ*(tᵢ ·)` for the index `q = (i, j)`. -/
private def frameCoeff (q : ι × κ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (t q.1).cutoffFrameCoeff (χ q.1) (hχ q.1) (b.coord q.2).toContinuousLinearMap

variable (hχ1 : ∀ x, ∑ i, χ i x ^ 2 = 1)
include hχ1

/-- A smooth section is the sum of the cut-off frame sections times its coefficients. -/
private theorem eq_sum_frameCoeff_smul (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    h = ∑ q, frameCoeff t hχ b q h • frameSection t hχ b q := by
  simpa [frameCoeff, frameSection, Fintype.sum_prod_type] using
    h.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection t χ hχ (fun x _ ↦ hχ1 x) b

/-- The value of a smooth section is the sum of the cut-off frame vectors times its coefficients. -/
private theorem apply_eq_sum_frameCoeff_smul (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (x : M) :
    h x = ∑ q, frameCoeff t hχ b q h x • frameSection t hχ b q x := by
  conv_lhs => rw [eq_sum_frameCoeff_smul t hχ b hχ1 h]
  simp [ContMDiffSection.coe_sum, ContMDiffSection.smul_apply_of_normedAlgebra]

/-- A vector of a fibre is the sum of the cut-off frame vectors times its coefficients
`χᵢ(x) bⱼ*(tᵢ,ₓ w)`. -/
private theorem eq_sum_smul_frameSection [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
    {x : M} (w : F x) :
    w = ∑ q, (χ q.1 x • (b.coord q.2).toContinuousLinearMap
      ((t q.1).continuousLinearMapAt ℂ x w)) • frameSection t hχ b q x := by
  obtain ⟨h, hh, hhx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, CoordinateSpace n) W ∞ w
  have := apply_eq_sum_frameCoeff_smul t hχ b hχ1 ⟨h, hh⟩ x
  simpa [frameCoeff, Bundle.Trivialization.cutoffFrameCoeff_apply, hhx] using this

end Frame

/-! ### The moved operator in cut-off frames -/

section Expansion

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ιE κE : Type*} [Fintype ιE] [Fintype κE] {tE : ιE → Trivialization V (π V E)}
  [∀ a, MemTrivializationAtlas (tE a)] {χE : ιE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hχE : ∀ a, tsupport (χE a) ⊆ (tE a).baseSet) (bE : Module.Basis κE ℂ V)
  {ιF κF : Type*} [Fintype ιF] [Fintype κF] {tF : ιF → Trivialization W (π W F)}
  [∀ k, MemTrivializationAtlas (tF k)] {χF : ιF → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hχF : ∀ k, tsupport (χF k) ⊆ (tF k).baseSet) (bF : Module.Basis κF ℂ W)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- Moving a section `f s` multiplies the moved section `σ_g s` by `f ∘ ρ g`. -/
private theorem smul_moved (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) (g : G)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    σ g (f • s) = (ρ g).compRightComplexAlgEquiv f • σ g s := by
  ext z
  obtain ⟨y, rfl⟩ : ∃ y, (ρ g).symm y = z := ⟨ρ g z, (ρ g).symm_apply_apply z⟩
  rw [ContMDiffSection.smul_apply_of_normedAlgebra, hσ, hσ,
    Diffeomorph.compRightComplexAlgEquiv_apply, (ρ g).apply_symm_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, map_smul]

variable (ρ σ) in
/-- The input weight `D_q(g) : y ↦ χᵢ((ρ g)⁻¹ y) bⱼ*(tᵢ (σ_g s ((ρ g)⁻¹ y)))`, the frame
coefficient of index `q = (i, j)` of the moved section `σ_g s`, read at `(ρ g)⁻¹ y`. -/
private def inputWeight (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (q : ιE × κE) (g : G) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  (ρ g).compRightComplexAlgEquiv.symm (frameCoeff tE hχE bE q (σ g s))

/-- **The moved operator in cut-off frames.** At `y`, a functional `φ` of the moved value
`Φ_g(y) (P (σ_g (f s)) ((ρ g)⁻¹ y))` is a finite sum of the terms
`φ(Φ_g(y) e'_p((ρ g)⁻¹ y)) ((ρ g)_* B_{pq}) (D_q(g) f) (y)`, where `B_{pq} = c'_p ∘ P ∘ (· e_q)`
pairs the cut-off frame section `e_q` of `E` with the cut-off frame coefficient `c'_p` of `F`. -/
private theorem apply_apply_smul_eq_sum (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1) (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (g : G) (y : M) (φ : F y →L[ℂ] ℂ) :
    φ (Φ g y (P (σ g (f • s)) ((ρ g).symm y))) = ∑ p, ∑ q,
      φ (Φ g y (frameSection tF hχF bF p ((ρ g).symm y))) *
        (ρ g).pushforwardOperator (frameCoeff tF hχF bF p ∘ₗ P ∘ₗ
          (LinearMap.toSpanSingleton _ _ (frameSection tE hχE bE q)).restrictScalars ℂ)
          (inputWeight ρ σ hχE bE s q g * f) y := by
  rw [apply_eq_sum_frameCoeff_smul tF hχF bF hχF1 (P (σ g (f • s))) ((ρ g).symm y)]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_lhs => rw [eq_sum_frameCoeff_smul tE hχE bE hχE1 (σ g (f • s))]
  simp only [map_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Diffeomorph.pushforwardOperator_apply_apply, map_mul, inputWeight, AlgEquiv.apply_symm_apply,
    smul_moved hσ]
  simp only [frameCoeff, Bundle.Trivialization.cutoffFrameCoeff_smul_of_normedAlgebra,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]
  rw [mul_comm ((ρ g).compRightComplexAlgEquiv f), mul_comm]

omit [Fintype κE] in
/-- **The input weights are smooth.** For a smooth section `s`, the input weight
`(g, y) ↦ D_q(g)(y)` is smooth on `G × M`. -/
private theorem contMDiff_inputWeight [Finite κE] [TopologicalSpace G] [ChartedSpace HG G]
    (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1)
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (q : ιE × κE) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : G × M ↦ inputWeight ρ σ hχE bE s q p.1 p.2 := by
  have := Fintype.ofFinite κE
  -- Expand `s y` in the cut-off frames: each term is a smooth coefficient of `s` times the input
  -- weight of a frame section, which is smooth.
  have hterm (q' : ιE × κE) : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : G × M ↦ frameCoeff tE hχE bE q' s p.2 * (χE q.1 ((ρ p.1).symm p.2) •
        (bE.coord q.2).toContinuousLinearMap ((tE q.1).continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
          (Ψ p.1 p.2 ((tE q'.1).cutoffFrameSection (χE q'.1) (hχE q'.1) (bE q'.2) p.2)))) :=
    ((frameCoeff tE hχE bE q' s).contMDiff.comp contMDiff_snd).mul
      (contMDiff_smul_continuousLinearMapAt_symm_cutoffFrameSection hρ hΨ (tE q.1) (hχE q.1)
        (bE.coord q.2).toContinuousLinearMap (tE q'.1) (hχE q'.1) (bE q'.2))
  refine (contMDiff_finsetSum (t := Finset.univ) fun q' _ ↦ hterm q').congr fun p ↦ ?_
  have hs := apply_eq_sum_frameCoeff_smul tE hχE bE hχE1 s p.2
  simp only [inputWeight, Diffeomorph.compRightComplexAlgEquiv_symm_apply, frameCoeff,
    Bundle.Trivialization.cutoffFrameCoeff_apply, hσ]
  rw [congrArg (Ψ p.1 p.2) hs]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_eq_mul, frameSection, frameCoeff,
    Bundle.Trivialization.cutoffFrameCoeff_apply, Complex.real_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable (Φ) in
/-- The output weight `c_p(g, y) = χ(y) ℓ(t'_y (Φ_g(y) e'_p((ρ g)⁻¹ y)))`: the value at `y` of the
cut-off frame coefficient `χ ℓ(t' ·)` on the moved cut-off frame vector of index `p` of `F`. -/
private def outputWeight (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (ℓ : W →L[ℂ] ℂ) (p : ιF × κF) (g : G) (y : M) : ℂ :=
  χ y • ℓ (t'.continuousLinearMapAt ℂ y (Φ g y (frameSection tF hχF bF p ((ρ g).symm y))))

/-- **The reading of an average as a sum of weighted Haar averages.** Let `Q` be the average of
`P`. If the scalar operators `A_{pq}` are the weighted Haar averages, with the output weights `c_p`
and the input weights `D_q`, of the operators `B_{pq} = c'_p ∘ P ∘ (· e_q)` pairing the cut-off
frames of `E` and `F`, then the reading `f ↦ χ ℓ(t' (Q (f s)))` of `Q` is `∑ A_{pq}`. -/
private theorem cutoffFrameCoeff_comp_comp_toSpanSingleton_eq_sum [MeasurableSpace G]
    {ν : Measure G} (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1) (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ),
      φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    {A : ιF × κF → ιE × κE → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ p q u y, Integrable (fun g ↦ outputWeight Φ hχF bF t' (χ := χ) ℓ p g y *
        (ρ g).pushforwardOperator (frameCoeff tF hχF bF p ∘ₗ P ∘ₗ
          (LinearMap.toSpanSingleton _ _ (frameSection tE hχE bE q)).restrictScalars ℂ)
          (inputWeight ρ σ hχE bE s q g * u) y) ν ∧
      A p q u y = ∫ g, outputWeight Φ hχF bF t' (χ := χ) ℓ p g y *
        (ρ g).pushforwardOperator (frameCoeff tF hχF bF p ∘ₗ P ∘ₗ
          (LinearMap.toSpanSingleton _ _ (frameSection tE hχE bE q)).restrictScalars ℂ)
          (inputWeight ρ σ hχE bE s q g * u) y ∂ν) :
    t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ Q ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ =
      ∑ p, ∑ q, A p q := by
  refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun y ↦ ?_
  -- Read `Q` at `y` through the functional `φ = χ(y) ℓ(t'_y ·)`, and expand the moved operators.
  have hφ := hQ (f • s) y (χ y • (ℓ.comp (t'.continuousLinearMapAt ℂ y)))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hφ
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, Bundle.Trivialization.cutoffFrameCoeff_apply, hφ,
    LinearMap.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
  have hexp (g : G) := apply_apply_smul_eq_sum (Φ := Φ) hχE bE hχF bF hχE1 hχF1 hσ P s f g y
    (χ y • (ℓ.comp (t'.continuousLinearMapAt ℂ y)))
  simp only [smul_apply, ContinuousLinearMap.comp_apply] at hexp
  simp only [outputWeight] at hA
  simp_rw [hexp]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hA p q f y).1]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ (hA p q f y).1]
  exact Finset.sum_congr rfl fun q _ ↦ (hA p q f y).2.symm

/-- **Recombining the frame expansions.** For a linear map `L : E_z → F_z` at `z = (ρ g)⁻¹ x`,
the sum over the cut-off frames of the output weights, the frame coefficients of `L` on the frame
vectors of `E` and the input weights is the reading `χ(x) ℓ(t'ₓ (Φ_g(x) (L (Ψ_g(x) (s x)))))`. -/
private theorem sum_sum_outputWeight_mul_mul_inputWeight [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    [T2Space M] (hχE1 : ∀ x, ∑ a, χE a x ^ 2 = 1) (hχF1 : ∀ x, ∑ k, χF k x ^ 2 = 1)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (ℓ : W →L[ℂ] ℂ) (g : G) (x : M)
    (L : E ((ρ g).symm x) →ₗ[ℂ] F ((ρ g).symm x)) :
    ∑ p, ∑ q, outputWeight Φ hχF bF t' (χ := χ) ℓ p g x *
        ((χF p.1 ((ρ g).symm x) : ℂ) * (bF.coord p.2).toContinuousLinearMap
          ((tF p.1).continuousLinearMapAt ℂ ((ρ g).symm x)
            (L (frameSection tE hχE bE q ((ρ g).symm x))))) *
        inputWeight ρ σ hχE bE s q g x =
      χ x • ℓ (t'.continuousLinearMapAt ℂ x (Φ g x (L (Ψ g x (s x))))) := by
  -- Expand `Ψ_g(x) (s x) = σ_g s ((ρ g)⁻¹ x)` in the cut-off frames of `E`, with the input
  -- weights as coefficients.
  have hin : Ψ g x (s x) = ∑ q, inputWeight ρ σ hχE bE s q g x •
      frameSection tE hχE bE q ((ρ g).symm x) := by
    rw [← hσ, apply_eq_sum_frameCoeff_smul tE hχE bE hχE1 (σ g s) ((ρ g).symm x)]
    simp [inputWeight]
  rw [hin]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  -- Expand the image under `L` of each frame vector of `E` in the cut-off frames of `F`.
  conv_rhs => rw [eq_sum_smul_frameSection tF hχF bF hχF1
    (L (frameSection tE hχE bE q ((ρ g).symm x)))]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.smul_sum, outputWeight]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Complex.real_smul]
  ring

end Expansion

/-! ### The principal symbol of the average -/

section Average

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℝ EG]
  [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G)
  [IsFiniteMeasure ν] {m : ℝ}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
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
  (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hQ : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν)
include hρ hΦ hΨ hσ hP hQ

/-- **Reading the average along a section.** Let `Q` be the average of a classical
pseudodifferential operator `P` of order `m`. For a smooth section `s` of `E` and a cut-off frame
coefficient `χ ℓ(t' ·)` of `F`, the scalar operator `f ↦ χ ℓ(t' (Q (f s)))` is a classical
pseudodifferential operator of order `m`, whose principal symbol at `(x, ξ)` is the average of the
readings `χ(x) ℓ(t'ₓ (Φ_g(x) (σ_m(P)((ρ g)⁻¹ x, ξ ∘ dρ_g) (Ψ_g(x) (s x)))))`. -/
private theorem mem_and_classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] {χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) :
    t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ Q ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ ∈
        classicalPseudodifferentialOperators m ∧
      ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        Integrable (fun g ↦ χ x • ℓ (t'.continuousLinearMapAt ℂ x (Φ g x
          (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
            (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
              ((ρ g).symm x))) (Ψ g x (s x)))))) ν ∧
        classicalPrincipalSymbol m (t'.cutoffFrameCoeff χ hχ ℓ ∘ₗ Q ∘ₗ
            (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) x ξ =
          ∫ g, χ x • ℓ (t'.continuousLinearMapAt ℂ x (Φ g x
            (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
              (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g)
                ((ρ g).symm x))) (Ψ g x (s x))))) ∂ν := by
  -- Cut-off frames of `E` and `F` from square partitions of unity subordinate to the base sets of
  -- trivializations.
  obtain ⟨ιE, _, tE, _, χE, hχE', hχE1'⟩ := exists_sum_sq_eq_one_trivialization (n := n) V E
  obtain ⟨ιF, _, tF, _, χF, hχF', hχF1'⟩ := exists_sum_sq_eq_one_trivialization (n := n) W F
  set bE := Module.finBasis ℂ V
  set bF := Module.finBasis ℂ W
  -- The reading of `Q` is the sum of the weighted Haar averages `A p q` of the scalar operators
  -- `B p q` pairing the cut-off frames, with the output and input weights, which are smooth.
  have hB (p : ιF × Fin (Module.finrank ℂ W)) (q : ιE × Fin (Module.finrank ℂ V)) :
      frameCoeff tF hχF' bF p ∘ₗ P ∘ₗ
        (LinearMap.toSpanSingleton _ _ (frameSection tE hχE' bE q)).restrictScalars ℂ ∈
          classicalPseudodifferentialOperators m :=
    cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators _ _ _ _ hP _
  have hc (p : ιF × Fin (Module.finrank ℂ W)) :=
    contMDiff_smul_continuousLinearMapAt_cutoffFrameSection hρ hΦ t' hχ ℓ (tF p.1) (hχF' p.1)
      (bF p.2)
  have hD (q : ιE × Fin (Module.finrank ℂ V)) := contMDiff_inputWeight hχE' bE hχE1' hρ hΨ hσ s q
  choose A hA hAeq using fun p q ↦
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
      (c := outputWeight Φ hχF' bF t' (χ := χ) ℓ p) (hc p) (hD q) (hB p q)
  have heq := cutoffFrameCoeff_comp_comp_toSpanSingleton_eq_sum hχE' bE hχF' bF hχE1' hχF1' hσ hQ
    s t' hχ ℓ hAeq
  refine ⟨heq ▸ sum_mem fun p _ ↦ sum_mem fun q _ ↦ hA p q, fun x ξ ↦ ?_⟩
  -- The principal symbol of each `A p q` is the weighted average of that of `B p q`.
  have hσA (p q) :=
    integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral ν hρ
      (hc p) (hD q) (hB p q) (fun u y ↦ (hAeq p q u y).2) x ξ
  -- Recombined, the integrands are the readings of the moved principal symbols.
  have hrec (g : G) := sum_sum_outputWeight_mul_mul_inputWeight (Φ := Φ) hχE' bE hχF' bF hχE1'
    hχF1' hσ s t' (χ := χ) ℓ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x))))
  simp only [frameCoeff, classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton hP]
    at hσA
  have hint (p) := integrable_finsetSum Finset.univ fun q _ ↦ (hσA p q).1
  refine ⟨(integrable_finsetSum Finset.univ fun p _ ↦ hint p).congr (.of_forall hrec), ?_⟩
  rw [heq, classicalPrincipalSymbol_sum _ fun p _ ↦ sum_mem fun q _ ↦ hA p q,
    ← integral_congr_ae (.of_forall hrec), integral_finsetSum _ fun p _ ↦ hint p]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [classicalPrincipalSymbol_sum _ fun q _ ↦ hA p q, integral_finsetSum _ fun q _ ↦ (hσA p q).1]
  exact Finset.sum_congr rfl fun q _ ↦ (hσA p q).2

/-- **The average of a classical pseudodifferential operator between bundles is classical.** Let
`M` be a compact manifold of positive dimension and `G` a compact boundaryless manifold with a
group structure acting on `M` by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x` smooth. Let
`Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be fibre maps that are smooth in
trivializations jointly in `g` and the base point, and let `σ_g` move sections of `E` by
`(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. If `P` is a classical pseudodifferential operator of order
`m` and `Q` is its average for a finite measure `ν` on `G`, read through every continuous linear
functional `φ` on `F_x`,

`φ (Q s x) = ∫ φ (Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))) dν(g)`,

then `Q` is a classical pseudodifferential operator of order `m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral :
    Q ∈ sectionClassicalPseudodifferentialOperators m :=
  mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum
    (IsSectionProperlySupported.of_compactSpace Q) fun s _ _ _ t' _ χ hχ ℓ ↦
      ⟨1, fun _ ↦ 1, fun _ ↦ t'.cutoffFrameCoeff χ hχ ℓ, fun _ ↦
        (mem_and_classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton ν hρ hΦ hΨ hσ
          hP hQ s t' hχ ℓ).1,
        fun _ r x hr ↦ by simp [Bundle.Trivialization.cutoffFrameCoeff_apply, hr],
        fun r x _ ↦ by simp⟩

/-- **The principal symbol of an average of operators between bundles.** In the setting of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`, the
principal symbol of the average `Q` of `P` is the average of the principal symbol of `P` moved by
the action of `G` on the cotangent bundle and on the fibres: for every covector `ξ ∈ T*ₓM`, every
`w ∈ E_x` and every linear functional `φ` on `F_x`, the integrand below is integrable and

`φ (σ_m(Q)(x, ξ) w) = ∫ φ (Φ_g(x) (σ_m(P)((ρ g)⁻¹ x, ξ ∘ dρ_g) (Ψ_g(x) w))) dν(g)`.

This is the bundle form of
`TauCeti.integrable_and_classicalPrincipalSymbol_eq_integral_mul_of_forall_apply_eq_integral`. -/
theorem integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x) (φ : F x →L[ℂ] ℂ) :
    Integrable (fun g ↦ φ (Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        (Ψ g x w)))) ν ∧
      φ (sectionClassicalPrincipalSymbol m Q x ξ w) =
        ∫ g, φ (Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
          (Ψ g x w))) ∂ν := by
  -- Read the principal symbols along a section `s` through `w`, with the cut-off frame
  -- coefficient `χ φ(t'⁻¹ ·)` of the trivialization `t'` of `F` at `x`, where `χ = 1` near `x`.
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, CoordinateSpace n) V ∞ w
  set t' := trivializationAt W F x
  have hx : x ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x
  obtain ⟨χ, hχ, hχx⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (t'.open_baseSet.mem_nhds hx)
  obtain ⟨-, h⟩ := mem_and_classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton ν
    hρ hΦ hΨ hσ hP hQ ⟨s, hs⟩ t' hχ (φ.comp (t'.symmL ℂ x))
  obtain ⟨hint, heq⟩ := h x ξ
  rw [classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton
    (mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral ν hρ hΦ hΨ hσ hP
      hQ)] at heq
  simp only [ContMDiffSection.coeFn_mk, hsx, ContinuousLinearMap.comp_apply,
    t'.symmL_continuousLinearMapAt hx, hχx.self_of_nhds, one_smul, Complex.ofReal_one, one_mul]
    at hint heq
  exact ⟨hint, heq⟩

/-- **Averaging fixes invariant principal symbols.** In the setting of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`, if the
principal symbol of `P` is invariant under the actions,
`Φ_g(x) ∘ σ_m(P)((ρ g)⁻¹ x, ξ ∘ dρ_g) ∘ Ψ_g(x) = σ_m(P)(x, ξ)`, then the principal symbol of the
average `Q` of `P` is `ν(G) σ_m(P)`. For a probability measure `ν`, such as the normalized Haar
measure, `Q` has the same principal symbol as `P`. -/
theorem sectionClassicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_eq
    (hinv : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        (Ψ g x w)) = sectionClassicalPrincipalSymbol m P x ξ w)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m Q x ξ =
      (ν.real univ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ := by
  -- Compare the two sides through the functionals `ℓ ∘ t'ₓ`, for the trivialization `t'` at `x`.
  set t' := trivializationAt W F x
  have hx : x ∈ t'.baseSet := FiberBundle.mem_baseSet_trivializationAt W F x
  have hinj : Function.Injective (t'.continuousLinearMapAt ℂ x) := fun a b h ↦ by
    rw [← t'.symmL_continuousLinearMapAt (R := ℂ) hx a, h, t'.symmL_continuousLinearMapAt hx b]
  refine LinearMap.ext fun w ↦ hinj ((SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_)
  have h :=
    (integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral ν
      hρ hΦ hΨ hσ hP hQ x ξ w (ℓ.comp (t'.continuousLinearMapAt ℂ x))).2
  simp only [ContinuousLinearMap.comp_apply, hinv, integral_const] at h
  rw [h, LinearMap.smul_apply, map_smul, map_smul, Complex.real_smul, smul_eq_mul]

/-- **Averaging changes an operator with invariant principal symbol only in lower order.** In the
setting of `TauCeti.sectionClassicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_eq`, the
average `Q` of `P` differs from `ν(G) P` by an operator of order `m - 1`. For a probability measure
`ν`, averaging thus makes `P` equivariant without changing its principal symbol, and keeps it
elliptic when `P` is. -/
theorem sub_smul_mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral
    (hinv : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      Φ g x (sectionClassicalPrincipalSymbol m P ((ρ g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (ρ g) ((ρ g).symm x)))
        (Ψ g x w)) = sectionClassicalPrincipalSymbol m P x ξ w) :
    Q - (ν.real univ : ℂ) • P ∈ sectionClassicalPseudodifferentialOperators (m - 1) :=
  sub_mem_sectionClassicalPseudodifferentialOperators_of_sectionClassicalPrincipalSymbol_eq
    (mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral ν hρ hΦ hΨ hσ hP
      hQ) (Submodule.smul_mem _ _ hP) fun x ξ ↦ by
    rw [sectionClassicalPrincipalSymbol_eq_measureReal_univ_smul_of_forall_eq ν hρ hΦ hΨ hσ hP hQ
      hinv, sectionClassicalPrincipalSymbol_smul hP]

end Average

end TauCeti
