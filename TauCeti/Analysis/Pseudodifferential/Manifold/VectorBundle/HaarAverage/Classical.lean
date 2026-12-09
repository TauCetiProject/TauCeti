/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Haar averages of classical pseudodifferential operators between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, and let `E`, `F` be smooth complex vector
bundles of finite rank over `M`. Let a compact boundaryless manifold `G` with a group structure,
for instance a compact Lie group, act on `M` by diffeomorphisms `ρ g`, with `(g, x) ↦ (ρ g)⁻¹ x`
smooth on `G × M`, and let `ν` be a finite measure on `G`, such as its normalized Haar measure.
Let `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be continuous linear fibre
maps which, read in trivializations, are smooth jointly in `g` and the base point. They move an
operator `P : Γ(E) → Γ(F)` to

`(g • P) s (x) = Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))`,

where `σ_g s` is the section with `(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For a smooth action of
`G` on `E` and `F` by linear maps of the fibres covering `ρ`, `Φ_g` is the action of `g` on `F`
and `Ψ_g` that of `g⁻¹` on `E`, so that `g • P = g ∘ P ∘ g⁻¹`, and the average `∫ g • P dν(g)` is
the Haar average of `P`, an equivariant operator when `ν` is a Haar measure.

* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral`:
  **the average of a classical pseudodifferential operator of order `m` between bundles is a
  classical pseudodifferential operator of order `m`**: there is an operator `Q` in
  `TauCeti.sectionClassicalPseudodifferentialOperators m` with
  `φ (Q s x) = ∫ φ ((g • P) s x) dν(g)`, the integrand being integrable, for every smooth section
  `s` and every continuous linear functional `φ` on `F_x`. The fibres of `F` carry no norm, so the
  average is read weakly; it determines `Q`, since such functionals separate the points of a fibre.

This is the bundle form of
`TauCeti.exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_pushforwardOperator` for
operators on functions, and the classical counterpart of
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral` for
operators of order `-∞`. It is how an operator between bundles is made equivariant by averaging
over a compact group without changing its order.

## The argument

On the compact manifold `M`, finitely many cut-off frames `eₐ = ψᵢ tᵢ⁻¹ bₖ` of `E`, with cut-off
frame coefficients `fₐ = χᵢ bₖ*(tᵢ ·)`, expand every section: `s = ∑ₐ fₐ(s) eₐ`
(`IsCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply`). Likewise cut-off
frames `e'_b` with coefficients `f'_b` expand the sections of `F`. So
`P s = ∑_{a, b} A_{a b} (fₐ s) e'_b`, with the matrix entries `A_{a b} = f'_b ∘ P ∘ (· eₐ)` of `P`
(`TauCeti.sectionEntry`), which are classical of order `m`.

Moving `P` along `g`, the coefficient `fₐ(σ_g s)` is the composite with `ρ g` of the combination
`∑_{a'} D_{a a'}(g, ·) f_{a'}(s)`, where `D_{a a'}(g, y)` is the `fₐ`-coefficient of
`Ψ_g(y) (e_{a'} y)` at `(ρ g)⁻¹ y`. The moved output frame vectors `Φ_g(x) (e'_b ((ρ g)⁻¹ x))` are
the combinations `∑_{b'} c_{b' b}(g, x) e'_{b'}(x)`. Both weights are smooth in `g` and the point,
since `Φ` and `Ψ` are. Hence

`(g • P) s (x) = ∑ c_{b' b}(g, x) ((ρ g)_* A_{a b}) (D_{a a'}(g, ·) f_{a'}(s)) (x) e'_{b'}(x)`,

a finite sum of weighted pushforwards of scalar classical operators. The weighted Haar average
`Q_{a b a' b'}` of each of them is classical of order `m`
(`exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator`),
so the operator `s ↦ Q_{a b a' b'}(f_{a'}(s)) e'_{b'}` is classical of order `m` between the
bundles
(`toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators`),
and `Q` is the sum of these operators.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (the classical
  operators between bundles are those whose matrix entries in local frames are classical).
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
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}

/-! ### Smoothness of the weights -/

/-- A function on `G × M` that is smooth where `p.2 ∈ A` and `(ρ p.1)⁻¹ p.2 ∈ B`, multiplied by
cutoffs `a(p.2)` and `b((ρ p.1)⁻¹ p.2)` supported in `A` and in `B`, is smooth. -/
private theorem contMDiff_cutoff_mul_symm_smul
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2) {A B : Set M} (hA : IsOpen A) (hB : IsOpen B)
    {L : G × M → ℂ}
    (hL : ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ L
      {p | p.2 ∈ A ∧ (ρ p.1).symm p.2 ∈ B})
    (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (ha : tsupport a ⊆ A) (hb : tsupport b ⊆ B) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : G × M ↦ (a p.2 * b ((ρ p.1).symm p.2)) • L p := by
  have hc : Continuous fun p : G × M ↦ (ρ p.1).symm p.2 := hρ.continuous
  refine hL.contMDiff_smul_of_tsupport_subset ((hA.preimage continuous_snd).inter
    (hB.preimage hc)) ((a.contMDiff.comp contMDiff_snd).mul (b.contMDiff.comp hρ)).contMDiffOn ?_
  -- The support of the cutoff lies in the closed set where both cutoffs are in their supports.
  refine (closure_minimal (fun p hp ↦ ?_) (((isClosed_tsupport a).preimage continuous_snd).inter
    ((isClosed_tsupport b).preimage hc))).trans fun p hp ↦ ⟨ha hp.1, hb hp.2⟩
  obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.1 hp
  exact ⟨subset_tsupport _ ha0, subset_tsupport _ hb0⟩

variable [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- The coefficients `χ(x) ℓ(t'ₓ (Φ_g(x) (e' ((ρ g)⁻¹ x))))` of the moved cut-off frame sections
`e' = ψ t⁻¹ w` of `F` are smooth in `(g, x)`. -/
private theorem contMDiff_outputWeight
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (w : W)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦
      χ p.2 • ℓ (t'.continuousLinearMapAt ℂ p.2
        (Φ p.1 p.2 (t.cutoffFrameSection ψ hψ w ((ρ p.1).symm p.2)))) := by
  refine (contMDiff_cutoff_mul_symm_smul hρ t'.open_baseSet t.open_baseSet
    ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn (hΦ t t' w)) χ ψ hχ hψ).congr fun p ↦ ?_
  rw [← ContinuousLinearMap.comp_apply ℓ, ← ContinuousLinearMap.comp_apply (ℓ.comp _),
    t.apply_cutoffFrameSection]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.real_smul]
  push_cast
  ring

/-- The coefficients `χ((ρ g)⁻¹ y) ℓ(t'_{(ρ g)⁻¹ y} (Ψ_g(y) (e y)))` of the moved cut-off frame
sections `e = ψ t⁻¹ v` of `E` are smooth in `(g, y)`. -/
private theorem contMDiff_inputWeight
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ) :
    ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ fun p : G × M ↦
      χ ((ρ p.1).symm p.2) • ℓ (t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
        (Ψ p.1 p.2 (t.cutoffFrameSection ψ hψ v p.2))) := by
  refine (contMDiff_cutoff_mul_symm_smul hρ t.open_baseSet t'.open_baseSet
    ((ℓ.restrictScalars ℝ).contMDiff.comp_contMDiffOn (hΨ t t' v)) ψ χ hψ hχ).congr fun p ↦ ?_
  rw [← ContinuousLinearMap.comp_apply ℓ, ← ContinuousLinearMap.comp_apply (ℓ.comp _),
    t.apply_cutoffFrameSection]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.real_smul]
  push_cast
  ring

/-! ### Expansions in cut-off frames -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W]

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ V] in
/-- If finitely many cut-off frames `ψᵢ tᵢ⁻¹ bⱼ` with coefficients `χᵢ bⱼ*(tᵢ ·)` expand every
section of `F`, they expand every vector `w ∈ F_x`, with the coefficients `χᵢ(x) bⱼ*(tᵢ w)`. -/
private theorem eq_sum_smul_cutoffFrameSection_of_forall {ι κ : Type*} [Fintype ι] [Fintype κ]
    {t : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t i)]
    {χ ψ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet}
    {hψ : ∀ i, tsupport (ψ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ W}
    (hF : ∀ (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      (∑ i, ∑ j, (t i).cutoffFrameCoeff (χ i) (hχ i) (b.coord j).toContinuousLinearMap h •
        (t i).cutoffFrameSection (ψ i) (hψ i) (b j)) x = h x)
    {x : M} (w : F x) :
    w = ∑ i, ∑ j, (χ i x • (b.coord j) ((t i).continuousLinearMapAt ℂ x w) : ℂ) •
      (t i).cutoffFrameSection (ψ i) (hψ i) (b j) x := by
  obtain ⟨h, hh, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) (n := ∞) x w Filter.univ_mem
  rw [← hh]
  conv_lhs => rw [← hF h x]
  simp [ContMDiffSection.coe_sum, Finset.sum_apply, ContMDiffSection.smul_apply_of_normedAlgebra]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] in
/-- **An operator in cut-off frames.** If finitely many cut-off frames `eₐ` with coefficients `fₐ`
expand every section of `E`, and cut-off frames `e'_b` with coefficients `f'_b` expand every section
of `F`, then every operator `R : Γ(E) → Γ(F)` is `R u = ∑_{a, b} A_{a b} (fₐ u) e'_b`, with the
matrix entries `A_{a b} = f'_b ∘ R ∘ (· eₐ)` of `R`. -/
private theorem apply_eq_sum_sectionEntry {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {χ ψ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet}
    {hψ : ∀ i, tsupport (ψ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
    (hE : ∀ (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) x,
      (∑ i, ∑ j, (t i).cutoffFrameCoeff (χ i) (hχ i) (b.coord j).toContinuousLinearMap h •
        (t i).cutoffFrameSection (ψ i) (hψ i) (b j)) x = h x)
    {t' : ι' → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    {χ' ψ' : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ' : ∀ i, tsupport (χ' i) ⊆ (t' i).baseSet} {hψ' : ∀ i, tsupport (ψ' i) ⊆ (t' i).baseSet}
    {b' : Module.Basis κ' ℂ W}
    (hF : ∀ (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      (∑ i, ∑ j, (t' i).cutoffFrameCoeff (χ' i) (hχ' i) (b'.coord j).toContinuousLinearMap h •
        (t' i).cutoffFrameSection (ψ' i) (hψ' i) (b' j)) x = h x)
    (R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : M) :
    R u y = ∑ β : ι' × κ', ∑ α : ι × κ,
      sectionEntry (t α.1) (ψ α.1) (hψ α.1) (b α.2) (t' β.1) (χ' β.1) (hχ' β.1)
          (b'.coord β.2).toContinuousLinearMap R
          ((t α.1).cutoffFrameCoeff (χ α.1) (hχ α.1) (b.coord α.2).toContinuousLinearMap u) y •
        (t' β.1).cutoffFrameSection (ψ' β.1) (hψ' β.1) (b' β.2) y := by
  have hu : u = ∑ i, ∑ j, (t i).cutoffFrameCoeff (χ i) (hχ i) (b.coord j).toContinuousLinearMap u •
      (t i).cutoffFrameSection (ψ i) (hψ i) (b j) :=
    ContMDiffSection.ext fun x ↦ (hE u x).symm
  -- Each frame coefficient of `R u` is the sum of the entries of `R` on the coefficients of `u`.
  have hc (i : ι') (j : κ') :
      (t' i).cutoffFrameCoeff (χ' i) (hχ' i) (b'.coord j).toContinuousLinearMap (R u) =
        ∑ α : ι × κ, sectionEntry (t α.1) (ψ α.1) (hψ α.1) (b α.2) (t' i) (χ' i) (hχ' i)
          (b'.coord j).toContinuousLinearMap R
          ((t α.1).cutoffFrameCoeff (χ α.1) (hχ α.1) (b.coord α.2).toContinuousLinearMap u) := by
    conv_lhs => rw [hu]
    rw [Fintype.sum_prod_type]
    simp only [map_sum, sectionEntry_apply_eq_cutoffFrameCoeff]
  rw [← hF (R u) y, Fintype.sum_prod_type]
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, hc, Finset.sum_smul]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [FiniteDimensional ℂ W]
  [TopologicalSpace G] in
/-- **Frame coefficients of a moved section.** Let `σ_g` move the sections of `E` by
`(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`, and let cut-off frames `eₐ` with coefficients `fₐ` expand
every section of `E`. A cut-off frame coefficient `χ₀ ℓ(t₀ ·)` of `σ_g s` at `(ρ g)⁻¹ y` is the
combination of the coefficients `fₐ(s)(y)` with the weights
`χ₀((ρ g)⁻¹ y) ℓ(t₀ (Ψ_g(y) (eₐ y)))`. -/
private theorem cutoffFrameCoeff_apply_symm_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {χ ψ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet}
    {hψ : ∀ i, tsupport (ψ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
    (hE : ∀ (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) x,
      (∑ i, ∑ j, (t i).cutoffFrameCoeff (χ i) (hχ i) (b.coord j).toContinuousLinearMap h •
        (t i).cutoffFrameSection (ψ i) (hψ i) (b j)) x = h x)
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ)
    (g : G) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : M) :
    t₀.cutoffFrameCoeff χ₀ hχ₀ ℓ (σ g s) ((ρ g).symm y) = ∑ α : ι × κ,
      (χ₀ ((ρ g).symm y) • ℓ (t₀.continuousLinearMapAt ℂ ((ρ g).symm y)
        (Ψ g y ((t α.1).cutoffFrameSection (ψ α.1) (hψ α.1) (b α.2) y)))) *
        (t α.1).cutoffFrameCoeff (χ α.1) (hχ α.1) (b.coord α.2).toContinuousLinearMap s y := by
  rw [Bundle.Trivialization.cutoffFrameCoeff_apply, hσ]
  conv_lhs => rw [← hE s y]
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, map_sum, map_smul, Finset.smul_sum,
    Fintype.sum_prod_type, smul_eq_mul, Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [TopologicalSpace G] in
/-- **The moved operator in cut-off frames.** Let cut-off frames `eₐ` with coefficients `fₐ` expand
every section of `E`, and cut-off frames `e'_b` with coefficients `f'_b` expand every section of
`F`. Let `c_{b' b}(g, x)` be the `f'_{b'}`-coefficient of the moved output frame vector
`Φ_g(x) (e'_b ((ρ g)⁻¹ x))` and `D_{a a'}(g, y)` the `fₐ`-coefficient at `(ρ g)⁻¹ y` of the moved
input frame vector `Ψ_g(y) (e_{a'} y)`. Then the moved operator `(g • P) s (x)`, read through `φ`,
is the sum of `c_{b' b}(g, x) ((ρ g)_* A_{a b}) (D_{a a'}(g, ·) f_{a'}(s)) (x) φ(e'_{b'}(x))` over
all indices, where `A_{a b}` are the matrix entries of `P`. -/
private theorem apply_eq_sum_pushforwardOperator_sectionEntry {ι κ ι' κ' : Type*} [Fintype ι]
    [Fintype κ] [Fintype ι'] [Fintype κ'] {t : ι → Trivialization V (π V E)}
    [∀ i, MemTrivializationAtlas (t i)] {χ ψ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ : ∀ i, tsupport (χ i) ⊆ (t i).baseSet} {hψ : ∀ i, tsupport (ψ i) ⊆ (t i).baseSet}
    {b : Module.Basis κ ℂ V}
    (hE : ∀ (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) x,
      (∑ i, ∑ j, (t i).cutoffFrameCoeff (χ i) (hχ i) (b.coord j).toContinuousLinearMap h •
        (t i).cutoffFrameSection (ψ i) (hψ i) (b j)) x = h x)
    {t' : ι' → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    {χ' ψ' : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ' : ∀ i, tsupport (χ' i) ⊆ (t' i).baseSet} {hψ' : ∀ i, tsupport (ψ' i) ⊆ (t' i).baseSet}
    {b' : Module.Basis κ' ℂ W}
    (hF : ∀ (h : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      (∑ i, ∑ j, (t' i).cutoffFrameCoeff (χ' i) (hχ' i) (b'.coord j).toContinuousLinearMap h •
        (t' i).cutoffFrameSection (ψ' i) (hψ' i) (b' j)) x = h x)
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) {c : ι' × κ' → ι' × κ' → G → M → ℂ}
    (hc : ∀ β' β g x, c β' β g x = χ' β'.1 x • (b'.coord β'.2).toContinuousLinearMap
      ((t' β'.1).continuousLinearMapAt ℂ x
        (Φ g x ((t' β.1).cutoffFrameSection (ψ' β.1) (hψ' β.1) (b' β.2) ((ρ g).symm x)))))
    {D : ι × κ → ι × κ → G → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : ∀ α α' g y, D α α' g y = χ α.1 ((ρ g).symm y) • (b.coord α.2).toContinuousLinearMap
      ((t α.1).continuousLinearMapAt ℂ ((ρ g).symm y)
        (Ψ g y ((t α'.1).cutoffFrameSection (ψ α'.1) (hψ α'.1) (b α'.2) y))))
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) (g : G) :
    φ (Φ g x (P (σ g s) ((ρ g).symm x))) = ∑ τ : (ι × κ) × (ι' × κ') × (ι × κ) × (ι' × κ'),
      c τ.2.2.2 τ.2.1 g x * (ρ g).pushforwardOperator
        (sectionEntry (t τ.1.1) (ψ τ.1.1) (hψ τ.1.1) (b τ.1.2) (t' τ.2.1.1) (χ' τ.2.1.1)
          (hχ' τ.2.1.1) (b'.coord τ.2.1.2).toContinuousLinearMap P)
        (D τ.1 τ.2.2.1 g * (t τ.2.2.1.1).cutoffFrameCoeff (χ τ.2.2.1.1) (hχ τ.2.2.1.1)
          (b.coord τ.2.2.1.2).toContinuousLinearMap s) x *
        φ ((t' τ.2.2.2.1).cutoffFrameSection (ψ' τ.2.2.2.1) (hψ' τ.2.2.2.1) (b' τ.2.2.2.2) x) := by
  set f : ι × κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun α ↦ (t α.1).cutoffFrameCoeff (χ α.1) (hχ α.1) (b.coord α.2).toContinuousLinearMap
  set e' : ι' × κ' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
    fun β ↦ (t' β.1).cutoffFrameSection (ψ' β.1) (hψ' β.1) (b' β.2)
  set A : ι × κ → ι' × κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun α β ↦ sectionEntry (t α.1) (ψ α.1) (hψ α.1) (b α.2) (t' β.1) (χ' β.1) (hχ' β.1)
      (b'.coord β.2).toContinuousLinearMap P
  -- The moved output frame vectors in the output frames.
  have hout (β) : φ (Φ g x (e' β ((ρ g).symm x))) = ∑ β', c β' β g x * φ (e' β' x) := by
    conv_lhs => rw [eq_sum_smul_cutoffFrameSection_of_forall hF (Φ g x (e' β ((ρ g).symm x)))]
    simp [map_sum, map_smul, Fintype.sum_prod_type, hc, e']
  -- The coefficients of `σ_g s` are composites with `ρ g` of combinations of those of `s`.
  have hin (α β) : A α β (f α (σ g s)) ((ρ g).symm x) =
      ∑ α', (ρ g).pushforwardOperator (A α β) (D α α' g * f α' s) x := by
    have hmove : f α (σ g s) = (ρ g).compRightComplexAlgEquiv (∑ α', D α α' g * f α' s) := by
      ext y'
      obtain ⟨y, rfl⟩ : ∃ y, (ρ g).symm y = y' := ⟨ρ g y', (ρ g).symm_apply_apply y'⟩
      rw [Diffeomorph.compRightComplexAlgEquiv_apply, Diffeomorph.apply_symm_apply]
      refine (cutoffFrameCoeff_apply_symm_eq_sum hE σ hσ (t α.1) (χ α.1) (hχ α.1)
        (b.coord α.2).toContinuousLinearMap g s y).trans ?_
      simp [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hD, f]
    rw [hmove, ← Diffeomorph.pushforwardOperator_apply_apply, map_sum, ContMDiffMap.coe_sum,
      Finset.sum_apply]
  have hP : P (σ g s) ((ρ g).symm x) = ∑ β, ∑ α,
      A α β (f α (σ g s)) ((ρ g).symm x) • e' β ((ρ g).symm x) :=
    apply_eq_sum_sectionEntry hE hF P (σ g s) ((ρ g).symm x)
  have hτ (S : (ι × κ) × (ι' × κ') × (ι × κ) × (ι' × κ') → ℂ) :
      ∑ τ, S τ = ∑ α, ∑ β, ∑ α', ∑ β', S (α, β, α', β') := by
    simp only [Fintype.sum_prod_type]
  rw [hP, hτ, Finset.sum_comm]
  simp only [map_sum, map_smul, smul_eq_mul, hin, hout, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  ring

omit [Group G] [TopologicalSpace G] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **Assembling the average.** Let `Q_τ`, for `τ` in a finite type, be scalar classical
pseudodifferential operators of order `m` which average integrable families `F_τ(u, x, g)` over
`ν`, and suppose that each value `L s x g ∈ F_x` of a family of maps is, through every `φ`, the sum
of the `F_τ(f_τ(s), x, g) φ(e'_τ(x))`, for cut-off frame coefficients `f_τ` of `E` and smooth
sections `e'_τ` of `F`. Then `s ↦ ∑_τ Q_τ(f_τ(s)) e'_τ` is a classical pseudodifferential operator
of order `m` whose values average the `L s x g` over `ν`. -/
private theorem exists_mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_sum
    [MeasurableSpace G] (ν : Measure G) {T : Type*} [Fintype T]
    {t : T → Trivialization V (π V E)} [∀ τ, MemTrivializationAtlas (t τ)]
    {χ : T → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ τ, tsupport (χ τ) ⊆ (t τ).baseSet}
    {ℓ : T → V →L[ℂ] ℂ} {e' : T → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
    {Q : T → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hQ : ∀ τ, Q τ ∈ classicalPseudodifferentialOperators m)
    {Fτ : T → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ → M → G → ℂ}
    (hQeq : ∀ τ u x, Integrable (Fτ τ u x) ν ∧ Q τ u x = ∫ g, Fτ τ u x g ∂ν)
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → ∀ x : M, G → F x}
    (hL : ∀ s x (φ : F x →L[ℂ] ℂ) g, φ (L s x g) =
      ∑ τ, Fτ τ ((t τ).cutoffFrameCoeff (χ τ) (hχ τ) (ℓ τ) s) x g * φ (e' τ x)) :
    ∃ R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      R ∈ sectionClassicalPseudodifferentialOperators m ∧ ∀ s x (φ : F x →L[ℂ] ℂ),
        Integrable (fun g ↦ φ (L s x g)) ν ∧ φ (R s x) = ∫ g, φ (L s x g) ∂ν := by
  refine ⟨∑ τ, (LinearMap.toSpanSingleton _ _ (e' τ)).restrictScalars ℂ ∘ₗ Q τ ∘ₗ
      (t τ).cutoffFrameCoeff (χ τ) (hχ τ) (ℓ τ), Submodule.sum_mem _ fun τ _ ↦
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
      (hQ τ) _ _ _ _ _, fun s x φ ↦ ?_⟩
  have hterm (τ : T) :=
    (hQeq τ ((t τ).cutoffFrameCoeff (χ τ) (hχ τ) (ℓ τ) s) x).1.mul_const (φ (e' τ x))
  simp only [hL s x φ]
  refine ⟨integrable_finsetSum _ fun τ _ ↦ hterm τ, ?_⟩
  rw [integral_finsetSum _ fun τ _ ↦ hterm τ]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, ContMDiffSection.coe_sum,
    ContMDiffSection.smul_apply_of_normedAlgebra, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [(hQeq τ _ x).2, integral_mul_const]

/-! ### The average -/

/-- **Haar averages of classical pseudodifferential operators between bundles are classical.** Let
`M` be a compact manifold of positive dimension and let a compact boundaryless manifold `G` with a
group structure, for instance a compact Lie group, act on `M` by diffeomorphisms `ρ g`, with
`(g, x) ↦ (ρ g)⁻¹ x` smooth. Let `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be fibre maps that are smooth in trivializations jointly in `g` and
the base point, and let `σ_g` move sections of `E` by `(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For
every finite measure `ν` on `G` and every classical pseudodifferential operator `P` of order `m`
between the bundles, the average `s ↦ (x ↦ ∫ Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x)) dν(g))`, read through
every continuous linear functional `φ` on `F_x`, has an integrable integrand and is a classical
pseudodifferential operator of order `m`. For a smooth linear action of a compact Lie group on the
bundles and its Haar measure, this is the Haar average `∫ g ∘ P ∘ g⁻¹ dν(g)`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral
    [CompactSpace M] [NeZero n] [FiniteDimensional ℝ EG] [IG.Boundaryless] [IsManifold IG ∞ G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (ν : Measure G) [IsFiniteMeasure ν]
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
  -- Cut-off frames `eₐ`, with coefficients `fₐ`, expanding every section of `E`, and cut-off
  -- frames `e'_b`, with coefficients `f'_b`, expanding every section of `F`.
  obtain ⟨ι, _, c, χ, ψ, hχ, hψ, hE⟩ :=
    (isCompact_univ (X := M)).exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (W := V) (F := E) (Module.finBasis ℂ V)
  obtain ⟨ι', _, c', χ', ψ', hχ', hψ', hF⟩ :=
    (isCompact_univ (X := M)).exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (W := W) (F := F) (Module.finBasis ℂ W)
  replace hE := fun h x ↦ hE h x (mem_univ x)
  replace hF := fun h x ↦ hF h x (mem_univ x)
  -- The weights of the moved output frames and of the moved input frames are smooth.
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ W
  set t := fun i ↦ trivializationAt V E (c i)
  set t' := fun j ↦ trivializationAt W F (c' j)
  set cw : (ι' × Fin (Module.finrank ℂ W)) → (ι' × Fin (Module.finrank ℂ W)) → G → M → ℂ :=
    fun β' β g x ↦ χ' β'.1 x • (b'.coord β'.2).toContinuousLinearMap
      ((t' β'.1).continuousLinearMapAt ℂ x
        (Φ g x ((t' β.1).cutoffFrameSection (ψ' β.1) (hψ' β.1) (b' β.2) ((ρ g).symm x))))
  have hc (β' β) : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : G × M ↦ cw β' β p.1 p.2 :=
    contMDiff_outputWeight hρ hΦ _ (ψ' β.1) (hψ' β.1) (b' β.2) _ (χ' β'.1) (hχ' β'.1) _
  set dw : (ι × Fin (Module.finrank ℂ V)) → (ι × Fin (Module.finrank ℂ V)) → G → M → ℂ :=
    fun α α' g y ↦ χ α.1 ((ρ g).symm y) • (b.coord α.2).toContinuousLinearMap
      ((t α.1).continuousLinearMapAt ℂ ((ρ g).symm y)
        (Ψ g y ((t α'.1).cutoffFrameSection (ψ α'.1) (hψ α'.1) (b α'.2) y)))
  have hD (α α') : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun p : G × M ↦ dw α α' p.1 p.2 :=
    contMDiff_inputWeight hρ hΨ _ (ψ α'.1) (hψ α'.1) (b α'.2) _ (χ α.1) (hχ α.1) _
  set D : (ι × Fin (Module.finrank ℂ V)) → (ι × Fin (Module.finrank ℂ V)) → G →
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    fun α α' g ↦ ⟨dw α α' g, (hD α α').comp (contMDiff_const.prodMk contMDiff_id)⟩
  -- Each weighted Haar average `Q_τ` of a moved entry of `P` is classical of order `m`.
  choose Q hQ hQeq using fun τ : (ι × Fin (Module.finrank ℂ V)) ×
      (ι' × Fin (Module.finrank ℂ W)) × (ι × Fin (Module.finrank ℂ V)) ×
        (ι' × Fin (Module.finrank ℂ W)) ↦
    exists_mem_classicalPseudodifferentialOperators_apply_eq_integral_mul_pushforwardOperator ν hρ
      (hc τ.2.2.2 τ.2.1) (D := D τ.1 τ.2.2.1) (hD τ.1 τ.2.2.1)
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 (t τ.1.1) (ψ τ.1.1)
        (hψ τ.1.1) (b τ.1.2) (t' τ.2.1.1) (χ' τ.2.1.1) (hχ' τ.2.1.1)
        (b'.coord τ.2.1.2).toContinuousLinearMap)
  -- The average is the sum of the operators `s ↦ Q_τ(f_{a'}(s)) e'_{b'}`.
  exact exists_mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_sum ν hQ hQeq
    (L := fun s x g ↦ Φ g x (P (σ g s) ((ρ g).symm x)))
    (apply_eq_sum_pushforwardOperator_sectionEntry hE hF σ hσ (fun _ _ _ _ ↦ rfl) (D := D)
      (fun _ _ _ _ ↦ rfl) P)

end TauCeti
