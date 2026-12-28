/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Classical
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing

/-!
# Averages of operators of order `-∞` between bundles on noncompact manifolds

Let `M` be a manifold modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact, and `E`, `F` smooth
complex vector bundles of finite rank over `M`. Let a compact boundaryless manifold `G` with a group
structure, for instance a compact Lie group, act on `M` by diffeomorphisms `ρ g`, with
`(g, x) ↦ (ρ g)⁻¹ x` smooth, and let `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` be fibre maps that are smooth in trivializations jointly in `g` and
the base point. They move an operator `P : Γ(E) → Γ(F)` to

`(g • P) s (x) = Φ_g(x) (P (σ_g s) ((ρ g)⁻¹ x))`,

where `(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`.

* `mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral_apply_symm`, in the
  namespace `TauCeti`: if `P` has order `-∞`
  (`TauCeti.sectionSmoothingPseudodifferentialOperators`), so does its average `Q` for a finite
  measure `ν` on `G`, given by `φ (Q s x) = ∫ φ ((g • P) s x) dν(g)` for every smooth section `s`
  and every continuous linear functional `φ` on `F_x`.

No measure on `M` is needed: the average is classical of every order `m`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`). On a
compact `M` with an invariant measure, the average is constructed through its smooth kernel in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage`, for a compact manifold `G`
which need not be a group and may have a boundary. The corresponding results for operators on
functions are in `TauCeti.Analysis.Pseudodifferential.Manifold.HaarAverage.Smoothing`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory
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

/-- **The average of an operator of order `-∞` between bundles has order `-∞`.** In the setting of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral`, if `P` has
order `-∞`, then so does its average `Q`. In contrast to
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral`, `M` need
not be compact and need not carry an invariant measure. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral_apply_symm
    [TopologicalSpace G] [ChartedSpace HG G]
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
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (Φ g x (P (σ g s) ((ρ g).symm x))) ∂ν) :
    Q ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    mem_sectionClassicalPseudodifferentialOperators_of_forall_apply_eq_integral ν hρ hΦ hΨ hσ
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m) hQ

end TauCeti
