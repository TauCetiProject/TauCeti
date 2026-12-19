/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol
public import TauCeti.Topology.VectorBundle.IsometricAction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Averaging keeps positivity relative to an invariant family

Let a group `G`, compact and a manifold, act on a compact manifold `M` through diffeomorphisms
`α g`, and through fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and `κE g x : E_x → E_{(α g)⁻¹ x}` on
smooth complex vector bundles `E`, `F` over `M`, as in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol`. Let the
fibres of `F` carry Hermitian inner products preserved by the maps `κF g x`. Call a family
`S(x, ξ) : E_x → F_x` of linear maps indexed by covectors *invariant* if
`κF g x ∘ S((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = S(x, ξ)`.

This file shows that if `S` is invariant and injective at nonzero covectors, and the principal
symbol of a classical pseudodifferential operator `P` is positive relative to `S`,

`0 < re ⟪S(x, ξ) v, σ_m(P)(x, ξ) v⟫` for every nonzero covector `ξ` and every `v ≠ 0`,

then so is the principal symbol of every average `Q` of `P` over a probability measure on `G`
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`). The principal
symbol of `Q` is the average of the moved principal symbols of `P`
(`integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral` in
the namespace `TauCeti`), each of which is positive relative to the moved `S`, that is to `S`
itself, since the maps `κF g x` are isometric. This positivity is what makes the average of an
operator whose principal symbol is close to an invariant elliptic symbol elliptic.

## Main results

* `TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`: averaging
  keeps positivity relative to an invariant family.
* `TauCeti.norm_apply_eq_of_forall_apply_eq`: fibre maps acting on sections as an isometric bundle
  action preserve the Hermitian norms.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.5)–(5.6) (averaging over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] [NeZero n]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {m : ℝ}
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν]
  {α : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {κF : ∀ (g : G) (x : M), F ((α g).symm x) →L[ℂ] F x}
  {κE : ∀ (g : G) (y : M), E y →L[ℂ] E ((α g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [FiniteDimensional ℂ W] [CompactSpace M] [NeZero n] [TopologicalSpace G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- If the fibre maps `κF g x` act on smooth sections as the isometries `Ψ g x` of an
isometric bundle action, the diffeomorphisms `α g` acting as `g`, then they preserve the Hermitian
norms. This is the hypothesis `hκFn` of
`TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`. -/
theorem norm_apply_eq_of_forall_apply_eq [MulAction G M]
    (hαG : ∀ g x, (α g).symm x = g⁻¹ • x) (Ψ : IsometricBundleAction ℂ W F G)
    (hκFΨ : ∀ g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      κF g x (s ((α g).symm x)) = Ψ g x (s (g⁻¹ • x)))
    (g : G) (x : M) (f : F ((α g).symm x)) : ‖κF g x f‖ = ‖f‖ := by
  obtain ⟨s, hs, hsf⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, CoordinateSpace n) W ∞ f
  have h := hκFΨ g ⟨s, hs⟩ x
  simp only [ContMDiffSection.coeFn_mk] at h
  rw [← hsf, h, LinearIsometry.norm_map, hαG]

/-- **Averaging keeps positivity relative to an invariant family.** Let `Q` be the average of a
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` over a compact group `G`
acting through diffeomorphisms `α g` of `M` and fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and
`κE g x : E_x → E_{(α g)⁻¹ x}`, for a probability measure `ν`, as in
`integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral` in
the namespace `TauCeti`, where the maps `κF g x` preserve the Hermitian norms. Let `S` be a
family of linear maps `S(x, ξ) : E_x → F_x`, injective at nonzero covectors and invariant:
`κF g x ∘ S((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = S(x, ξ)`. If `0 < re ⟪S(x, ξ) v, σ_m(P)(x, ξ) v⟫` for
every nonzero covector `ξ` and every `v ≠ 0`, then the same holds for `σ_m(Q)`. This is the
positivity that makes the average of an operator with principal symbol close to an invariant
elliptic symbol elliptic: the principal symbol of `Q` is the average of the moved principal symbols
of `P`, each of which is positive relative to `S` by invariance. -/
theorem re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral
    (hα : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (α p.1).symm p.2)
    (hκF : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (κF p.1 p.2 (t.symmL ℂ ((α p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (α p.1).symm p.2 ∈ t.baseSet})
    (hκE : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((α p.1).symm p.2)
            (κE p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (α p.1).symm p.2 ∈ t'.baseSet})
    (hσ : ∀ g s y, σ g s ((α g).symm y) = κE g y (s y))
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : ∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (κF g x (P (σ g s) ((α g).symm x))) ∂ν)
    (hκFn : ∀ g x (f : F ((α g).symm x)), ‖κF g x f‖ = ‖f‖)
    {S : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}
    (hS : ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E x),
      κF g x (S ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w)) = S x ξ w)
    (hSi : ∀ x ξ, ξ ≠ 0 → Function.Injective (S x ξ))
    (hpos : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v : E x, v ≠ 0 →
      0 < RCLike.re ⟪S x ξ v, sectionClassicalPrincipalSymbol m P x ξ v⟫_ℂ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {w : E x}
    (hw : w ≠ 0) : 0 < RCLike.re ⟪S x ξ w, sectionClassicalPrincipalSymbol m Q x ξ w⟫_ℂ := by
  obtain ⟨hint, heq⟩ :=
    integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral
      ν hα hκF hκE hσ hP hQ x ξ w (innerSL ℂ (S x ξ w))
  simp only [innerSL_apply_apply] at hint heq
  -- Each integrand is the inner product of `S` and `σ_m(P)` at the moved point and covector.
  have hg (g : G) : 0 < RCLike.re ⟪S x ξ w, κF g x (sectionClassicalPrincipalSymbol m P
      ((α g).symm x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
        (κE g x w))⟫_ℂ := by
    have hi (a b : F ((α g).symm x)) : ⟪κF g x a, κF g x b⟫_ℂ = ⟪a, b⟫_ℂ :=
      (⟨(κF g x).toLinearMap, hκFn g x⟩ : F ((α g).symm x) →ₗᵢ[ℂ] F x).inner_map_map a b
    conv_rhs => rw [← hS g x ξ w]
    rw [hi]
    refine hpos _ _ (fun h0 ↦ hξ (((α g).comp_mfderiv_eq_zero_iff (by simp) _).1 h0)) _
      fun h0 ↦ hw (hSi x ξ hξ ?_)
    rw [← hS g x ξ w, h0, map_zero, map_zero, map_zero]
  rw [heq, ← integral_re hint, integral_pos_iff_support_of_nonneg (fun g ↦ (hg g).le) hint.re,
    show Function.support _ = univ from eq_univ_of_forall fun g ↦ (hg g).ne', measure_univ]
  exact one_pos

end TauCeti
