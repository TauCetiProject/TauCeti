/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Averaging keeps closeness to an invariant family

Let a group `G`, compact and a manifold, act on a compact manifold `M` through diffeomorphisms
`α g`, and through fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and `κE g x : E_x → E_{(α g)⁻¹ x}` on
smooth complex vector bundles `E`, `F` over `M`, as in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.PrincipalSymbol`. Let the
maps `κF g x` preserve the norms of the fibres of `F`. Call a family `S(x, ξ) : E_x → F_x` of
linear maps indexed by covectors *invariant* if
`κF g x ∘ S((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = S(x, ξ)`.

This file shows that if `S` is invariant and the principal symbol of a classical
pseudodifferential operator `P` is close to `S` relative to its size,

`‖σ_m(P)(x, ξ) v - S(x, ξ) v‖ ≤ ε ‖S(x, ξ) v‖` for every nonzero covector `ξ` and every `v`,

then so is the principal symbol of every average `Q` of `P` over a probability measure on `G`
(`TauCeti.norm_sectionClassicalPrincipalSymbol_sub_le_of_forall_apply_eq_integral`). The principal
symbol of `Q` is the average of the moved principal symbols of `P`
(`integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral` in
the namespace `TauCeti`), each of which is as close to the moved `S`, that is to `S` itself, since
the maps `κF g x` are isometric. The same holds for positivity relative to `S`
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_pos_of_forall_apply_eq_integral`).

## Main results

* `TauCeti.norm_sectionClassicalPrincipalSymbol_sub_le_of_forall_apply_eq_integral`: averaging
  keeps closeness to an invariant family.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.5)–(5.6) (averaging over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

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
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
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

/-- **Averaging keeps closeness to an invariant family.** Let `Q` be the average of a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` over a compact group `G` acting through
diffeomorphisms `α g` of `M` and fibre maps `κF g x : F_{(α g)⁻¹ x} → F_x` and
`κE g x : E_x → E_{(α g)⁻¹ x}`, for a probability measure `ν`, as in
`integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral` in
the namespace `TauCeti`, where the maps `κF g x` preserve the norms of the fibres. Let `S` be an
invariant family of linear maps `S(x, ξ) : E_x → F_x`:
`κF g x ∘ S((α g)⁻¹ x, ξ ∘ dα_g) ∘ κE g x = S(x, ξ)`. If
`‖σ_m(P)(x, ξ) v - S(x, ξ) v‖ ≤ ε ‖S(x, ξ) v‖` for every nonzero covector `ξ` and every `v`, then
the same holds for `σ_m(Q)`: it is the average of the moved principal symbols of `P`, each of which
satisfies the bound by invariance. -/
theorem norm_sectionClassicalPrincipalSymbol_sub_le_of_forall_apply_eq_integral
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
        (κE g x w)) = S x ξ w) {ε : ℝ}
    (hPS : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v : E x,
      ‖sectionClassicalPrincipalSymbol m P x ξ v - S x ξ v‖ ≤ ε * ‖S x ξ v‖)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (w : E x) :
    ‖sectionClassicalPrincipalSymbol m Q x ξ w - S x ξ w‖ ≤ ε * ‖S x ξ w‖ := by
  -- The moved principal symbols of `P` satisfy the bound.
  have hg (g : G) : ‖κF g x (sectionClassicalPrincipalSymbol m P ((α g).symm x)
      (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (α g) ((α g).symm x)))
      (κE g x w)) - S x ξ w‖ ≤ ε * ‖S x ξ w‖ := by
    rw [← hS g x ξ w, ← map_sub, hκFn, hκFn]
    exact hPS _ _ (fun h0 ↦ hξ (((α g).comp_mfderiv_eq_zero_iff (by simp) _).1 h0)) _
  -- So does their average, tested against the continuous linear functionals on `F_x`.
  refine NormedSpace.norm_le_dual_bound ℂ _ ((norm_nonneg _).trans (hPS x ξ hξ w)) fun f ↦ ?_
  obtain ⟨hint, heq⟩ :=
    integrable_and_apply_sectionClassicalPrincipalSymbol_eq_integral_of_forall_apply_eq_integral
      ν hα hκF hκE hσ hP hQ x ξ w f
  have hc : f (S x ξ w) = ∫ _, f (S x ξ w) ∂ν := by simp
  rw [map_sub, heq, hc, ← integral_sub hint (integrable_const _)]
  refine (norm_integral_le_of_norm_le_const (C := ε * ‖S x ξ w‖ * ‖f‖)
    (Filter.Eventually.of_forall fun g ↦ ?_)).trans_eq (by simp)
  rw [← map_sub, mul_comm]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg g) (norm_nonneg f))

end TauCeti
