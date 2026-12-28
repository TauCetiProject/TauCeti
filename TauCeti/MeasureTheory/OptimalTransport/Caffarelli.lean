/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import TauCeti.MeasureTheory.OptimalTransport.Aleksandrov
import TauCeti.Analysis.Convex.MongeAmpere.GradientHolder
import TauCeti.Analysis.Convex.MongeAmpere.SobolevRegularity
import TauCeti.Analysis.Convex.MongeAmpere.StrictConvexity
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Caffarelli's regularity of optimal transport maps with a convex target

Let `X` be a bounded open set and `Y` a bounded convex set in a finite-dimensional real inner
product space `E` with an additive Haar measure `ρ`, and let `μ = (ρ.restrict X).withDensity f` and
`ν = (ρ.restrict Y).withDensity g` be probability laws with densities pinched between positive
constants, `λ ≤ f ≤ Λ` on `X` and `m ≤ g ≤ M` on `Y`. An optimal quadratic transport map from `μ`
to `ν` agrees almost everywhere on `X` with the gradient of a convex potential whose Aleksandrov
Monge–Ampère measure is concentrated on `X`
(`TauCeti.exists_mongeAmpereMeasure_ite_bounds_of_isKantorovichOptimalTransportMap`). Its
subgradients lie in the bounded set `closure Y`, so it is finite everywhere
(`TauCeti.ne_top_of_forall_norm_le_of_mem_subdifferential`), and its real representative `u` is a
convex function on `E` with `(λ / M) ρ ≤ MA_u` on `X` and `MA_u ≤ (Λ / m) ρ` on `E`.

Caffarelli's strict convexity theorem for such global solutions
(`TauCeti.eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure`) then says that a plane
supporting `u` at a point of `X` touches it only there; the contact set is taken in all of `E`.
His interior `C^{1,α}` estimate
(`Measure.exists_differentiableAt_and_holderOnWith_gradient_of_smul_restrict_le_mongeAmpereMeasure`)
further makes `u` differentiable on `X` with a gradient that is `α`-Hölder on every compact subset
of `X`, for a single positive exponent `α` (whose quantitative dependence on `E`, `ρ` and
`(Λ M) / (λ m)` is exposed in that PDE theorem). Thus the optimal map agrees `ρ.restrict X`-almost
everywhere with a locally Hölder gradient on `X`.

The interior `W^{2,1+ε}` estimate of De Philippis, Figalli and Savin
(`Measure.exists_hasWeakFDerivOn_and_memLpLoc_of_smul_restrict_le_mongeAmpereMeasure`) adds that
this gradient is weakly differentiable on `X`, with a derivative that is integrable to a power
`1 + ε` on every compact subset of `X`.

## Main statements

* `TauCeti.exists_ae_eq_gradient_and_subsingleton_of_isKantorovichOptimalTransportMap` — **strict
  convexity of the Brenier potential** at the points of `X`, with the Monge–Ampère bounds for
  the same potential;
* `TauCeti.exists_holderOnWith_of_isKantorovichOptimalTransportMap_of_convex` — **Hölder continuity
  of the optimal map** on compact subsets of `X`, with a convex potential that is `C^{1,α}` on
  compact subsets of `X` (locally `C^{1,α}`);
* `TauCeti.exists_memLpLoc_fderiv_gradient_of_isKantorovichOptimalTransportMap_of_convex` —
  **Sobolev regularity of the Brenier potential**: its second weak derivatives are integrable to a
  power `1 + ε` on compact subsets of `X`.

## Formalization provenance

The transport argument adapts G. Chazareix's SexionDasso/VarOpt formalization in
`VarOpt/Regularity/BrenierRegularity.lean` at revision `842ae3b`.

## References

* L. A. Caffarelli, *The regularity of mappings with a convex potential*, J. Amer. Math. Soc. 5
  (1992), 99–104.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580 (arXiv:1310.6167v1),
  Theorem 2.14 (arXiv p. 15) and Theorem 3.3 (arXiv pp. 25–26).
* G. De Philippis, A. Figalli and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. 357 (2013), 11–22.
-/

public section

open MeasureTheory Measure Set TopologicalSpace
open scoped Gradient NNReal ENNReal RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- The Brenier potential of an optimal map into a bounded convex target, with pinched densities,
is a real convex function on `E` whose Monge–Ampère measure is at least `(λ / M) ρ` on `X` and at
most `(Λ / m) ρ` on `E`: its subgradients lie in `closure Y`, so it is finite everywhere. -/
private lemma exists_convexOn_ae_eq_gradient_and_mongeAmpereMeasure_bounds
    {X Y : Set E} {f g : E → ℝ≥0∞} {T : E → E} {lam Lam m M : ℝ≥0}
    (hX : IsOpen X) (hXb : Bornology.IsBounded X)
    (hY : Convex ℝ Y) (hYb : Bornology.IsBounded Y)
    (hf : AEMeasurable f (ρ.restrict X)) (hg : Measurable g)
    (hlam : 0 < lam) (hm : 0 < m)
    (hflo : ∀ᵐ x ∂ρ.restrict X, (lam : ℝ≥0∞) ≤ f x)
    (hfhi : ∀ᵐ x ∂ρ.restrict X, f x ≤ Lam)
    (hglo : ∀ᵐ y ∂ρ.restrict Y, (m : ℝ≥0∞) ≤ g y)
    (hghi : ∀ᵐ y ∂ρ.restrict Y, g y ≤ M)
    [IsProbabilityMeasure ((ρ.restrict X).withDensity f)]
    (hT : IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ.restrict X).withDensity f) ((ρ.restrict Y).withDensity g) T) :
    0 < lam / M ∧ ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ (T =ᵐ[ρ.restrict X] ∇ u) ∧
      ((lam / M : ℝ≥0) : ℝ≥0∞) • ρ.restrict X ≤ mongeAmpereMeasure ρ (fun y => (u y : EReal)) ∧
      mongeAmpereMeasure ρ (fun y => (u y : EReal)) ≤ ((Lam / m : ℝ≥0) : ℝ≥0∞) • ρ := by
  obtain ⟨hpos, u, hconv, hlsc, hbot, hTu, -, hXD, hsubcl, hlo, hhi, -⟩ :=
    exists_mongeAmpereMeasure_ite_bounds_of_isKantorovichOptimalTransportMap hX hXb hY hYb hf hg
      hlam hm hflo hfhi hglo hghi hT
  -- `X` is nonempty, since `μ` is a probability measure.
  obtain ⟨x₀, hx₀⟩ : X.Nonempty := ne_empty_iff_nonempty.1 fun hXe => by
    have h := measure_univ (μ := (ρ.restrict X).withDensity f)
    simp [hXe] at h
  -- The subgradients lie in the bounded set `closure Y`, so `u` is finite everywhere.
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hYb.closure
  have hfin := ne_top_of_forall_norm_le_of_mem_subdifferential hconv hbot hlsc
    ⟨x₀, interior_subset (hXD hx₀)⟩ fun x q hq => hR q (hsubcl x hq)
  have hu : (fun y => ((u y).toReal : EReal)) = u :=
    funext fun y => EReal.coe_toReal (hfin y) (hbot y)
  refine ⟨hpos, fun y => (u y).toReal, ?_, hTu, ?_, ?_⟩
  · simpa [hfin] using convexOn_toReal hconv hbot
  · rwa [hu]
  · rw [hu]
    refine hhi.trans ?_
    rw [← Measure.restrict_smul]
    exact Measure.restrict_le_self

/-- **Strict convexity of the Brenier potential** (Caffarelli). Let `X` be bounded and open, `Y`
bounded and convex, `0 < λ` and `0 < m`, with `λ ≤ f ≤ Λ` almost everywhere on `X` and `m ≤ g ≤ M`
almost everywhere on `Y`, where `μ = (ρ.restrict X).withDensity f` is a probability measure. Any
optimal quadratic transport map `T` from `μ` to `ν = (ρ.restrict Y).withDensity g` agrees
`ρ.restrict X`-almost everywhere with the gradient of a convex `u : E → ℝ` that is strictly convex
at every point of `X`: a plane supporting `u` at `x ∈ X` touches `u` only at `x`. The same
potential has Monge–Ampère measure at least `(λ / M) ρ` on `X`, with `λ / M > 0`, and at most
`(Λ / m) ρ` on `E`. The contact property holds in all of `E` for any bounded open `X`. -/
theorem exists_ae_eq_gradient_and_subsingleton_of_isKantorovichOptimalTransportMap
    {X Y : Set E} {f g : E → ℝ≥0∞} {T : E → E} {lam Lam m M : ℝ≥0}
    (hX : IsOpen X) (hXb : Bornology.IsBounded X)
    (hY : Convex ℝ Y) (hYb : Bornology.IsBounded Y)
    (hf : AEMeasurable f (ρ.restrict X)) (hg : Measurable g)
    (hlam : 0 < lam) (hm : 0 < m)
    (hflo : ∀ᵐ x ∂ρ.restrict X, (lam : ℝ≥0∞) ≤ f x)
    (hfhi : ∀ᵐ x ∂ρ.restrict X, f x ≤ Lam)
    (hglo : ∀ᵐ y ∂ρ.restrict Y, (m : ℝ≥0∞) ≤ g y)
    (hghi : ∀ᵐ y ∂ρ.restrict Y, g y ≤ M)
    [IsProbabilityMeasure ((ρ.restrict X).withDensity f)]
    (hT : IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ.restrict X).withDensity f) ((ρ.restrict Y).withDensity g) T) :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ (T =ᵐ[ρ.restrict X] ∇ u) ∧
      0 < lam / M ∧
      ((lam / M : ℝ≥0) : ℝ≥0∞) • ρ.restrict X ≤ mongeAmpereMeasure ρ (fun y => (u y : EReal)) ∧
      mongeAmpereMeasure ρ (fun y => (u y : EReal)) ≤ ((Lam / m : ℝ≥0) : ℝ≥0∞) • ρ ∧
      ∀ x ∈ X, ∀ p : E, (∀ y, u x + ⟪y - x, p⟫ ≤ u y) →
        {y | u y = u x + ⟪y - x, p⟫}.Subsingleton := by
  obtain ⟨hpos, u, hu, hTu, hlo, hhi⟩ :=
    exists_convexOn_ae_eq_gradient_and_mongeAmpereMeasure_bounds hX hXb hY hYb hf hg hlam hm
      hflo hfhi hglo hghi hT
  refine ⟨u, hu, hTu, hpos, hlo, hhi, fun x hx p hp y₁ hy₁ y₂ hy₂ => ?_⟩
  rw [eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure ρ hX hpos hlo hhi hx hp hy₁,
    eq_of_add_inner_le_of_smul_restrict_le_mongeAmpereMeasure ρ hX hpos hlo hhi hx hp hy₂]

/-- **Hölder continuity of the optimal transport map** (Caffarelli 1992; De Philippis–Figalli,
Theorem 3.3, arXiv pp. 25–26). Let `X` be bounded and open, `Y` bounded and convex, `0 < λ` and
`0 < m`, with `λ ≤ f ≤ Λ` almost everywhere on `X` and `m ≤ g ≤ M` almost everywhere on `Y`, where
`μ = (ρ.restrict X).withDensity f` is a probability measure. Any optimal quadratic transport map
`T` from `μ` to `ν = (ρ.restrict Y).withDensity g` agrees `ρ.restrict X`-almost everywhere with the
gradient of a convex `u : E → ℝ` that is differentiable at every point of `X`, and there is an
exponent `α > 0` such that `∇ u` is `α`-Hölder on every compact subset of `X`. The quantitative
dependence of `α` on `E`, `ρ` and `(Λ M) / (λ m)` is exposed in
`Measure.exists_differentiableAt_and_holderOnWith_gradient_of_smul_restrict_le_mongeAmpereMeasure`.
-/
theorem exists_holderOnWith_of_isKantorovichOptimalTransportMap_of_convex
    {X Y : Set E} {f g : E → ℝ≥0∞} {T : E → E} {lam Lam m M : ℝ≥0}
    (hX : IsOpen X) (hXb : Bornology.IsBounded X)
    (hY : Convex ℝ Y) (hYb : Bornology.IsBounded Y)
    (hf : AEMeasurable f (ρ.restrict X)) (hg : Measurable g)
    (hlam : 0 < lam) (hm : 0 < m)
    (hflo : ∀ᵐ x ∂ρ.restrict X, (lam : ℝ≥0∞) ≤ f x)
    (hfhi : ∀ᵐ x ∂ρ.restrict X, f x ≤ Lam)
    (hglo : ∀ᵐ y ∂ρ.restrict Y, (m : ℝ≥0∞) ≤ g y)
    (hghi : ∀ᵐ y ∂ρ.restrict Y, g y ≤ M)
    [IsProbabilityMeasure ((ρ.restrict X).withDensity f)]
    (hT : IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ.restrict X).withDensity f) ((ρ.restrict Y).withDensity g) T) :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ (T =ᵐ[ρ.restrict X] ∇ u) ∧
      (∀ x ∈ X, DifferentiableAt ℝ u x) ∧ ∃ α : ℝ≥0, 0 < α ∧
        ∀ K, IsCompact K → K ⊆ X → ∃ C : ℝ≥0, HolderOnWith C α (∇ u) K := by
  obtain ⟨u, hu, hTu, hpos, hlo, hhi, -⟩ :=
    exists_ae_eq_gradient_and_subsingleton_of_isKantorovichOptimalTransportMap hX hXb hY hYb hf hg
      hlam hm hflo hfhi hglo hghi hT
  obtain ⟨C, hreg⟩ :=
    ρ.exists_differentiableAt_and_holderOnWith_gradient_of_smul_restrict_le_mongeAmpereMeasure
  obtain ⟨hd, hK⟩ := hreg (lam / M) (Lam / m) hpos X u hX hlo hhi
  exact ⟨u, hu, hTu, hd, (1 + C * (Lam / m) / (lam / M))⁻¹, inv_pos.2 (by positivity), hK⟩

/-- **Sobolev regularity of the Brenier potential** (De Philippis–Figalli–Savin 2013;
De Philippis–Figalli, Theorem 3.3, arXiv pp. 25–26). Let `X` be bounded and open, `Y` bounded and
convex, `0 < λ` and `0 < m`, with `λ ≤ f ≤ Λ` almost everywhere on `X` and `m ≤ g ≤ M` almost
everywhere on `Y`, where `μ = (ρ.restrict X).withDensity f` is a probability measure. Any optimal
quadratic transport map `T` from `μ` to `ν = (ρ.restrict Y).withDensity g` agrees
`ρ.restrict X`-almost everywhere with the gradient of a convex `u : E → ℝ` that is differentiable at
every point of `X`, and there is `ε > 0` such that `u` is of class `W^{2,1+ε}` on every compact
subset of `X`: the pointwise derivative `D(∇ u)` is the weak derivative of `∇ u` on `X`, and it
belongs to `L^{1+ε}(K)` for every compact `K ⊆ X`. That `ε` can be chosen in terms of `E`, `ρ` and
`(Λ M) / (λ m)` only is exposed in
`Measure.exists_hasWeakFDerivOn_and_memLpLoc_of_smul_restrict_le_mongeAmpereMeasure`. -/
theorem exists_memLpLoc_fderiv_gradient_of_isKantorovichOptimalTransportMap_of_convex
    {X Y : Set E} {f g : E → ℝ≥0∞} {T : E → E} {lam Lam m M : ℝ≥0}
    (hX : IsOpen X) (hXb : Bornology.IsBounded X)
    (hY : Convex ℝ Y) (hYb : Bornology.IsBounded Y)
    (hf : AEMeasurable f (ρ.restrict X)) (hg : Measurable g)
    (hlam : 0 < lam) (hm : 0 < m)
    (hflo : ∀ᵐ x ∂ρ.restrict X, (lam : ℝ≥0∞) ≤ f x)
    (hfhi : ∀ᵐ x ∂ρ.restrict X, f x ≤ Lam)
    (hglo : ∀ᵐ y ∂ρ.restrict Y, (m : ℝ≥0∞) ≤ g y)
    (hghi : ∀ᵐ y ∂ρ.restrict Y, g y ≤ M)
    [IsProbabilityMeasure ((ρ.restrict X).withDensity f)]
    (hT : IsKantorovichOptimalTransportMap (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((ρ.restrict X).withDensity f) ((ρ.restrict Y).withDensity g) T) :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ (T =ᵐ[ρ.restrict X] ∇ u) ∧
      (∀ x ∈ X, DifferentiableAt ℝ u x) ∧ ∃ ε : ℝ, 0 < ε ∧
        HasWeakFDerivOn ρ ⟨X, hX⟩ (∇ u) (fderiv ℝ (∇ u)) ∧
        MemLpLoc (ENNReal.ofReal (1 + ε)) X (fderiv ℝ (∇ u)) ρ := by
  obtain ⟨u, hu, hTu, hpos, hlo, hhi, -⟩ :=
    exists_ae_eq_gradient_and_subsingleton_of_isKantorovichOptimalTransportMap hX hXb hY hYb hf hg
      hlam hm hflo hfhi hglo hghi hT
  obtain ⟨_, hreg⟩ :=
    ρ.exists_differentiableAt_and_holderOnWith_gradient_of_smul_restrict_le_mongeAmpereMeasure
  obtain ⟨ε, hε, hsob⟩ :=
    ρ.exists_hasWeakFDerivOn_and_memLpLoc_of_smul_restrict_le_mongeAmpereMeasure
      ((Lam / m) / (lam / M))
  exact ⟨u, hu, hTu, (hreg (lam / M) (Lam / m) hpos X u hX hlo hhi).1, ε, hε,
    hsob (lam / M) (Lam / m) hpos (div_mul_cancel₀ _ hpos.ne').ge ⟨X, hX⟩ u hlo hhi⟩

end TauCeti
