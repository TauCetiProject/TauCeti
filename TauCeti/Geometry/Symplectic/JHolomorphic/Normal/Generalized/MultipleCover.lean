/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ChernNumber
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.FirstChernClass
import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic

/-!
# The generalized normal bundle of a multiple cover

Let `u : S → N` be an immersed closed pseudoholomorphic curve in an almost complex manifold and
`φ : T → S` a finite holomorphic map onto its domain. The multiple cover `u ∘ φ` is critical
exactly at the branch points of `φ`, with critical order at `x` one less than the ramification index
of `φ` at `x`, so its total critical order is the ramification degree `R(φ)`. Hence the first Chern
number of its generalized normal bundle `N_(u ∘ φ)` is `deg φ · (c₁(u) - χ(S))`, `deg φ` times
the first Chern number of the normal bundle of `u`
(`TauCeti.evalFundamentalClass_firstChernClass_generalizedNormal_comp`). This combines the
splitting `c₁(u ∘ φ) = χ(T) + Z(u ∘ φ) + c₁(N_(u ∘ φ))` with `c₁(u ∘ φ) = deg φ · c₁(u)` and the
Riemann–Hurwitz formula `χ(T) = deg φ · χ(S) - R(φ)`.

## Main results

* `TauCeti.evalFundamentalClass_firstChernClass_generalizedNormal_comp`: the first Chern number of
  the generalized normal bundle of a multiple cover of an immersed curve.
-/

public section

noncomputable section

open Bundle Module Function
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open RiemannSurface SmoothAlmostComplexStructure

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T]
  [T2Space T] [CompactSpace T] [ConnectedSpace T]
  {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-- **The normal degree of a multiple cover.** Let `u` be an immersed closed curve and `φ` a
finite holomorphic map onto its domain. The first Chern number of the generalized normal bundle of
`u ∘ φ` is `deg φ` times `c₁(u) - χ(S)`, the first Chern number of the normal bundle of `u`. -/
theorem evalFundamentalClass_firstChernClass_generalizedNormal_comp
    (G₂ : Type) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
    [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G₂)]
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) (φ : FiniteHolomorphicMap T S)
    (hJφ : IsPseudoholomorphic (ofComplexManifold ℂ T) J
      (u.comp (realContMDiffMap φ φ.holomorphic)))
    (hφne : ∃ x₁ x₂, u.comp (realContMDiffMap φ φ.holomorphic) x₁ ≠
      u.comp (realContMDiffMap φ φ.holomorphic) x₂) :
    letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
    letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
    ((complexHomologicalOrientation T).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id T)
        (firstChernClass G₂ (generalizedNormalComplexStructure hJφ hφne).Fiber)).down =
      RiemannSurface.degree φ * (curveChernNumber G J u - eulerChar S) := by
  have h :=
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJφ hφne G₂ G
  have hc : ⇑(u.comp (realContMDiffMap φ φ.holomorphic)) = u ∘ φ :=
    funext fun x ↦ by simp only [ContMDiffMap.comp_apply, coe_realContMDiffMap, comp_apply]
  have hZ : totalCriticalPointOrder I (u.comp (realContMDiffMap φ φ.holomorphic)) =
      ramificationDegree φ := by
    rw [totalCriticalPointOrder_def, ramificationDegree_def, hc]
    refine finsum_congr fun x ↦ ?_
    have hx := criticalPointOrder_comp u.contMDiff hJu hne (φ := φ) (x := x)
      (.of_forall fun y ↦ φ.holomorphic y)
    rw [(criticalPointOrder_eq_zero_iff u.contMDiff hJu hne _).2 (himm _), mul_zero, add_zero] at hx
    exact hx
  rw [hZ, ← curveChernNumber_def, curveChernNumber_comp_finiteHolomorphicMap,
    φ.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree] at h
  linear_combination -h

end TauCeti
