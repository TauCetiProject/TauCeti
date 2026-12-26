/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ChernNumber
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.FirstChernClass
import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Naturality

/-!
# The generalized normal bundle of a multiple cover

Let `u : S → N` be a nonconstant closed pseudoholomorphic curve in a Hausdorff `σ`-compact almost
complex manifold and `φ : T → S` a finite holomorphic map onto its domain. The first Chern number
of the generalized normal bundle `N_(u ∘ φ)` of the multiple cover `u ∘ φ` is `deg φ` times that of
`N_u`
(`TauCeti.evalFundamentalClass_firstChernClass_generalizedNormal_comp`), whether or not `u` has
critical points. This combines the splittings `c₁(u) = χ(S) + Z(du) + c₁(N_u)` and
`c₁(u ∘ φ) = χ(T) + Z(d(u ∘ φ)) + c₁(N_(u ∘ φ))` with `c₁(u ∘ φ) = deg φ · c₁(u)`, the
Riemann–Hurwitz formula `χ(T) = deg φ · χ(S) - R(φ)`, and
`Z(d(u ∘ φ)) = R(φ) + deg φ · Z(du)`.

## Main results

* `TauCeti.evalFundamentalClass_firstChernClass_generalizedNormal_comp`: the first Chern number of
  the generalized normal bundle of a multiple cover.
-/

public section

noncomputable section

open Bundle Module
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
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-- **The normal degree of a multiple cover.** Let `u` be a nonconstant closed pseudoholomorphic
curve in a Hausdorff `σ`-compact manifold and `φ` a finite holomorphic map onto its domain. The
first Chern number of the generalized normal bundle of `u ∘ φ` is `deg φ` times that of the
generalized normal bundle of `u`. -/
theorem evalFundamentalClass_firstChernClass_generalizedNormal_comp
    (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (φ : FiniteHolomorphicMap T S) :
    haveI hJφ := hJu.comp_realContMDiffMap φ φ.holomorphic
    haveI hφne := exists_comp_finiteHolomorphicMap_ne hne φ
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
    letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
    ((complexHomologicalOrientation T).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id T)
        (firstChernClass G (generalizedNormalComplexStructure hJφ hφne).Fiber)).down =
      RiemannSurface.degree φ *
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass G (generalizedNormalComplexStructure hJu hne).Fiber)).down := by
  have hJφ := hJu.comp_realContMDiffMap φ φ.holomorphic
  have hφne := exists_comp_finiteHolomorphicMap_ne hne φ
  -- `G × ℂ` is a complex model fibre of the tangent bundle of the target.
  have hE := two_mul_finrank_generalizedNormalComplexStructure_fiber_add_two hJu hne hne.choose
  have : Fact (finrank ℝ E = 2 * finrank ℂ (G × ℂ)) := ⟨by
    have h : finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G := Fact.out
    rw [finrank_fin_fun] at h
    rw [Module.finrank_prod, finrank_self]
    omega⟩
  have hu :=
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJu hne G (G × ℂ)
  have h :=
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJφ hφne G (G × ℂ)
  have hc : ⇑(u.comp (realContMDiffMap φ φ.holomorphic)) = u ∘ φ :=
    funext fun x ↦ by
      simp only [ContMDiffMap.comp_apply, coe_realContMDiffMap, Function.comp_apply]
  have hZ : totalCriticalPointOrder I (u.comp (realContMDiffMap φ φ.holomorphic)) =
      ramificationDegree φ + RiemannSurface.degree φ * totalCriticalPointOrder I u := by
    rw [hc, u.contMDiff.totalCriticalPointOrder_comp_finiteHolomorphicMap hJu hne]
  rw [← curveChernNumber_def] at hu
  rw [hZ, ← curveChernNumber_def, curveChernNumber_comp_finiteHolomorphicMap,
    φ.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree, Nat.cast_add, Nat.cast_mul] at h
  linear_combination (RiemannSurface.degree φ : ℤ) * hu - h

end TauCeti
