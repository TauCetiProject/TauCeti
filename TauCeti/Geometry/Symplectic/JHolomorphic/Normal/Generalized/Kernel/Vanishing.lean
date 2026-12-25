/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FundamentalClass
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.FirstChernClass
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Kernel
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.MultipleCover
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroCount

/-!
# Vanishing of the normal kernel in negative degree

Let `u : S → N` be a nonconstant closed connected pseudoholomorphic curve in an almost complex
four-manifold. Its generalized normal bundle `N_u` is then a complex line bundle, and the normal
Cauchy–Riemann operator `D_u^N` is a real Cauchy–Riemann operator on it. By the zero count for
solutions of such an equation, a nonzero solution has a nonnegative number of zeros, counted with
multiplicity, equal to the first Chern number of `N_u`. Hence `ker D_u^N = 0` when
`c₁(N_u)[S] < 0` (`TauCeti.generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg`).

Let `N` be Hausdorff and `σ`-compact. If `φ` is a finite holomorphic map onto `S`, then
`c₁(N_(u ∘ φ)) = deg φ · c₁(N_u)`. So when `c₁(N_u)[S] < 0`, the normal kernels of all multiple
covers of `u` vanish as well
(`TauCeti.generalizedNormalKernel_comp_eq_bot_of_evalFundamentalClass_neg`).

## Main results

* `TauCeti.generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg`: the normal kernel of a
  curve in a four-manifold vanishes in negative normal degree.
* `TauCeti.generalizedNormalKernel_comp_eq_bot_of_evalFundamentalClass_neg`: so do the normal
  kernels of its multiple covers.

## References

* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159 (the argument for embedded curves).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem C.1.10 (iii) (the zero count).
* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), §§3.3–3.4 (the generalized normal bundle and its operator
  for curves with critical points).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open RiemannSurface SmoothAlmostComplexStructure

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-- **The normal kernel vanishes in negative degree.** If the generalized normal bundle `N_u` is a
complex line bundle and `c₁(N_u)[S] < 0`, then `ker D_u^N = 0`. -/
theorem generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg (hE : finrank ℝ E = 4)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hneg : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      haveI : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (generalizedNormalComplexStructure hJu hne).Fiber)).down < 0) :
    generalizedNormalKernel hJu hne = ⊥ := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  let K := generalizedNormalComplexStructure hJu hne
  let := VectorBundle.restrictScalars ℝ ℂ ℂ K.Fiber
  have := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
  have hJN := contMDiff_generalizedNormalComplexStructure hJu hne
  have := K.contMDiffVectorBundle_fiber ℂ hJN
  refine (Submodule.eq_bot_iff _).2 fun ν hν ↦ ?_
  obtain ⟨hs, hD⟩ := (mem_generalizedNormalKernel_iff hJu hne).1 hν
  have hν' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun x ↦ TotalSpace.mk' ℂ (E := K.Fiber) x (ν x)) := by
    refine (K.contMDiff_section_fiberEquiv_symm ℂ hJN hs).congr fun x ↦ ?_
    exact congrArg (TotalSpace.mk' ℂ x) ((K.fiberEquiv x).symm_apply_apply (ν x)).symm
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def] at hneg
  exact IsRealCauchyRiemannOperator.eq_zero_of_evalFundamentalClass_complexEulerClass_neg
    (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne ℂ)
    (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne ℂ) hneg
    (hν'.of_le (by simp)) hD

/-- **The normal kernels of multiple covers vanish in negative degree.** Let `u : S → N` be a
nonconstant closed pseudoholomorphic curve in a Hausdorff `σ`-compact almost complex four-manifold
with `c₁(N_u)[S] < 0`. Then `ker D_(u ∘ φ)^N = 0` for every finite holomorphic map `φ` onto `S`. The
genus of `S` is arbitrary, and `u` may have critical points. -/
theorem generalizedNormalKernel_comp_eq_bot_of_evalFundamentalClass_neg
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T] [T2Space T]
    [CompactSpace T] [ConnectedSpace T] [T2Space N] [SigmaCompactSpace N] (hE : finrank ℝ E = 4)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hneg : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      haveI : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (generalizedNormalComplexStructure hJu hne).Fiber)).down < 0)
    (φ : FiniteHolomorphicMap T S) :
    generalizedNormalKernel (hJu.comp_realContMDiffMap φ φ.holomorphic)
      (exists_comp_finiteHolomorphicMap_ne hne φ) = ⊥ := by
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  refine generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg hE _ _ ?_
  rw [evalFundamentalClass_firstChernClass_generalizedNormal_comp ℂ hJu hne φ]
  exact mul_neg_of_pos_of_neg (mod_cast RiemannSurface.degree_pos φ) hneg

end TauCeti
