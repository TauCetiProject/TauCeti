/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Constructions
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback

/-!
# Pullbacks of real Cauchy–Riemann operators that correspond under a bundle isomorphism

Let `θ : N → N'` be a smooth map, let `W → N` and `V → N'` be complex vector bundles with real
Cauchy–Riemann operators `D` and `D'`, and let `Φ y : W y ≃ V (θ y)` be a smooth family of complex
linear isomorphisms under which `D` is the pullback of `D'`: `Φ (D (Φ⁻¹ ∘ s ∘ θ)) = (D' s) ∘ dθ`
for smooth sections `s` of `V`. Typically `θ` is a reparametrization of a curve, and `W` and `V` are
the normal bundles of the reparametrized curve and of the curve.

For a pseudoholomorphic map `ψ : M → N`, such as a covering, the pullback operators `ψ*D` on `ψ*W`
and `(θ ∘ ψ)*D'` on `(θ ∘ ψ)*V` then correspond under `Φ ∘ ψ`
(`TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_comp_apply_of_bundleEquiv`).
So the kernels of `ψ*D` and of `(θ ∘ ψ)*D'` correspond under `Φ ∘ ψ`. The proof transports `ψ*D`
along `Φ ∘ ψ` and uses the uniqueness of the pullback
(`TauCeti.IsRealCauchyRiemannOperator.eq_cauchyRiemannOperatorPullback`).

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_comp_apply_of_bundleEquiv`:
  the pullbacks of two operators that correspond under a bundle isomorphism correspond.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3.2 (pullbacks of Cauchy–Riemann operators along coverings).
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E E' E'' H H' H'' M N N' F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace N'] [ChartedSpace H'' N']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : N' → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, TopologicalSpace (V y)]
  [FiberBundle F V] [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, IsScalarTower ℝ ℂ (V y)] [VectorBundle ℝ F V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, TopologicalSpace (W y)]
  [FiberBundle G W] [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [VectorBundle ℝ G W]
  {θ : C^∞⟮I', N; I'', N'⟯} {ψ : C^∞⟮I, M; I', N⟯}

variable [IsManifold I ∞ M] [IsManifold I' ∞ N] [FiniteDimensional ℝ F]
  [∀ y, ContinuousSMul ℂ (V y)] [ContMDiffVectorBundle ∞ F V I'']
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [∀ y, ContinuousSMul ℂ (W y)] [ContMDiffVectorBundle ∞ G W I']
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure I' N}
  {D : (Π y : N, W y) → Π y : N, TangentSpace I' y →L[ℝ] W y}
  {D' : (Π y : N', V y) → Π y : N', TangentSpace I'' y →L[ℝ] V y}

/-- **Pullbacks of operators that correspond under a bundle isomorphism.** Let `Φ y : W y ≃ V (θ y)`
be a smooth family of complex linear isomorphisms covering a smooth map `θ : N → N'`. Let `D` and
`D'` be operators on `W` and `V`, with `D` a real Cauchy–Riemann operator, such that
`Φ (D (Φ⁻¹ ∘ s ∘ θ)) = (D' s) ∘ dθ` at `ψ x` for every section `s` of `V` smooth near `θ (ψ x)`;
here one may use that the section `Φ⁻¹ ∘ s ∘ θ` of `W` is differentiable at `ψ x`. Then, for a
pseudoholomorphic map `ψ : M → N`, the pullbacks of `D` along `ψ` and of `D'` along `θ ∘ ψ`
correspond under `Φ ∘ ψ` at `x`, on the sections of `ψ*W` differentiable there. -/
theorem IsRealCauchyRiemannOperator.cauchyRiemannOperatorPullback_comp_apply_of_bundleEquiv
    (hD : IsRealCauchyRiemannOperator G j' D) (hψ : IsPseudoholomorphic j j' ψ)
    {Φ : ∀ y, W y ≃L[ℂ] ((θ : N → N') *ᵖ V) y}
    (hΦ : ContMDiff I' (I'.prod 𝓘(ℝ, G →L[ℝ] F)) ∞ fun y ↦
      TotalSpace.mk' (G →L[ℝ] F) (E := fun y ↦ W y →L[ℝ] ((θ : N → N') *ᵖ V) y) y
        ((Φ y).restrictScalars' ℝ : W y →L[ℝ] ((θ : N → N') *ᵖ V) y))
    {x : M}
    (hDD' : ∀ s : Π y, V y,
      (∀ᶠ y in 𝓝 (θ (ψ x)), ContMDiffAt I'' (I''.prod 𝓘(ℝ, F)) ∞ (T% s) y) →
      MDifferentiableAt I' (I'.prod 𝓘(ℝ, G))
        (fun z ↦ TotalSpace.mk' G z ((Φ z).symm (s (θ z)))) (ψ x) →
      ∀ v, Φ (ψ x) (D (fun z ↦ (Φ z).symm (s (θ z))) (ψ x) v) =
        D' s (θ (ψ x)) (mfderiv I' I'' θ (ψ x) v))
    {σ : Π x, ((ψ : M → N) *ᵖ W) x}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, G))
      (fun z ↦ TotalSpace.mk' G (E := (ψ : M → N) *ᵖ W) z (σ z)) x)
    (v : TangentSpace I x) :
    cauchyRiemannOperatorPullback F j (θ.comp ψ) D' (fun z ↦ Φ (ψ z) (σ z)) x v =
      Φ (ψ x) (cauchyRiemannOperatorPullback G j ψ D σ x v) := by
  let Ψ : ∀ z, ((ψ : M → N) *ᵖ W) z ≃L[ℂ] ((θ.comp ψ : M → N') *ᵖ V) z := fun z ↦ Φ (ψ z)
  have := FiniteDimensional.completeSpace ℝ G
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  -- The inverses of the isomorphisms `Φ y` are again a smooth family.
  have hΦs := hΦ.clm_bundle_equiv_symm (Φ := fun y ↦ (Φ y).restrictScalars' ℝ)
  have hT := (hD.pullback hψ).transport (Φ := Ψ)
    fun _ _ hτ ↦ by
      have h := Bundle.Pullback.mdifferentiableAt_clm_bundle_apply_of_comp h0
        (hΦs.mdifferentiableAt h0) hτ
      simp only [ContinuousLinearEquiv.restrictScalars'_symm, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_restrictScalars'] at h
      -- The fibres of `(θ ∘ ψ)*V` at `z` and of `θ*V` at `ψ z` are both `V (θ (ψ z))`.
      exact h
  have key := hT.eq_cauchyRiemannOperatorPullback (φ := θ.comp ψ) (D := D') (x := x)
    (fun s hs ↦ ?_)
    (by simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_restrictScalars'] using
      Bundle.Pullback.mdifferentiableAt_comp_clm_bundle_apply h0 (hΦ.mdifferentiableAt h0) hσ)
  · refine (DFunLike.congr_fun key v).symm.trans
      ((DFunLike.congr_fun (sectionTransport_apply Ψ _ x) v).trans ?_)
    refine congrArg (Φ (ψ x)) (congrArg
      (fun τ ↦ cauchyRiemannOperatorPullback G j ψ D τ x v) (funext fun z ↦ ?_))
    exact (Ψ z).symm_apply_apply (σ z)
  · -- `Ψ⁻¹` carries the pullback of `s` to the pullback of the section `Φ⁻¹ ∘ s ∘ θ` of `W`.
    have hsθ : MDifferentiableAt I' (I'.prod 𝓘(ℝ, F))
        (fun z ↦ TotalSpace.mk' F (E := (θ : N → N') *ᵖ V) z (s (θ z))) (ψ x) :=
      Manifold.mdifferentiableAt_pullback_of_mdifferentiableAt θ
        ((hs.self_of_nhds.mdifferentiableAt (by simp)).comp (ψ x)
          (θ.contMDiff.mdifferentiableAt (by simp)))
    have hs₁ : MDifferentiableAt I' (I'.prod 𝓘(ℝ, G))
        (fun z ↦ TotalSpace.mk' G z ((Φ z).symm (s (θ z)))) (ψ x) := by
      simpa only [ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_restrictScalars'_symm] using
        (hΦs.mdifferentiableAt h0).clm_bundle_apply hsθ
    ext v
    have h := DFunLike.congr_fun (hD.cauchyRiemannOperatorPullback_sectionPullback
      (hψ.isPseudoholomorphicAt x) hs₁) v
    refine (DFunLike.congr_fun (sectionTransport_apply Ψ _ x) v).trans ?_
    have hsψ : (fun y ↦ (Ψ y).symm (sectionPullback (θ.comp ψ) s y)) =
        sectionPullback ψ fun z ↦ (Φ z).symm (s (θ z)) :=
      funext fun y ↦ (congrArg (Ψ y).symm (sectionPullback_apply (θ.comp ψ) s y)).trans
        (sectionPullback_apply ψ (fun z ↦ (Φ z).symm (s (θ z))) y).symm
    rw [hsψ]
    refine (congrArg (Φ (ψ x)) (h.trans (formPullback_apply _ x v))).trans ?_
    refine (hDD' s hs hs₁ _).trans ?_
    refine Eq.trans ?_ (formPullback_apply (f := θ.comp ψ) (D' s) x v).symm
    -- The chain rule is stated for `θ ∘ ψ`, which is the coercion of `θ.comp ψ` by definition
    -- (`ContMDiffMap.comp_apply`). Rewriting with that equality is not type correct, because the
    -- fibre `V (θ.comp ψ x)` in which both sides lie depends on it.
    exact congrArg (D' s (θ (ψ x))) (mfderiv_comp_apply x
      (θ.contMDiff.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp)) v).symm

end TauCeti
