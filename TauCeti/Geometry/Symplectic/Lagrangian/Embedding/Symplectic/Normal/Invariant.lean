/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Action
public import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle.Invariant
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic

/-!
# Invariant connections and minimal coupling forms on the symplectic normal bundle

Let `σ` be a nondegenerate two-form on a finite-dimensional manifold `N`, and let `f : M → N` be a
smooth embedding of a σ-compact Hausdorff manifold with symplectic tangent images, so that `f`
parametrizes a symplectic submanifold with symplectic normal bundle `TM^σ`
(`TauCeti.SmoothEmbedding.symplecticNormalSpace`) and fibre form `Ω = σ|TM^σ`
(`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`). Let a compact Lie group `Γ` act smoothly on
`N` preserving `σ`, and on `M` so that `f` is equivariant; for instance `Γ` may fix the submanifold
pointwise and act trivially on `M`. The differentials of the action form a smooth linear action of
`Γ` on `TM^σ` preserving `Ω` (`TauCeti.SmoothEmbedding.symplecticNormalAction`).

This file shows that `TM^σ` carries a smooth connection `∇` invariant under this action, and that
its minimal coupling form `ω_∇ = π^* (f^* σ) + dλ_∇` (`CovariantDerivative.minimalCouplingForm`)
is invariant under the action of `Γ` on the total space of `TM^σ`
(`TauCeti.SmoothEmbedding.exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_symplecticNormalAction`).
The connection is the Haar average of any smooth connection
(`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`), and the form on
the base is invariant because `f` is equivariant and `σ` is preserved, so the invariance of `ω_∇`
is `CovariantDerivative.mpullback_minimalCouplingForm_inv_smul`.

This is the model for the equivariant normal form of a symplectic action near an invariant compact
symplectic submanifold, such as a component of the fixed set of a compact group of
symplectomorphisms: the minimal coupling normal form
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm_of_isNondegenerate`) holds
for every smooth connection, and an invariant one makes the model form invariant.

## Main results

* `exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_symplecticNormalAction`,
  in the namespace `TauCeti.SmoothEmbedding`: the symplectic normal bundle of an equivariant
  symplectic embedding carries a smooth invariant connection with invariant minimal coupling form.

## References

* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 22 (equivariant normal forms near invariant submanifolds).
* V. Guillemin, E. Lerman and S. Sternberg, *Symplectic fibrations and multiplicity diagrams*,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
-/

public section

noncomputable section

open Bundle Manifold Module Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {n : ℕ∞ω} {σ : SmoothTwoForm J N} {hσ : σ.IsNondegenerate} {r : ℕ}
  {Γ : Type*} [Group Γ] [MulAction Γ M] [MulAction Γ N]
  {EΓ HΓ : Type*} [NormedAddCommGroup EΓ] [NormedSpace ℝ EΓ] [TopologicalSpace HΓ]
  {IΓ : ModelWithCorners ℝ EΓ HΓ} [TopologicalSpace Γ] [ChartedSpace HΓ Γ] [LieGroup IΓ ∞ Γ]
  [CompactSpace Γ] [T2Space Γ] [ContMDiffSMul IΓ J ∞ Γ N]
  {f : SmoothEmbedding I J n M N} (h : hσ.HasSymplecticTangentImages I f)
  (hf : ∀ (g : Γ) x, f (g • x) = g • f x)
  (hσΓ : ∀ g : Γ, SmoothForm.mpullback (fun y : N ↦ g • y)
    (ContMDiffSMul.contMDiff_const_smul (I := IΓ) g) σ = σ) (hn : n ≠ 0) (hn' : ∞ ≤ n)
  (hr : finrank ℝ V = finrank ℝ E + r)

/-- **Invariant minimal coupling forms on the symplectic normal bundle.** Let a compact Lie group
`Γ` act smoothly on `N` preserving the nondegenerate two-form `σ`, and on `M` so that the smooth
embedding `f` of a σ-compact Hausdorff symplectic submanifold of codimension `r` is equivariant.
Then the symplectic normal bundle `TM^σ` carries a smooth connection `∇` which is invariant under
the action of `Γ` by the differentials of its action on `N`
(`TauCeti.SmoothEmbedding.symplecticNormalAction`): for every section `s` differentiable at
`g⁻¹ • y`, `∇ (g • s) y = g ∘ ∇ s (g⁻¹ • y) ∘ d(g⁻¹ •)_y`. Its minimal coupling form
`π^* (f^* σ) + dλ_∇`, for the fibre form `Ω = σ|TM^σ`, is pulled back to itself by the action
`v ↦ g⁻¹ • v` of every `g` on the total space of `TM^σ`. -/
theorem exists_contMDiffCovariantDerivative_mpullback_minimalCouplingForm_symplecticNormalAction :
    letI := f.symplecticNormalFiberBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    letI := f.symplecticNormalVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    haveI := f.symplecticNormalContMDiffVectorBundle h hn (m := ∞) (by simpa using hn') (by simp) hr
    ∃ (cov : CovariantDerivative I (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn))
      (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞),
      (∀ (g : Γ) {s : Π x, f.symplecticNormalSpace hσ x hn} {y : M},
        MDifferentiableAt I (I.prod 𝓘(ℝ, Fin r → ℝ)) (fun x ↦ TotalSpace.mk' (Fin r → ℝ)
          (E := fun x ↦ f.symplecticNormalSpace hσ x hn) x (s x)) (g⁻¹ • y) →
        cov (fun z ↦ f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn g z (s (g⁻¹ • z))) y =
          (f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn g y :
              f.symplecticNormalSpace hσ (g⁻¹ • y) hn →L[ℝ] f.symplecticNormalSpace hσ y hn) ∘L
            cov s (g⁻¹ • y) ∘L mfderiv I I (fun z : M ↦ g⁻¹ • z) y) ∧
      ∀ (g : Γ) (ha : ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞
          fun v : TotalSpace (Fin r → ℝ) (fun x ↦ f.symplecticNormalSpace hσ x hn) ↦
            TotalSpace.mk' (Fin r → ℝ) (E := fun x ↦ f.symplecticNormalSpace hσ x hn)
              (g⁻¹ • v.proj)
              ((f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn g v.proj).symm v.snd)),
        SmoothForm.mpullback _ ha (cov.minimalCouplingForm
            (fun x ↦ f.symplecticNormalSpaceFlat hσ x hn)
            (f.contMDiff_symplecticNormalSpaceFlat h hn (m := ∞) (by simpa using hn') (by simp) hr)
            (SmoothForm.mpullback f (f.contMDiff.of_le hn') σ)) =
          cov.minimalCouplingForm (fun x ↦ f.symplecticNormalSpaceFlat hσ x hn)
            (f.contMDiff_symplecticNormalSpaceFlat h hn (m := ∞) (by simpa using hn') (by simp) hr)
            (SmoothForm.mpullback f (f.contMDiff.of_le hn') σ) := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ n := by simpa using hn'
  let := f.symplecticNormalFiberBundle h hn hm (by simp) hr
  let := f.symplecticNormalVectorBundle h hn hm (by simp) hr
  let := f.symplecticNormalContMDiffVectorBundle h hn hm (by simp) hr
  have : ContMDiffConstSMul J ∞ Γ N := ContMDiffSMul.contMDiffConstSMul IΓ
  let Φ := f.symplecticNormalAction IΓ (Fin r → ℝ) hσ hf hσΓ hn
  have hΦ := f.contMDiff_symplecticNormalAction_symm (IΓ := IΓ) h hf hσΓ hn hm (by simp) hr
  obtain ⟨cov, hcov, hinv⟩ := Φ.exists_contMDiffCovariantDerivative_smul_section hΦ
  refine ⟨cov, hcov, fun g _ _ hs ↦ hinv g hs, fun g _ ↦ ?_⟩
  have hfs : ContMDiff I J ∞ f := f.contMDiff.of_le hn'
  -- The action of `g⁻¹` on `M` is smooth, since `f` intertwines it with that on `N`.
  have hcomp : f ∘ (fun y : M ↦ g⁻¹ • y) = (fun z : N ↦ g⁻¹ • z) ∘ f := funext (hf g⁻¹)
  have hg : ContMDiff I I ∞ fun y : M ↦ g⁻¹ • y :=
    ((f.isSmoothEmbedding.of_le hn').contMDiff_iff_comp).2
      (hcomp ▸ (contMDiff_const_smul g⁻¹).comp hfs)
  -- The action of `g⁻¹` on `M` preserves `f^* σ`.
  have hfσ : SmoothForm.mpullback _ hg (SmoothForm.mpullback f hfs σ) =
      SmoothForm.mpullback f hfs σ := by
    rw [SmoothForm.mpullback_mpullback_of_comp_eq hg hfs hfs (contMDiff_const_smul g⁻¹) hcomp,
      hσΓ g⁻¹]
  exact cov.mpullback_minimalCouplingForm_inv_smul _ Φ
    (fun _ ↦ hΦ.comp (contMDiff_const.prodMk contMDiff_id)) g (hinv g)
    (f.symplecticNormalSpaceFlat_symplecticNormalAction g) hg hfσ

end TauCeti.SmoothEmbedding
