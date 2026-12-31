/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.PrescribedDifferential
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# Functions with prescribed normal gradient along a closed submanifold

Let `f : M → N` be a smooth embedding with closed image into a Riemannian manifold, and let `ν` be a
smooth section of its normal bundle. There is a smooth function `ψ` on `N` that vanishes along `f`
and whose gradient there is the representative of `ν` orthogonal to `f`
(`TauCeti.SmoothEmbedding.exists_contMDiffMap_mvfderiv_eq_inner_normalRepresentative`). This is the
extension theorem with prescribed differential
(`TauCeti.SmoothEmbedding.exists_contMDiffMap_mvfderiv_eq`) for the function `0` on `M` and the
covectors `⟪ν, ·⟫`, which vanish on the tangent spaces of `M`.
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E V P H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ V H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-- **Ambient functions with a prescribed normal gradient.** For a smooth section `ν` of the normal
bundle of an embedding `f` with closed image, there is a smooth function `ψ` on the ambient manifold
that vanishes along `f` and whose gradient there is the representative of `ν` orthogonal to `f`. -/
theorem exists_contMDiffMap_mvfderiv_eq_inner_normalRepresentative (f : SmoothEmbedding I J ∞ M N)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hcl : IsClosed (range f)) :
    letI := f.normalSpaceFiberBundle hn hdim
    ∀ {ν : Π x, f.isImmersion.NormalSpace x hn},
      ContMDiff I (I.prod 𝓘(ℝ, P)) ∞ (fun x ↦ TotalSpace.mk' P x (ν x)) →
      ∃ ψ : C^∞⟮J, N; ℝ⟯, ∀ x, ψ (f x) = 0 ∧ ∀ v : TangentSpace J (f x),
        mvfderiv J ψ (f x) v = inner ℝ (f.normalRepresentative x hn (ν x)) v := by
  intro ν hν
  let := f.normalSpaceFiberBundle hn hdim
  have hr : ContMDiff I J.tangent ∞ fun x ↦
      TotalSpace.mk' V (f x) (f.normalRepresentative x hn (ν x)) :=
    (f.contMDiff_normalRepresentative hn (by simp) hdim).comp hν
  obtain ⟨ψ, hψ⟩ := f.exists_contMDiffMap_mvfderiv_eq (by simp) hcl (g := fun _ ↦ (0 : ℝ))
    contMDiff_const (A := fun x ↦ innerSL ℝ (f.normalRepresentative x hn (ν x)))
    (fun x ↦ contMDiffWithinAt_univ.1
      (ContMDiffWithinAt.innerSL_bundle (b := f) (hr x).contMDiffWithinAt))
    fun x ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [mvfderiv_const, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        f.inner_normalRepresentative_mfderiv]
      rfl
  exact ⟨ψ, fun x ↦ ⟨(hψ x).1, fun v ↦ by rw [(hψ x).2, innerSL_apply_apply]⟩⟩

end TauCeti.SmoothEmbedding
