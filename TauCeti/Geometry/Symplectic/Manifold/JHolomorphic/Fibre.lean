/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Pseudoholomorphic fibres and sections

Let `q : X → N` be a map between almost complex manifolds `(X, J)` and `(N, j)`. This file relates
the `J`-invariance of the vertical spaces `ker dq` to pseudoholomorphic fibres and sections.

* If a neighbourhood of `a` in a pseudoholomorphic immersion `D : M → X` lies in a fibre of `q`, and
  `q` is a submersion at `D a` with fibres of the dimension of `M`, then the vertical space of `q`
  at `D a` is the tangent space of `D`, and so is `J`-invariant
  (`TauCeti.IsPseudoholomorphicAt.mfderiv_apply_eq_zero_of_eventuallyEq_const`).
* If the vertical space of `q` at `f b` is `J`-invariant for a pseudoholomorphic section `f` of `q`,
  then `q` is pseudoholomorphic at `f b`
  (`TauCeti.IsPseudoholomorphicAt.of_comp_eventuallyEq_id`).

Together they show that the projection of a tube foliated by pseudoholomorphic discs around a
pseudoholomorphic curve is pseudoholomorphic along the curve, which is how
`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.DiscTube` uses them.
-/

public section

open Module
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I' : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I' ∞ X]
  {J : SmoothAlmostComplexStructure I' X}
  {E₁ H₁ M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ ∞ M]
  {E₂ H₂ N : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace N] [ChartedSpace H₂ N]
  {j : SmoothAlmostComplexStructure I₁ M} {q : X → N} {D : M → X} {a : M}

/-- **Pseudoholomorphic fibres have `J`-invariant tangent spaces.** Let `q : X → N` have surjective
differential at `D a`, and let `D : M → X` be pseudoholomorphic at `a` with injective differential,
mapping a neighbourhood of `a` to a fibre of `q`. If the dimensions of `M` and `N` add up to that of
`X`, the kernel of `dq` at `D a` is the tangent space of `D`, and so is invariant under `J`. -/
theorem IsPseudoholomorphicAt.mfderiv_apply_eq_zero_of_eventuallyEq_const [FiniteDimensional ℝ E]
    (hD : IsPseudoholomorphicAt j J D a) (hinj : Function.Injective (mfderiv I₁ I' D a))
    (hs : Function.Surjective (mfderiv I' I₂ q (D a)))
    (hconst : q ∘ D =ᶠ[𝓝 a] fun _ ↦ q (D a)) (hdim : finrank ℝ E = finrank ℝ E₁ + finrank ℝ E₂)
    {v : TangentSpace I' (D a)} (hv : mfderiv I' I₂ q (D a) v = 0) :
    mfderiv I' I₂ q (D a) (J (D a) v) = 0 := by
  have hconst' : ∀ᶠ b in 𝓝 a, q (D b) = q (D a) := hconst
  have hrange := IsRegularPoint.range_mfderiv_eq_ker_mfderiv hconst'
    (isRegularPoint_iff.2 hs) hinj (by omega)
  obtain ⟨w, rfl⟩ : v ∈ (mfderiv I₁ I' D a).range := hrange ▸ hv
  have h := range_mfderiv_le_ker_mfderiv_of_eventually_eq (I := I') (J := I₂) (K := I₁) hconst'
    ⟨j a w, rfl⟩
  exact (congrArg (mfderiv I' I₂ q (D a)) (hD.mfderiv_apply_commute w).symm).trans h

/-- **A projection is pseudoholomorphic along a pseudoholomorphic section.** If `f` is
pseudoholomorphic at `b` and `q ∘ f = id` near `b`, and the kernel of `dq` at `f b` is
`J`-invariant, then `q` is pseudoholomorphic at `f b`. -/
theorem IsPseudoholomorphicAt.of_comp_eventuallyEq_id [IsManifold I₂ ∞ N]
    {j : SmoothAlmostComplexStructure I₂ N} {f : N → X} {b : N}
    (hf : IsPseudoholomorphicAt j J f b) (hq : MDifferentiableAt I' I₂ q (f b))
    (hqf : q ∘ f =ᶠ[𝓝 b] id)
    (hJ : ∀ v, mfderiv I' I₂ q (f b) v = 0 → mfderiv I' I₂ q (f b) (J (f b) v) = 0) :
    IsPseudoholomorphicAt J j q (f b) := by
  refine isPseudoholomorphicAt_iff_mfderiv.2 ⟨hq, fun v ↦ ?_⟩
  let L : TangentSpace I' (f b) →L[ℝ] E₂ := mfderiv I' I₂ q (f b)
  let δ : E₂ →L[ℝ] TangentSpace I' (f b) := mfderiv I₂ I' f b
  have hLδ (w : E₂) : L (δ w) = w :=
    hq.mfderiv_apply_mfderiv_of_eventuallyEq_id hf.mdifferentiableAt hqf w
  -- `v` differs from the image of `L v` under the section by a vertical vector.
  have h0 : L (J.toEndomorphism (f b) (v - δ (L v))) = 0 :=
    hJ _ ((map_sub L _ _).trans (sub_eq_zero.2 (hLδ _).symm))
  have h1 : J.toEndomorphism (f b) (δ (L v)) = δ (j b (L v)) :=
    (hf.mfderiv_apply_commute (L v)).symm
  rw [map_sub, map_sub, h1] at h0
  exact ((sub_eq_zero.1 h0).trans (hLδ _)).trans (j.apply_congr hqf.eq_of_nhds.symm (L v))

end TauCeti
