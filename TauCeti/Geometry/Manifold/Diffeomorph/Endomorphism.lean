/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Transporting the smoothness of endomorphism fields along a diffeomorphism

Let `A_(p, x)` be a family of endomorphisms of the tangent spaces `T_x M` of a manifold `M`,
indexed by a parameter `p` in a manifold `P`, and read it as the section
`(p, x) ↦ A_(p, x)` of the endomorphism bundle of `TM` along the projection `P × M → M`. Let a
`C^n` diffeomorphism `h : M → N` intertwine it near `(p, x)` with a family `B_(q, y)` of
endomorphisms of the tangent spaces of `N`, indexed by `q ∈ Q`, along a map `g : P → Q`:

`dh_y ∘ A_(p', y) = B_(g p', h y) ∘ dh_y` for `(p', y)` near `(p, x)`.

Then `A_(p', y) = (dh_y)⁻¹ ∘ B_(g p', h y) ∘ dh_y`, so on total spaces `A` is the tangent map of
`h`, followed by `B` at the reparametrized point and the tangent map of `h⁻¹`. If `B` is `C^m` at
`(g p, h x)`, `g` is `C^m` at `p` and `m + 1 ≤ n`, then `A` is `C^m` at `(p, x)`
(`Diffeomorph.contMDiffAt_of_mfderiv_apply_eq`).

With `N = M` and `B = A`, this is how equivariance of a family under a group of deck
transformations spreads its regularity from a fundamental domain: smoothness near one point of an
orbit gives smoothness near every point of that orbit.

## Main results

* `Diffeomorph.contMDiffAt_of_mfderiv_apply_eq`: a family intertwined by a diffeomorphism with a
  family that is `C^m` at the image point is `C^m`.
-/

public section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q]
  {m n : ℕ∞ω}

/-- **Transporting the smoothness of an endomorphism field along a diffeomorphism.** Let
`h : M → N` be a `C^n` diffeomorphism with `m + 1 ≤ n`, let `A_(p, x)` be a family of
endomorphisms of the tangent spaces of `M`, indexed by `p ∈ P`, and `B_(q, y)` one of `N`, indexed
by `q ∈ Q`, with `dh_y ∘ A_(p', y) = B_(g p', h y) ∘ dh_y` for `(p', y)` near `(p, x)`. If `g` is
`C^m` at `p` and `B` is `C^m` at `(g p, h x)`, as a section of the endomorphism bundle along
`Q × N → N`, then `A` is `C^m` at `(p, x)`, as a section along `P × M → M`. -/
theorem contMDiffAt_of_mfderiv_apply_eq
    (h : M ≃ₘ^n⟮I, J⟯ N) (hmn : m + 1 ≤ n) {g : P → Q}
    {A : P → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {B : Q → ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y} {p : P} {x : M}
    (hAB : ∀ᶠ r in 𝓝 (p, x), ∀ v : TangentSpace I r.2,
      mfderiv I J h r.2 (A r.1 r.2 v) = B (g r.1) (h r.2) (mfderiv I J h r.2 v))
    (hg : ContMDiffAt IP IQ m g p)
    (hB : ContMDiffAt (IQ.prod J) (J.prod 𝓘(ℝ, E' →L[ℝ] E')) m
      (fun r : Q × N ↦ TotalSpace.mk' (E' →L[ℝ] E')
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y) r.2 (B r.1 r.2))
      (g p, h x)) :
    ContMDiffAt (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) m
      (fun r : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2 (A r.1 r.2))
      (p, x) := by
  have hn : n ≠ 0 := fun h0 ↦ by simp [h0] at hmn
  rw [TauCeti.contMDiffAt_hom_bundle_prod_iff]
  intro v
  -- The family `B` at the image point, read on total spaces.
  have hB' := (TauCeti.contMDiffAt_hom_bundle_prod_iff
    (E₁ := fun y : N ↦ TangentSpace J y) (E₂ := fun y : N ↦ TangentSpace J y)
    (fun r : Q × N ↦ B r.1 r.2) (g p, h x)).1 hB (mfderiv I J h x v)
  have ht := (h.contMDiff.contMDiff_tangentMap hmn).contMDiffAt
    (x := (⟨x, v⟩ : TangentBundle I M))
  have hti := (h.symm.contMDiff.contMDiff_tangentMap hmn).contMDiffAt
    (x := (⟨h x, B (g p) (h x) (mfderiv I J h x v)⟩ : TangentBundle J N))
  have hcomp := hti.comp (p, (⟨x, v⟩ : TangentBundle I M))
    (hB'.comp (p, (⟨x, v⟩ : TangentBundle I M))
      ((hg.comp (p, (⟨x, v⟩ : TangentBundle I M)) contMDiffAt_fst).prodMk
        (ht.comp (p, (⟨x, v⟩ : TangentBundle I M)) contMDiffAt_snd)))
  refine hcomp.congr_of_eventuallyEq ?_
  -- Near `(p, v)`, the intertwining relation turns the composite back into `A`.
  have hcont : ContinuousAt (fun q : P × TangentBundle I M ↦ (q.1, q.2.proj))
      (p, (⟨x, v⟩ : TangentBundle I M)) :=
    (continuous_fst.prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd)).continuousAt
  filter_upwards [hcont.eventually hAB] with ⟨q, y, w⟩ hq
  dsimp only at hq
  have hA : A q y w = (mfderiv I J h y).inverse (B (g q) (h y) (mfderiv I J h y w)) := by
    rw [← hq w, (h.isInvertible_mfderiv hn).inverse_apply_self]
  exact (congrArg (TotalSpace.mk' E y) hA).trans (h.tangentMap_symm_mk hn y _).symm

end Diffeomorph
