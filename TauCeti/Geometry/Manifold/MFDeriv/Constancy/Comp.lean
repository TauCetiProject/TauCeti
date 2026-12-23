/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Composites of nonconstant maps

Let `f : M → N` be a nonconstant differentiable map on a preconnected real manifold, and let
`g : N → P` have injective differential at every point of the image of `f`. Then `g ∘ f` is
nonconstant (`MDifferentiable.exists_comp_apply_ne`): otherwise `dg ∘ df = 0`, so `df = 0` and `f`
is constant. The map `g` itself need not be injective.

## Main results

* `MDifferentiable.exists_comp_apply_ne`: the statement for differentiable maps.
* `ContMDiffMap.exists_comp_apply_ne`: the statement for bundled `C^n` maps.
* `Diffeomorph.exists_comp_apply_ne`: a nonconstant bundled `C^n` map stays nonconstant after
  composition with a diffeomorphism of the target.
-/

public section

open Function
open scoped Manifold

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {n : WithTop ℕ∞}

/-- A nonconstant differentiable map `f` on a preconnected real manifold stays nonconstant after
composition with a map `g` whose differential is injective at every point of the image of `f`. -/
theorem MDifferentiable.exists_comp_apply_ne [IsManifold I 1 M] [IsManifold J 1 N]
    [PreconnectedSpace M] {f : M → N} {g : N → P} (hf : MDifferentiable I J f)
    (hg : ∀ x, Injective (mfderiv J K g (f x))) (hne : ∃ x₁ x₂, f x₁ ≠ f x₂) :
    ∃ x₁ x₂, g (f x₁) ≠ g (f x₂) := by
  by_contra! h
  obtain ⟨x₁, x₂, hx⟩ := hne
  refine hx (hf.apply_eq_of_mfderiv_eq_zero (fun x ↦ ?_) x₁ x₂)
  have hconst : g ∘ f = fun _ ↦ g (f x) := funext fun y ↦ h y x
  rw [← TauCeti.mfderiv_comp_eq_zero_iff_of_injective (hg x) (hf x), hconst, mfderiv_const]

/-- A nonconstant bundled `C^n` map `f`, `n ≠ 0`, on a preconnected real manifold stays nonconstant
after composition with a bundled map `g` whose differential is injective at every point of the image
of `f`. -/
theorem ContMDiffMap.exists_comp_apply_ne [IsManifold I 1 M] [IsManifold J 1 N]
    [PreconnectedSpace M] {f : C^n⟮I, M; J, N⟯} {g : C^n⟮J, N; K, P⟯} (hn : n ≠ 0)
    (hg : ∀ x, Injective (mfderiv J K g (f x))) (hne : ∃ x₁ x₂, f x₁ ≠ f x₂) :
    ∃ x₁ x₂, g.comp f x₁ ≠ g.comp f x₂ := by
  simpa only [ContMDiffMap.comp_apply] using
    (f.contMDiff.mdifferentiable hn).exists_comp_apply_ne hg hne

/-- A nonconstant bundled `C^n` map stays nonconstant after composition with a diffeomorphism of the
target. -/
theorem Diffeomorph.exists_comp_apply_ne (Φ : N ≃ₘ^n⟮J, K⟯ P) {f : C^n⟮I, M; J, N⟯}
    (hne : ∃ x₁ x₂, f x₁ ≠ f x₂) :
    ∃ x₁ x₂, (Φ : C^n⟮J, N; K, P⟯).comp f x₁ ≠ (Φ : C^n⟮J, N; K, P⟯).comp f x₂ := by
  obtain ⟨x₁, x₂, h⟩ := hne
  refine ⟨x₁, x₂, ?_⟩
  rw [ContMDiffMap.comp_apply, ContMDiffMap.comp_apply, Diffeomorph.coe_coe]
  exact Φ.injective.ne h
