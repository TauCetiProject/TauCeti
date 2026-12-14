/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Module.GradedModule.HomogeneousPart

/-!
# Extending homogeneous intertwiners from images

Let `f` and `g` be endomorphisms of the same degree on internally graded semisimple modules.
A homogeneous intertwiner between their images extends to an intertwiner of the same degree
between the ambient modules. In particular, a commuting operator on the image of a raising
or lowering operator extends without changing its degree.

The two splittings come from Mathlib's `IsSemisimpleModule.extension_property` and
`IsSemisimpleModule.lifting_property`. They can be chosen without regard to the grading
because taking `TauCeti.InternalGrading.homogeneousPart` preserves both required equations.

The opposite-degree case for complex graded vector spaces is Lemma 3.2 of H. Atobe,
S. Kondo and S. Yasuda, *Local newforms for the general linear groups over a non-archimedean
local field*, Forum of Mathematics, Pi 10 (2022), e24.
-/

public section

namespace LinearMap.IsHomogeneous

open TauCeti (InternalGrading)

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [IsSemisimpleModule R V] [IsSemisimpleModule R W]
  {G : InternalGrading R V ℤ} {H : InternalGrading R W ℤ}
  {f : Module.End R V} {g : Module.End R W} {r q : ℤ}

/-- An intertwiner of degree `q` between the images of homogeneous operators of the same
degree extends to an intertwiner of degree `q` on the ambient modules. -/
theorem exists_intertwiner_extension (hf : IsHomogeneous f G.piece G.piece r)
    (hg : IsHomogeneous g H.piece H.piece r) (L : f.range →ₗ[R] g.range)
    (hL : ∀ (a : ℤ) (v : f.range), (v : V) ∈ G.piece a → (L v : W) ∈ H.piece (a + q))
    (hcomm : ∀ v : f.range, L (f.rangeRestrict v) = g.rangeRestrict (L v)) :
    ∃ T : V →ₗ[R] W, IsHomogeneous T G.piece H.piece q ∧ T ∘ₗ f = g ∘ₗ T ∧
      ∀ v : f.range, T v = L v := by
  obtain ⟨A, hA⟩ := IsSemisimpleModule.extension_property f.range.subtype
    f.range.injective_subtype (g.range.subtype ∘ₗ L)
  have ha (v : f.range) : A v = L v := LinearMap.congr_fun hA v
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property g.rangeRestrict
    g.surjective_rangeRestrict .id
  have hsec (w : g.range) : g.rangeRestrict (s w) = w := LinearMap.congr_fun hs w
  -- Correct the defect of the arbitrary extension A. The correction vanishes on range f.
  let B := A + s ∘ₗ (L ∘ₗ f.rangeRestrict - g.rangeRestrict ∘ₗ A)
  have hb (v : f.range) : B v = L v := by
    simp only [B, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, ha, hcomm,
      sub_self, map_zero, add_zero]
  let C := g.range.subtype ∘ₗ L ∘ₗ f.rangeRestrict
  have hbf : B ∘ₗ f = C := LinearMap.ext fun x ↦ hb (f.rangeRestrict x)
  have hgb : g ∘ₗ B = C := by
    refine LinearMap.ext fun x ↦ ?_
    have h : g.rangeRestrict (B x) = L (f.rangeRestrict x) := by
      simp only [B, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        map_add, hsec]
      abel
    exact congrArg Subtype.val h
  -- Both composites already have the required degree, so projection leaves them intact.
  have hc : IsHomogeneous C G.piece H.piece (r + q) := by
    refine isHomogeneous_def.2 fun a x hx ↦ ?_
    rw [← add_assoc]
    exact hL _ (f.rangeRestrict x) (hf.map_mem hx)
  have hcomp : G.homogeneousPart H B q ∘ₗ f = C := by
    rw [← G.homogeneousPart_comp G H B q hf, hbf, G.homogeneousPart_eq_self H C _ hc]
  refine ⟨_, G.isHomogeneous_homogeneousPart H B q, ?_, ?_⟩
  · rw [hcomp, G.comp_homogeneousPart H H B q hg, hgb, add_comm q r,
      G.homogeneousPart_eq_self H C _ hc]
  · intro v
    obtain ⟨x, rfl⟩ := f.surjective_rangeRestrict v
    exact LinearMap.congr_fun hcomp x

end LinearMap.IsHomogeneous
