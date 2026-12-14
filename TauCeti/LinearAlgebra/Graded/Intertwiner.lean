/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.GradedModule.HomogeneousPart

/-!
# Extending homogeneous intertwiners from images

Let `f` and `g` be endomorphisms of the same degree on internally graded modules. Suppose
the inclusion of the image of `f` admits a retraction and the map from the target module
onto the image of `g` admits a section. A homogeneous intertwiner between the images then
extends to an intertwiner of the same degree between the ambient modules.

The splittings need not respect the grading because taking
`TauCeti.InternalGrading.homogeneousPart` preserves both required equations. For semisimple
modules, Mathlib's `IsSemisimpleModule.extension_property` and
`IsSemisimpleModule.lifting_property` supply these splittings.

For a single operator `f = g` of degree +1 or −1 on a finite-dimensional graded complex
vector space, the commuting case with an intertwiner of opposite degree is Lemma 3.2 of
H. Atobe, S. Kondo and S. Yasuda, *Local newforms for the general linear groups over a
non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24.
-/

public section

namespace LinearMap.IsHomogeneous

open TauCeti (InternalGrading)

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {G : InternalGrading R V ℤ} {H : InternalGrading R W ℤ}
  {f : Module.End R V} {g : Module.End R W} {r q : ℤ}

/-- Given a retraction onto the source image and a section of the target operator onto
its image, any degree-`q` intertwiner between the images of two operators of the same degree
extends to a degree-`q` intertwiner on the ambient modules. -/
theorem exists_intertwiner_extension (hf : IsHomogeneous f G.piece G.piece r)
    (hg : IsHomogeneous g H.piece H.piece r)
    (p : V →ₗ[R] f.range) (hp : p ∘ₗ f.range.subtype = LinearMap.id)
    (s : g.range →ₗ[R] W) (hs : g.rangeRestrict ∘ₗ s = LinearMap.id)
    (L : f.range →ₗ[R] g.range)
    (hL : IsHomogeneous L (G.submodule f.range hf.isHomogeneous_range).piece
      (H.submodule g.range hg.isHomogeneous_range).piece q)
    (hcomm : L ∘ₗ f.rangeRestrict ∘ₗ f.range.subtype = g.rangeRestrict ∘ₗ g.range.subtype ∘ₗ L) :
    ∃ T : V →ₗ[R] W, IsHomogeneous T G.piece H.piece q ∧ T ∘ₗ f = g ∘ₗ T ∧
      ∀ v : f.range, T v = L v := by
  let A := g.range.subtype ∘ₗ L ∘ₗ p
  have ha : A ∘ₗ f.range.subtype = g.range.subtype ∘ₗ L := by
    simp only [A, comp_assoc, hp, comp_id]
  -- The correction of the intertwining defect vanishes on the source image.
  let B := s ∘ₗ (L ∘ₗ f.rangeRestrict - g.rangeRestrict ∘ₗ A) + A
  have hb : B ∘ₗ f.range.subtype = g.range.subtype ∘ₗ L := by
    simp only [B, add_comp, comp_assoc, sub_comp, ha, hcomm, sub_self, comp_zero, zero_add]
  let C := g.range.subtype ∘ₗ L ∘ₗ f.rangeRestrict
  have hbf : B ∘ₗ f = C := by
    rw [← f.subtype_comp_rangeRestrict, ← comp_assoc, hb, comp_assoc]
  have hgb : g ∘ₗ B = C := by
    have h : g.rangeRestrict ∘ₗ B = L ∘ₗ f.rangeRestrict := by
      rw [comp_add, ← comp_assoc, hs, id_comp, sub_add_cancel]
    rw [← g.subtype_comp_rangeRestrict, comp_assoc, h]
  -- Both composites already have the required degree, so projection leaves them intact.
  have hc : IsHomogeneous C G.piece H.piece (r + q) := by
    simpa only [add_zero] using (H.isHomogeneous_subtype g.range hg.isHomogeneous_range).comp
      (hL.comp (G.isHomogeneous_rangeRestrict hf))
  have hcomp : G.homogeneousPart H B q ∘ₗ f = C := by
    rw [← G.homogeneousPart_comp G H B q hf, hbf, G.homogeneousPart_eq_self H C _ hc]
  refine ⟨_, G.isHomogeneous_homogeneousPart H B q, ?_, ?_⟩
  · rw [hcomp, G.comp_homogeneousPart H H B q hg, hgb, add_comm q r,
      G.homogeneousPart_eq_self H C _ hc]
  · have he : G.homogeneousPart H B q ∘ₗ f.range.subtype = g.range.subtype ∘ₗ L := by
      apply (LinearMap.cancel_right f.surjective_rangeRestrict).mp
      rw [comp_assoc, subtype_comp_rangeRestrict, hcomp, comp_assoc]
    intro v
    simpa only [comp_apply, Submodule.subtype_apply] using LinearMap.congr_fun he v

end LinearMap.IsHomogeneous
