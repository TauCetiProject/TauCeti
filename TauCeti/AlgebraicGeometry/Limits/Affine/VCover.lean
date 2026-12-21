/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.Algebra.Category.Ring.Approximation

/-!
# Affine approximation of v-covers

An affine v-cover is a cofiltered limit of affine v-covers of finite presentation,
as in Bhatt–Scholze, *Projectivity of the Witt vector affine Grassmannian*, Lemma 2.12.
This allows finitary descent arguments to use refinements of finitely presented covers.
Keeping the base fixed is essential: each valuation lift to the limit then projects to a
lift of the same test at every stage.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

/-- The spectrum map of an affine v-cover is a cofiltered limit over `Spec A` of spectra
of finitely presented v-covers. The maps `p.app i` are the stage ring maps out of `A`. -/
public theorem RingHom.IsVCover.exists_isLimit_spec_finitePresentation
    {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B} (hf : f.IsVCover) :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommRingCat.{u})
      (p : (Functor.const I).obj (CommRingCat.of A) ⟶ D)
      (π : (Functor.const Iᵒᵖ).obj (Over.mk (Spec.map (CommRingCat.ofHom f))) ⟶
        Over.lift (D.op ⋙ Scheme.Spec) (Scheme.Spec.mapCocone (Cone.mk _ p).op).ι),
      Nonempty (IsLimit (Cone.mk _ π)) ∧ ∀ i, (p.app i).hom.IsVCover ∧
        LocallyOfFinitePresentation (Spec.map (p.app i)) := by
  obtain ⟨I, hI, hfil, D, p, s, hs, hp⟩ :=
    CommRingCat.ind_finitePresentation (CommRingCat.ofHom f)
  have : Nonempty Iᵒᵖ := hfil.nonempty.map Opposite.op
  let c := Scheme.Spec.mapCone (Cocone.mk _ s).op
  let t := (Scheme.Spec.mapCocone (Cone.mk _ p).op).ι
  -- Unfolding `mapCone`, `mapCocone` and the opposite cones gives the two legs
  -- `Spec.map (s.app i.unop)` and `Spec.map (p.app i.unop)`, respectively.
  have fac (i : Iᵒᵖ) : c.π.app i ≫ t.app i = Spec.map (CommRingCat.ofHom f) :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map (hp i.unop).2)
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec hs.op
  refine ⟨I, hI, hfil, D, p, (Over.liftCone _ t c _ fac).π,
    ⟨Over.isLimitLiftCone _ t c _ fac hc⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · apply RingHom.IsVCover.of_comp (g := (s.app i).hom)
    rw [← CommRingCat.hom_comp, (hp i).2, CommRingCat.hom_ofHom]
    exact hf
  · exact (LocallyOfFinitePresentation.SpecMap_iff _).mpr (hp i).1
