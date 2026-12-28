/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.OpenMap

/-!
# Étale morphisms of analytic adic spaces are open

A finite étale morphism `f : X ⟶ Y` of adic spaces (`TauCeti.AdicSpace.IsFiniteEtale`) is, locally
on `Y`, the map of adic spectra induced by a finite étale morphism of Huber pairs over a Tate ring.
Such maps are open (`TauCeti.Huber.Pair.Hom.IsFiniteEtale.isOpenMap_spaComap`), and openness is
local on the target, so `f` is open on underlying spaces
(`TauCeti.AdicSpace.IsFiniteEtale.isOpenMap`).

An étale morphism `f : Y ⟶ X` in the sense of Kedlaya–Liu
(`TauCeti.AdicSpace.IsEtaleLocalDescription`) is, locally on `Y`, an open immersion followed by a
finite étale morphism and another open immersion, so it is open as well
(`TauCeti.AdicSpace.IsEtaleLocalDescription.isOpenMap`). Neither statement needs a sheafiness or
noetherian hypothesis. Openness means that the images of a family of étale maps are open subsets,
so a jointly surjective family of étale maps covers the target by open images.

## Main results

* `TauCeti.AdicSpace.IsFiniteEtale.isOpenMap`: finite étale morphisms are open.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.isOpenMap`: étale morphisms are open.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Definition 8.2.16.
* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §6, Definition 6.2.
* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of Mathematics
  E30 (1996), Proposition 1.7.8, for the locally noetherian case.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.AdicSpace

universe u

variable {X Y : AdicSpace.{u}}

/-- **Finite étale morphisms of adic spaces are open.** If `f : X ⟶ Y` is finite étale, the
underlying continuous map of `f` sends open subsets of `X` to open subsets of `Y`. -/
theorem IsFiniteEtale.isOpenMap {f : X ⟶ Y} (hf : IsFiniteEtale f) : IsOpenMap f.hom.base := by
  have c (y : Y.obj) : IsFiniteEtale.OfPairChart f y := (hf.exists_ofPair_chart y).some
  have hU : IsOpenCover fun y ↦ (c y).V :=
    eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, (c y).mem⟩
  refine hU.isOpenMap_iff_restrictPreimage.mpr fun y ↦ ?_
  -- on the chart `c y`, the restriction of `f` is `Spa` of a finite étale morphism of Huber pairs
  rw [← (c y).targetHomeomorph.comp_isOpenMap_iff]
  have h : (c y).targetHomeomorph ∘ (c y).V.carrier.restrictPreimage f.hom.base =
      (c y).data.pairHom.spaComap ∘ (c y).sourceHomeomorph :=
    funext (c y).targetHomeomorph_restrictPreimage
  rw [h]
  exact (c y).data.isFiniteEtale.isOpenMap_spaComap.comp (c y).sourceHomeomorph.isOpenMap

/-- **Étale morphisms of analytic adic spaces are open.** If `f : Y ⟶ X` is étale in the sense of
Kedlaya and Liu, the underlying continuous map of `f` sends open subsets of `Y` to open subsets of
`X`. -/
theorem IsEtaleLocalDescription.isOpenMap {f : Y ⟶ X} (hf : IsEtaleLocalDescription f) :
    IsOpenMap f.hom.base := by
  intro s hs
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨y, hys, rfl⟩
  obtain ⟨U, V, W, u, i, j, g, -, ⟨x, rfl⟩, hi, hj, hg, hfac⟩ :=
    ((isEtaleLocalDescription_iff f).mp hf).2.2 y
  -- the image of `s ∩ range u` is the image of `u⁻¹(s)` under `i ∘ g ∘ j`, which is open
  have hcomp : f.hom.base ∘ u.hom.base = i.hom.base ∘ g.hom.base ∘ j.hom.base := by
    rw [← comp_hom_base, hfac, comp_hom_base, comp_hom_base, Function.comp_assoc]
  refine ⟨f.hom.base '' (u.hom.base '' (u.hom.base ⁻¹' s)),
    (Set.image_mono (Set.image_preimage_subset _ _)), ?_, ⟨u.hom.base x, ⟨x, hys, rfl⟩, rfl⟩⟩
  rw [← Set.image_comp, hcomp]
  exact hi.base_open.isOpenMap.comp (hg.isOpenMap.comp hj.base_open.isOpenMap) _
    (hs.preimage u.hom.base.hom.continuous)

end TauCeti.AdicSpace
