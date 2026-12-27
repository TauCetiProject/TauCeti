/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms
public import TauCeti.Topology.Spectral.WLocal.Basic

/-!
# Sections over split open covers of pre-adic spaces

For the splitting condition in DiamondsAndVStacks D1.1, the locally constant choice of a
covering member partitions the base into clopen fibres. On each fibre the inclusion lifts
through the chosen open immersion. These lifts give a section by gluing.

## Main result

* `TauCeti.PreAdicSpace.exists_section_of_openCoversSplit`: a morphism with local sections on
  an open immersion cover of a sheafy base with split open covers admits a section.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.PreAdicSpace

universe u v

/-- If every open cover of the sheafy pre-adic space `X` splits, a morphism `d : Z ⟶ X`
with lifts of a jointly surjective family of open immersions admits a section. In particular
one can take `d` to be the map from the disjoint union of the covering spaces. -/
theorem exists_section_of_openCoversSplit {X Z : PreAdicSpace.{u}} (hX : isSheafy X)
    (hs : OpenCoversSplit X) (d : Z ⟶ X) {ι : Type v} {U : ι → PreAdicSpace.{u}}
    (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hf : ∀ x : X, ∃ (i : ι) (y : U i), (f i).base y = x)
    (j : ∀ i, U i ⟶ Z) (hj : ∀ i, j i ≫ d = f i) :
    ∃ s : X ⟶ Z, s ≫ d = 𝟙 X := by
  obtain ⟨g, hg, hloc⟩ := hs.exists_isLocallyConstant_index
    (U := fun i ↦ Set.range (f i).base)
    (fun i ↦ (f i).isOpenEmbedding.isOpenMap.isOpen_range)
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hf x))
  let V : ι → Opens X := fun i ↦ ⟨{x | g x = i}, hloc.isOpen_fiber i⟩
  have hV : ⨆ i, V i = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨g x, rfl⟩
  let a := fun i ↦ X.ofRestrict (V i).isOpenEmbedding
  have ha (i : ι) : Set.range (a i).base ⊆ Set.range (f i).base := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact (show g x = i from hx) ▸ hg x
  let t := fun i ↦ IsOpenImmersion.lift (f i) (a i) (ha i) ≫ j i
  have ht (i k : ι) : pullback.fst (a i) (a k) ≫ t i = pullback.snd _ _ ≫ t k := by
    by_cases e : i = k
    · subst k
      exact congrArg (· ≫ t i) (cancel_mono (a i) |>.mp pullback.condition)
    -- Distinct fibres have empty overlap, so the empty cover detects equality there.
    let P : PreAdicSpace.{u} := pullback (a i) (a k)
    have hempty : (⨆ _ : Empty, (⊥ : Opens P)) = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      let y := (pullback.snd (a i) (a k)).base x
      have hy : (a k).base y ∈ Set.range (a i).base := by
        rw [← Set.mem_preimage, ← IsOpenImmersion.range_pullback_snd_of_left]
        exact ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := hy
      exact (e ((show g ((a i).base z) = i from z.property).symm.trans
        ((congrArg g hz).trans (show g ((a k).base y) = k from y.property)))).elim
    exact hom_ext_of_ofRestrict (isSheafy_of_isOpenImmersion hX
      (pullback.fst (a i) (a k) ≫ a i)) _ hempty fun b ↦ b.elim
  refine ⟨glueMorphisms hX V hV t ht, hom_ext_of_ofRestrict hX V hV fun i ↦ ?_⟩
  rw [← Category.assoc, ofRestrict_glueMorphisms, Category.comp_id]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hj i)).trans
    (IsOpenImmersion.lift_fac _ _ _))

end TauCeti.PreAdicSpace
