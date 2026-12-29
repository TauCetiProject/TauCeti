/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms
public import TauCeti.Topology.Spectral.WLocal.Basic
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Sections over split open covers of pre-adic spaces

The locally constant choice of a covering member partitions the base into clopen fibres.
On each fibre the inclusion lifts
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
  let G : LocallyConstant X ι := ⟨g, hloc⟩
  let V : ι → Opens X := fun i ↦ (G.fiberClopens i).toOpens
  have hV : ⨆ i, V i = ⊤ := G.iSup_toOpens_fiberClopens
  let a := fun i ↦ X.ofRestrict (V i).isOpenEmbedding
  have fibre (i : ι) (x : X) (hx : x ∈ Set.range (a i).base) : g x = i := by
    rw [show a i = X.ofRestrict (V i).isOpenEmbedding from rfl, ofRestrict_base] at hx
    have hx' : x ∈ V i := (Opens.set_range_inclusion' (V i)).le hx
    exact (LocallyConstant.mem_fiberClopens (f := G) (a := i) (x := x)).mp hx'
  have ha (i : ι) : Set.range (a i).base ⊆ Set.range (f i).base := by
    intro x hx
    exact (fibre i x hx) ▸ hg x
  let t := fun i ↦ IsOpenImmersion.lift (f i) (a i) (ha i) ≫ j i
  have ht (i k : ι) : pullback.fst (a i) (a k) ≫ t i = pullback.snd _ _ ≫ t k := by
    by_cases e : i = k
    · subst k
      rw [fst_eq_snd_of_mono_eq]
    -- Distinct fibres have empty overlap.
    apply hom_ext_of_forall_exists_isOpenImmersion
      (isSheafy_of_isOpenImmersion hX (pullback.fst (a i) (a k) ≫ a i))
    intro x
    have h := ((X.pullbackOfRestrictIso (V i) (V k)).hom.base x).property
    have hd := Clopens.coe_disjoint.mpr (G.pairwise_disjoint_fiberClopens e)
    exact (Set.disjoint_left.mp hd h.1 h.2).elim
  refine ⟨glueMorphisms hX V hV t ht, hom_ext_of_ofRestrict hX V hV fun i ↦ ?_⟩
  rw [← Category.assoc, ofRestrict_glueMorphisms, Category.comp_id]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hj i)).trans
    (IsOpenImmersion.lift_fac _ _ _))

end TauCeti.PreAdicSpace
