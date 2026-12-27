/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Descent
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.OpenImmersion
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Sheaf
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient
public import TauCeti.Topology.Category.TopCommRingCat.CompleteSeparated.Limits

import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.Geometry.RingedSpace.PresheafedSpace.HasColimits

/-!
# The quotient of a pre-adic space by an automorphism

Let `φ` be an automorphism of a pre-adic space `X`, and suppose that every point of `X` lies in a
wandering open, one disjoint from its images under the positive iterates of `φ`. Equivalently, the
non-wandering set of `φ` is empty; then the powers of `φ` act freely. This file makes the quotient
of `X` by `φ` a pre-adic space, when `X` is sheafy.

The quotient `q : X ⟶ Z` is first formed in presheafed spaces of complete separated topological
rings: `Z` is any coequalizer of the identity and `φ` there, and the constructions take that colimit
property as an argument. Wandering opens are charts of `Z`
(`AlgebraicGeometry.PresheafedSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen`), so `q`
induces isomorphisms on stalks. The powers of `φ` preserve the stalk valuations and act
transitively on the fibres of `q`, so the valuations descend, and `TauCeti.PreAdicSpace.descend`
gives the pre-adic structure on `Z`. The result is again sheafy, and it is the coequalizer of the
identity and `φ` in the category `𝒱^pre` of pre-adic spaces.

The main examples are the adic Fargues–Fontaine curves `𝒴 / φ^ℤ`
(`TauCeti.FarguesFontaine.spaXPreAdicSpace`, `TauCeti.FarguesFontaine.ramifiedSpaXPreAdicSpace`).

## Main definitions

* `TauCeti.PreAdicSpace.cyclicQuotient`: the quotient of `X` by `φ`, as a pre-adic space.
* `TauCeti.PreAdicSpace.toCyclicQuotient`: the projection `X ⟶ cyclicQuotient`.
* `TauCeti.PreAdicSpace.cyclicQuotientDesc`: the morphism out of the quotient given by a
  `φ`-invariant morphism out of `X`.
* `TauCeti.PreAdicSpace.isColimitCyclicQuotientCofork`: the quotient is the coequalizer of the
  identity and `φ` in `𝒱^pre`.

## Main results

* `TauCeti.PreAdicSpace.isSheafy_cyclicQuotient`: the quotient is sheafy.
* `TauCeti.PreAdicSpace.isOpenImmersion_ofRestrict_comp_toCyclicQuotient`: wandering opens are
  charts of the quotient.
* `TauCeti.PreAdicSpace.exists_isWanderingOpen_toCyclicQuotient_base_eq`: these charts cover the
  quotient.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, §8.1, for the category `𝒱^pre`.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

namespace TauCeti.PreAdicSpace

universe u

variable {X : PreAdicSpace.{u}} {φ : X ⟶ X} [IsIso φ]
  {Z : PresheafedSpace CompleteSeparatedTopCommRingCat.{u}} {q : X.toPresheafedSpace ⟶ Z}
  {w : 𝟙 X.toPresheafedSpace ≫ q = φ.toHom ≫ q} (hq : IsColimit (Cofork.ofπ q w))

/-- The homeomorphism underlying the automorphism `φ`. -/
private abbrev homeo (φ : X ⟶ X) [IsIso φ] : X ≃ₜ X :=
  TopCat.homeoOfIso (asIso φ.toHom.base)

include hq

/-- **Wandering opens are charts of the presheafed quotient**: if `X` is sheafy and `V` is a
wandering open, then `V ⟶ X ⟶ Z` is an open immersion of presheafed spaces. -/
theorem isOpenImmersion_ofRestrict_comp_of_isColimit (hX : isSheafy X) {V : Opens X}
    (hV : IsWanderingOpen φ.base V) :
    PresheafedSpace.IsOpenImmersion ((X.ofRestrict V.isOpenEmbedding).toHom ≫ q) :=
  PresheafedSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen hq hX (e := homeo φ) rfl hV

/-- **The projection onto the presheafed quotient induces isomorphisms on stalks**, if `X` is sheafy
and every point of `X` lies in a wandering open. -/
theorem isIso_stalkMap_of_isColimit (hX : isSheafy X) (hφ : nonwanderingSet φ.base = ∅) (x : X) :
    IsIso ((toRingPresheafedSpaceHom q).stalkMap x) := by
  obtain ⟨V, hV, hx⟩ := notMem_nonwanderingSet_iff.mp (hφ ▸ Set.notMem_empty x)
  lift V to Opens X using hV.isOpen
  let o := X.ofRestrict V.isOpenEmbedding
  let x' : X.restrict V.isOpenEmbedding := ⟨x, hx⟩
  have := isOpenImmersion_ofRestrict_comp_of_isColimit hq hX hV
  -- the open immersion `V → Z` stays one after forgetting the topology on sections
  have : PresheafedSpace.IsOpenImmersion
      (toRingPresheafedSpaceHom o.toHom ≫ toRingPresheafedSpaceHom q) :=
    Functor.map_comp (TopCommRingCat.isCompleteSeparated.ι ⋙
      forget₂ TopCommRingCat CommRingCat).mapPresheaf o.toHom q ▸
      PresheafedSpace.IsOpenImmersion.mapPresheaf_map _ (o.toHom ≫ q) (H := this)
  have : IsIso ((toRingPresheafedSpaceHom o.toHom).stalkMap x') :=
    Hom.stalkMap_def o x' ▸ IsOpenImmersion.isIso_stalkMap (X.ofRestrict _) x'
  exact PresheafedSpace.isIso_stalkMap_of_isOpenImmersion_comp
    (toRingPresheafedSpaceHom o.toHom) (toRingPresheafedSpaceHom q) x'

/-- Two points of `X` with the same image in the quotient are related by a morphism of pre-adic
spaces over the quotient, a power of `φ`. -/
private theorem exists_hom_base_eq {x x' : X} (h : q.base x = q.base x') :
    ∃ g : X ⟶ X, g.toHom ≫ q = q ∧ g.base x' = x := by
  obtain ⟨n, hn⟩ :=
    (PresheafedSpace.base_eq_base_iff_of_isColimit hq (e := homeo φ) rfl).mp h
  let γ : Aut X := .of (asIso φ)
  -- the underlying morphism of `φ ^ n` is the power of the underlying morphism of `φ`
  have hγ : forgetToPresheafedSpace.mapAut X (γ ^ n) = forgetToPresheafedSpace.mapAut X γ ^ n :=
    map_zpow _ _ _
  refine ⟨(γ ^ n).asIso.hom, ?_, ?_⟩
  · exact (congr(($hγ).asIso.hom ≫ q)).trans
      ((forgetToPresheafedSpace.mapAut X γ).zpow_asIso_hom_comp_eq
        (w.symm.trans (Category.id_comp q)) n)
  · exact ((congr(($hγ).asIso.hom.base x')).trans (congrFun (PresheafedSpace.coe_base_zpow
      (forgetToPresheafedSpace.mapAut X γ) (e := homeo φ) rfl n) x')).trans hn

/-- Two points of `X` with the same image in the quotient induce the same valuation on the stalk of
the quotient: the compatibility hypothesis of `PreAdicSpace.descend`. -/
private theorem comap_stalkMap_eq (x x' : X) (h : q.base x = q.base x') :
    ValuationSpectrum.comap ((toRingPresheafedSpaceHom q).stalkMap x').hom (X.stalkValuation x') =
      ValuationSpectrum.comap (eqToHom (congrArg
        ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).mapPresheaf.obj
          Z).presheaf.stalk h.symm)).hom
        (ValuationSpectrum.comap ((toRingPresheafedSpaceHom q).stalkMap x).hom
          (X.stalkValuation x)) := by
  obtain ⟨g, hg, rfl⟩ := exists_hom_base_eq hq h
  exact comap_stalkMap_base_eq_of_comp_eq (X := fun _ : Unit ↦ X) (π := fun _ ↦ q)
    (i := ()) (j := ()) g (𝟙 X) (hg.trans (Category.id_comp q).symm) x' h

variable (hX : isSheafy X) (hφ : nonwanderingSet φ.base = ∅)

/-! ### The quotient -/

-- The pre-adic space is exposed, as `descend` is: its points must be points of `Z` for the
-- projection and the charts on wandering opens to be stated.
@[expose] public section Defs

/-- **The quotient of a pre-adic space by an automorphism.** For a sheafy pre-adic space `X` with an
automorphism `φ` without non-wandering points, and a coequalizer `q : X ⟶ Z` of the identity and
`φ` in presheafed spaces, this is `Z` with the valuation at `q x` descended from that of `X` at
`x`. -/
def cyclicQuotient : PreAdicSpace.{u} :=
  descend (fun _ : Unit ↦ X) (fun _ ↦ q)
    (fun z ↦ ⟨(), (PresheafedSpace.isOpenQuotientMap_base_of_isColimit hq
      (e := TopCat.homeoOfIso (asIso φ.toHom.base)) rfl).surjective z⟩)
    fun _ ↦ isIso_stalkMap_of_isColimit hq hX hφ

end Defs

/-- The presheafed space underlying the quotient is the given coequalizer `Z`. -/
@[simp]
theorem cyclicQuotient_toPresheafedSpace : (cyclicQuotient hq hX hφ).toPresheafedSpace = Z :=
  (rfl)

/-- **The projection onto the quotient of a pre-adic space by an automorphism.** -/
def toCyclicQuotient : X ⟶ cyclicQuotient hq hX hφ :=
  toDescend (X := fun _ : Unit ↦ X) (π := fun _ ↦ q) _ _ (fun _ _ ↦ comap_stalkMap_eq hq) ()

/-- The morphism of presheafed spaces underlying the projection is `q`. -/
@[simp]
theorem toCyclicQuotient_toHom : (toCyclicQuotient hq hX hφ).toHom = q :=
  toDescend_toHom (X := fun _ : Unit ↦ X) (π := fun _ ↦ q) ..

/-- The projection onto the quotient is an open quotient map. -/
theorem isOpenQuotientMap_toCyclicQuotient_base :
    IsOpenQuotientMap (toCyclicQuotient hq hX hφ).base := by
  rw [congrArg PresheafedSpace.Hom.base (toCyclicQuotient_toHom hq hX hφ)]
  exact PresheafedSpace.isOpenQuotientMap_base_of_isColimit hq (e := homeo φ) rfl

/-- **The quotient of a sheafy pre-adic space by an automorphism is sheafy.** -/
theorem isSheafy_cyclicQuotient : isSheafy (cyclicQuotient hq hX hφ) :=
  PresheafedSpace.isSheaf_of_isColimit _ (by rintro ⟨_ | _⟩ <;> exact hX) hq

/-- The projection onto the quotient by `φ` is invariant under `φ`. -/
@[reassoc (attr := simp)]
theorem comp_toCyclicQuotient :
    φ ≫ toCyclicQuotient hq hX hφ = toCyclicQuotient hq hX hφ :=
  Hom.ext' (by
    rw [comp_toHom, toCyclicQuotient_toHom]
    exact w.symm.trans (Category.id_comp q))

/-- **Wandering opens are charts of the quotient**: if `V` is a wandering open of `X`, then `V ⟶ X`
followed by the projection is an open immersion of pre-adic spaces. -/
theorem isOpenImmersion_ofRestrict_comp_toCyclicQuotient {V : Opens X}
    (hV : IsWanderingOpen φ.base V) :
    IsOpenImmersion (X.ofRestrict V.isOpenEmbedding ≫ toCyclicQuotient hq hX hφ) := by
  rw [IsOpenImmersion, comp_toHom, toCyclicQuotient_toHom]
  exact isOpenImmersion_ofRestrict_comp_of_isColimit hq hX hV

/-- **The charts on wandering opens cover the quotient.** -/
theorem exists_isWanderingOpen_toCyclicQuotient_base_eq (z : cyclicQuotient hq hX hφ) :
    ∃ V : Opens X, IsWanderingOpen φ.base V ∧ ∃ x ∈ V, (toCyclicQuotient hq hX hφ).base x = z := by
  obtain ⟨x, rfl⟩ := (isOpenQuotientMap_toCyclicQuotient_base hq hX hφ).surjective z
  obtain ⟨V, hV, hx⟩ := notMem_nonwanderingSet_iff.mp (hφ ▸ Set.notMem_empty x)
  exact ⟨⟨V, hV.isOpen⟩, hV, x, hx, rfl⟩

/-! ### The universal property -/

variable {W : PreAdicSpace.{u}}

/-- **Morphisms out of the quotient.** A morphism `g : X ⟶ W` of pre-adic spaces with `φ ≫ g = g`
factors through the projection onto the quotient of `X` by `φ`
(`toCyclicQuotient_comp_cyclicQuotientDesc`), and uniquely so (`cyclicQuotient_hom_ext`). -/
def cyclicQuotientDesc (g : X ⟶ W) (hg : φ ≫ g = g) : cyclicQuotient hq hX hφ ⟶ W :=
  Hom.ofFacOfSurjective g (toCyclicQuotient hq hX hφ)
    (Cofork.IsColimit.desc hq g.toHom
      ((Category.id_comp _).trans (congrArg Hom.toHom hg).symm))
    (isOpenQuotientMap_toCyclicQuotient_base hq hX hφ).surjective
    ((congrArg (· ≫ _) (toCyclicQuotient_toHom hq hX hφ)).trans (Cofork.IsColimit.π_desc' hq _ _))

/-- The morphism of presheafed spaces underlying `cyclicQuotientDesc` is the one given by the
universal property of the quotient in presheafed spaces. -/
@[simp]
theorem cyclicQuotientDesc_toHom (g : X ⟶ W) (hg : φ ≫ g = g) :
    (cyclicQuotientDesc hq hX hφ g hg).toHom = Cofork.IsColimit.desc hq g.toHom
      ((Category.id_comp _).trans (congrArg Hom.toHom hg).symm) :=
  Hom.ofFacOfSurjective_toHom ..

/-- A `φ`-invariant morphism factors through the projection onto the quotient by `φ`. -/
@[reassoc (attr := simp)]
theorem toCyclicQuotient_comp_cyclicQuotientDesc (g : X ⟶ W) (hg : φ ≫ g = g) :
    toCyclicQuotient hq hX hφ ≫ cyclicQuotientDesc hq hX hφ g hg = g :=
  Hom.ext' ((congrArg₂ (· ≫ ·) (toCyclicQuotient_toHom hq hX hφ)
    (cyclicQuotientDesc_toHom hq hX hφ g hg)).trans (Cofork.IsColimit.π_desc' hq _ _))

variable {hq hX hφ} in
/-- **Morphisms of pre-adic spaces out of the quotient are determined by their composites with the
projection.** -/
theorem cyclicQuotient_hom_ext {m₁ m₂ : cyclicQuotient hq hX hφ ⟶ W}
    (h : toCyclicQuotient hq hX hφ ≫ m₁ = toCyclicQuotient hq hX hφ ≫ m₂) : m₁ = m₂ :=
  Hom.ext' (Cofork.IsColimit.hom_ext hq (by
    have h' := congrArg Hom.toHom h
    rw [comp_toHom, comp_toHom, toCyclicQuotient_toHom] at h'
    exact h'))

instance : Epi (toCyclicQuotient hq hX hφ) :=
  ⟨fun _ _ ↦ cyclicQuotient_hom_ext⟩

/-- **The quotient of a pre-adic space by an automorphism is a coequalizer in `𝒱^pre`**, of the
identity and the automorphism. -/
def isColimitCyclicQuotientCofork :
    IsColimit (Cofork.ofπ (f := 𝟙 X) (g := φ) (toCyclicQuotient hq hX hφ)
      ((Category.id_comp _).trans (comp_toCyclicQuotient hq hX hφ).symm)) :=
  Cofork.IsColimit.mk _
    (fun s ↦ cyclicQuotientDesc hq hX hφ s.π (by simpa using s.condition.symm))
    (fun _ ↦ toCyclicQuotient_comp_cyclicQuotientDesc ..)
    (fun _ _ hm ↦ cyclicQuotient_hom_ext
      (hm.trans (toCyclicQuotient_comp_cyclicQuotientDesc ..).symm))

end TauCeti.PreAdicSpace
