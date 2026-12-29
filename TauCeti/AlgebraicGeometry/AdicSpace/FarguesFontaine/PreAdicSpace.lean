/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.StructurePresheaf
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.CyclicQuotient

import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Category.TopCat.CyclicQuotient

/-!
# The Frobenius orbit space as a pre-adic space

Let `R` be a perfect ring of characteristic `p` and give the Witt vectors `𝕎 R` the `(p, [ϖ])`-adic
topology; for `R = 𝒪_F` this is `A_inf`. The adic Fargues–Fontaine curve is the orbit space
`𝒳 = 𝒴 / φ^ℤ` of the open subset `𝒴 = D(p) ∩ D([ϖ])` of `Spa(𝕎 R, 𝕎 R)` under Witt Frobenius, with
the structure presheaf `𝒪_𝒳(U) = 𝒪_𝒴(q⁻¹U)^{φ=1}` (`TauCeti.FarguesFontaine.spaXPresheaf`). This
file makes `𝒳` an object of Wedhorn's category `𝒱^pre` of pre-adic spaces and identifies its charts
on wandering opens, such as the Frobenius windows, with the corresponding pieces of `𝒴`.

* `𝒴` is the pre-adic space obtained by restricting `Spa(𝕎 R, 𝕎 R)`, and Frobenius acts on it by
  an endomorphism in `𝒱^pre`, the restriction of the automorphism of `Spa(𝕎 R, 𝕎 R)` induced by
  `φ`; on sections it is `spaYPresheafFrobenius`.
* The projection `q : 𝒴 → 𝒳`, with the inclusion of the Frobenius-invariant sections, is a
  morphism of presheafed spaces, and it is invariant under Frobenius.
* Suppose that `𝒪_𝒴` is a sheaf. Every point of `𝒴` lies in a Frobenius window, an open subset
  meeting none of its nontrivial Frobenius translates, so the general theory of quotients by an
  automorphism (`TauCeti.PreAdicSpace.cyclicQuotient`) applies to the coequalizer `q`: every such
  open `V` gives an open immersion `V → 𝒳`, the stalk at `q y` receives the valuation of `𝒴` at `y`,
  which does not depend on the point `y` of the orbit, and `𝒳` is a pre-adic space with `q` a
  morphism of `𝒱^pre`.
* `𝒳` is the quotient of `𝒴` by Frobenius: a morphism out of `𝒴` with `φ ≫ g = g` factors
  uniquely through `q`, so `q` is the coequalizer of the identity and Frobenius, among presheafed
  spaces and, when `𝒪_𝒴` is a sheaf, in `𝒱^pre`. On points the factorization is the induced map of
  orbit spaces; on sections it takes values in the Frobenius-invariant sections of `𝒪_𝒴`, which are
  those of `𝒪_𝒳`.

The sheaf condition on `𝒪_𝒴` is a hypothesis for the window charts and the stalks of `𝒳`, for `𝒳`
as a pre-adic space and for the universal property in `𝒱^pre`, as for `isSheaf_spaXPresheaf` and
`isIso_spaXPresheafRestrict`. It is not proved here; `TauCeti.FarguesFontaine.isSheaf_spaYPresheaf`
proves it when `R` is the ring of integers of a valuation on a field. Frobenius on `𝒴`, the
projection `q` and its universal property among presheafed spaces do not need it.

## Main definitions

* `TauCeti.FarguesFontaine.spaYPreAdicSpace`: `𝒴` as a pre-adic space.
* `TauCeti.FarguesFontaine.spaYFrobenius`: Witt Frobenius as an endomorphism of `𝒴` in `𝒱^pre`.
* `TauCeti.FarguesFontaine.quotientPresheafedHom`: the projection `q : 𝒴 → 𝒳` of presheafed
  spaces.
* `TauCeti.FarguesFontaine.spaXPreAdicSpace`: `𝒳` as a pre-adic space, when `𝒪_𝒴` is a sheaf.
* `TauCeti.FarguesFontaine.quotientPreAdicHom`: the projection `q` as a morphism of pre-adic
  spaces.
* `TauCeti.FarguesFontaine.quotientPresheafedDesc` and
  `TauCeti.FarguesFontaine.quotientPreAdicDesc`: the factorization through `q` of a
  Frobenius-invariant morphism out of `𝒴`.
* `TauCeti.FarguesFontaine.spaYRingSheafedSpace` and `TauCeti.FarguesFontaine.spaXRingSheafedSpace`:
  `𝒴` and `𝒳` as ringed spaces, forgetting the topology on sections, with the projection
  `TauCeti.FarguesFontaine.quotientRingSheafedSpaceHom`, when `𝒪_𝒴` is a sheaf.

## Main results

* `TauCeti.FarguesFontaine.nonwanderingSet_spaYFrobenius_base`: every point of `𝒴` is wandering for
  Frobenius.
* `TauCeti.FarguesFontaine.spaYFrobenius_toHom_comp_quotientPresheafedHom`: `q ∘ φ = q` as
  morphisms of presheafed spaces.
* `TauCeti.FarguesFontaine.isOpenImmersion_ofRestrict_comp_quotientPresheafedHom`: `V → 𝒳` is an
  open immersion for every wandering open `V`.
* `TauCeti.FarguesFontaine.isIso_stalkMap_quotientPresheafedHom`: the stalk maps of `q` are
  isomorphisms.
* `TauCeti.FarguesFontaine.isSheafy_spaXPreAdicSpace`: the pre-adic space `𝒳` is sheafy.
* `TauCeti.FarguesFontaine.isOpenImmersion_ofRestrict_comp_quotientPreAdicHom`: the window charts
  `V → 𝒳` are open immersions of pre-adic spaces.
* `TauCeti.FarguesFontaine.exists_isOpenImmersion_ofRestrict_comp_quotientPreAdicHom`:
  these open charts cover `𝒳`.
* `TauCeti.FarguesFontaine.spaYFrobenius_comp_ofRestrict`: Frobenius on `𝒴` is the restriction of
  Frobenius on `Spa(𝕎 R, 𝕎 R)`.
* `TauCeti.FarguesFontaine.isColimitQuotientPresheafedCofork` and
  `TauCeti.FarguesFontaine.isColimitQuotientPreAdicCofork`: `q` is the coequalizer of the
  identity and Frobenius on `𝒴`, among presheafed spaces and in `𝒱^pre`; uniqueness is
  `quotientPresheafedHom_hom_ext` and `quotientPreAdicHom_hom_ext`.
* `TauCeti.FarguesFontaine.isColimitQuotientRingSheafedSpaceCofork`: the same among presheafed
  spaces of commutative rings, after forgetting the topology on sections. Frobenius of the ringed
  space `𝒴` is `spaYFrobeniusRingSheafedSpaceIso`, given on points by
  `coe_spaYFrobeniusRingSheafedSpaceIso_hom_hom_base`.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, §8.1, for the category `𝒱^pre`.
* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes, §3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 1.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open AlgebraicGeometry _root_.CategoryTheory Opposite _root_.TopologicalSpace Topology
open TauCeti.Huber TauCeti.ValuationSpectrum _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [TopologicalSpace (WittVector p R)]
  [IsTopologicalRing (WittVector p R)] {ϖ : R}
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-! ### `𝒴` as a pre-adic space -/

-- The construction is exposed, as `PreAdicSpace.restrict` is: a point of `𝒴` must be a point of
-- this pre-adic space, and its presheaf `spaYPresheaf`, for the Frobenius action and the
-- projection to `𝒳` to be morphisms out of it.
@[expose] public section SpaYDef

/-- `Spa(𝕎 R, 𝕎 R)` with its presentation-limit structure presheaf, as a pre-adic space. Every
element of the `(p, [ϖ])`-adic ring `𝕎 R` is power-bounded, so `𝕎 R` is a plus ring of itself. -/
abbrev spaPreAdicSpace : PreAdicSpace.{v} :=
  presentationLimitPreAdicSpace P (⊤ : Subring (WittVector p R)) (fun a _ ↦ hI.isPowerBounded a)
    le_top

/-- **`𝒴` as a pre-adic space**: the restriction of the pre-adic space `Spa(𝕎 R, 𝕎 R)` to the open
subset `𝒴 = D(p) ∩ D([ϖ])`. Its presheaf is `𝒪_𝒴 = spaYPresheaf P ϖ`. -/
def spaYPreAdicSpace : PreAdicSpace.{v} :=
  (spaPreAdicSpace P hI).restrict (isOpenEmbedding_spaYInclusion p ϖ)

end SpaYDef

/-- The presheaf of the pre-adic space `𝒴` is `𝒪_𝒴`. -/
theorem spaYPreAdicSpace_presheaf :
    (spaYPreAdicSpace P hI).toPresheafedSpace.presheaf = spaYPresheaf P ϖ :=
  (rfl)

/-! ### Frobenius on `𝒴` -/

variable [CharP R p] [PerfectRing R p]

/-- Witt Frobenius on `𝒴` as a morphism of presheafed spaces: `v ↦ v ∘ φ` on points, and
`spaYPresheafFrobenius` on sections. It underlies the morphism of pre-adic spaces
`spaYFrobenius`. -/
@[expose]
def spaYFrobeniusHom :
    (spaYPreAdicSpace P hI).toPresheafedSpace ⟶ (spaYPreAdicSpace P hI).toPresheafedSpace where
  base := frobeniusTopHom hI
  c := spaYPresheafFrobenius P hI

/-- Frobenius on `𝒴` is compatible with Frobenius on `Spa(𝕎 R, 𝕎 R)` along the inclusion. -/
private theorem spaYFrobeniusHom_comp_ofRestrict :
    spaYFrobeniusHom P hI ≫ ((spaPreAdicSpace P hI).ofRestrict
      (isOpenEmbedding_spaYInclusion p ϖ)).toHom =
    (((spaPreAdicSpace P hI).ofRestrict
      (isOpenEmbedding_spaYInclusion p ϖ)) ≫
      (presentationLimitPreAdicSpaceFrobeniusIso P hI).hom).toHom := by
  -- on sections, Frobenius of `Spa(𝕎 R, 𝕎 R)` is the transport of the structure presheaf
  refine Eq.trans ?_
    (congrArg (fun t ↦ _ ≫ t) (presentationLimitPreAdicSpaceComapIso_hom_toHom ..)).symm
  refine PresheafedSpace.ext _ _ ?_ ?_
  · ext v
    exact Subtype.ext ((spaYInclusion_apply_val ϖ _).trans
      ((frobeniusHomeomorph_apply_val hI v).trans
        ((congrArg (comap WittVector.frobenius) (spaYInclusion_apply_val ϖ v)).symm.trans
          (spaComap_val ..).symm)))
  · refine NatTrans.ext (funext fun W ↦ ?_)
    refine Eq.trans (congrArg (fun t ↦ (_ ≫ t) ≫ _) (spaYPresheafFrobenius_app P hI _)) ?_
    -- the casts in `spaYPresheafFrobenius_app` relate objects that are only definitionally
    -- equal, so `eqToHom_refl` cannot remove them; unification absorbs them instead
    exact (presentationLimitPresheafFrobeniusIso P hI).hom.map_comp_app_comp_map_comp_map
      _ rfl _ rfl _ _

/-- **Witt Frobenius as an endomorphism of the pre-adic space `𝒴`**: on points it is `v ↦ v ∘ φ`
and on sections it is `spaYPresheafFrobenius` (`spaYFrobenius_toHom`). It is compatible with the
stalk valuations, being the restriction to `𝒴` of the automorphism of `Spa(𝕎 R, 𝕎 R)` induced by
`φ`. -/
def spaYFrobenius : spaYPreAdicSpace P hI ⟶ spaYPreAdicSpace P hI :=
  -- the inclusion of `𝒴` is typed into `Spa(𝕎 R, 𝕎 R)` rather than into the underlying space of
  -- its pre-adic space, so the open-immersion instance of the inclusion is supplied by hand
  PreAdicSpace.Hom.ofFac
    (i := (spaPreAdicSpace P hI).ofRestrict _ ≫
      (presentationLimitPreAdicSpaceFrobeniusIso P hI).hom)
    (j := (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ))
    (g := spaYFrobeniusHom P hI)
    (hj := fun _ ↦ @PreAdicSpace.IsOpenImmersion.isIso_stalkMap _ _ _
      (PreAdicSpace.IsOpenImmersion.ofRestrict _ (isOpenEmbedding_spaYInclusion p ϖ)) _)
    (spaYFrobeniusHom_comp_ofRestrict P hI)

/-- The underlying morphism of presheafed spaces of `spaYFrobenius`. -/
@[simp]
theorem spaYFrobenius_toHom : (spaYFrobenius P hI).toHom = spaYFrobeniusHom P hI := by
  -- instance search cannot find the stalk-isomorphism instance that `spaYFrobenius` supplies by
  -- hand, so `PreAdicSpace.Hom.ofFac_toHom` is applied to the unfolded definition with all of its
  -- arguments, including that instance, read off by unification
  unfold spaYFrobenius
  exact @PreAdicSpace.Hom.ofFac_toHom ..

/-- **Frobenius on `𝒴` is the restriction of Frobenius on `Spa(𝕎 R, 𝕎 R)`**: the inclusion of `𝒴`
intertwines `spaYFrobenius` with the automorphism of `Spa(𝕎 R, 𝕎 R)` induced by `φ`. -/
@[reassoc]
theorem spaYFrobenius_comp_ofRestrict :
    spaYFrobenius P hI ≫ (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ) =
      (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ) ≫
        (presentationLimitPreAdicSpaceFrobeniusIso P hI).hom :=
  PreAdicSpace.Hom.ext' ((congrArg (· ≫ _) (spaYFrobenius_toHom P hI)).trans
    (spaYFrobeniusHom_comp_ofRestrict P hI))

/-- On points, `spaYFrobenius` is the Frobenius homeomorphism of `𝒴`. -/
theorem spaYFrobenius_base : ⇑(spaYFrobenius P hI).base = frobeniusHomeomorph hI :=
  funext fun y ↦ congrArg (fun f ↦ f.base y) (spaYFrobenius_toHom P hI)

/-- **Frobenius is an automorphism of the pre-adic space `𝒴`**: it is a homeomorphism on points, and
the restriction to `𝒴` of an automorphism of `Spa(𝕎 R, 𝕎 R)`. -/
instance : IsIso (spaYFrobenius P hI) :=
  let i : spaYPreAdicSpace P hI ⟶ spaPreAdicSpace P hI :=
    (spaPreAdicSpace P hI).ofRestrict (isOpenEmbedding_spaYInclusion p ϖ)
  have : PreAdicSpace.IsOpenImmersion i :=
    PreAdicSpace.IsOpenImmersion.ofRestrict _ (isOpenEmbedding_spaYInclusion p ϖ)
  have : PreAdicSpace.IsOpenImmersion (spaYFrobenius P hI ≫ i) :=
    spaYFrobenius_comp_ofRestrict P hI ▸ PreAdicSpace.IsOpenImmersion.comp i _
  PreAdicSpace.IsOpenImmersion.isIso_of_surjective_of_comp _ i
    (spaYFrobenius_base P hI ▸ (frobeniusHomeomorph hI).surjective)

/-! ### The projection to `𝒳` -/

-- The presheafed space and the projection are exposed: a point of `𝒳` must be a point of
-- `spaXPresheafedSpace`, and the projection must unfold to `q` and to the inclusion of the
-- Frobenius-invariant sections, for the stalk maps of the projection to typecheck.
@[expose] public section SpaXDef

/-- The Frobenius orbit space `𝒳` with its structure presheaf `𝒪_𝒳`, as a presheafed space of
complete separated topological rings. -/
def spaXPresheafedSpace : PresheafedSpace CompleteSeparatedTopCommRingCat.{v} where
  carrier := TopCat.of (spaX hI)
  presheaf := spaXPresheaf P hI

/-- **The projection `q : 𝒴 → 𝒳`** as a morphism of presheafed spaces: on sections it is the
inclusion `𝒪_𝒳(U) → 𝒪_𝒴(q⁻¹U)` of the Frobenius-invariant sections. -/
def quotientPresheafedHom :
    (spaYPreAdicSpace P hI).toPresheafedSpace ⟶ spaXPresheafedSpace P hI where
  base := quotientTopHom hI
  c := spaXPresheafι P hI

end SpaXDef

/-- On points, the presheafed-space projection to `𝒳` sends a point to its Frobenius orbit. -/
@[simp]
theorem quotientPresheafedHom_base_apply (y : spaY p ϖ) :
    (quotientPresheafedHom P hI).base y = quotientMap hI y :=
  rfl

/-- **The projection to `𝒳` is Frobenius-invariant**, as a morphism of presheafed spaces: on
points because `q ∘ φ = q`, on sections because the sections of `𝒪_𝒳` are Frobenius-invariant. -/
theorem spaYFrobenius_toHom_comp_quotientPresheafedHom :
    (spaYFrobenius P hI).toHom ≫ quotientPresheafedHom P hI = quotientPresheafedHom P hI := by
  -- the invariance of the sections of `𝒪_𝒳`, on each open of `𝒳`
  have h (U : (Opens (spaX hI))ᵒᵖ) := by
    have h := congrArg (fun f ↦ NatTrans.app f U)
      (spaXPresheafι_comp_pushforwardSpaYPresheafFrobenius P hI)
    rw [NatTrans.comp_app, pushforwardSpaYPresheafFrobenius_app] at h
    exact h
  rw [spaYFrobenius_toHom]
  refine PresheafedSpace.ext _ _ (frobeniusTopHom_comp_quotientTopHom hI) ?_
  -- the two restriction maps to `q⁻¹U` agree, as the opens of `𝒴` form a thin category
  exact NatTrans.ext (funext fun U ↦ (Category.assoc _ _ _).trans
    ((congrArg (fun t ↦ _ ≫ _ ≫ (spaYPresheaf P ϖ).map t) (Subsingleton.elim _ _)).trans (h U)))

/-! ### The universal property of the projection -/

section Desc

open CategoryTheory.Limits

/-- On points, the projection `q : 𝒴 → 𝒳` is the coequalizer of the identity and Frobenius. -/
private def isColimitQuotientBaseCofork :
    IsColimit (Cofork.ofπ (f := 𝟙 _) (g := (spaYFrobenius P hI).toHom.base)
      (quotientPresheafedHom P hI).base (congrArg PresheafedSpace.Hom.base
        ((Category.id_comp _).trans
          (spaYFrobenius_toHom_comp_quotientPresheafedHom P hI).symm))) :=
  -- on points, `q` is `quotientMap` (`quotientPresheafedHom_base_apply`)
  TopCat.isColimitCyclicQuotientCoforkOfIsQuotientMap (e := (frobeniusHomeomorph hI).toEquiv)
    (spaYFrobenius_base P hI) (isOpenQuotientMap_quotientMap hI).isQuotientMap fun v v' h ↦
      ((quotientMap_eq_iff hI v v').mp h).imp fun n hn ↦
        (congrFun ((frobeniusHomeomorph hI).coe_zpow n) v').symm.trans hn

/-- On sections over an open `U` of `𝒳`, Frobenius of `q_* 𝒪_𝒴` is the pullback of functions on
`q⁻¹ U` along Frobenius of `𝒴`. -/
theorem pushforwardSpaYPresheafFrobenius_app_eq_appLE (U : Opens (spaX hI))
    (hU : (Opens.map (quotientTopHom hI)).obj U ≤
      (Opens.map (spaYFrobenius P hI).toHom.base).obj ((Opens.map (quotientTopHom hI)).obj U)) :
    (pushforwardSpaYPresheafFrobenius P hI).app (op U) =
      (spaYFrobenius P hI).toHom.appLE _ _ hU := by
  have hU' : (Opens.map (quotientTopHom hI)).obj U ≤
      (Opens.map (spaYFrobeniusHom P hI).base).obj ((Opens.map (quotientTopHom hI)).obj U) :=
    spaYFrobenius_toHom P hI ▸ hU
  refine (pushforwardSpaYPresheafFrobenius_app P hI (op U)).trans (Eq.trans ?_
    (PresheafedSpace.Hom.congr_appLE (spaYFrobenius_toHom P hI) hU hU').symm)
  -- the coefficient map of `spaYFrobeniusHom` is `spaYPresheafFrobenius` by definition, and the two
  -- restriction maps to `q⁻¹ U` agree, as the opens of `𝒴` form a thin category
  exact (congrArg (fun t ↦ (spaYPresheafFrobenius P hI).app _ ≫ (spaYPresheaf P ϖ).map t)
    (Subsingleton.elim _ (homOfLE hU').op)).trans
      (PresheafedSpace.Hom.appLE_def (spaYFrobeniusHom P hI) _ _ hU').symm

/-- **`𝒳` is the coequalizer of the identity and Frobenius on `𝒴`** in presheafed spaces of complete
separated topological rings, with the projection `q` as coprojection. On points `𝒳` is the space of
Frobenius orbits, and the sections of `𝒪_𝒳` are the Frobenius-invariant sections of `𝒪_𝒴`. -/
def isColimitQuotientPresheafedCofork :
    IsColimit (Cofork.ofπ (f := 𝟙 _) (g := (spaYFrobenius P hI).toHom)
      (quotientPresheafedHom P hI)
      ((Category.id_comp _).trans (spaYFrobenius_toHom_comp_quotientPresheafedHom P hI).symm)) :=
  PresheafedSpace.isColimitCoforkOfIsLimitSectionsFork (isColimitQuotientBaseCofork P hI) fun U ↦ by
    refine IsLimit.equivOfNatIsoOfIso (parallelPair.eqOfHomEq
        ((PresheafedSpace.Hom.id_appLE _ _).trans
          ((spaYPresheaf P ϖ).map_id (op ((Opens.map (quotientTopHom hI)).obj U)))).symm
        (pushforwardSpaYPresheafFrobenius_app_eq_appLE P hI U _)) _ _ ?_
      (isLimitForkMapOfIsLimit ((evaluation _ _).obj (op U)) _ (isLimitSpaXPresheafFork P hI))
    -- the map on sections of `q` is by definition the inclusion `spaXPresheafι`
    exact Fork.ext (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)

instance : Epi (quotientPresheafedHom P hI) :=
  Cofork.IsColimit.epi (isColimitQuotientPresheafedCofork P hI)

variable {P hI} {W : PresheafedSpace CompleteSeparatedTopCommRingCat.{v}}
  {g : (spaYPreAdicSpace P hI).toPresheafedSpace ⟶ W}

variable (g) in
/-- **Morphisms out of `𝒳`**: a morphism of presheafed spaces `g : 𝒴 → W` with `φ ≫ g = g`
factors through the projection `q : 𝒴 → 𝒳`
(`quotientPresheafedHom_comp_quotientPresheafedDesc`), and uniquely so
(`quotientPresheafedHom_hom_ext`). On points it is the map induced on Frobenius orbits; on
sections it lands in the Frobenius-invariant sections of `𝒪_𝒴`, which are those of `𝒪_𝒳`. -/
def quotientPresheafedDesc (hg : (spaYFrobenius P hI).toHom ≫ g = g) :
    spaXPresheafedSpace P hI ⟶ W :=
  Cofork.IsColimit.desc (isColimitQuotientPresheafedCofork P hI) g
    ((Category.id_comp g).trans hg.symm)

/-- A Frobenius-invariant morphism out of `𝒴` factors through the projection `q : 𝒴 → 𝒳`. -/
@[reassoc (attr := simp)]
theorem quotientPresheafedHom_comp_quotientPresheafedDesc
    (hg : (spaYFrobenius P hI).toHom ≫ g = g) :
    quotientPresheafedHom P hI ≫ quotientPresheafedDesc g hg = g :=
  Cofork.IsColimit.π_desc' (isColimitQuotientPresheafedCofork P hI) _ _

/-- The factorization of a Frobenius-invariant morphism through `q` sends the orbit of a point to
the image of that point. -/
@[simp]
theorem quotientPresheafedDesc_base_quotientMap (hg : (spaYFrobenius P hI).toHom ≫ g = g)
    (v : spaY p ϖ) : (quotientPresheafedDesc g hg).base (quotientMap hI v) = g.base v :=
  -- the orbit of `v` is by definition `q v`, and a composite is evaluated one map at a time
  congr(PresheafedSpace.Hom.base $(quotientPresheafedHom_comp_quotientPresheafedDesc hg) v)

/-- **Morphisms out of `𝒳` are determined by their composites with `q`**: the projection is an
epimorphism of presheafed spaces. On points this is surjectivity of `q`; on sections it is
injectivity of the inclusion of the Frobenius-invariant sections. -/
theorem quotientPresheafedHom_hom_ext {m₁ m₂ : spaXPresheafedSpace P hI ⟶ W}
    (h : quotientPresheafedHom P hI ≫ m₁ = quotientPresheafedHom P hI ≫ m₂) : m₁ = m₂ :=
  (cancel_epi _).mp h

end Desc

/-! ### Charts on wandering opens -/

section Wandering

variable {P hI}

/-- A Frobenius-wandering open of `𝒴` is wandering for the map underlying `spaYFrobenius`. -/
private theorem isWanderingOpen_spaYFrobenius {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    IsWanderingOpen (spaYFrobenius P hI).base (V : Set (spaY p ϖ)) := by
  rw [spaYFrobenius_base]
  exact (frobeniusHomeomorph hI).isWanderingOpen_iff_forall_disjoint_preimage_zpow.mpr
    ⟨V.isOpen, hV⟩

variable (P hI) in
/-- Every point of `𝒴` is wandering for Frobenius, as it lies in a Frobenius window. -/
theorem nonwanderingSet_spaYFrobenius_base :
    nonwanderingSet (spaYFrobenius P hI).base = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun y ↦ by
    obtain ⟨V, hV, hy⟩ := exists_wandering_open_mem hI y
    exact notMem_nonwanderingSet_iff.mpr ⟨_, isWanderingOpen_spaYFrobenius hV, hy⟩

/-- **The projection is an open immersion on every wandering open.** If `𝒪_𝒴` is a sheaf and the
open `V ⊆ 𝒴` meets none of its nontrivial integer Frobenius translates, then `V → 𝒳`, the
inclusion followed by the projection, is an open immersion of presheafed spaces: it is an open
embedding, and over each open of its image it identifies the sections of `𝒪_𝒳` with those of
`𝒪_𝒴`. -/
theorem isOpenImmersion_ofRestrict_comp_quotientPresheafedHom (h : (spaYPresheaf P ϖ).IsSheaf)
    {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    PresheafedSpace.IsOpenImmersion
      ((spaYPreAdicSpace P hI).toPresheafedSpace.ofRestrict V.isOpenEmbedding ≫
        quotientPresheafedHom P hI) :=
  PreAdicSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen
    (isColimitQuotientPresheafedCofork P hI) h (isWanderingOpen_spaYFrobenius hV)

/-- **The stalk maps of the projection are isomorphisms** when `𝒪_𝒴` is a sheaf: every point of
`𝒴` lies in a wandering window, on which the projection is an open immersion. -/
theorem isIso_stalkMap_quotientPresheafedHom (h : (spaYPresheaf P ϖ).IsSheaf) (y : spaY p ϖ) :
    IsIso ((PreAdicSpace.toRingPresheafedSpaceHom
      (X := spaYPreAdicSpace P hI) (quotientPresheafedHom P hI)).stalkMap y) :=
  PreAdicSpace.isIso_stalkMap_of_notMem_nonwanderingSet (isColimitQuotientPresheafedCofork P hI) h
    (nonwanderingSet_spaYFrobenius_base P hI ▸ Set.notMem_empty y)

end Wandering

/-! ### The pre-adic space `𝒳` -/

section SpaX

variable {P hI}

-- The pre-adic space is exposed, as `PreAdicSpace.descend` is: a point of `𝒳` must be a point of
-- this pre-adic space for the projection and its charts on wandering opens to be stated.
@[expose] public section SpaXPreAdicDef

variable (P hI) in
/-- **The Frobenius orbit space `𝒳 = 𝒴 / φ^ℤ` as a pre-adic space**, when `𝒪_𝒴` is a sheaf. Its
presheaf is `𝒪_𝒳`, the Frobenius-invariant sections of `𝒪_𝒴`; the stalk of `𝒪_𝒳` at `q y` is the
stalk of `𝒪_𝒴` at `y` through the projection, hence local, and carries the valuation of `𝒴` at `y`,
which does not depend on the point `y` of the orbit. -/
def spaXPreAdicSpace (h : (spaYPresheaf P ϖ).IsSheaf) : PreAdicSpace.{v} :=
  PreAdicSpace.cyclicQuotient (isColimitQuotientPresheafedCofork P hI) h
    (nonwanderingSet_spaYFrobenius_base P hI)

end SpaXPreAdicDef

variable (P hI) in
/-- **The projection `𝒴 → 𝒳` as a morphism of pre-adic spaces**, when `𝒪_𝒴` is a sheaf. -/
def quotientPreAdicHom (h : (spaYPresheaf P ϖ).IsSheaf) :
    spaYPreAdicSpace P hI ⟶ spaXPreAdicSpace P hI h :=
  PreAdicSpace.toCyclicQuotient (isColimitQuotientPresheafedCofork P hI) h
    (nonwanderingSet_spaYFrobenius_base P hI)

/-- The presheafed space underlying the pre-adic space `𝒳` is `(𝒳, 𝒪_𝒳)`. -/
@[simp]
theorem spaXPreAdicSpace_toPresheafedSpace (h : (spaYPresheaf P ϖ).IsSheaf) :
    (spaXPreAdicSpace P hI h).toPresheafedSpace = spaXPresheafedSpace P hI :=
  (rfl)

/-- The morphism of presheafed spaces underlying the pre-adic projection is `q`. -/
@[simp]
theorem quotientPreAdicHom_toHom (h : (spaYPresheaf P ϖ).IsSheaf) :
    (quotientPreAdicHom P hI h).toHom = quotientPresheafedHom P hI :=
  PreAdicSpace.toCyclicQuotient_toHom ..

/-- On points, the pre-adic projection to `𝒳` sends a point to its Frobenius orbit.
For simplification the underlying morphism is already rewritten by `quotientPreAdicHom_toHom`;
this lemma gives the pointwise equality directly. -/
theorem quotientPreAdicHom_base_eq_quotientMap (h : (spaYPresheaf P ϖ).IsSheaf) (y : spaY p ϖ) :
    (quotientPreAdicHom P hI h).base y = quotientMap hI y :=
  (congrArg (fun g ↦ PresheafedSpace.Hom.base g y) (quotientPreAdicHom_toHom h)).trans
    (quotientPresheafedHom_base_apply P hI y)

/-- **The pre-adic space `𝒳` is sheafy** when `𝒪_𝒴` is a sheaf. -/
theorem isSheafy_spaXPreAdicSpace (h : (spaYPresheaf P ϖ).IsSheaf) :
    PreAdicSpace.isSheafy (spaXPreAdicSpace P hI h) :=
  isSheaf_spaXPresheaf P hI h

/-- **The projection to `𝒳` is Frobenius-invariant** as a morphism of pre-adic spaces. -/
@[reassoc (attr := simp)]
theorem spaYFrobenius_comp_quotientPreAdicHom (h : (spaYPresheaf P ϖ).IsSheaf) :
    spaYFrobenius P hI ≫ quotientPreAdicHom P hI h = quotientPreAdicHom P hI h :=
  PreAdicSpace.comp_toCyclicQuotient ..

/-- **The window charts of `𝒳`.** If `𝒪_𝒴` is a sheaf and the open `V ⊆ 𝒴` meets none of its
nontrivial integer Frobenius translates, as every open subset of a Frobenius window does, then
`V → 𝒳`, the inclusion followed by the projection, is an open immersion of pre-adic spaces, so
that `PreAdicSpace.IsOpenImmersion.isoRestrict` identifies `𝒴` restricted to `V` with `𝒳`
restricted to the open image `q V`, as objects of `𝒱^pre`. -/
theorem isOpenImmersion_ofRestrict_comp_quotientPreAdicHom (h : (spaYPresheaf P ϖ).IsSheaf)
    {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    PreAdicSpace.IsOpenImmersion
      ((spaYPreAdicSpace P hI).ofRestrict V.isOpenEmbedding ≫ quotientPreAdicHom P hI h) :=
  PreAdicSpace.isOpenImmersion_ofRestrict_comp_toCyclicQuotient _ _ _
    (isWanderingOpen_spaYFrobenius hV)

/-- When `𝒪_𝒴` is a sheaf, every point of `𝒳` lies in an open chart coming from an open
subspace of `𝒴`. -/
theorem exists_isOpenImmersion_ofRestrict_comp_quotientPreAdicHom
    (h : (spaYPresheaf P ϖ).IsSheaf) (x : spaXPreAdicSpace P hI h) :
    ∃ (V : Opens (spaY p ϖ)) (y : V),
      PreAdicSpace.IsOpenImmersion
        ((spaYPreAdicSpace P hI).ofRestrict V.isOpenEmbedding ≫ quotientPreAdicHom P hI h) ∧
      ((spaYPreAdicSpace P hI).ofRestrict V.isOpenEmbedding ≫ quotientPreAdicHom P hI h).base y =
        x := by
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_quotientMap hI).surjective x
  obtain ⟨V, hV, hy⟩ := exists_wandering_open_mem hI y
  let i := (spaYPreAdicSpace P hI).ofRestrict V.isOpenEmbedding
  let f := i ≫ quotientPreAdicHom P hI h
  have hbase : f.base ⟨y, hy⟩ = quotientMap hI y :=
    (PreAdicSpace.comp_base_apply i (quotientPreAdicHom P hI h) ⟨y, hy⟩).trans
      (quotientPreAdicHom_base_eq_quotientMap h y)
  exact ⟨V, ⟨y, hy⟩, isOpenImmersion_ofRestrict_comp_quotientPreAdicHom h hV, hbase⟩

/-! ### The universal property of `𝒳` in `𝒱^pre` -/

section Desc

open CategoryTheory.Limits

variable {W : PreAdicSpace.{v}} {g : spaYPreAdicSpace P hI ⟶ W}

variable (g) in
/-- **Morphisms out of the pre-adic space `𝒳`**: when `𝒪_𝒴` is a sheaf, a morphism of pre-adic
spaces `g : 𝒴 → W` with `φ ≫ g = g` factors through the projection `q : 𝒴 → 𝒳`
(`quotientPreAdicHom_comp_quotientPreAdicDesc`), and uniquely so (`quotientPreAdicHom_hom_ext`).
Its underlying morphism of presheafed spaces is `quotientPresheafedDesc`; it is compatible with the
stalk valuations because `q` is surjective and those of `𝒳` are descended from `𝒴`. -/
def quotientPreAdicDesc (h : (spaYPresheaf P ϖ).IsSheaf) (hg : spaYFrobenius P hI ≫ g = g) :
    spaXPreAdicSpace P hI h ⟶ W :=
  PreAdicSpace.cyclicQuotientDesc _ _ _ g hg

/-- The morphism of presheafed spaces underlying `quotientPreAdicDesc` is
`quotientPresheafedDesc`. -/
@[simp]
theorem quotientPreAdicDesc_toHom (h : (spaYPresheaf P ϖ).IsSheaf)
    (hg : spaYFrobenius P hI ≫ g = g) :
    (quotientPreAdicDesc g h hg).toHom =
      quotientPresheafedDesc g.toHom (congrArg PreAdicSpace.Hom.toHom hg) :=
  (PreAdicSpace.cyclicQuotientDesc_toHom ..).trans <| quotientPresheafedHom_hom_ext <|
    (Cofork.IsColimit.π_desc' (isColimitQuotientPresheafedCofork P hI) _ _).trans
      (quotientPresheafedHom_comp_quotientPresheafedDesc _).symm

/-- A Frobenius-invariant morphism of pre-adic spaces out of `𝒴` factors through the projection
`q : 𝒴 → 𝒳`. -/
@[reassoc (attr := simp)]
theorem quotientPreAdicHom_comp_quotientPreAdicDesc (h : (spaYPresheaf P ϖ).IsSheaf)
    (hg : spaYFrobenius P hI ≫ g = g) :
    quotientPreAdicHom P hI h ≫ quotientPreAdicDesc g h hg = g :=
  PreAdicSpace.toCyclicQuotient_comp_cyclicQuotientDesc ..

/-- **Morphisms of pre-adic spaces out of `𝒳` are determined by their composites with `q`.** -/
theorem quotientPreAdicHom_hom_ext {h : (spaYPresheaf P ϖ).IsSheaf}
    {m₁ m₂ : spaXPreAdicSpace P hI h ⟶ W}
    (hm : quotientPreAdicHom P hI h ≫ m₁ = quotientPreAdicHom P hI h ≫ m₂) : m₁ = m₂ :=
  PreAdicSpace.cyclicQuotient_hom_ext hm

variable (P hI) in
/-- **`𝒳 = 𝒴 / φ^ℤ` is the quotient of `𝒴` by Frobenius in `𝒱^pre`**: when `𝒪_𝒴` is a sheaf, the
pre-adic space `𝒳` is the coequalizer of the identity and Frobenius on `𝒴`, with the projection `q`
as coprojection. -/
def isColimitQuotientPreAdicCofork (h : (spaYPresheaf P ϖ).IsSheaf) :
    IsColimit (Cofork.ofπ (f := 𝟙 _) (g := spaYFrobenius P hI) (quotientPreAdicHom P hI h)
      ((Category.id_comp _).trans (spaYFrobenius_comp_quotientPreAdicHom h).symm)) :=
  PreAdicSpace.isColimitCyclicQuotientCofork (isColimitQuotientPresheafedCofork P hI) h
    (nonwanderingSet_spaYFrobenius_base P hI)

instance (h : (spaYPresheaf P ϖ).IsSheaf) : Epi (quotientPreAdicHom P hI h) :=
  Cofork.IsColimit.epi (isColimitQuotientPreAdicCofork P hI h)

end Desc

/-! ### The underlying ringed spaces -/

section RingSheafedSpace

open CategoryTheory.Limits

variable (P hI) (h : (spaYPresheaf P ϖ).IsSheaf)

/-- The period domain `𝒴` as a ringed space, forgetting the topology on sections. -/
abbrev spaYRingSheafedSpace : SheafedSpace.{_, _, v} CommRingCat.{v} :=
  SheafyPreAdicSpace.forgetToRingSheafedSpace.obj ⟨spaYPreAdicSpace P hI, h⟩

/-- The curve `𝒳` as a ringed space, forgetting the topology on sections. -/
abbrev spaXRingSheafedSpace : SheafedSpace.{_, _, v} CommRingCat.{v} :=
  SheafyPreAdicSpace.forgetToRingSheafedSpace.obj
    ⟨spaXPreAdicSpace P hI h, isSheafy_spaXPreAdicSpace h⟩

/-- The projection `q : 𝒴 → 𝒳` as a morphism of ringed spaces. -/
abbrev quotientRingSheafedSpaceHom : spaYRingSheafedSpace P hI h ⟶ spaXRingSheafedSpace P hI h :=
  PreAdicSpace.toCyclicQuotientRingSheafedSpaceHom (isColimitQuotientPresheafedCofork P hI) h
    (nonwanderingSet_spaYFrobenius_base P hI)

/-- On points, the projection of ringed spaces to `𝒳` sends a point to its Frobenius orbit. -/
theorem quotientRingSheafedSpaceHom_hom_base_apply (y : spaY p ϖ) :
    (quotientRingSheafedSpaceHom P hI h).hom.base y = quotientMap hI y :=
  (ConcreteCategory.congr_hom (PreAdicSpace.toCyclicQuotientRingSheafedSpaceHom_hom_base
    (isColimitQuotientPresheafedCofork P hI) h _) y).trans
    (quotientPresheafedHom_base_apply P hI y)

/-- Frobenius of `𝒴`, as an automorphism of ringed spaces. -/
abbrev spaYFrobeniusRingSheafedSpaceIso :
    spaYRingSheafedSpace P hI h ≅ spaYRingSheafedSpace P hI h :=
  SheafyPreAdicSpace.forgetToRingSheafedSpace.mapIso
    (ObjectProperty.isoMk _ (asIso (spaYFrobenius P hI)))

/-- The morphism of presheafed spaces of rings underlying `spaYFrobeniusRingSheafedSpaceIso` is
`spaYFrobenius`, with the topology on sections forgotten. -/
theorem spaYFrobeniusRingSheafedSpaceIso_hom_hom :
    (spaYFrobeniusRingSheafedSpaceIso P hI h).hom.hom =
      PreAdicSpace.toRingPresheafedSpaceHom (spaYFrobenius P hI).toHom :=
  -- `forgetToRingSheafedSpace` is `toRingPresheafedSpaceHom` on morphisms, by definition
  (rfl)

/-- On points, Frobenius of the ringed space `𝒴` is the homeomorphism `frobeniusHomeomorph`. -/
theorem coe_spaYFrobeniusRingSheafedSpaceIso_hom_hom_base :
    ⇑(spaYFrobeniusRingSheafedSpaceIso P hI h).hom.hom.base = frobeniusHomeomorph hI := by
  rw [spaYFrobeniusRingSheafedSpaceIso_hom_hom, Functor.mapPresheaf_map_f]
  exact spaYFrobenius_base P hI

/-- Every point of the ringed space `𝒴` is wandering for Frobenius. -/
theorem nonwanderingSet_spaYFrobeniusRingSheafedSpaceIso_hom_hom_base :
    nonwanderingSet (spaYFrobeniusRingSheafedSpaceIso P hI h).hom.hom.base = ∅ := by
  rw [coe_spaYFrobeniusRingSheafedSpaceIso_hom_hom_base, ← spaYFrobenius_base P hI]
  exact nonwanderingSet_spaYFrobenius_base P hI

/-- **The projection of ringed spaces to `𝒳` is Frobenius-invariant**, in the form in which
`SheafedSpace.pushforwardSheafEnd` and coforks take it. -/
theorem id_comp_quotientRingSheafedSpaceHom_hom :
    𝟙 _ ≫ (quotientRingSheafedSpaceHom P hI h).hom =
      (spaYFrobeniusRingSheafedSpaceIso P hI h).hom.hom ≫
        (quotientRingSheafedSpaceHom P hI h).hom := by
  rw [spaYFrobeniusRingSheafedSpaceIso_hom_hom]
  exact PreAdicSpace.comp_toCyclicQuotientRingSheafedSpaceHom_hom
    (isColimitQuotientPresheafedCofork P hI) h _

/-- **The projection of ringed spaces to `𝒳` is Frobenius-invariant.** -/
@[reassoc]
theorem spaYFrobeniusRingSheafedSpaceIso_hom_comp_quotientRingSheafedSpaceHom :
    (spaYFrobeniusRingSheafedSpaceIso P hI h).hom ≫ quotientRingSheafedSpaceHom P hI h =
      quotientRingSheafedSpaceHom P hI h :=
  InducedCategory.hom_ext <|
    (id_comp_quotientRingSheafedSpaceHom_hom P hI h).symm.trans (Category.id_comp _)

/-- After forgetting the topology on sections, the projection `q : 𝒴 → 𝒳` is the coequalizer of the
identity and Frobenius in presheafed spaces of commutative rings. -/
def isColimitQuotientRingSheafedSpaceCofork :
    IsColimit (Cofork.ofπ (f := 𝟙 _) (g := (spaYFrobeniusRingSheafedSpaceIso P hI h).hom.hom)
      (quotientRingSheafedSpaceHom P hI h).hom (id_comp_quotientRingSheafedSpaceHom_hom P hI h)) :=
  -- Frobenius is read by the definitional equality `spaYFrobeniusRingSheafedSpaceIso_hom_hom`
  PreAdicSpace.isColimitToCyclicQuotientRingSheafedSpaceHomCofork
    (isColimitQuotientPresheafedCofork P hI) h _

end RingSheafedSpace

end SpaX

end TauCeti.FarguesFontaine
