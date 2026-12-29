/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.HasColimits

import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Sites.IsSheafForTrans
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Category.TopCat.CyclicQuotient
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.Sheaves.DisjointGluing

/-!
# Quotients of presheafed spaces by an automorphism

Let `φ` be an automorphism of a presheafed space `X` with values in a category `C` with equalizers,
and let `q : X ⟶ Z` be its quotient, that is, a coequalizer of `𝟙 X` and `φ`. This file describes
`Z` without choosing a construction of the coequalizer: every statement about `Z` takes the colimit
property of `q` as a hypothesis, so it applies to Mathlib's `coequalizer (𝟙 X) φ` as well as to a
quotient built by hand. On points `q` is then the quotient by the homeomorphism underlying `φ`, by
`isColimitCoforkMapOfIsColimit` for the forgetful functor to topological spaces, and
`TauCeti.Topology.Category.TopCat.CyclicQuotient` applies: the points of `Z` are the orbits of the
integer powers of `φ`, and `q` is an open quotient map.

* The sections of `𝒪_Z` over `U` are the `φ`-invariant sections of `𝒪_X` over `q⁻¹ U`.
* If `𝒪_X` is a sheaf and `V` is a wandering open, disjoint from its images under the positive
  iterates of `φ`, then `V ⟶ X ⟶ Z` is an open immersion. Indeed `q⁻¹ (q V)` is the disjoint union
  of the translates of `V`, so a section over `V` extends uniquely to an invariant one.
* The last two results concern only `X` and `φ`. For sheaves of rings, let `W` be the union of the
  translates of a wandering open `V`, which is `q⁻¹ (q V)` if there is a quotient. Then every
  `φ`-invariant invertible function `a` on `W`, for instance the pullback of one on `q V`, is an
  eigenvalue: there is an invertible function `u` on `W` with `φ u = a * u`. This needs no quotient,
  and `φ` need only be a homeomorphism on points. If `φ` is an automorphism, every function on `V`
  extends uniquely to a `φ`-invariant one on `W`.

The homeomorphism underlying `φ` is an argument `e : X ≃ₜ X` with `⇑φ.base = e`, so that the integer
powers can be taken in the form in which they are known in an application.

## Main definitions

* `AlgebraicGeometry.PresheafedSpace.isLimitInvariantSectionsFork`: the sections of the
  quotient are the equalizer of the identity and `φ` on the sections of `X`.

## Main results

* `AlgebraicGeometry.PresheafedSpace.isIso_appLE_of_isWanderingOpen`: over the image of a wandering
  open `V`, the sections of `𝒪_Z` are the sections of `𝒪_X` over `V`.
* `AlgebraicGeometry.PresheafedSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen`: wandering
  opens are charts of the quotient.
* `AlgebraicGeometry.PresheafedSpace.exists_isUnit_appLE_eq_mul_of_isWanderingOpen`: eigenunits over
  the union of the translates of a wandering open.
* `AlgebraicGeometry.PresheafedSpace.existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen`: functions
  on a wandering open extend uniquely to invariant functions on the union of its translates.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1, where
  the relative Fargues–Fontaine curve is formed as such a quotient.
* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict`, for the `p`-typical Fargues–Fontaine curve,
  is the case of Frobenius of the theorem on sections over wandering opens.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open TauCeti

namespace AlgebraicGeometry.PresheafedSpace

universe w v u

variable {C : Type u} [Category.{v} C]

/-! ### Sections over the quotient -/

variable {X Z : PresheafedSpace.{v, u, v} C} {φ : X ⟶ X} {q : X ⟶ Z}

section Sections

variable [HasEqualizers C] {w : 𝟙 X ≫ q = φ ≫ q} (hq : IsColimit (Cofork.ofπ q w))
include hq

/-- **The sections of the quotient are the invariant sections**: over an open `U` of the quotient of
`X` by `φ`, the sections of `𝒪_Z` are the equalizer of the identity and `φ` on the sections of
`𝒪_X` over the preimage of `U`. -/
noncomputable def isLimitInvariantSectionsFork (U : Opens Z) :
    IsLimit (Fork.ofι (f := 𝟙 _) (g := φ.appLE _ _ (map_base_obj_le_of_comp_eq w U))
      (q.c.app (op U)) ((Category.comp_id _).trans (c_app_comp_appLE_of_comp_eq w U).symm)) :=
  have h : (𝟙 X : X ⟶ X).appLE _ _ le_rfl = 𝟙 (X.presheaf.obj (op ((Opens.map q.base).obj U))) :=
    (Hom.appLE_eq_app _ _).trans ((id_c_app _ _).trans (X.presheaf.map_id _))
  by
    refine IsLimit.equivOfNatIsoOfIso (parallelPair.eqOfHomEq h rfl) _ _ ?_
      (isLimitSectionsForkOfIsColimitCofork hq U)
    exact Fork.ext (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)

end Sections

/-! ### Charts on wandering opens -/

section Wandering

variable {e : X ≃ₜ X} {V : Opens X}

/-- An isomorphism `X ⟶ X` as an element of the group of automorphisms of `X`. -/
private noncomputable abbrev aut (φ : X ⟶ X) [IsIso φ] : Aut X := .of (asIso φ)

/-- The translate `φ⁻ᵏ V` of an open `V`, where `e` is the homeomorphism underlying `φ`. -/
private abbrev translate (e : X ≃ₜ X) (V : Opens X) (k : ℤ) : Opens X :=
  ⟨⇑(e ^ k) ⁻¹' V, V.isOpen.preimage (e ^ k).continuous⟩

private theorem disjoint_translate (hV : IsWanderingOpen e V) {i j : ℤ}
    (hij : i ≠ j) : translate e V i ⊓ translate e V j = ⊥ := by
  have h : Disjoint (⇑(e ^ i) ⁻¹' (V : Set X)) (⇑(e ^ j) ⁻¹' (V : Set X)) := by
    simpa [Function.onFun, zpow_neg, ← Homeomorph.inv_def, Homeomorph.image_symm] using
      (e.isWanderingOpen_iff_pairwise_disjoint_zpow.mp hV).2 (neg_injective.ne hij)
  exact Opens.ext (Set.disjoint_iff_inter_eq_empty.mp h)

/-- The `k`-th power of `φ` carries the translate `φ⁻ᵏ V` into `V`. -/
private theorem translate_le_map_aut_zpow [IsIso φ] (he : ⇑φ.base = e) (k : ℤ) :
    translate e V k ≤ (Opens.map (aut φ ^ k).asIso.hom.base).obj V := fun _ hx ↦
  Opens.mem_map.mpr ((aut φ).coe_base_zpow he k ▸ hx)

/-- The morphism `φ` carries the translate `φ⁻ᵏ V` into `φ⁻⁽ᵏ⁻¹⁾ V`. -/
private theorem translate_le_map_translate_sub_one (he : ⇑φ.base = e) (k : ℤ) :
    translate e V k ≤ (Opens.map φ.base).obj (translate e V (k - 1)) := fun x hx ↦ by
  have h : (e ^ (k - 1)) (φ.base x) ∈ V := by
    rw [he, ← Homeomorph.mul_apply, ← zpow_add_one, sub_add_cancel]
    exact hx
  exact h

/-- Restriction to the translates of `V` transports sections over `V` by the powers of `φ`: this
family of maps is compatible, as the translates are disjoint. -/
private theorem appLE_aut_zpow_comp_map_eq [IsIso φ] (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e)
    (hV : IsWanderingOpen e V) ⦃W : Opens X⦄ ⦃i j : ℤ⦄ (a : W ⟶ translate e V i)
    (b : W ⟶ translate e V j) :
    (aut φ ^ i).asIso.hom.appLE V _ (translate_le_map_aut_zpow he i) ≫ X.presheaf.map a.op =
      (aut φ ^ j).asIso.hom.appLE V _ (translate_le_map_aut_zpow he j) ≫ X.presheaf.map b.op := by
  rcases eq_or_ne i j with rfl | hij
  · rw [Subsingleton.elim a b]
  · exact (TopCat.Sheaf.isTerminalOfEqEmpty ⟨_, hX⟩
      (le_bot_iff.mp ((le_inf a.le b.le).trans (disjoint_translate hV hij).le))).hom_ext _ _

/-- The translates of `V` lie in their union `W`. -/
private theorem translate_le {W : Opens X} (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (k : ℤ) :
    translate e V k ≤ W :=
  (Set.subset_iUnion (fun k : ℤ ↦ ⇑(e ^ k) ⁻¹' (V : Set X)) k).trans hW.ge

/-- The translates of `V` cover their union `W`. -/
private theorem ofArrows_translate_mem {W : Opens X}
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    Sieve.ofArrows _ (fun k ↦ homOfLE (translate_le hW k)) ∈ Opens.grothendieckTopology _ W :=
  (TauCeti.TopologicalSpace.Opens.ofArrows_mem_grothendieckTopology_iff _).mpr fun _ hx ↦
    Set.mem_iUnion.mp (hW.le hx)

variable [HasEqualizers C] {w : 𝟙 X ≫ q = φ ≫ q} (hq : IsColimit (Cofork.ofπ q w))

include hq

/-- A section over the image of `V` in the quotient is determined by its restriction to `V`. -/
private theorem mono_appLE [IsIso φ] (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e) {U : Opens Z}
    (hVU : V ≤ (Opens.map q.base).obj U)
    (hW : ((Opens.map q.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    Mono (q.appLE U V hVU) := by
  have hres (k : ℤ) : q.c.app (op U) ≫ X.presheaf.map (homOfLE (translate_le hW k)).op =
      q.appLE U V hVU ≫ (aut φ ^ k).asIso.hom.appLE V _ (translate_le_map_aut_zpow he k) := by
    rw [← Hom.appLE_def, Hom.appLE_comp_appLE]
    exact Hom.congr_appLE
      ((aut φ).zpow_asIso_hom_comp_eq (w.symm.trans (Category.id_comp q)) k).symm _ _
  refine ⟨fun a b hab ↦ ?_⟩
  have := mono_c_app_of_isColimit_cofork hq U
  rw [← cancel_mono (q.c.app (op U))]
  refine hX.hom_ext_ofArrows _ (ofArrows_translate_mem hW) fun k ↦ ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  rw [hres, reassoc_of% hab]

/-- Every section over a wandering open `V` is the restriction of a section over its image in the
quotient: its transports to the translates of `V` glue to an invariant section. -/
private theorem exists_comp_appLE_eq_id [IsIso φ] (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e)
    (hV : IsWanderingOpen e V) {U : Opens Z} (hVU : V ≤ (Opens.map q.base).obj U)
    (hW : ((Opens.map q.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    ∃ t, t ≫ q.appLE U V hVU = 𝟙 _ := by
  have hcover := ofArrows_translate_mem hW
  let s := hX.amalgamateOfArrows _ hcover _ fun _ _ _ a b _ ↦
    appLE_aut_zpow_comp_map_eq hX he hV a b
  have hs (k : ℤ) : s ≫ X.presheaf.map (homOfLE (translate_le hW k)).op =
      (aut φ ^ k).asIso.hom.appLE V _ (translate_le_map_aut_zpow he k) :=
    hX.amalgamateOfArrows_map _ hcover _ _ k
  -- `φ` shifts the transports, so `s` is invariant
  have hinv : s ≫ φ.appLE _ _ (map_base_obj_le_of_comp_eq w U) = s := by
    refine hX.hom_ext_ofArrows _ hcover fun k ↦ ?_
    have hk : φ ≫ (aut φ ^ (k - 1)).asIso.hom = (aut φ ^ k).asIso.hom := by
      conv_rhs => rw [← sub_add_cancel k 1, zpow_add_one, Aut.mul_asIso, Iso.trans_hom]
      rw [asIso_hom]
    have hle := translate_le_map_translate_sub_one (V := V) he k
    rw [hs, Category.assoc, Hom.appLE_map,
      ← Hom.map_appLE φ hle (homOfLE (translate_le hW (k - 1))).op, reassoc_of% hs,
      Hom.appLE_comp_appLE]
    exact Hom.congr_appLE hk _ _
  obtain ⟨t, ht⟩ : ∃ t, t ≫ q.c.app (op U) = s :=
    ⟨_, Fork.IsLimit.lift_ι' (isLimitInvariantSectionsFork hq U) s
      ((Category.comp_id s).trans hinv.symm)⟩
  have h0 : V ≤ translate e V 0 := fun x hx ↦ by simpa using hx
  -- restriction to `V` factors through the translate `φ⁰ V`, as the opens of `X` form a poset
  have hfac : (homOfLE hVU).op = (homOfLE (translate_le hW 0)).op ≫ (homOfLE h0).op :=
    Subsingleton.elim _ _
  refine ⟨t, ?_⟩
  rw [Hom.appLE_def, reassoc_of% ht, hfac, Functor.map_comp, reassoc_of% hs, Hom.appLE_map]
  have h1 : (aut φ ^ (0 : ℤ)).asIso.hom = 𝟙 X := by rw [zpow_zero, Aut.one_asIso, Iso.refl_hom]
  refine (Hom.congr_appLE h1 _ le_rfl).trans ?_
  rw [Hom.id_appLE]
  exact X.presheaf.map_id _

/-- **Sections over the image of a wandering open.** Let `q : X ⟶ Z` be the quotient of `X` by an
automorphism `φ`, with `𝒪_X` a sheaf. If `V` is a wandering open, disjoint from its translates by
the nontrivial powers of `φ`, then restriction identifies the sections of `𝒪_Z` over the image of
`V` with the sections of `𝒪_X` over `V`. -/
theorem isIso_appLE_of_isWanderingOpen [IsIso φ] (hX : X.presheaf.IsSheaf)
    (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) {U : Opens Z} (hVU : V ≤ (Opens.map q.base).obj U)
    (hU : (U : Set Z) ⊆ q.base '' V) : IsIso (q.appLE U V hVU) := by
  have hW : ((Opens.map q.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V :=
    e.preimage_eq_iUnion_preimage_zpow
      (fun _ _ ↦ TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient
        (isColimitCoforkMapOfIsColimit (forget C) w hq) he) hVU hU
  have := mono_appLE hq hX he hVU hW
  obtain ⟨t, ht⟩ := exists_comp_appLE_eq_id hq hX he hV hVU hW
  have : IsSplitEpi (q.appLE U V hVU) := .mk' ⟨t, ht⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- A wandering open embeds as an open subspace of the quotient. -/
private theorem isOpenEmbedding_ofRestrict_comp_base (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) :
    IsOpenEmbedding (X.ofRestrict V.isOpenEmbedding ≫ q).base :=
  have hb := isColimitCoforkMapOfIsColimit (forget C) w hq
  have ho := TopCat.isOpenQuotientMap_of_isColimit_cyclicQuotient hb he
  ho.isOpenMap.isOpenEmbedding_domRestrict ho.continuous.continuousOn V.isOpen
    (e.injOn_of_disjoint_preimage_zpow
      (fun _ _ ↦ (TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient hb he).mp)
      (e.isWanderingOpen_iff_forall_disjoint_preimage_zpow.mp hV).2)

/-- **Wandering opens are charts of the quotient.** Let `q : X ⟶ Z` be the quotient of `X` by an
automorphism `φ`, with `𝒪_X` a sheaf. If `V` is a wandering open, then `V ⟶ X ⟶ Z` is an open
immersion. -/
theorem isOpenImmersion_ofRestrict_comp_of_isWanderingOpen [IsIso φ]
    (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) :
    IsOpenImmersion (X.ofRestrict V.isOpenEmbedding ≫ q) where
  base_open := isOpenEmbedding_ofRestrict_comp_base hq he hV
  c_iso W := by
    -- the open `V'` of `X` over which the sections of the restriction of `X` to `V` are computed
    let U : Opens Z := (isOpenEmbedding_ofRestrict_comp_base hq he hV).functor.obj W
    let V' : Opens X := V.isOpenEmbedding.functor.obj
      ((Opens.map V.inclusion').obj ((Opens.map q.base).obj U))
    have hV'V : V' ≤ V := by
      rintro _ ⟨x, -, rfl⟩
      exact x.property
    have hVU : V' ≤ (Opens.map q.base).obj U := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have := isIso_appLE_of_isWanderingOpen hq hX he (hV.mono V'.isOpen hV'V) hVU (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩)
    rw [Hom.appLE_def] at this
    rw [comp_c_app, ofRestrict_c_app]
    -- morphisms of opens are unique, so the two restrictions to `V'` agree
    exact this

end Wandering

/-! ### Eigenunits over the translates of a wandering open -/

section Eigenunits

variable {X : PresheafedSpace.{v, v + 1, v} CommRingCat.{v}} {φ : X ⟶ X} {e : X ≃ₜ X}
  {V W : Opens X}

/-- If `V` is a wandering open and `f k` is a function on the union `W` of its translates for each
integer `k`, there is a unique function on `W` which agrees with `f k` on the translate `φ⁻ᵏ V` for
every `k`. -/
private theorem existsUnique_map_translate_eq (hX : X.presheaf.IsSheaf) (hV : IsWanderingOpen e V)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (f : ℤ → X.presheaf.obj (op W)) :
    ∃! s, ∀ k, X.presheaf.map (homOfLE (translate_le hW k)).op s =
      X.presheaf.map (homOfLE (translate_le hW k)).op (f k) := by
  -- distinct translates are disjoint, so there is no compatibility condition
  obtain rfl : W = iSup (translate e V) :=
    Opens.ext (hW.trans (Opens.coe_iSup (translate e V)).symm)
  obtain ⟨s, hs⟩ :=
    ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (CategoryTheory.forget CommRingCat.{v}) _).mp
      hX).exists_isGluing_of_pairwise_disjoint
        (fun _ _ hij ↦ disjoint_iff.mpr (disjoint_translate hV hij))
        fun k ↦ X.presheaf.map (homOfLE (translate_le hW k)).op (f k)
  exact ⟨s, hs, fun t ht ↦ TopCat.Sheaf.eq_of_locally_eq ⟨X.presheaf, hX⟩ _ t s fun k ↦
    (ht k).trans (hs k).symm⟩

/-- Pulling back along `φ` shifts the translates of `V`: functions that agree on `φ⁻⁽ˡ⁻¹⁾ V` have
pullbacks that agree on `φ⁻ˡ V`. -/
private theorem map_translate_appLE_congr (he : ⇑φ.base = e)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hφW : W ≤ (Opens.map φ.base).obj W) (l : ℤ)
    {s t : X.presheaf.obj (op W)}
    (hst : X.presheaf.map (homOfLE (translate_le hW (l - 1))).op s =
      X.presheaf.map (homOfLE (translate_le hW (l - 1))).op t) :
    X.presheaf.map (homOfLE (translate_le hW l)).op (φ.appLE W W hφW s) =
      X.presheaf.map (homOfLE (translate_le hW l)).op (φ.appLE W W hφW t) := by
  have hle := translate_le_map_translate_sub_one (V := V) he l
  have h : φ.appLE W W hφW ≫ X.presheaf.map (homOfLE (translate_le hW l)).op =
      X.presheaf.map (homOfLE (translate_le hW (l - 1))).op ≫ φ.appLE _ _ hle := by
    rw [Hom.appLE_map, Hom.map_appLE]
  exact congr($h s).trans ((congrArg (φ.appLE _ _ hle) hst).trans congr($h t).symm)

/-- **Eigenunits over the translates of a wandering open.** Let `φ` be an endomorphism of a ringed
space `X` that is a homeomorphism `e` on points, for instance an automorphism. Let `V` be a
wandering open and `W` the union of its translates by the integer powers of `φ`, and let `a` be a
unit of `𝒪_X(W)` with `φ a = a`. Then there is a unit `u` of `𝒪_X(W)` with `φ u = a * u` that
restricts to `1` on `V`: on the translate `φ⁻ᵏ V` it is `a⁻ᵏ`.

If `q : X ⟶ Z` is a quotient by `φ`, then `W` is the preimage of the image `U` of `V`, by
`Homeomorph.preimage_eq_iUnion_preimage_zpow`, and `a` can be the pullback of a function on `U`. -/
theorem exists_isUnit_appLE_eq_mul_of_isWanderingOpen (hX : X.presheaf.IsSheaf)
    (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (hVW : V ≤ W) (hφW : W ≤ (Opens.map φ.base).obj W) {a : X.presheaf.obj (op W)} (ha : IsUnit a)
    (hφa : φ.appLE W W hφW a = a) :
    ∃ u : X.presheaf.obj (op W), IsUnit u ∧ φ.appLE W W hφW u = a * u ∧
      X.presheaf.map (homOfLE hVW).op u = 1 := by
  obtain ⟨a, rfl⟩ := ha
  have hglue := existsUnique_map_translate_eq hX hV hW
  let Φ := (φ.appLE W W hφW).hom
  let r (k : ℤ) := (X.presheaf.map (homOfLE (translate_le hW k)).op).hom
  have hext {s t} (hst : ∀ k, r k s = r k t) : s = t := (hglue fun _ ↦ t).unique hst fun _ ↦ rfl
  -- `φ` fixes all the powers of `a`
  have hΦ (m : ℤ) : Φ ↑(a ^ m) = ↑(a ^ m) := by
    have : Units.map Φ.toMonoidHom a = a := Units.ext hφa
    simpa [-map_zpow] using congrArg Units.val ((map_zpow (Units.map Φ.toMonoidHom) a m).trans
      (congrArg (· ^ m) this))
  -- the glued functions `u` and `v`, with their restrictions written through the ring
  -- homomorphisms `r k`, to which the application of a morphism of `CommRingCat` reduces
  obtain ⟨u, hu⟩ : ∃ u, ∀ k, r k u = r k ↑(a ^ (-k)) := (hglue fun k ↦ ↑(a ^ (-k))).exists
  obtain ⟨v, hv⟩ : ∃ v, ∀ k, r k v = r k ↑(a ^ k) := (hglue fun k ↦ ↑(a ^ k)).exists
  have huv : u * v = 1 := hext fun k ↦ by
    rw [map_mul, hu, hv, ← map_mul, ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  refine ⟨u, .of_mul_eq_one _ huv, hext fun l ↦ ?_, ?_⟩
  · -- `φ` carries `a⁻ᵏ` on `φ⁻ᵏ V` to `a⁻ᵏ = a * a⁻⁽ᵏ⁺¹⁾` on `φ⁻⁽ᵏ⁺¹⁾ V`
    calc r l (Φ u) = r l (Φ ↑(a ^ (-(l - 1)))) :=
          map_translate_appLE_congr he hW hφW l (hu (l - 1))
      _ = r l a * r l ↑(a ^ (-l)) := by
          rw [hΦ, ← map_mul, ← Units.val_mul, ← zpow_one_add]
          congr! 3
          omega
      _ = r l (a * u) := by rw [map_mul, hu]
  · -- on `V = φ⁰ V` the glued section is `a⁰ = 1`
    have h0 : V ≤ translate e V 0 := fun x hx ↦ by simpa using hx
    have h (s) : X.presheaf.map (homOfLE hVW).op s = X.presheaf.map (homOfLE h0).op (r 0 s) :=
      (congr($(X.presheaf.map_comp_map_eq (homOfLE (translate_le hW 0)).op (homOfLE h0).op
        (homOfLE hVW).op) s)).symm
    rw [h, hu, neg_zero, zpow_zero, Units.val_one, map_one, map_one]

end Eigenunits

/-! ### Invariant functions on the translates of a wandering open -/

/-- **Invariant functions on the translates of a wandering open.** Let `φ` be an automorphism of a
ringed space `X`, let `V` be a wandering open and let `W` be the union of its translates by the
integer powers of `φ`. Then every function on `V` extends uniquely to a function `s` on `W` with
`φ s = s`. -/
theorem existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen
    {X : PresheafedSpace.{v, v + 1, v} CommRingCat.{v}} {φ : X ⟶ X} [IsIso φ] {e : X ≃ₜ X}
    {V W : Opens X} (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e) (hV : IsWanderingOpen e V)
    (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (hVW : V ≤ W)
    (hφW : W ≤ (Opens.map φ.base).obj W) (r : X.presheaf.obj (op V)) :
    ∃! s, φ.appLE W W hφW s = s ∧ X.presheaf.map (homOfLE hVW).op s = r := by
  -- the invariant functions on `W` are the functions on the image `U` of `V` in the quotient by `φ`
  let q := coequalizer.π (𝟙 X) φ
  have w : 𝟙 X ≫ q = φ ≫ q := coequalizer.condition _ _
  have hq : IsColimit (Cofork.ofπ q w) := coequalizerIsCoequalizer _ _
  have hb := isColimitCoforkMapOfIsColimit (forget _) w hq
  let U : Opens ↥(coequalizer (𝟙 X) φ) := ⟨q.base '' V,
    (TopCat.isOpenQuotientMap_of_isColimit_cyclicQuotient hb he).isOpenMap _ V.isOpen⟩
  have hVU : V ≤ (Opens.map q.base).obj U := fun x hx ↦ ⟨x, hx, rfl⟩
  obtain rfl : (Opens.map q.base).obj U = W :=
    Opens.ext ((e.preimage_eq_iUnion_preimage_zpow
      (fun _ _ ↦ TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient hb he) hVU subset_rfl).trans
        hW.symm)
  have := isIso_appLE_of_isWanderingOpen hq hX he hV hVU subset_rfl
  have hbij := ConcreteCategory.bijective_of_isIso (q.appLE U V hVU)
  have hres (t) : X.presheaf.map (homOfLE hVW).op (q.c.app (op U) t) = q.appLE U V hVU t :=
    congr($(Hom.appLE_def q U V hVU) t).symm
  obtain ⟨t, ht⟩ := hbij.surjective r
  refine ⟨q.c.app (op U) t, ⟨congr($(c_app_comp_appLE_of_comp_eq w U) t), (hres t).trans ht⟩, ?_⟩
  rintro s ⟨hs, hsr⟩
  -- the forgetful functor to types sends a ring homomorphism to its underlying function
  obtain ⟨t', rfl⟩ := (Types.unique_of_type_equalizer _ _ (isLimitForkMapOfIsLimit
    (CategoryTheory.forget CommRingCat.{v}) _ (isLimitInvariantSectionsFork hq U)) s hs.symm).exists
  exact congrArg _ (hbij.injective (((hres t').symm.trans hsr).trans ht.symm))

end AlgebraicGeometry.PresheafedSpace
