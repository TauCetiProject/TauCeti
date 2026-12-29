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
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Maps.IsOpenMap

/-!
# Quotients of presheafed spaces by an automorphism

Let `φ` be an automorphism of a presheafed space `X` with values in a category `C` with equalizers,
and let `q : X ⟶ Z` be its quotient, that is, a coequalizer of `𝟙 X` and `φ`. This file describes
`Z` without choosing a construction of the coequalizer: every statement takes the colimit property
of `q` as a hypothesis, so it applies to Mathlib's `coequalizer (𝟙 X) φ` as well as to a quotient
built by hand. The statements about points need only that the forgetful functor to topological
spaces preserves the coequalizer, which holds when `C` has equalizers.

* The points of `Z` are the orbits of the integer powers of `φ`, and `q` is an open quotient map.
* The sections of `𝒪_Z` over `U` are the `φ`-invariant sections of `𝒪_X` over `q⁻¹ U`.
* If `𝒪_X` is a sheaf and `V` is a wandering open, disjoint from its images under the positive
  iterates of `φ`, then `V ⟶ X ⟶ Z` is an open immersion. Indeed `q⁻¹ (q V)` is the disjoint union
  of the translates of `V`, so a section over `V` extends uniquely to an invariant one.

The homeomorphism underlying `φ` is an argument `e : X ≃ₜ X` with `⇑φ.base = e`, so that the integer
powers can be taken in the form in which they are known in an application.

## Main definitions

* `AlgebraicGeometry.PresheafedSpace.isLimitInvariantSectionsFork`: the sections of the
  quotient are the equalizer of the identity and `φ` on the sections of `X`.

## Main results

* `AlgebraicGeometry.PresheafedSpace.base_eq_base_iff_of_isColimit_cyclicQuotient`: the
  fibres of `q` are the orbits of `φ`.
* `AlgebraicGeometry.PresheafedSpace.isOpenQuotientMap_base_of_isColimit_cyclicQuotient`: `q` is
  an open quotient map.
* `AlgebraicGeometry.PresheafedSpace.injOn_base_of_disjoint_preimage_zpow`: `q` is injective on a
  set disjoint from its translates by the nonzero powers of `φ`, for instance a wandering open.
* `AlgebraicGeometry.PresheafedSpace.isIso_appLE_of_isWanderingOpen`: over the image of a wandering
  open `V`, the sections of `𝒪_Z` are the sections of `𝒪_X` over `V`.
* `AlgebraicGeometry.PresheafedSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen`: wandering
  opens are charts of the quotient.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1, where
  the relative Fargues–Fontaine curve is formed as such a quotient.
* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict`, for the `p`-typical Fargues–Fontaine curve,
  is the case of Frobenius of the theorem on sections over wandering opens. The argument here, which
  glues the transports of a section to the translates of the open, is due to its original
  formalization.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open TauCeti

namespace AlgebraicGeometry.PresheafedSpace

universe w v u

variable {C : Type u} [Category.{v} C]

/-! ### Points of the quotient -/

section Points

variable {X Z : PresheafedSpace.{v, u, w} C} {φ : X ⟶ X} {q : X ⟶ Z}

variable [PreservesColimit (parallelPair (𝟙 X) φ) (forget C)] {w : 𝟙 X ≫ q = φ ≫ q}
  (hq : IsColimit (Cofork.ofπ q w))
include hq

variable {e : X ≃ₜ X} (he : ⇑φ.base = e)
include he

/-- **The points of the quotient are the orbits**: two points of `X` have the same image in the
quotient by `φ` exactly when an integer power of `φ` carries one to the other. -/
theorem base_eq_base_iff_of_isColimit_cyclicQuotient {x y : X} :
    q.base x = q.base y ↔ ∃ n : ℤ, (e ^ n) y = x := by
  have hw : Function.Semiconj q.base e (1 : Z ≃ₜ Z) := fun x ↦
    he ▸ (congr($(congrArg Hom.base w) x)).symm
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ by simpa using hw.homeomorph_zpow_right n y⟩
  -- the projection onto the set of orbits factors through `q`
  let p : (X : TopCat) ⟶ TopCat.of (MulAction.orbitRel.Quotient (Subgroup.zpowers e) X) :=
    TopCat.ofHom ⟨Quotient.mk _, continuous_quot_mk⟩
  have hp : 𝟙 _ ≫ p = φ.base ≫ p := by
    ext x
    refine Quotient.sound (MulAction.mem_orbit_zpowers_iff.mpr ⟨-1, ?_⟩)
    rw [zpow_neg_one, inv_smul_eq_iff]
    exact congrFun he x
  have hd := Cofork.IsColimit.π_desc' (isColimitCoforkMapOfIsColimit (forget C) w hq) p hp
  exact MulAction.mem_orbit_zpowers_iff.mp
    (Quotient.exact (congr($hd x).symm.trans ((congrArg _ h).trans congr($hd y))))

/-- The projection onto the quotient by an automorphism is an open quotient map. -/
theorem isOpenQuotientMap_base_of_isColimit_cyclicQuotient : IsOpenQuotientMap q.base := by
  have hquot : IsQuotientMap q.base :=
    TopCat.isQuotientMap_of_isColimit_cofork _ (isColimitCoforkMapOfIsColimit (forget C) w hq)
  refine hquot.isOpenQuotientMap_of_fibers_eq_orbits (G := Subgroup.zpowers e) fun x y ↦ ?_
  simp only [base_eq_base_iff_of_isColimit_cyclicQuotient hq he, MulAction.mem_orbit_zpowers_iff,
    Homeomorph.smul_def]

/-- The projection to the quotient is injective on a set, open or not, that is disjoint from its
translates by the nonzero powers of `φ`. -/
theorem injOn_base_of_disjoint_preimage_zpow {V : Set X}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(e ^ k) ⁻¹' V) V) : Set.InjOn q.base V := by
  intro x hx y hy hxy
  obtain ⟨n, rfl⟩ := (base_eq_base_iff_of_isColimit_cyclicQuotient hq he).mp hxy
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (Set.disjoint_left.mp (hV n hn) hx hy).elim

/-- A wandering open embeds as an open subspace of the quotient. -/
private theorem isOpenEmbedding_ofRestrict_comp_base {V : Opens X} (hV : IsWanderingOpen e V) :
    IsOpenEmbedding (X.ofRestrict V.isOpenEmbedding ≫ q).base :=
  (isOpenQuotientMap_base_of_isColimit_cyclicQuotient hq he).isOpenMap.isOpenEmbedding_domRestrict
    (isOpenQuotientMap_base_of_isColimit_cyclicQuotient hq he).continuous.continuousOn V.isOpen
    (injOn_base_of_disjoint_preimage_zpow hq he
      (e.isWanderingOpen_iff_forall_disjoint_preimage_zpow.mp hV).2)

end Points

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

variable [IsIso φ] {e : X ≃ₜ X} {V : Opens X}

/-- An isomorphism `X ⟶ X` as an element of the group of automorphisms of `X`. -/
private noncomputable abbrev aut (φ : X ⟶ X) [IsIso φ] : Aut X := .of (asIso φ)

/-- The translate `φ⁻ᵏ V` of an open `V`. -/
private noncomputable abbrev translate (φ : X ⟶ X) [IsIso φ] (V : Opens X) (k : ℤ) : Opens X :=
  (Opens.map (aut φ ^ k).asIso.hom.base).obj V

private theorem mem_translate (he : ⇑φ.base = e) {k : ℤ} {x : X} :
    x ∈ translate φ V k ↔ (e ^ k) x ∈ V := by
  rw [← (aut φ).coe_base_zpow he]
  exact Opens.mem_map

private theorem disjoint_translate (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) {i j : ℤ}
    (hij : i ≠ j) : translate φ V i ⊓ translate φ V j = ⊥ := by
  have h : Disjoint (⇑(e ^ i) ⁻¹' (V : Set X)) (⇑(e ^ j) ⁻¹' (V : Set X)) := by
    simpa [Function.onFun, zpow_neg, ← Homeomorph.inv_def, Homeomorph.image_symm] using
      (e.isWanderingOpen_iff_pairwise_disjoint_zpow.mp hV).2 (neg_injective.ne hij)
  exact Opens.ext (Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun x hi hj ↦
    Set.disjoint_left.mp h ((mem_translate he).mp hi) ((mem_translate he).mp hj)))

/-- The translates of `V` lie over the image of `V` in the quotient. -/
private theorem translate_le (w : 𝟙 X ≫ q = φ ≫ q) {U : Opens Z}
    (hVU : V ≤ (Opens.map q.base).obj U) (k : ℤ) :
    translate φ V k ≤ (Opens.map q.base).obj U := fun x hx ↦
  (congr($(congrArg Hom.base ((aut φ).zpow_asIso_hom_comp_eq (w.symm.trans
    (Category.id_comp q)) k)) x) ▸
    hVU hx : q.base x ∈ U)

/-- Restriction to the translates of `V` transports sections over `V` by the powers of `φ`: this
family of maps is compatible, as the translates are disjoint. -/
private theorem map_app_aut_zpow_eq (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e)
    (hV : IsWanderingOpen e V) ⦃W : Opens X⦄ ⦃i j : ℤ⦄ (a : W ⟶ translate φ V i)
    (b : W ⟶ translate φ V j) :
    (aut φ ^ i).asIso.hom.c.app (op V) ≫ X.presheaf.map a.op =
      (aut φ ^ j).asIso.hom.c.app (op V) ≫ X.presheaf.map b.op := by
  rcases eq_or_ne i j with rfl | hij
  · rw [Subsingleton.elim a b]
  · exact (TopCat.Sheaf.isTerminalOfEqEmpty ⟨_, hX⟩
      (le_bot_iff.mp ((le_inf a.le b.le).trans (disjoint_translate he hV hij).le))).hom_ext _ _

variable [HasEqualizers C] {w : 𝟙 X ≫ q = φ ≫ q} (hq : IsColimit (Cofork.ofπ q w))

include hq

/-- The translates of `V` cover the preimage of the image of `V`. -/
private theorem ofArrows_translate_mem (he : ⇑φ.base = e) {U : Opens Z}
    (hVU : V ≤ (Opens.map q.base).obj U) (hU : (U : Set Z) ⊆ q.base '' V) :
    Sieve.ofArrows _ (fun k ↦ homOfLE (translate_le w hVU k)) ∈
      Opens.grothendieckTopology _ ((Opens.map q.base).obj U) := fun x hx ↦ by
  obtain ⟨y, hy, hxy⟩ : q.base x ∈ q.base '' V := hU hx
  obtain ⟨k, hk⟩ := (base_eq_base_iff_of_isColimit_cyclicQuotient hq he).mp hxy
  exact ⟨_, homOfLE (translate_le w hVU k), Sieve.ofArrows_mk _ _ k,
    (mem_translate he).mpr (hk ▸ hy)⟩

/-- A section over the image of `V` in the quotient is determined by its restriction to `V`. -/
private theorem mono_appLE (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e) {U : Opens Z}
    (hVU : V ≤ (Opens.map q.base).obj U) (hU : (U : Set Z) ⊆ q.base '' V) :
    Mono (q.appLE U V hVU) := by
  have hres (k : ℤ) : q.c.app (op U) ≫ X.presheaf.map (homOfLE (translate_le w hVU k)).op =
      q.appLE U V hVU ≫ (aut φ ^ k).asIso.hom.c.app (op V) := by
    rw [← Hom.appLE_def, Hom.app_eq_appLE, Hom.appLE_comp_appLE]
    exact Hom.congr_appLE
      ((aut φ).zpow_asIso_hom_comp_eq (w.symm.trans (Category.id_comp q)) k).symm _ _
  refine ⟨fun a b hab ↦ ?_⟩
  have := mono_c_app_of_isColimit_cofork hq U
  rw [← cancel_mono (q.c.app (op U))]
  refine hX.hom_ext_ofArrows _ (ofArrows_translate_mem hq he hVU hU) fun k ↦ ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  rw [hres, reassoc_of% hab]

/-- Every section over a wandering open `V` is the restriction of a section over its image in the
quotient: its transports to the translates of `V` glue to an invariant section. -/
private theorem exists_comp_appLE_eq_id (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e)
    (hV : IsWanderingOpen e V) {U : Opens Z} (hVU : V ≤ (Opens.map q.base).obj U)
    (hU : (U : Set Z) ⊆ q.base '' V) : ∃ t, t ≫ q.appLE U V hVU = 𝟙 _ := by
  have hcover := ofArrows_translate_mem hq he hVU hU
  let s := hX.amalgamateOfArrows _ hcover _ fun _ _ _ a b _ ↦ map_app_aut_zpow_eq hX he hV a b
  have hs (k : ℤ) : s ≫ X.presheaf.map (homOfLE (translate_le w hVU k)).op =
      (aut φ ^ k).asIso.hom.appLE V (translate φ V k) le_rfl :=
    (hX.amalgamateOfArrows_map _ hcover _ _ k).trans (Hom.app_eq_appLE _ _)
  -- `φ` shifts the transports, so `s` is invariant
  have hinv : s ≫ φ.appLE _ _ (map_base_obj_le_of_comp_eq w U) = s := by
    refine hX.hom_ext_ofArrows _ hcover fun k ↦ ?_
    have hk : φ ≫ (aut φ ^ (k - 1)).asIso.hom = (aut φ ^ k).asIso.hom := by
      conv_rhs => rw [← sub_add_cancel k 1, zpow_add_one, Aut.mul_asIso, Iso.trans_hom]
      rw [asIso_hom]
    have hle : translate φ V k ≤ (Opens.map φ.base).obj (translate φ V (k - 1)) := by
      rw [translate, ← hk, comp_base, Opens.map_comp_obj]
    rw [hs, Category.assoc, Hom.appLE_map,
      ← Hom.map_appLE φ hle (homOfLE (translate_le w hVU (k - 1))).op, reassoc_of% hs,
      Hom.appLE_comp_appLE]
    exact Hom.congr_appLE hk _ _
  obtain ⟨t, ht⟩ : ∃ t, t ≫ q.c.app (op U) = s :=
    ⟨_, Fork.IsLimit.lift_ι' (isLimitInvariantSectionsFork hq U) s
      ((Category.comp_id s).trans hinv.symm)⟩
  have h0 : V ≤ translate φ V 0 := fun x hx ↦ (mem_translate he).mpr (by simpa using hx)
  -- restriction to `V` factors through the translate `φ⁰ V`, as the opens of `X` form a poset
  have hfac : (homOfLE hVU).op = (homOfLE (translate_le w hVU 0)).op ≫ (homOfLE h0).op :=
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
theorem isIso_appLE_of_isWanderingOpen (hX : X.presheaf.IsSheaf) (he : ⇑φ.base = e)
    (hV : IsWanderingOpen e V) {U : Opens Z} (hVU : V ≤ (Opens.map q.base).obj U)
    (hU : (U : Set Z) ⊆ q.base '' V) : IsIso (q.appLE U V hVU) := by
  have := mono_appLE hq hX he hVU hU
  obtain ⟨t, ht⟩ := exists_comp_appLE_eq_id hq hX he hV hVU hU
  have : IsSplitEpi (q.appLE U V hVU) := .mk' ⟨t, ht⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- **Wandering opens are charts of the quotient.** Let `q : X ⟶ Z` be the quotient of `X` by an
automorphism `φ`, with `𝒪_X` a sheaf. If `V` is a wandering open, then `V ⟶ X ⟶ Z` is an open
immersion. -/
theorem isOpenImmersion_ofRestrict_comp_of_isWanderingOpen (hX : X.presheaf.IsSheaf)
    (he : ⇑φ.base = e) (hV : IsWanderingOpen e V) :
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

end AlgebraicGeometry.PresheafedSpace
