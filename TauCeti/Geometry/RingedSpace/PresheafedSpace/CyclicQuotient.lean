/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Dynamics.WanderingSet
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic

import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.Geometry.RingedSpace.PresheafedSpace.HasColimits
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

* `AlgebraicGeometry.PresheafedSpace.isLimitSectionsFork`: the sections of the quotient are the
  equalizer of the identity and `φ` on the sections of `X`.

## Main results

* `AlgebraicGeometry.PresheafedSpace.base_eq_base_iff_of_isColimit`: the fibres of `q` are the
  orbits of `φ`.
* `AlgebraicGeometry.PresheafedSpace.isOpenQuotientMap_base_of_isColimit`: `q` is an open quotient
  map.
* `AlgebraicGeometry.PresheafedSpace.injOn_base_of_isWanderingOpen`: `q` is injective on a
  wandering open.
* `AlgebraicGeometry.PresheafedSpace.isIso_appLE_of_isWanderingOpen`: over the image of a wandering
  open `V`, the sections of `𝒪_Z` are the sections of `𝒪_X` over `V`.
* `AlgebraicGeometry.PresheafedSpace.isOpenImmersion_ofRestrict_comp_of_isWanderingOpen`: wandering
  opens are charts of the quotient.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1, where
  the relative Fargues–Fontaine curve is formed as such a quotient.
* The theorem on sections over wandering opens, and its proof by gluing the transports of a section
  to the translates of the open, generalize the original formalization of
  `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict` for the `p`-typical Fargues–Fontaine curve,
  in `TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.WindowSections`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open TauCeti

namespace AlgebraicGeometry.PresheafedSpace

universe v u

variable {C : Type u} [Category.{v} C] {X Z : PresheafedSpace.{v, u, v} C}
  {φ : X ⟶ X} {q : X ⟶ Z}

/-- An isomorphism `X ⟶ X` as an element of the group of automorphisms of `X`. -/
private noncomputable abbrev aut (φ : X ⟶ X) [IsIso φ] : Aut X := .of (asIso φ)

/-! ### Points of the quotient -/

section Points

variable [PreservesColimit (parallelPair (𝟙 X) φ) (forget C)] {w : 𝟙 X ≫ q = φ ≫ q}
  (hq : IsColimit (Cofork.ofπ q w))
include hq

/-- The underlying space of the quotient is the quotient of the underlying space. -/
private noncomputable def isColimitBase :
    IsColimit (Cofork.ofπ (f := 𝟙 (X : TopCat)) (g := φ.base) q.base (congrArg Hom.base w)) :=
  isColimitMapCoconeCoforkEquiv (forget C) w (isColimitOfPreserves (forget C) hq)

variable {e : X ≃ₜ X} (he : ⇑φ.base = e)
include he

/-- **The points of the quotient are the orbits**: two points of `X` have the same image in the
quotient by `φ` exactly when an integer power of `φ` carries one to the other. -/
theorem base_eq_base_iff_of_isColimit {x y : X} :
    q.base x = q.base y ↔ ∃ n : ℤ, (e ^ n) y = x := by
  have hw (x : X) : q.base (e x) = q.base x := by
    rw [← he]
    exact (congr($(congrArg Hom.base w) x)).symm
  have hw' (n : ℤ) (x : X) : q.base ((e ^ n) x) = q.base x := by
    induction n using Int.induction_on generalizing x with
    | zero => rfl
    | succ n ih => rw [zpow_add_one, Homeomorph.mul_apply, ih, hw]
    | pred n ih =>
      rw [zpow_sub_one, Homeomorph.mul_apply, ih, ← hw, ← Homeomorph.mul_apply, mul_inv_cancel,
        Homeomorph.one_apply]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ hw' n y⟩
  -- the projection onto the set of orbits factors through `q`
  let p : (X : TopCat) ⟶ TopCat.of (MulAction.orbitRel.Quotient (Subgroup.zpowers e) X) :=
    TopCat.ofHom ⟨Quotient.mk _, continuous_quot_mk⟩
  have hp : 𝟙 _ ≫ p = φ.base ≫ p := by
    ext x
    refine Quotient.sound ⟨⟨e⁻¹, inv_mem (Subgroup.mem_zpowers e)⟩, ?_⟩
    exact (congrArg _ (congrFun he x)).trans (e.symm_apply_apply x)
  have hd := Cofork.IsColimit.π_desc' (isColimitBase hq) p hp
  have := Quotient.exact (congr($hd x).symm.trans ((congrArg _ h).trans congr($hd y)))
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := this
  exact ⟨n, hn⟩

/-- The projection onto the quotient by an automorphism is an open quotient map. -/
theorem isOpenQuotientMap_base_of_isColimit : IsOpenQuotientMap q.base := by
  have hquot : IsQuotientMap q.base := TopCat.isQuotientMap_of_isColimit_cofork _ (isColimitBase hq)
  refine ⟨hquot.surjective, hquot.continuous, fun V hV ↦ hquot.isOpen_preimage.mp ?_⟩
  have : q.base ⁻¹' (q.base '' V) = ⋃ n : ℤ, ⇑(e ^ n) ⁻¹' V := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, base_eq_base_iff_of_isColimit hq he,
      Set.mem_iUnion]
    exact ⟨fun ⟨_, hy, n, hn⟩ ↦ ⟨n, hn ▸ hy⟩, fun ⟨n, hn⟩ ↦ ⟨_, hn, n, rfl⟩⟩
  rw [this]
  exact isOpen_iUnion fun n ↦ (e ^ n).continuous.isOpen_preimage _ hV

/-- The projection to the quotient is injective on a wandering open. -/
theorem injOn_base_of_isWanderingOpen {V : Set X} (hV : IsWanderingOpen e V) :
    Set.InjOn q.base V := by
  intro x hx y hy hxy
  obtain ⟨n, rfl⟩ := (base_eq_base_iff_of_isColimit hq he).mp hxy
  by_contra hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn rfl
  exact Set.disjoint_left.mp
    ((e.isWanderingOpen_iff_forall_disjoint_preimage_zpow.mp hV).2 n hn0) hx hy

/-- A wandering open embeds as an open subspace of the quotient. -/
private theorem isOpenEmbedding_ofRestrict_comp_base {V : Opens X} (hV : IsWanderingOpen e V) :
    IsOpenEmbedding (X.ofRestrict V.isOpenEmbedding ≫ q).base :=
  (isOpenQuotientMap_base_of_isColimit hq he).isOpenMap.isOpenEmbedding_domRestrict
    (isOpenQuotientMap_base_of_isColimit hq he).continuous.continuousOn V.isOpen
    (injOn_base_of_isWanderingOpen hq he hV)

end Points

/-- If `C` has equalizers, the points of a coequalizer of presheafed spaces are the coequalizer of
the points. -/
private theorem preservesColimit_forget [HasEqualizers C] (φ : X ⟶ X) :
    PreservesColimit (parallelPair (𝟙 X) φ) (forget C) :=
  have := hasLimitsOfShape_of_equivalence (C := C) walkingParallelPairOpEquiv
  inferInstance

/-! ### Sections over the quotient -/

section Sections

/-- The preimage in `X` of an open subset of the quotient is stable under `φ`. -/
theorem map_base_obj_le_of_comp_eq (w : 𝟙 X ≫ q = φ ≫ q) (U : Opens Z) :
    (Opens.map q.base).obj U ≤ (Opens.map φ.base).obj ((Opens.map q.base).obj U) :=
  -- the preimage under the identity is the open itself by definition
  map_base_obj_le_map_base_obj_of_comp_eq w U

/-- The sections of a presheafed space `Z` pulled back along a `φ`-invariant morphism `X ⟶ Z` are
`φ`-invariant. -/
@[reassoc]
theorem c_app_comp_appLE_of_comp_eq (w : 𝟙 X ≫ q = φ ≫ q) (U : Opens Z) :
    q.c.app (op U) ≫ φ.appLE _ _ (map_base_obj_le_of_comp_eq w U) = q.c.app (op U) := by
  refine (c_app_comp_appLE_eq_of_comp_eq w U).symm.trans ?_
  rw [Hom.id_appLE]
  exact (congrArg (_ ≫ ·) (X.presheaf.map_id _)).trans (Category.comp_id _)

variable [HasEqualizers C] {w : 𝟙 X ≫ q = φ ≫ q} (hq : IsColimit (Cofork.ofπ q w))
include hq

/-- **The sections of the quotient are the invariant sections**: over an open `U` of the quotient of
`X` by `φ`, the sections of `𝒪_Z` are the equalizer of the identity and `φ` on the sections of
`𝒪_X` over the preimage of `U`. -/
noncomputable def isLimitSectionsFork (U : Opens Z) :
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

/-- The translate `φ⁻ᵏ V` of an open `V`. -/
private noncomputable abbrev translate (φ : X ⟶ X) [IsIso φ] (V : Opens X) (k : ℤ) : Opens X :=
  (Opens.map (aut φ ^ k).asIso.hom.base).obj V

private theorem mem_translate (he : ⇑φ.base = e) {k : ℤ} {x : X} :
    x ∈ translate φ V k ↔ (e ^ k) x ∈ V := by
  rw [← (aut φ).coe_base_zpow he]
  rfl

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
  have := preservesColimit_forget φ
  obtain ⟨y, hy, hxy⟩ : q.base x ∈ q.base '' V := hU hx
  obtain ⟨k, hk⟩ := (base_eq_base_iff_of_isColimit hq he).mp hxy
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
      conv_rhs => rw [← sub_add_cancel k 1, zpow_add_one]
      rfl
    have hle : translate φ V k ≤ (Opens.map φ.base).obj (translate φ V (k - 1)) := by
      rw [translate, ← hk]
      rfl
    rw [hs, Category.assoc, Hom.appLE_map,
      ← Hom.map_appLE φ hle (homOfLE (translate_le w hVU (k - 1))).op, reassoc_of% hs,
      Hom.appLE_comp_appLE]
    exact Hom.congr_appLE hk _ _
  obtain ⟨t, ht⟩ : ∃ t, t ≫ q.c.app (op U) = s :=
    ⟨_, Fork.IsLimit.lift_ι' (isLimitSectionsFork hq U) s ((Category.comp_id s).trans hinv.symm)⟩
  have h0 : V ≤ translate φ V 0 := fun x hx ↦ (mem_translate he).mpr hx
  -- restriction to `V` factors through the translate `φ⁰ V`, as the opens of `X` form a poset
  have hfac : (homOfLE hVU).op = (homOfLE (translate_le w hVU 0)).op ≫ (homOfLE h0).op :=
    Subsingleton.elim _ _
  refine ⟨t, ?_⟩
  rw [Hom.appLE_def, reassoc_of% ht, hfac, Functor.map_comp, reassoc_of% hs, Hom.appLE_map]
  -- the identity of `Aut X` is the identity morphism by definition
  have h1 : (aut φ ^ (0 : ℤ)).asIso.hom = 𝟙 X := by rw [zpow_zero]; rfl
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
  base_open :=
    have := preservesColimit_forget φ
    isOpenEmbedding_ofRestrict_comp_base hq he hV
  c_iso W := by
    have := preservesColimit_forget φ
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
