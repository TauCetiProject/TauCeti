/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Hom.Basic

import TauCeti.Topology.Sheaves.Stalks

/-!
# The integral stalks `𝒪⁺_{X,x}` of a pre-adic space

For a point `x` of a pre-adic space `X`, the *integral stalk* `𝒪⁺_{X,x}` is the stalk at `x` of the
presheaf `𝒪_X⁺` of integral sections. Since stalks of presheaves of rings are filtered colimits,
the inclusion `𝒪_X⁺ ⟶ 𝒪_X` induces an injection `𝒪⁺_{X,x} → 𝒪_{X,x}`, and this file treats
`𝒪⁺_{X,x}` as its image: the subring of germs at `x` of integral sections near `x`.

Every germ in `𝒪⁺_{X,x}` is sub-unit for the stalk valuation `v_x`. When `X` is locally affinoid
the converse holds:

```text
𝒪⁺_{X,x} = { f ∈ 𝒪_{X,x} : v_x(f) ≤ 1 }.
```

The input is that for a section `s` over an open `U` the locus `{y ∈ U : v_y(s_y) ≤ 1}` is open: on
an open affinoid `Spa(A, A⁺)` inside `U` the section is an element `a` of `A`, and the locus is
the rational subset `{|a| ≤ 1}`.

Consequently the maximal ideal `𝔪_x` of `𝒪_{X,x}`, the support of `v_x`, lies in `𝒪⁺_{X,x}`, and the
residue map identifies `𝒪⁺_{X,x}/𝔪_x` with the valuation ring `k(x)⁺` of `v_x` on the residue field
`k(x)`. If `ϖ ∈ 𝒪⁺_{X,x}` is a unit of `𝒪_{X,x}`, for instance the germ of a topologically nilpotent
unit of an affinoid neighbourhood, then `𝔪_x ⊆ ϖⁿ𝒪⁺_{X,x}` for every `n`, so that reduction modulo
`ϖⁿ` does not see `𝔪_x`: the residue map induces `𝒪⁺_{X,x}/ϖⁿ ≅ k(x)⁺/ϖⁿ`. So the integral stalks
modulo `ϖⁿ` depend only on the valued residue field `(k(x), k(x)⁺)`.

## Main definitions

* `TauCeti.PreAdicSpace.plusStalk`: the integral stalk `𝒪⁺_{X,x}`, a subring of `𝒪_{X,x}`.
* `TauCeti.PreAdicSpace.plusStalkEquiv`: the isomorphism `(𝒪_X⁺)_x ≃+* 𝒪⁺_{X,x}`.
* `TauCeti.PreAdicSpace.plusStalkResidue`: the residue map `𝒪⁺_{X,x} → k(x)⁺`.
* `TauCeti.PreAdicSpace.plusStalkQuotientMaximalIdealEquiv`: `𝒪⁺_{X,x}/𝔪_x ≅ k(x)⁺`.
* `TauCeti.PreAdicSpace.plusStalkQuotientEquiv`: `𝒪⁺_{X,x}/ϖⁿ ≅ k(x)⁺/ϖⁿ` for a unit `ϖ`.

## Main results

* `TauCeti.PreAdicSpace.stalkFunctor_map_plusPresheafι_injective`: the stalk of `𝒪_X⁺` at `x`
  injects into `𝒪_{X,x}`, with image `plusStalk X x`.
* `TauCeti.PreAdicSpace.coe_plusStalkEquiv` and
  `TauCeti.PreAdicSpace.coe_plusStalkEquiv_stalkPushforward_plusPresheafMap`: compatibility of
  `plusStalkEquiv` with the inclusion into `𝒪_{X,x}` and with morphisms.
* `TauCeti.PreAdicSpace.mem_plusStalk_iff`: the elements of `𝒪⁺_{X,x}` are the germs of integral
  sections.
* `TauCeti.PreAdicSpace.Hom.plusStalk_le_comap_stalkMap`: stalk maps of morphisms carry integral
  germs to integral germs.
* `TauCeti.PreAdicSpace.isOpen_setOf_vle_germ_one_of_mem_affinoidOpens`,
  `TauCeti.PreAdicSpace.isCompact_setOf_vle_germ_one_of_mem_affinoidOpens` and their `one_vle`
  versions: in an open affinoid the loci `{|s| ≤ 1}` and `{1 ≤ |s|}` of a section `s` are open and
  quasi-compact.
* `TauCeti.PreAdicSpace.isOpen_setOf_vle_germ_one`: on a locally affinoid pre-adic space, the locus
  where a section is sub-unit is open.
* `TauCeti.PreAdicSpace.plusStalk_eq`: on a locally affinoid pre-adic space,
  `𝒪⁺_{X,x} = {f : v_x(f) ≤ 1}`.
* `TauCeti.PreAdicSpace.maximalIdeal_comap_le_span_pow`: `𝔪_x ⊆ ϖⁿ𝒪⁺_{X,x}` for a unit `ϖ`.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace TauCeti

universe u

namespace PreAdicSpace

variable (X : PreAdicSpace.{u}) (x : X)

/-! ### The integral stalk -/

/-- **The integral stalk `𝒪⁺_{X,x}`**: the image in the stalk `𝒪_{X,x}` of the stalk at `x` of the
presheaf of integral sections, under the map induced by the inclusion `𝒪_X⁺ ⟶ 𝒪_X`. This map is
injective (`stalkFunctor_map_plusPresheafι_injective`), and its image consists of the germs of
integral sections (`mem_plusStalk_iff`). -/
noncomputable def plusStalk : Subring (X.toRingPresheafedSpace.presheaf.stalk x) :=
  ((TopCat.Presheaf.stalkFunctor CommRingCat x).map X.plusPresheafι).hom.range

/-- The integral stalk is the image of the stalk of `𝒪_X⁺` in the stalk of `𝒪_X`. -/
theorem plusStalk_def :
    X.plusStalk x = ((TopCat.Presheaf.stalkFunctor CommRingCat x).map X.plusPresheafι).hom.range :=
  (rfl)

/-- The stalk of `𝒪_X⁺` at `x` injects into `𝒪_{X,x}`: stalks are filtered colimits, which
preserve the injections `𝒪_X⁺(U) → 𝒪_X(U)`. -/
theorem stalkFunctor_map_plusPresheafι_injective :
    Function.Injective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map X.plusPresheafι) :=
  TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
    (fun U ↦ X.plusPresheafι_app_injective (op U)) x

/-- The canonical isomorphism between the stalk of the presheaf `𝒪_X⁺` at `x` and the subring
`plusStalk X x` of `𝒪_{X,x}`. -/
noncomputable def plusStalkEquiv : X.plusPresheaf.stalk x ≃+* X.plusStalk x :=
  (RingEquiv.ofBijective
    (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map X.plusPresheafι).hom.rangeRestrict)
    ⟨fun _ _ h ↦ X.stalkFunctor_map_plusPresheafι_injective x (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩).trans
    (RingEquiv.subringCongr (X.plusStalk_def x).symm)

/-- `plusStalkEquiv` sends a germ of `𝒪_X⁺` to its image in `𝒪_{X,x}`.
Not `@[simp]`: `simp` rewrites the type of the stalk of `toRingPresheafedSpace`. -/
theorem coe_plusStalkEquiv (a : X.plusPresheaf.stalk x) :
    (X.plusStalkEquiv x a : X.toRingPresheafedSpace.presheaf.stalk x) =
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map X.plusPresheafι a := by
  rfl

variable {X x}

/-- **The integral stalk consists of the germs of integral sections**: an element of `𝒪_{X,x}`
lies in `𝒪⁺_{X,x}` exactly when it is the germ at `x` of an integral section over some open
neighbourhood of `x`. -/
theorem mem_plusStalk_iff {f : X.toRingPresheafedSpace.presheaf.stalk x} :
    f ∈ X.plusStalk x ↔ ∃ (U : Opens X) (hx : x ∈ U) (s : X.toRingPresheafedSpace.presheaf.obj
      (op U)), s ∈ X.plusSubring U ∧ X.toRingPresheafedSpace.presheaf.germ U x hx s = f := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hx, t, rfl⟩ := X.plusPresheaf.exists_germ_eq t
    refine ⟨U, hx, X.plusPresheafι.app (op U) t, ?_,
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx X.plusPresheafι t).symm⟩
    rw [← range_plusPresheafι_app]
    exact ⟨t, rfl⟩
  · rintro ⟨U, hx, s, hs, rfl⟩
    rw [← range_plusPresheafι_app] at hs
    obtain ⟨t, rfl⟩ := hs
    exact ⟨X.plusPresheaf.germ U x hx t,
      TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx X.plusPresheafι t⟩

/-- The germ of an integral section lies in the integral stalk. -/
theorem germ_mem_plusStalk {U : Opens X} (hx : x ∈ U)
    {s : X.toRingPresheafedSpace.presheaf.obj (op U)} (hs : s ∈ X.plusSubring U) :
    X.toRingPresheafedSpace.presheaf.germ U x hx s ∈ X.plusStalk x :=
  mem_plusStalk_iff.mpr ⟨U, hx, s, hs, rfl⟩

/-- **Integral germs are sub-unit**: every element of `𝒪⁺_{X,x}` has stalk valuation at most `1`. -/
theorem vle_one_of_mem_plusStalk {f : X.toRingPresheafedSpace.presheaf.stalk x}
    (hf : f ∈ X.plusStalk x) : (X.stalkValuation x).toValuativeRel.vle f 1 := by
  obtain ⟨U, hx, s, hs, rfl⟩ := mem_plusStalk_iff.mp hf
  exact mem_plusSubring_iff.mp hs x hx

/-- **Stalk maps preserve integral germs**: for a morphism `f : X ⟶ Y` of pre-adic spaces, the
stalk map `𝒪_{Y,f(x)} → 𝒪_{X,x}` carries `𝒪⁺_{Y,f(x)}` into `𝒪⁺_{X,x}`. -/
theorem Hom.plusStalk_le_comap_stalkMap {Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X) :
    Y.plusStalk (f.base x) ≤ (X.plusStalk x).comap (f.stalkMap x).hom := by
  intro g hg
  obtain ⟨V, hx, s, hs, rfl⟩ := mem_plusStalk_iff.mp hg
  rw [Subring.mem_comap, f.stalkMap_germ_apply]
  exact germ_mem_plusStalk (U := (Opens.map f.base).obj V) hx
    (Subring.mem_comap.mp (f.plusSubring_le_comap V hs))

/-- Under `plusStalkEquiv`, the stalk map of `f.plusPresheafMap` is the restriction of the stalk
map of `f` to `plusStalk`. -/
theorem coe_plusStalkEquiv_stalkPushforward_plusPresheafMap
    {Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X) (a : Y.plusPresheaf.stalk (f.base x)) :
    (X.plusStalkEquiv x
        (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map f.plusPresheafMap ≫
          TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base X.plusPresheaf x) a) :
        X.toRingPresheafedSpace.presheaf.stalk x) =
      f.stalkMap x (Y.plusStalkEquiv (f.base x) a).val := by
  rw [coe_plusStalkEquiv, coe_plusStalkEquiv, Hom.stalkMap_def]
  have h := TopCat.Presheaf.stalkFunctor_map_comp_stalkPushforward_of_comm f.base
    Y.plusPresheafι f.plusPresheafMap (toRingPresheafedSpaceHom f.toHom).c X.plusPresheafι
    f.plusPresheafMap_comp_plusPresheafι.symm x
  -- `PresheafedSpace.Hom.stalkMap` is `stalkFunctor.map α.c ≫ stalkPushforward` by definition.
  have hst : (toRingPresheafedSpaceHom f.toHom).stalkMap x =
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (f.base x)).map
        (toRingPresheafedSpaceHom f.toHom).c ≫
      TopCat.Presheaf.stalkPushforward CommRingCat.{u} f.base
        X.toRingPresheafedSpace.presheaf x := rfl
  rw [hst]
  exact (ConcreteCategory.congr_hom h a).symm

/-! ### Sub-unit and super-unit loci of sections -/

section Affinoid

open Huber ValuationSpectrum

section Chart

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Aplus : Subring A} {hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a}
  {hP : P.ringOfDefinition ≤ Aplus} (g : presentationLimitPreAdicSpace P Aplus hAplus hP ⟶ X)
  {V : Set X} (hgV : Set.range g.base = V) {p : ∀ y : X, y ∈ V → Prop} {Z : Set (spa Aplus)}

include hgV in
/-- A subset of the image `V` of `g : Spa(A, A⁺) ⟶ X` is the image of its preimage. -/
private theorem setOf_eq_image_of_forall_iff
    (hp : ∀ z : spa Aplus, p (g.base z) (hgV.le ⟨z, rfl⟩) ↔ z ∈ Z) :
    {y | ∃ hy, p y hy} = g.base '' Z := by
  ext y
  constructor
  · rintro ⟨hy, hpy⟩
    obtain ⟨z, rfl⟩ := hgV.ge hy
    exact ⟨z, (hp z).mp hpy, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hgV.le ⟨z, rfl⟩, (hp z).mpr hz⟩

/-- Let `g : Spa(A, A⁺) ⟶ X` be an open immersion with image `V`. A subset of `V` whose preimage
under `g` is open is open. -/
theorem isOpen_setOf_of_isOpen_preimage [IsOpenImmersion g] (hZ : IsOpen Z)
    (hp : ∀ z : spa Aplus, p (g.base z) (hgV.le ⟨z, rfl⟩) ↔ z ∈ Z) :
    IsOpen {y | ∃ hy, p y hy} := by
  rw [setOf_eq_image_of_forall_iff g hgV hp]
  exact g.isOpenEmbedding.isOpenMap _ hZ

/-- Let `g : Spa(A, A⁺) ⟶ X` be a morphism with image `V`. A subset of `V` whose preimage under
`g` is quasi-compact is quasi-compact. -/
theorem isCompact_setOf_of_isCompact_preimage (hZ : IsCompact Z)
    (hp : ∀ z : spa Aplus, p (g.base z) (hgV.le ⟨z, rfl⟩) ↔ z ∈ Z) :
    IsCompact {y | ∃ hy, p y hy} := by
  rw [setOf_eq_image_of_forall_iff g hgV hp]
  exact hZ.image g.base.hom.continuous

end Chart

/-- The common proof of the four statements below: in an affinoid chart `Spa(A, A⁺)` of `V` the
section `s` is an element `a` of `A`, and the two loci are the rational subsets `{|a| ≤ 1}` and
`{1 ≤ |a|}`. -/
private theorem isOpen_isCompact_setOf_vle_germ {V U : Opens X} (hV : V ∈ X.affinoidOpens)
    (hVU : V ≤ U) (s : X.toRingPresheafedSpace.presheaf.obj (op U)) :
    (IsOpen {y : X | ∃ hy : y ∈ V, (X.stalkValuation y).toValuativeRel.vle
        (X.toRingPresheafedSpace.presheaf.germ U y (hVU hy) s) 1} ∧
      IsCompact {y : X | ∃ hy : y ∈ V, (X.stalkValuation y).toValuativeRel.vle
        (X.toRingPresheafedSpace.presheaf.germ U y (hVU hy) s) 1}) ∧
    IsOpen {y : X | ∃ hy : y ∈ V, (X.stalkValuation y).toValuativeRel.vle 1
        (X.toRingPresheafedSpace.presheaf.germ U y (hVU hy) s)} ∧
      IsCompact {y : X | ∃ hy : y ∈ V, (X.stalkValuation y).toValuativeRel.vle 1
        (X.toRingPresheafedSpace.presheaf.germ U y (hVU hy) s)} := by
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, ⟨e⟩⟩ :=
    (isAffinoid_iff_exists_complete _).mp ((mem_propOpens_iff isAffinoid).mp hV)
  let g := e.inv ≫ X.ofRestrict V.isOpenEmbedding
  have hgV : Set.range g.base = V := by
    rw [comp_base, TopCat.coe_comp,
      (isHomeomorph_base_of_isIso e.inv).surjective.range_comp, ofRestrict_base]
    exact Opens.set_range_inclusion' V
  obtain ⟨a, ha⟩ := exists_presentationLimitGlobalGerm_eq_stalkMap_germ P S.plus _ hP g
    (hgV.le.trans hVU) s
  have h1 : ∀ z, presentationLimitGlobalGerm P S.plus z 1 = g.stalkMap z 1 := fun z ↦
    (map_one _).trans (map_one _).symm
  have hZ := setOf_vle_one_mem_spaRationalFamily S.plus a
  have hp := fun z ↦
    stalkValuation_vle_iff_of_presentationLimitGlobalGerm_eq P S.plus _ hP g (ha z) (h1 z)
  have hZ' : (Subtype.val ⁻¹' rationalSubset S.plus {1} a : Set (spa S.plus)) ∈
      spaRationalFamily S.plus :=
    val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit_mem S.plus
      (Finset.mem_singleton_self 1) isUnit_one
  have hp' := fun z : spa S.plus ↦
    (stalkValuation_vle_iff_of_presentationLimitGlobalGerm_eq P S.plus _ hP g (h1 z) (ha z)).trans
      (mem_rationalSubset_singleton_one_iff z.property a).symm
  exact ⟨⟨isOpen_setOf_of_isOpen_preimage g hgV
        ((isTopologicalBasis_spaRationalFamily S.plus).isOpen hZ) hp,
      isCompact_setOf_of_isCompact_preimage g hgV
        (isCompact_of_mem_spaRationalFamily hZ) hp⟩,
    isOpen_setOf_of_isOpen_preimage g hgV
      ((isTopologicalBasis_spaRationalFamily S.plus).isOpen hZ') hp',
    isCompact_setOf_of_isCompact_preimage g hgV
      (isCompact_of_mem_spaRationalFamily hZ') hp'⟩

section AffinoidOpens

variable {V U : Opens X} (hV : V ∈ X.affinoidOpens) (hVU : V ≤ U)
  (s : X.toRingPresheafedSpace.presheaf.obj (op U))

include hV

/-- For a section `s` over `U` and an open affinoid `V ⊆ U`, the locus `{|s| ≤ 1}` in `V` is
open. -/
theorem isOpen_setOf_vle_germ_one_of_mem_affinoidOpens :
    IsOpen {y : X | ∃ hy : y ∈ V, (X.stalkValuation y).toValuativeRel.vle
      (X.toRingPresheafedSpace.presheaf.germ U y (hVU hy) s) 1} :=
  (isOpen_isCompact_setOf_vle_germ hV hVU s).1.1

/-- For a section `s` over `U` and an open affinoid `V ⊆ U`, the locus `{|s| ≤ 1}` in `V` is
quasi-compact. -/
theorem isCompact_setOf_vle_germ_one_of_mem_affinoidOpens :
    IsCompact {y : X | ∃ hy : y ∈ V, (X.stalkValuation y).toValuativeRel.vle
      (X.toRingPresheafedSpace.presheaf.germ U y (hVU hy) s) 1} :=
  (isOpen_isCompact_setOf_vle_germ hV hVU s).1.2

/-- For a section `s` over `U` and an open affinoid `V ⊆ U`, the locus `{1 ≤ |s|}` in `V` is
open. -/
theorem isOpen_setOf_one_vle_germ_of_mem_affinoidOpens :
    IsOpen {y : X | ∃ hy : y ∈ V, (X.stalkValuation y).toValuativeRel.vle 1
      (X.toRingPresheafedSpace.presheaf.germ U y (hVU hy) s)} :=
  (isOpen_isCompact_setOf_vle_germ hV hVU s).2.1

/-- For a section `s` over `U` and an open affinoid `V ⊆ U`, the locus `{1 ≤ |s|}` in `V` is
quasi-compact. -/
theorem isCompact_setOf_one_vle_germ_of_mem_affinoidOpens :
    IsCompact {y : X | ∃ hy : y ∈ V, (X.stalkValuation y).toValuativeRel.vle 1
      (X.toRingPresheafedSpace.presheaf.germ U y (hVU hy) s)} :=
  (isOpen_isCompact_setOf_vle_germ hV hVU s).2.2

end AffinoidOpens

/-- **The sub-unit locus of a section is open** on a locally affinoid pre-adic space: for a section
`s` over an open `U`, the points `y ∈ U` at which the germ of `s` has stalk valuation at most `1`
form an open set. -/
theorem isOpen_setOf_vle_germ_one (hX : isLocallyAffinoid X) (U : Opens X)
    (s : X.toRingPresheafedSpace.presheaf.obj (op U)) :
    IsOpen {y : X | ∃ hy : y ∈ U, (X.stalkValuation y).toValuativeRel.vle
      (X.toRingPresheafedSpace.presheaf.germ U y hy s) 1} := by
  refine isOpen_iff_forall_mem_open.mpr fun x ⟨hxU, hxs⟩ ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_affinoidOpens hX) hxU
  refine ⟨_, ?_, isOpen_setOf_vle_germ_one_of_mem_affinoidOpens hV hVU s, hxV, hxs⟩
  rintro y ⟨hy, hys⟩
  exact ⟨hVU hy, hys⟩

end Affinoid

/-- On a locally affinoid pre-adic space, a germ lies in `𝒪⁺_{X,x}` exactly when its stalk
valuation is at most `1`. A sub-unit germ is the germ of a section `s` over some `U`, and `s` is
integral on the open sub-unit locus of `s` in `U`. -/
theorem mem_plusStalk_iff_vle_one (hX : isLocallyAffinoid X)
    {f : X.toRingPresheafedSpace.presheaf.stalk x} :
    f ∈ X.plusStalk x ↔ (X.stalkValuation x).toValuativeRel.vle f 1 := by
  refine ⟨vle_one_of_mem_plusStalk, fun hf ↦ ?_⟩
  obtain ⟨U, hx, s, rfl⟩ := X.toRingPresheafedSpace.presheaf.exists_germ_eq f
  let W : Opens X := U ⊓ ⟨_, isOpen_setOf_vle_germ_one hX U s⟩
  have hWU : W ≤ U := inf_le_left
  have hxW : x ∈ W := ⟨hx, hx, hf⟩
  -- The points of `X.toTopCat` and the carrier of `X.toRingPresheafedSpace` agree only up to
  -- unfolding, so `rw`/`simp` cannot match `germ_res_apply`; below its equation is pushed through
  -- by elaboration, with `▸` and with `congrArg` along `vle _ 1`.
  have hres := TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) x hxW s
  refine hres ▸ germ_mem_plusStalk hxW (mem_plusSubring_iff.mpr fun y hy ↦ ?_)
  obtain ⟨_, hy'⟩ := hy.2
  exact (congrArg (fun f ↦ (X.stalkValuation y).toValuativeRel.vle f 1)
    (TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) y hy s)).mpr hy'

/-- **Integral germs are exactly the sub-unit germs**: on a locally
affinoid pre-adic space, `𝒪⁺_{X,x} = {f ∈ 𝒪_{X,x} : v_x(f) ≤ 1}`. -/
theorem plusStalk_eq (hX : isLocallyAffinoid X) (x : X) :
    X.plusStalk x = (X.stalkValuation x).valuation.integer := by
  ext f
  rw [mem_plusStalk_iff_vle_one hX, Valuation.mem_integer_iff,
    ← ValuationSpectrum.valuation_le_iff, map_one]

/-- On a locally affinoid pre-adic space, the maximal ideal `𝔪_x` of `𝒪_{X,x}` lies in `𝒪⁺_{X,x}`:
it is the support of `v_x`. -/
theorem mem_plusStalk_of_mem_maximalIdeal (hX : isLocallyAffinoid X)
    {f : X.toRingPresheafedSpace.presheaf.stalk x} (hf : f ∈ IsLocalRing.maximalIdeal _) :
    f ∈ X.plusStalk x := by
  rw [← supp_stalkValuation, ValuationSpectrum.mem_supp_iff] at hf
  exact (mem_plusStalk_iff_vle_one hX).mpr
    ((X.stalkValuation x).toValuativeRel.vle_trans hf
      ((X.stalkValuation x).toValuativeRel.zero_vle 1))

/-! ### The residue map -/

variable (X x) in
/-- **The residue map `𝒪⁺_{X,x} → k(x)⁺`**: reduction modulo `𝔪_x` carries integral germs into the
valuation ring `k(x)⁺` of the valuation of the residue field `k(x)`. -/
noncomputable def plusStalkResidue :
    X.plusStalk x →+* (X.valuation x).valuation.valuationSubring :=
  ((IsLocalRing.residue _).comp (X.plusStalk x).subtype).codRestrict _ fun f ↦
    (X.residue_mem_valuationSubring_iff x f.val).mpr (vle_one_of_mem_plusStalk f.property)

/-- The residue map sends an integral germ to its residue in `k(x)`.
Not `@[simp]`: `simp` rewrites the type of the stalk of `toRingPresheafedSpace`, so the
left-hand side is not in simp normal form. -/
theorem coe_plusStalkResidue (f : X.plusStalk x) :
    (X.plusStalkResidue x f : IsLocalRing.ResidueField _) = IsLocalRing.residue _ f.val :=
  (rfl)

/-- On a locally affinoid pre-adic space, the residue map `𝒪⁺_{X,x} → k(x)⁺` is surjective. -/
theorem plusStalkResidue_surjective (hX : isLocallyAffinoid X) :
    Function.Surjective (X.plusStalkResidue x) := by
  rintro ⟨b, hb⟩
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective b
  exact ⟨⟨f, (mem_plusStalk_iff_vle_one hX).mpr
    ((X.residue_mem_valuationSubring_iff x f).mp hb)⟩, rfl⟩

/-- The kernel of the residue map `𝒪⁺_{X,x} → k(x)⁺` is `𝔪_x`. -/
theorem ker_plusStalkResidue :
    RingHom.ker (X.plusStalkResidue x) =
      (IsLocalRing.maximalIdeal _).comap (X.plusStalk x).subtype := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_comap, ← Subtype.coe_inj, coe_plusStalkResidue]
  exact IsLocalRing.residue_eq_zero_iff _

variable (X x) in
/-- **`𝒪⁺_{X,x}/𝔪_x ≅ k(x)⁺`**: on a locally affinoid pre-adic space, the residue map identifies
the quotient of the integral stalk by the maximal ideal of `𝒪_{X,x}` with the valuation ring of
the residue field. -/
noncomputable def plusStalkQuotientMaximalIdealEquiv (hX : isLocallyAffinoid X) :
    X.plusStalk x ⧸ (IsLocalRing.maximalIdeal _).comap (X.plusStalk x).subtype ≃+*
      (X.valuation x).valuation.valuationSubring :=
  (Ideal.quotEquivOfEq ker_plusStalkResidue.symm).trans
    (RingHom.quotientKerEquivOfSurjective (plusStalkResidue_surjective hX))

/-- The isomorphism `𝒪⁺_{X,x}/𝔪_x ≅ k(x)⁺` sends the class of `f` to its residue.
Not `@[simp]`: `simp` rewrites the type of the stalk of `toRingPresheafedSpace`, so the
left-hand side is not in simp normal form. -/
theorem plusStalkQuotientMaximalIdealEquiv_mk (hX : isLocallyAffinoid X) (f : X.plusStalk x) :
    X.plusStalkQuotientMaximalIdealEquiv x hX (Ideal.Quotient.mk _ f) = X.plusStalkResidue x f :=
  (rfl)

/-! ### Reduction modulo a unit -/

/-- **`𝔪_x ⊆ ϖⁿ𝒪⁺_{X,x}`**: on a locally affinoid pre-adic space, if `ϖ ∈ 𝒪⁺_{X,x}` is a unit of
`𝒪_{X,x}`, then every element of `𝔪_x` is divisible in `𝒪⁺_{X,x}` by every power of `ϖ`, since
`𝔪_x` is an ideal of `𝒪_{X,x}` contained in `𝒪⁺_{X,x}`. -/
theorem maximalIdeal_comap_le_span_pow (hX : isLocallyAffinoid X) {ϖ : X.plusStalk x}
    (hϖ : IsUnit ϖ.val) (n : ℕ) :
    (IsLocalRing.maximalIdeal _).comap (X.plusStalk x).subtype ≤ Ideal.span {ϖ ^ n} := by
  intro f hf
  have hq : f.val * hϖ.unit⁻¹.val ^ n ∈ IsLocalRing.maximalIdeal _ :=
    Ideal.mul_mem_right _ _ hf
  refine Ideal.mem_span_singleton'.mpr ⟨⟨_, mem_plusStalk_of_mem_maximalIdeal hX hq⟩, ?_⟩
  ext
  push_cast
  simp only [mul_assoc, ← mul_pow, hϖ.val_inv_mul, one_pow, mul_one]

/-- The ideal `ϖⁿ𝒪⁺_{X,x}` contains the kernel of the residue map, and maps onto `ϖⁿk(x)⁺`. -/
private theorem comap_span_pow_plusStalkResidue (hX : isLocallyAffinoid X) {ϖ : X.plusStalk x}
    (hϖ : IsUnit ϖ.val) (n : ℕ) :
    (Ideal.span {X.plusStalkResidue x ϖ ^ n}).comap (X.plusStalkResidue x) =
      Ideal.span {ϖ ^ n} := by
  rw [← map_pow, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_surjective _ (plusStalkResidue_surjective hX), ← RingHom.ker_eq_comap_bot,
    ker_plusStalkResidue, sup_eq_left]
  exact maximalIdeal_comap_le_span_pow hX hϖ n

variable (X x) in
/-- **`𝒪⁺_{X,x}/ϖⁿ ≅ k(x)⁺/ϖⁿ`**: on a locally affinoid pre-adic space, for `ϖ ∈ 𝒪⁺_{X,x}` a unit
of `𝒪_{X,x}` and every `n`, the residue map induces an isomorphism from `𝒪⁺_{X,x}/ϖⁿ` onto the
quotient of the valuation ring `k(x)⁺` by the image of `ϖⁿ`. -/
noncomputable def plusStalkQuotientEquiv (hX : isLocallyAffinoid X) {ϖ : X.plusStalk x}
    (hϖ : IsUnit ϖ.val) (n : ℕ) :
    X.plusStalk x ⧸ Ideal.span {ϖ ^ n} ≃+*
      (X.valuation x).valuation.valuationSubring ⧸ Ideal.span {X.plusStalkResidue x ϖ ^ n} :=
  (Ideal.quotEquivOfEq (J := RingHom.ker ((Ideal.Quotient.mk
      (Ideal.span {X.plusStalkResidue x ϖ ^ n})).comp (X.plusStalkResidue x))) <| by
      rw [← RingHom.comap_ker, Ideal.mk_ker, comap_span_pow_plusStalkResidue hX hϖ]).trans
    (RingHom.quotientKerEquivOfSurjective (f := (Ideal.Quotient.mk
      (Ideal.span {X.plusStalkResidue x ϖ ^ n})).comp (X.plusStalkResidue x))
      (Ideal.Quotient.mk_surjective.comp (plusStalkResidue_surjective hX)))

/-- The isomorphism `𝒪⁺_{X,x}/ϖⁿ ≅ k(x)⁺/ϖⁿ` sends the class of `f` to the class of its residue.
Not `@[simp]`: `simp` rewrites the type of the stalk of `toRingPresheafedSpace`, so the
left-hand side is not in simp normal form. -/
theorem plusStalkQuotientEquiv_mk (hX : isLocallyAffinoid X) {ϖ : X.plusStalk x}
    (hϖ : IsUnit ϖ.val) (n : ℕ) (f : X.plusStalk x) :
    X.plusStalkQuotientEquiv x hX hϖ n (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (X.plusStalkResidue x f) :=
  (rfl)

end PreAdicSpace

end TauCeti

end
