/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyAffinoid

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Hom.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.ResidueField

/-!
# Completed residue fields of pre-adic spaces

Let `f : X ⟶ Y` be a morphism of pre-adic spaces and `x ∈ X`. Whenever the induced map
`k(f(x)) → k(x)` of residue fields is continuous for the valuation topologies, it extends to a
continuous ring homomorphism `K(f(x)) →+* K(x)` between the completed residue fields
(`TauCeti.PreAdicSpace.Hom.completedResidueFieldMap`). This map is compatible with the completed
valuations, so it restricts to a map `K(f(x))⁺ →+* K(x)⁺` between the completed valuation subrings
(`TauCeti.PreAdicSpace.Hom.completedValuationSubringMap`), which is bijective whenever the map of
completed residue fields is surjective.

On a locally affinoid pre-adic space `X`, any topologically nilpotent section over an open
neighborhood `U` of `x` maps to a topologically nilpotent element of the valued residue field at `x`
(`TauCeti.PreAdicSpace.isTopologicallyNilpotent_residue_germ`). Together with the
valuation-theoretic continuity criterion
`Valuation.isUniformInducing_withValMap_of_isTopologicallyNilpotent`, this yields continuity of
`f.residueFieldMap x` as soon as some nonzero element of `k(f(x))` maps to a topologically nilpotent
element of `k(x)`.

## Main definitions

* `TauCeti.PreAdicSpace.Hom.completedResidueFieldMap`: the induced map `K(f(x)) →+* K(x)`.
* `TauCeti.PreAdicSpace.Hom.completedValuationSubringMap`: the induced map `K(f(x))⁺ →+* K(x)⁺`.

## Main results

* `TauCeti.PreAdicSpace.Hom.completedResidueFieldMap_def`: defining equality with
  `UniformSpace.Completion.mapRingHom`.
* `TauCeti.PreAdicSpace.Hom.continuous_completedResidueFieldMap`: continuity of
  `completedResidueFieldMap`.
* `TauCeti.PreAdicSpace.Hom.completedResidueFieldMap_coe`: agreement with `f.residueFieldMap` on
  uncompleted residue fields.
* `TauCeti.PreAdicSpace.Hom.isEquiv_comap_completedResidueFieldMap`: compatibility with completed
  valuations.
* `TauCeti.PreAdicSpace.Hom.completedValuationSubringMap_bijective_of_surjective`: surjectivity on
  completed residue fields implies bijectivity on completed valuation subrings.
* `TauCeti.PreAdicSpace.isTopologicallyNilpotent_residue_germ`: topologically nilpotent sections on
  open neighborhoods remain topologically nilpotent in residue fields.
* `TauCeti.PreAdicSpace.Hom.continuous_withValMap_residueFieldMap_of_isTopologicallyNilpotent`:
  continuity of `f.residueFieldMap x` from a nonzero element mapping to a topologically nilpotent
  element.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1.
-/

public section

open CategoryTheory Opposite TopologicalSpace

namespace TauCeti.PreAdicSpace

universe u

/-! ### Completed residue field maps -/

/-- The continuous ring homomorphism `K(f(x)) →+* K(x)` between completed residue fields induced
by a morphism `f : X ⟶ Y` whose residue-field map is continuous for the valuation topologies. -/
noncomputable def Hom.completedResidueFieldMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x))) :
    (Y.valuation (f.base x)).valuation.Completion →+* (X.valuation x).valuation.Completion :=
  UniformSpace.Completion.mapRingHom _ hcont

/-- `completedResidueFieldMap` is the completion extension of `f.residueFieldMap`. -/
theorem Hom.completedResidueFieldMap_def {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x))) :
    f.completedResidueFieldMap x hcont = UniformSpace.Completion.mapRingHom _ hcont :=
  (rfl)

/-- `completedResidueFieldMap` is continuous for the completed valuation topologies. -/
theorem Hom.continuous_completedResidueFieldMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x))) :
    Continuous (f.completedResidueFieldMap x hcont) := by
  rw [Hom.completedResidueFieldMap_def, UniformSpace.Completion.coe_mapRingHom]
  exact UniformSpace.Completion.continuous_map

/-- On the uncompleted residue field, `completedResidueFieldMap` agrees with `f.residueFieldMap`. -/
theorem Hom.completedResidueFieldMap_coe {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (a : WithVal (Y.valuation (f.base x)).valuation) :
    f.completedResidueFieldMap x hcont (a : (Y.valuation (f.base x)).valuation.Completion) =
      (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
        (f.residueFieldMap x) a : (X.valuation x).valuation.Completion) :=
  UniformSpace.Completion.mapRingHom_coe hcont a

/-- `completedResidueFieldMap` is compatible with the completed valuations. -/
theorem Hom.isEquiv_comap_completedResidueFieldMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x))) :
    ((Valued.v : Valuation (X.valuation x).valuation.Completion _).comap
      (f.completedResidueFieldMap x hcont)).IsEquiv
      (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _) :=
  (f.isEquiv_comap_residueFieldMap x).isEquiv_comap_completionMapRingHom hcont

/-- The ring homomorphism `K(f(x))⁺ →+* K(x)⁺` between completed residue valuation subrings
induced by `f : X ⟶ Y`. -/
noncomputable def Hom.completedValuationSubringMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x))) :
    (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _).valuationSubring →+*
      (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring :=
  (f.completedResidueFieldMap x hcont).restrict
    (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _).valuationSubring
    (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring
    fun _ ha ↦ (Valuation.mem_valuationSubring_iff _ _).mpr <|
      (f.isEquiv_comap_completedResidueFieldMap x hcont).le_one_iff_le_one.mpr
        ((Valuation.mem_valuationSubring_iff _ _).mp ha)

/-- On underlying elements, `completedValuationSubringMap` is `completedResidueFieldMap`. -/
@[simp]
theorem Hom.coe_completedValuationSubringMap {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (a : (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _).valuationSubring) :
    ((f.completedValuationSubringMap x hcont a :
        (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring) :
      (X.valuation x).valuation.Completion) =
      f.completedResidueFieldMap x hcont (a : (Y.valuation (f.base x)).valuation.Completion) :=
  (rfl)

/-- If the induced map `K(f(x)) →+* K(x)` of completed residue fields is surjective, then it is an
isomorphism carrying `K(f(x))⁺` bijectively onto `K(x)⁺`: compatibility with the valuations forces
the preimage of any integral element to be integral. -/
theorem Hom.completedValuationSubringMap_bijective_of_surjective {X Y : PreAdicSpace.{u}}
    (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (hsurj : Function.Surjective (f.completedResidueFieldMap x hcont)) :
    Function.Bijective (f.completedValuationSubringMap x hcont) := by
  let e := RingEquiv.ofBijective (f.completedResidueFieldMap x hcont)
    ⟨(f.completedResidueFieldMap x hcont).injective, hsurj⟩
  exact (e.restrict
    (Valued.v : Valuation (Y.valuation (f.base x)).valuation.Completion _).valuationSubring
    (Valued.v : Valuation (X.valuation x).valuation.Completion _).valuationSubring
    fun _ ↦ by
      rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff]
      exact (f.isEquiv_comap_completedResidueFieldMap x hcont).le_one_iff_le_one.symm).bijective

/-! ### Topological nilpotence and continuity of residue-field maps -/

/-- Open immersions reflect topological nilpotence in the valued residue fields. -/
private theorem isTopologicallyNilpotent_of_isOpenImmersion_residue
    {U X : PreAdicSpace.{u}} (g : U ⟶ X) [IsOpenImmersion g] (z : U)
    {k : IsLocalRing.ResidueField (X.toRingPresheafedSpace.presheaf.stalk (g.base z))}
    (hk : IsTopologicallyNilpotent (WithVal.toVal (U.valuation z).valuation
      (g.residueFieldMap z k))) :
    IsTopologicallyNilpotent (WithVal.toVal (X.valuation (g.base z)).valuation k) := by
  have hsurjG : Function.Surjective (g.residueFieldMap z) := by
    have : IsIso (g.stalkMap z) := IsOpenImmersion.isIso_stalkMap g z
    rw [Hom.residueFieldMap_def]
    exact (IsLocalRing.ResidueField.mapEquiv
      (asIso (g.stalkMap z)).commRingCatIsoToRingEquiv).surjective
  have hindG : IsUniformInducing (WithVal.map (X.valuation (g.base z)).valuation
      (U.valuation z).valuation (g.residueFieldMap z)) :=
    Valuation.isUniformInducing_withValMap _ _ _ (g.isEquiv_comap_residueFieldMap z) fun r hr ↦ by
      obtain ⟨s, rfl⟩ := hsurjG r
      exact ⟨s, fun hs ↦ hr (by rw [hs, map_zero]), le_rfl⟩
  exact hindG.isInducing.isTopologicallyNilpotent_map_iff.mp hk

/-- In an affinoid pre-adic space `Spa(A, A⁺)`, a topologically nilpotent element of `A` maps to a
topologically nilpotent element of the valued residue field at every point. -/
private theorem isTopologicallyNilpotent_presentationLimit_residue
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [Huber.IsHuberRing A]
    (S : Huber.Pair A) (P : Huber.PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (hAplus : ∀ ⦃b⦄, b ∈ S.plus → Huber.IsPowerBounded b)
    (z : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP)
    {b : A} (hb : IsTopologicallyNilpotent b) :
    IsTopologicallyNilpotent (WithVal.toVal
      ((ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP).valuation z).valuation
      (IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b))) := by
  have := ValuationSpectrum.isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP z
  have hzc : (z : ValuationSpectrum.spa S.plus).val.IsContinuous :=
    ((ValuationSpectrum.mem_spa_iff _ _).mp z.property).1
  let φ₃ := WithVal.map (ValuationSpectrum.residueFieldValuation z.val)
    (ValuationSpectrum.presentationLimitStalkResidueValuation hAplus hP z).valuation
    (ValuationSpectrum.residueFieldToStalkResidueField P S.plus hAplus hP z)
  have hφ₃ : Continuous φ₃ :=
    (Valuation.isUniformInducing_withValMap _ _ _
      (ValuationSpectrum.isEquiv_comap_residueFieldToStalkResidueField P S.plus hAplus hP z)
      (Valuation.exists_ne_zero_le_of_dense _ _ fun r hr ↦
        ValuationSpectrum.exists_valuation_residueFieldToStalkResidueField_sub_lt
          P S.plus hAplus hP z r r hr)).uniformContinuous.continuous
  have h := (hb.map (ValuationSpectrum.continuous_algebraMap_residueFieldValuation hzc)).map hφ₃
  have hEq : φ₃ (algebraMap A _ b) = WithVal.toVal _
      (IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b)) := by
    simp only [φ₃, WithVal.map_apply, WithVal.algebraMap_right_apply]
    exact congrArg (WithVal.toVal _)
      (ValuationSpectrum.residueFieldToStalkResidueField_algebraMap P S.plus hAplus hP z b)
  rwa [hEq] at h

/-- Helper for `isTopologicallyNilpotent_residue_germ`: pull back a topologically nilpotent section
over `U` to an affinoid open chart `g : Spa(A, A⁺) ⟶ X` landing inside `U`. -/
private theorem isTopologicallyNilpotent_residue_germ_of_chart
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [Huber.IsHuberRing A]
    (S : Huber.Pair A) (P : Huber.PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (hAplus : ∀ ⦃b⦄, b ∈ S.plus → Huber.IsPowerBounded b)
    {X : PreAdicSpace.{u}} {U : Opens X}
    (g : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP ⟶ X)
    [IsOpenImmersion g] (hU : ⊤ ≤ (Opens.map g.base).obj U)
    (z : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP)
    {a : (X.toPresheafedSpace.presheaf.obj (op U)).obj} (ha : IsTopologicallyNilpotent a) :
    IsTopologicallyNilpotent (WithVal.toVal (X.valuation (g.base z)).valuation
      (IsLocalRing.residue _
        (X.toRingPresheafedSpace.presheaf.germ U (g.base z) (hU (Opens.mem_top z)) a))) := by
  let Y' := ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP
  let φTop : X.toPresheafedSpace.presheaf.obj (op U) ⟶ Y'.toPresheafedSpace.presheaf.obj (op ⊤) :=
    g.toHom.c.app (op U) ≫ Y'.toPresheafedSpace.presheaf.map (homOfLE hU).op
  let t : (Y'.toPresheafedSpace.presheaf.obj (op ⊤)).obj :=
    (TopCommRingCat.isCompleteSeparated.ι.map φTop).val a
  let b : A := (ValuationSpectrum.presentationLimitPreAdicSpaceTopIso P S.plus hAplus hP).hom.val t
  have hb : IsTopologicallyNilpotent b :=
    (ha.map (TopCommRingCat.isCompleteSeparated.ι.map φTop).property).map
      (ValuationSpectrum.presentationLimitPreAdicSpaceTopIso P S.plus hAplus hP).hom.property
  have ht : t = Y'.toRingPresheafedSpace.presheaf.map (homOfLE hU).op
      ((toRingPresheafedSpaceHom g.toHom).c.app (op U) a) := by
    have hmap : (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
        φTop = (toRingPresheafedSpaceHom g.toHom).c.app (op U) ≫
        Y'.toRingPresheafedSpace.presheaf.map (homOfLE hU).op := by
      simp only [φTop, Functor.map_comp, toRingPresheafedSpaceHom, Functor.mapPresheaf_map_c,
        Functor.mapPresheaf_obj_presheaf, Functor.comp_map]
      rfl
    -- `(forget₂ TopCommRingCat CommRingCat).map` preserves the underlying ring homomorphism `.val`.
    exact (show (TopCommRingCat.isCompleteSeparated.ι.map φTop).val a =
      ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map φTop) a
      from rfl).trans (ConcreteCategory.congr_hom hmap a)
  have := ValuationSpectrum.isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP z
  have hnilZ := isTopologicallyNilpotent_presentationLimit_residue S P hP hAplus z hb
  have hgz : g.residueFieldMap z (IsLocalRing.residue _
      (X.toRingPresheafedSpace.presheaf.germ U (g.base z) (hU (Opens.mem_top z)) a)) =
      IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b) := by
    rw [Hom.residueFieldMap_residue]
    have h1 := RingHom.congr_fun
      (ValuationSpectrum.presentationLimitAppTop_comp_germ P S.plus hAplus hP (𝟙 Y') z) b
    rw [ValuationSpectrum.presentationLimitAppTop_id, PreAdicSpace.stalkMap_id] at h1
    have h2 : (ValuationSpectrum.presentationLimitPreAdicSpaceTopIso P S.plus hAplus hP).inv b =
        t :=
      ValuationSpectrum.presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply P S.plus hAplus hP t
    have hres := TopCat.Presheaf.germ_res_apply Y'.toRingPresheafedSpace.presheaf
      (homOfLE hU) z (Opens.mem_top z) ((toRingPresheafedSpaceHom g.toHom).c.app (op U) a)
    exact congrArg (IsLocalRing.residue _)
      ((Hom.stalkMap_germ_apply g U z (hU (Opens.mem_top z)) a).trans
        (hres.symm.trans ((congrArg _ (ht.symm.trans h2.symm)).trans h1)))
  exact isTopologicallyNilpotent_of_isOpenImmersion_residue g z
    (k := IsLocalRing.residue _
      (X.toRingPresheafedSpace.presheaf.germ U (g.base z) (hU (Opens.mem_top z)) a))
    (hgz.symm ▸ hnilZ)

/-- A topologically nilpotent section over an open neighborhood `U` of `x` in a locally affinoid
pre-adic space has topologically nilpotent image in the valued residue field at `x`. -/
theorem isTopologicallyNilpotent_residue_germ {X : PreAdicSpace.{u}} (hX : isLocallyAffinoid X)
    {U : Opens X} {x : X} (hx : x ∈ U)
    {a : (X.toPresheafedSpace.presheaf.obj (op U)).obj} (ha : IsTopologicallyNilpotent a) :
    IsTopologicallyNilpotent (WithVal.toVal (X.valuation x).valuation
      (IsLocalRing.residue _ (X.toRingPresheafedSpace.presheaf.germ U x hx a))) := by
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_affinoidOpens hX) hx
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, ⟨e⟩⟩ :=
    (isAffinoid_iff_exists_complete _).mp ((mem_propOpens_iff isAffinoid).mp hV)
  have hAplus : ∀ ⦃b⦄, b ∈ S.plus → Huber.IsPowerBounded b :=
    fun _ hb ↦ S.isRingOfIntegralElements.isPowerBounded_of_mem hb
  let g : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP ⟶ X :=
    e.inv ≫ X.ofRestrict V.isOpenEmbedding
  let z : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP :=
    e.hom.base ⟨x, hxV⟩
  have hz : g.base z = x := by
    have he : e.inv.base (e.hom.base ⟨x, hxV⟩) = ⟨x, hxV⟩ :=
      ConcreteCategory.congr_hom (congrArg (fun k ↦ k.base) e.hom_inv_id) ⟨x, hxV⟩
    rw [comp_base_apply, he, ofRestrict_base]
    rfl
  have hU : ⊤ ≤ (Opens.map g.base).obj U := fun w _ ↦
    hVU (by rw [comp_base_apply, ofRestrict_base]; exact (e.inv.base w).property)
  have hres := isTopologicallyNilpotent_residue_germ_of_chart S P hP hAplus g hU z ha
  have hgoal : ∀ (y : X) (hy : y ∈ U), g.base z = y →
      IsTopologicallyNilpotent (WithVal.toVal (X.valuation y).valuation
        (IsLocalRing.residue _ (X.toRingPresheafedSpace.presheaf.germ U y hy a))) := by
    rintro _ _ rfl
    exact hres
  exact hgoal x hx hz

/-- **Continuity of a residue-field map from a topologically nilpotent element.** If a nonzero
element `ϖ` of `k(f(x))` maps to a topologically nilpotent element of `k(x)`, then
`f.residueFieldMap x` is continuous for the valuation topologies. -/
theorem Hom.continuous_withValMap_residueFieldMap_of_isTopologicallyNilpotent
    {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    {ϖ : IsLocalRing.ResidueField (Y.toRingPresheafedSpace.presheaf.stalk (f.base x))}
    (hϖ : ϖ ≠ 0)
    (hnil : IsTopologicallyNilpotent (WithVal.toVal (X.valuation x).valuation
      (f.residueFieldMap x ϖ))) :
    Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)) :=
  (Valuation.isUniformInducing_withValMap_of_isTopologicallyNilpotent _ _ _
    (f.isEquiv_comap_residueFieldMap x) hϖ hnil).uniformContinuous.continuous

end TauCeti.PreAdicSpace
