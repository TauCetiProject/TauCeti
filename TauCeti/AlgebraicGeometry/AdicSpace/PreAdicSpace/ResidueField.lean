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
* `TauCeti.PreAdicSpace.Hom.continuous_withValMap_residueFieldMap_id` and
  `TauCeti.PreAdicSpace.Hom.continuous_withValMap_residueFieldMap_comp`: continuity of the
  uncompleted residue-field maps for identities and composites.
* `TauCeti.PreAdicSpace.Hom.completedResidueFieldMap_id`,
  `TauCeti.PreAdicSpace.Hom.completedResidueFieldMap_comp`,
  `TauCeti.PreAdicSpace.Hom.completedValuationSubringMap_id`, and
  `TauCeti.PreAdicSpace.Hom.completedValuationSubringMap_comp`: functoriality on completed residue
  fields and valuation subrings.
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
@[simp]
theorem Hom.completedResidueFieldMap_coe {X Y : PreAdicSpace.{u}} (f : X ⟶ Y) (x : X)
    (hcont : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (a : WithVal (Y.valuation (f.base x)).valuation) :
    f.completedResidueFieldMap x hcont (a : (Y.valuation (f.base x)).valuation.Completion) =
      (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
        (f.residueFieldMap x) a : (X.valuation x).valuation.Completion) :=
  UniformSpace.Completion.mapRingHom_coe hcont a

private theorem withValMap_residueFieldMap_id (X : PreAdicSpace.{u}) (x : X) :
    WithVal.map (X.valuation ((𝟙 X : X ⟶ X).base x)).valuation
      (X.valuation x).valuation ((𝟙 X : X ⟶ X).residueFieldMap x) = RingHom.id _ :=
  (congrArg (WithVal.map _ _) (PreAdicSpace.residueFieldMap_id X x)).trans (WithVal.map_id _)

private theorem withValMap_residueFieldMap_comp {X Y Z : PreAdicSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    WithVal.map (Z.valuation ((f ≫ g).base x)).valuation (X.valuation x).valuation
      ((f ≫ g).residueFieldMap x) =
      (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
        (f.residueFieldMap x)).comp
        (WithVal.map (Z.valuation (g.base (f.base x))).valuation
          (Y.valuation (f.base x)).valuation (g.residueFieldMap (f.base x))) := by
  ext a
  refine (congrArg (fun φ ↦ WithVal.map _ _ φ a)
    (PreAdicSpace.residueFieldMap_comp f g x)).trans ?_
  -- `WithVal.ofVal_toVal` is `rfl`, so the intermediate `toVal`/`ofVal` round-trip vanishes.
  exact congrArg (fun k ↦ WithVal.toVal (X.valuation x).valuation (f.residueFieldMap x k))
    (WithVal.ofVal_toVal (Y.valuation (f.base x)).valuation _).symm

/-- The uncompleted residue-field map of the identity morphism is continuous for the valuation
topologies. -/
theorem Hom.continuous_withValMap_residueFieldMap_id (X : PreAdicSpace.{u}) (x : X) :
    Continuous (WithVal.map (X.valuation ((𝟙 X : X ⟶ X).base x)).valuation
      (X.valuation x).valuation ((𝟙 X : X ⟶ X).residueFieldMap x)) := by
  rw [withValMap_residueFieldMap_id]
  exact continuous_id

/-- The uncompleted residue-field map of a composite is continuous for the valuation topologies
whenever those of the factors are. -/
theorem Hom.continuous_withValMap_residueFieldMap_comp {X Y Z : PreAdicSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (hf : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (hg : Continuous (WithVal.map (Z.valuation (g.base (f.base x))).valuation
      (Y.valuation (f.base x)).valuation (g.residueFieldMap (f.base x)))) :
    Continuous (WithVal.map (Z.valuation ((f ≫ g).base x)).valuation (X.valuation x).valuation
      ((f ≫ g).residueFieldMap x)) := by
  rw [withValMap_residueFieldMap_comp]
  exact hf.comp hg

private theorem mapRingHom_congr {A B : Type*} [Ring A] [Ring B]
    [UniformSpace A] [UniformSpace B] [IsUniformAddGroup A] [IsUniformAddGroup B]
    [IsTopologicalRing A] [IsTopologicalRing B]
    {φ ψ : A →+* B} (h : φ = ψ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    UniformSpace.Completion.mapRingHom φ hφ = UniformSpace.Completion.mapRingHom ψ hψ := by
  subst h
  rfl

/-- The completed residue-field map of the identity morphism is the identity. -/
@[simp]
theorem Hom.completedResidueFieldMap_id (X : PreAdicSpace.{u}) (x : X) :
    (𝟙 X : X ⟶ X).completedResidueFieldMap x (Hom.continuous_withValMap_residueFieldMap_id X x) =
      RingHom.id _ :=
  (mapRingHom_congr (withValMap_residueFieldMap_id X x) _ continuous_id).trans
    UniformSpace.Completion.mapRingHom_id

/-- The completed residue-field map of a composite is the composite of the completed residue-field
maps. -/
theorem Hom.completedResidueFieldMap_comp {X Y Z : PreAdicSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (hf : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (hg : Continuous (WithVal.map (Z.valuation (g.base (f.base x))).valuation
      (Y.valuation (f.base x)).valuation (g.residueFieldMap (f.base x)))) :
    (f ≫ g).completedResidueFieldMap x
      (Hom.continuous_withValMap_residueFieldMap_comp f g x hf hg) =
      (f.completedResidueFieldMap x hf).comp (g.completedResidueFieldMap (f.base x) hg) :=
  (mapRingHom_congr (withValMap_residueFieldMap_comp f g x) _ (hf.comp hg)).trans
    (UniformSpace.Completion.mapRingHom_comp hf hg).symm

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

/-- The completed valuation-subring map of the identity morphism is the identity. -/
@[simp]
theorem Hom.completedValuationSubringMap_id (X : PreAdicSpace.{u}) (x : X) :
    (𝟙 X : X ⟶ X).completedValuationSubringMap x
      (Hom.continuous_withValMap_residueFieldMap_id X x) = RingHom.id _ :=
  RingHom.ext fun a ↦ Subtype.ext <| by
    rw [Hom.coe_completedValuationSubringMap, Hom.completedResidueFieldMap_id]
    rfl

/-- The completed valuation-subring map of a composite is the composite of the completed
valuation-subring maps. -/
theorem Hom.completedValuationSubringMap_comp {X Y Z : PreAdicSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (hf : Continuous (WithVal.map (Y.valuation (f.base x)).valuation (X.valuation x).valuation
      (f.residueFieldMap x)))
    (hg : Continuous (WithVal.map (Z.valuation (g.base (f.base x))).valuation
      (Y.valuation (f.base x)).valuation (g.residueFieldMap (f.base x)))) :
    (f ≫ g).completedValuationSubringMap x
      (Hom.continuous_withValMap_residueFieldMap_comp f g x hf hg) =
      (f.completedValuationSubringMap x hf).comp (g.completedValuationSubringMap (f.base x) hg) :=
  RingHom.ext fun a ↦ Subtype.ext <| by
    rw [Hom.coe_completedValuationSubringMap, Hom.completedResidueFieldMap_comp f g x hf hg]
    rfl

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
  have h := (hb.map (ValuationSpectrum.continuous_residueFieldCompletionMap hzc)).map
    (ValuationSpectrum.continuous_stalkResidueFieldCompletionEquiv P S.plus hAplus hP z)
  have h' : IsTopologicallyNilpotent
      (((WithVal.toVal
          (ValuationSpectrum.presentationLimitStalkResidueValuation hAplus hP z).valuation
          (IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b)) :
          WithVal
            (ValuationSpectrum.presentationLimitStalkResidueValuation hAplus hP z).valuation) :
        (ValuationSpectrum.presentationLimitStalkResidueValuation
          hAplus hP z).valuation.Completion)) :=
    (ValuationSpectrum.stalkResidueFieldCompletionEquiv_residueFieldCompletionMap
      P S.plus hAplus hP z b) ▸ h
  exact (UniformSpace.Completion.isDenseInducing_coe.isInducing.isTopologicallyNilpotent_map_iff
    (φ := UniformSpace.Completion.coeRingHom)).mp h'

/-- Helper for `isTopologicallyNilpotent_residue_germ`: pull back a topologically nilpotent section
over `U` to an affinoid chart `g : Spa(A, A⁺) ⟶ X` landing inside `U`. -/
private theorem isTopologicallyNilpotent_residue_germ_of_chart
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [Huber.IsHuberRing A]
    (S : Huber.Pair A) (P : Huber.PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (hAplus : ∀ ⦃b⦄, b ∈ S.plus → Huber.IsPowerBounded b)
    {X : PreAdicSpace.{u}} {U : Opens X}
    (g : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP ⟶ X)
    (hf : Set.range g.base ⊆ U)
    (z : ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP)
    {a : (X.toPresheafedSpace.presheaf.obj (op U)).obj} (ha : IsTopologicallyNilpotent a) :
    IsTopologicallyNilpotent (WithVal.toVal (X.valuation (g.base z)).valuation
      (IsLocalRing.residue _
        (X.toRingPresheafedSpace.presheaf.germ U (g.base z) (hf ⟨z, rfl⟩) a))) := by
  let b : A := ValuationSpectrum.presentationLimitSectionPullback P S.plus hAplus hP g hf a
  have hb : IsTopologicallyNilpotent b :=
    ha.map (ValuationSpectrum.continuous_presentationLimitSectionPullback P S.plus hAplus hP g hf)
  have := ValuationSpectrum.isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP z
  have hnilZ := isTopologicallyNilpotent_presentationLimit_residue S P hP hAplus z hb
  have hgz : g.residueFieldMap z (IsLocalRing.residue _
      (X.toRingPresheafedSpace.presheaf.germ U (g.base z) (hf ⟨z, rfl⟩) a)) =
      IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b) := by
    rw [Hom.residueFieldMap_residue,
      ValuationSpectrum.presentationLimitGlobalGerm_presentationLimitSectionPullback
        P S.plus hAplus hP g hf a z]
    rfl
  have hgz' : WithVal.map (X.valuation (g.base z)).valuation
      ((ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP).valuation z).valuation
      (g.residueFieldMap z)
      (WithVal.toVal (X.valuation (g.base z)).valuation
        (IsLocalRing.residue _
          (X.toRingPresheafedSpace.presheaf.germ U (g.base z) (hf ⟨z, rfl⟩) a))) =
      WithVal.toVal
        ((ValuationSpectrum.presentationLimitPreAdicSpace P S.plus hAplus hP).valuation z).valuation
        (IsLocalRing.residue _ (ValuationSpectrum.presentationLimitGlobalGerm P S.plus z b)) := by
    rw [WithVal.map_apply, WithVal.ofVal_toVal, hgz]
    -- The two stalk carriers agree definitionally.
    rfl
  exact Valuation.isTopologicallyNilpotent_of_withValMap _ _ _
    (g.isEquiv_comap_residueFieldMap z) (hgz'.symm ▸ hnilZ)

/-- A topologically nilpotent section over an open neighborhood `U` of `x` in a locally affinoid
pre-adic space has topologically nilpotent image in the valued residue field at `x`. -/
theorem isTopologicallyNilpotent_residue_germ {X : PreAdicSpace.{u}} (hX : isLocallyAffinoid X)
    {U : Opens X} {x : X} (hx : x ∈ U)
    {a : (X.toPresheafedSpace.presheaf.obj (op U)).obj} (ha : IsTopologicallyNilpotent a) :
    IsTopologicallyNilpotent (WithVal.toVal (X.valuation x).valuation
      (IsLocalRing.residue _ (X.toRingPresheafedSpace.presheaf.germ U x hx a))) := by
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_affinoidOpens hX) hx
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, g, _, hgV⟩ :=
    exists_complete_openImmersion_of_mem_affinoidOpens hV
  obtain ⟨z, rfl⟩ := hgV.ge hxV
  exact isTopologicallyNilpotent_residue_germ_of_chart S P hP _ g (hgV.le.trans hVU) z ha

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
