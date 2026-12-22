/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
public import TauCeti.NumberTheory.ClassFieldTheory.Local.CohomologicalDimension
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.GaloisModule
import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The third cohomology of the units of a number field

For a number field `K` with absolute Galois group `G_K`, this file proves

```text
H³(G_K, (Kˢ)ˣ) = 0
```

on Mathlib's continuous cohomology of `TauCeti.ClassFieldTheory.unitsRep K`
(`NumberField.subsingleton_h3_unitsRep`). It follows that `H²(G_K, B) → H²(G_K, C)` is surjective
for every short exact sequence `0 → (Kˢ)ˣ → B → C → 0` of discrete `G_K`-modules.

The proof uses the exact sequence `0 → Lˣ → I_L → C_L → 0` of the ideles and the idele classes.

* On every finite layer `L/F`, `H³(Gal(L/F), I_L) = 0`
  (`NormalLayer.subsingleton_H3_ideleFormation`). This cohomology is detected place by place, and
  by Shapiro's lemma the component at a place is `H³(Gal(L_w/F_v), L_wˣ)`. It vanishes because the
  units formation of `F_v` is a class formation, at the finite and at the infinite places.
* Hence the obstruction `H²(Gal(L/F), C_L) → H³(Gal(L/F), Lˣ)` is surjective
  (`surjective_classToMultiplicativeH3`).
* Every class of `H²(Gal(L/F), C_L)` lifts to the ideles after inflation to a larger layer. So every
  class of `H³(Gal(L/F), Lˣ)` becomes zero in a larger layer
  (`exists_refinement_forall_cohomologyInfl_H3_eq_zero`), and
  `H²(G_K, I_{Kˢ}) → H²(G_K, C_{Kˢ})` is surjective (`surjective_explicitCoeff2_ideleClassMk`).

The larger layer is necessary: the group `H³(Gal(L/F), Lˣ)` of a finite layer can be nonzero. For
`F = ℚ` and `L = ℚ(√13, √17)`, every local degree is `1` or `2`, so the classes that lift to the
ideles have index two in `H²(Gal(L/F), C_L) ≅ ℤ/4`, and `H³(Gal(L/F), Lˣ)` has order two.

## Main results

* `NumberField.subsingleton_h3_unitsRep`: `H³(G_K, (Kˢ)ˣ) = 0` for a number field `K`.
* `TauCeti.ClassFieldTheory.exists_refinement_forall_cohomologyInfl_H3_eq_zero`: the third
  cohomology of the units of a finite layer dies in a larger layer.
* `TauCeti.ClassFieldTheory.surjective_classToMultiplicativeH3`: every class of
  `H³(Gal(L/F), Lˣ)` is the obstruction of a class of `H²(Gal(L/F), C_L)`.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_idelesRep`:
  `H³(Gal(L/K), I_L) = 0` for a finite Galois extension `L/K` of number fields.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, Chapter I, §4, Corollary 4.18 (the statement; its
  proof there uses Poitou–Tate duality).
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
-/

public section

noncomputable section

open CategoryTheory Limits IsDedekindDomain IntermediateField NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped AdicCompletionExtension

/-! ### Galois extensions of a field whose units formation is a class formation -/

/-- **`H³(Gal(E/k), Eˣ) = 0`** for a finite Galois extension `E/k` of a field `k` whose units
formation is a class formation. -/
theorem TauCeti.ClassFieldTheory.ClassFormation.subsingleton_groupCohomology_three_units
    {k : Type} [Field k] (cf : ClassFormation (unitsFormation k)) (E : Type) [Field E]
    [Algebra k E] [FiniteDimensional k E] [IsGalois k E] :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits k E) 3) :=
  have := cf.subsingleton_H3 (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup k E))
  (layerCohomologyEquiv (IsSepClosed.lift : E →ₐ[k] SeparableClosure k)
    3).symm.injective.subsingleton

/-! ### The ideles of a finite Galois extension -/

section Semilocal

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- The third Tate cohomology of the semi-local units at a finite place vanishes, for any finite
Galois extension of number fields. -/
theorem IsDedekindDomain.HeightOneSpectrum.isZero_tateCohomology_three_semilocalUnitsRep
    (v : HeightOneSpectrum (𝓞 K)) :
    IsZero (tateCohomology (semilocalUnitsRep L v) (3 : ℕ)) := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  have := HeightOneSpectrum.isGalois_adicCompletion (w.under (𝓞 K)) w
  have := (localClassFormation
    ((w.under (𝓞 K)).adicCompletion K)).subsingleton_groupCohomology_three_units
      (w.adicCompletion L)
  have h := ModuleCat.isZero_of_subsingleton (groupCohomology
    (Rep.ofAlgebraAutOnUnits ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L)) 3)
  exact h.of_iso <|
    HeightOneSpectrum.semilocalUnitsTateCohomologyIsoPos _ w 3 ≪≫
      (_root_.TateCohomology.isoGroupCohomology 3).app _

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver in
/-- The third Tate cohomology of the semi-local units at an infinite place vanishes, including at
real places that become complex in the extension. -/
theorem NumberField.InfinitePlace.isZero_tateCohomology_three_infiniteSemilocalUnitsRep
    (v : InfinitePlace K) :
    IsZero (tateCohomology (GlobalNumberFields.infiniteSemilocalUnitsRep L v) (3 : ℕ)) := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  have := InfinitePlace.isGalois_completion (w.comap (algebraMap K L)) w
  have := (infiniteClassFormation
    (w.comap (algebraMap K L))).subsingleton_groupCohomology_three_units w.Completion
  have h := ModuleCat.isZero_of_subsingleton (groupCohomology
    (Rep.ofAlgebraAutOnUnits (w.comap (algebraMap K L)).Completion w.Completion) 3)
  exact h.of_iso <|
    InfinitePlace.infiniteSemilocalUnitsTateCohomologyIsoPos _ w 3 ≪≫
      (_root_.TateCohomology.isoGroupCohomology 3).app _

end Semilocal

namespace TauCeti.ClassFieldTheory

/-- **`H³(Gal(L/K), I_L) = 0`** for a finite Galois extension `L/K` of number fields: a class is
detected at the places of `K`, where the semi-local components vanish by local class field
theory. -/
theorem subsingleton_groupCohomology_three_idelesRep (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Subsingleton (groupCohomology (idelesRep K L) 3) := by
  have : Subsingleton (tateCohomology (idelesRep K L) (3 : ℕ)) :=
    subsingleton_of_forall_eq 0 fun x ↦ eq_zero_of_forall_map_semilocal_eq_zero L 3
      (fun v ↦ (ModuleCat.subsingleton_of_isZero
        (v.isZero_tateCohomology_three_semilocalUnitsRep (L := L))).elim _ _)
      (fun v ↦ (ModuleCat.subsingleton_of_isZero
        (v.isZero_tateCohomology_three_infiniteSemilocalUnitsRep (L := L))).elim _ _)
  exact ((_root_.TateCohomology.isoGroupCohomology 3).app
    (idelesRep K L)).toLinearEquiv.symm.injective.subsingleton

variable (K : Type) [Field K] [NumberField K]

/-! ### The finite layers -/

variable {K} in
/-- **The third cohomology of every layer of the idele formation vanishes**: with `F` and `L` the
fixed fields of the ground and the top subgroup, it is `H³(Gal(L/F), I_L)`. -/
theorem NormalLayer.subsingleton_H3_ideleFormation (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Subsingleton (Lay.H (ideleFormation K) 3) := by
  have hle : fixedField Lay.ground.toSubgroup ≤ fixedField Lay.top.toSubgroup :=
    fixedField_le (OpenSubgroup.toSubgroup_le.2 Lay.top_le_ground)
  have : NumberField (fixedField Lay.ground.toSubgroup) := .of_module_finite K _
  have : NumberField (fixedField Lay.top.toSubgroup) := .of_module_finite K _
  let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (fixedField Lay.ground.toSubgroup) (fixedField Lay.top.toSubgroup)
      (SeparableClosure K) := .of_algebraMap_eq fun _ ↦ rfl
  have := Lay.isGalois_of_fixedField rfl rfl
  have := subsingleton_groupCohomology_three_idelesRep (fixedField Lay.ground.toSubgroup)
    (fixedField Lay.top.toSubgroup)
  exact (Lay.ideleCohomologyEquiv rfl
    (Lay.coe_galEquivOfFixedField_mk_apply rfl rfl) 3).injective.subsingleton

/-- **Every class of `H³(Gal(L/F), Lˣ)` is an obstruction**: the connecting homomorphism
`H²(Gal(L/F), C_L) → H³(Gal(L/F), Lˣ)` is surjective, because `H³(Gal(L/F), I_L) = 0`. -/
theorem surjective_classToMultiplicativeH3 (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    Function.Surjective (classToMultiplicativeH3 K Lay) := by
  have := Lay.subsingleton_H3_ideleFormation
  rw [classToMultiplicativeH3_def]
  intro x
  exact (ShortComplex.moduleCat_exact_iff _).1
    (groupCohomology.mapShortComplex₁_exact (ideleShortComplex_shortExact K Lay)
      (i := 2) (j := 3) rfl) x (this.elim _ _)

variable {K} in
/-- **The third cohomology of the units of a finite layer dies in a larger layer**: some refinement
`L'/F` of every layer `L/F` is such that every class of `H³(Gal(L/F), Lˣ)` has inflation zero in
`H³(Gal(L'/F), L'ˣ)`. -/
theorem exists_refinement_forall_cohomologyInfl_H3_eq_zero
    (Lay : NormalLayer (AbsoluteGaloisGroup K)) :
    ∃ (Lay' : NormalLayer (AbsoluteGaloisGroup K)) (T : LayerRefinement Lay Lay'),
      ∀ x : Lay.H (unitsFormation K) 3, T.cohomologyInfl (unitsFormation K) 3 x = 0 := by
  obtain ⟨Lay', T, hT⟩ := exists_refinement_mem_range_ideleToClassH2 Lay
  refine ⟨Lay', T, fun x ↦ ?_⟩
  obtain ⟨c, rfl⟩ := surjective_classToMultiplicativeH3 K Lay x
  have hc := hT c
  rw [range_ideleToClassH2, AddMonoidHom.mem_ker, classToMultiplicativeH3_cohomologyInfl] at hc
  exact hc

/-! ### The absolute Galois group -/

/-- **Every class of `H²(G_K, C_{Kˢ})` lifts to the ideles**: it is inflated from a finite layer,
and there it lifts to the ideles after a refinement. -/
theorem surjective_explicitCoeff2_ideleClassMk :
    Function.Surjective (explicitCoeff2 (AbsoluteGaloisGroup K) (IdeleCoeff K) (ideleClassMk K)
      continuous_of_discreteTopology) := by
  intro c
  obtain ⟨L₁, T₁, y, hy⟩ :=
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K K)).exists_explicitInfl2_eq
      (ideleClassCoeffEquivGlobalFormation K) (ideleClassCoeffEquivGlobalFormation_smul K)
      (explicitRes2 _ _ _ c)
  obtain ⟨L₂, T₂, hT⟩ := exists_refinement_mem_range_ideleToClassH2 L₁
  obtain ⟨z, hz⟩ := hT y
  -- the ground subgroup of the layer `L₂` is `G_K`
  have hg : L₂.ground = ⊤ := by
    rw [← T₂.same_ground, ← T₁.same_ground, NormalLayer.ground_ofOpenNormal]
  let j : AbsoluteGaloisGroup K →ₜ* L₂.ground.toSubgroup :=
    ⟨⟨⟨fun g ↦ ⟨g, hg.symm ▸ OpenSubgroup.mem_top g⟩, rfl⟩, fun _ _ ↦ rfl⟩,
      continuous_id.subtype_mk _⟩
  -- the restriction of `c` to that subgroup is the image of the inflation of `z`
  have h := L₂.explicitInfl2_map_repMap (ideleCoeffEquivIdeleFormation K)
    (ideleCoeffEquivIdeleFormation_smul K) (ideleClassCoeffEquivGlobalFormation K)
    (ideleClassCoeffEquivGlobalFormation_smul K) (ideleClassHom K) (ideleClassMk K)
    (ideleClassHom_hom_apply K) z
  rw [← ideleToClassH2_apply, hz, NormalLayer.explicitInfl2_cohomologyInfl, hy] at h
  refine ⟨explicitMap2 _ _ _ _ j (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
    (L₂.explicitInfl2 (ideleCoeffEquivIdeleFormation K) (ideleCoeffEquivIdeleFormation_smul K) z),
    ?_⟩
  generalize L₂.explicitInfl2 (ideleCoeffEquivIdeleFormation K)
    (ideleCoeffEquivIdeleFormation_smul K) z = w at h ⊢
  -- pulling back along `G_K → L₂.ground` commutes with the coefficient map and undoes the
  -- restriction; both are read on cocycles
  trans explicitMap2 _ _ _ _ j (AddMonoidHom.id _) continuous_id (fun _ _ ↦ rfl)
    (explicitMap2 L₂.ground.toSubgroup (IdeleCoeff K) L₂.ground.toSubgroup (IdeleClassCoeff K)
      (ContinuousMonoidHom.id _) (ideleClassMk K : IdeleCoeff K →+ IdeleClassCoeff K)
      continuous_of_discreteTopology (fun _ _ ↦ by simp [Subgroup.smul_def]) w)
  · induction w using QuotientAddGroup.induction_on with
    | _ a =>
      rw [explicitMap2_mk, explicitCoeff2_mk, explicitMap2_mk, explicitMap2_mk]
      refine congrArg _ (Subtype.ext (funext fun ⟨g, g'⟩ ↦ ?_))
      simp only [cocyclesMap2_apply]
      exact (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g g').trans <|
        congrArg (ideleClassMk K : IdeleCoeff K →+ IdeleClassCoeff K)
          (cocyclesMap2_apply _ _ _ _ j _ _ _ a g g')
  · rw [← h]
    induction c using QuotientAddGroup.induction_on with
    | _ a =>
      refine (congrArg _ (congrArg _ ((congrArg _ (explicitRes2_mk _ _ _ a)).trans
        (explicitMap2_mk _ _ _ _ _ _ _ _ _)))).trans ?_
      refine (congrArg _ (explicitMap2_mk _ _ _ _ _ _ _ _ _)).trans ?_
      refine (explicitMap2_mk _ _ _ _ _ _ _ _ _).trans
        (congrArg _ (Subtype.ext (funext fun ⟨g, g'⟩ ↦ ?_)))
      exact (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g g').trans <|
        (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ _ _).trans <|
          (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ _ _).trans <|
            cocyclesMap2_apply _ _ _ _ _ _ _ _ a _ _

/-- **`H³(G_K, I_{Kˢ}) = 0`** for the ideles of the separable closure of a number field `K`. -/
theorem subsingleton_h3_ideleCoeff :
    Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (IdeleCoeff K))) :=
  ((ideleFormation K).subsingleton_continuousCohomology_ofDiscreteModule_iff
    (ideleCoeffEquivIdeleFormation K) (ideleCoeffEquivIdeleFormation_smul K) 3).2 <|
      (ideleFormation K).subsingleton_continuousCohomology_of_forall_ofOpenNormal 3 fun V ↦
        (NormalLayer.ofOpenNormal V).subsingleton_H3_ideleFormation

/-- **`H³(G_K, (Kˢ)ˣ) = 0`** for a number field `K`. In the long exact sequence of
`0 → (Kˢ)ˣ → I_{Kˢ} → C_{Kˢ} → 0`, the map `H²(G_K, I_{Kˢ}) → H²(G_K, C_{Kˢ})` is surjective and
`H³(G_K, I_{Kˢ})` vanishes. -/
theorem _root_.NumberField.subsingleton_h3_unitsRep :
    Subsingleton (continuousCohomology 3 (unitsRep K)) := by
  have hI : Subsingleton (continuousCohomology (2 + 1)
    (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (IdeleCoeff K))) := subsingleton_h3_ideleCoeff K
  have hU : Subsingleton (continuousCohomology (2 + 1)
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K))) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨c, rfl⟩ := ((ideleShortExact K).longExact_exact₁ 2 x).1 (hI.elim _ _)
    obtain ⟨c, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).surjective c
    obtain ⟨z, rfl⟩ := surjective_explicitCoeff2_ideleClassMk K c
    refine ((ideleShortExact K).longExact_exact₃ 2 _).2
      ⟨explicitH2AddEquivContinuousCohomology _ _ z, ?_⟩
    simp only [ideleShortExact_proj]
    exact explicitH2AddEquivContinuousCohomology_coeffMap _ _ _ (ideleClassMk K) z
  have := ((unitsFormation K).subsingleton_continuousCohomology_ofDiscreteModule_iff
    (unitsCoeffEquivUnitsFormation K) (unitsCoeffEquivUnitsFormation_smul K) 3).1 hU
  exact subsingleton_continuousCohomology_unitsRep K 3

end TauCeti.ClassFieldTheory
