/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.ClassField
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ContinuousCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.DegreeThree
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.GaloisModule

/-!
# The third cohomology of the units of a number field

For a number field `K` with absolute Galois group `G_K`, this file proves

```text
H³(G_K, (Kˢ)ˣ) = 0
```

on Mathlib's continuous cohomology of `TauCeti.ClassFieldTheory.unitsRep K`
(`TauCeti.ClassFieldTheory.subsingleton_h3_unitsRep_of_numberField`). It follows that
`H²(G_K, B) → H²(G_K, C)` is surjective for every short exact
sequence `0 → (Kˢ)ˣ → B → C → 0` of discrete `G_K`-modules.

The proof uses the exact sequence `0 → Lˣ → I_L → C_L → 0` of the ideles and the idele classes.

* On every finite layer `L/F`, `H³(Gal(L/F), I_L) = 0`
  (`NormalLayer.subsingleton_H3_ideleFormation`). This is the layer form of
  `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_idelesRep`.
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

* `TauCeti.ClassFieldTheory.subsingleton_h3_unitsRep_of_numberField`: `H³(G_K, (Kˢ)ˣ) = 0` for a
  number field `K`.
* `TauCeti.ClassFieldTheory.exists_refinement_forall_cohomologyInfl_H3_eq_zero`: the third
  cohomology of the units of a finite layer dies in a larger layer.
* `TauCeti.ClassFieldTheory.surjective_classToMultiplicativeH3`: every class of
  `H³(Gal(L/F), Lˣ)` is the obstruction of a class of `H²(Gal(L/F), C_L)`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, Chapter I, §4, Corollary 4.18 (the statement; its
  proof there uses Poitou–Tate duality).
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
-/

public section

noncomputable section

open CategoryTheory IntermediateField NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
namespace TauCeti.ClassFieldTheory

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
  -- pulling back along `G_K → L₂.ground` commutes with the coefficient map and undoes the
  -- restriction
  let pull (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M] :=
    explicitMap2 L₂.ground.toSubgroup M (AbsoluteGaloisGroup K) M j (AddMonoidHom.id M)
      continuous_id (fun _ _ ↦ rfl)
  have hcoeff : (explicitCoeff2 (AbsoluteGaloisGroup K) (IdeleCoeff K) (ideleClassMk K)
      continuous_of_discreteTopology).comp (pull (IdeleCoeff K)) =
        (pull (IdeleClassCoeff K)).comp (explicitMap2 L₂.ground.toSubgroup (IdeleCoeff K)
          L₂.ground.toSubgroup (IdeleClassCoeff K) (ContinuousMonoidHom.id _)
          (ideleClassMk K : IdeleCoeff K →+ IdeleClassCoeff K)
          continuous_of_discreteTopology (fun _ _ ↦ by simp [Subgroup.smul_def])) := by
    rw [explicitCoeff2_eq_explicitMap2]
    refine (explicitMap2_comp ..).symm.trans (Eq.trans ?_ (explicitMap2_comp ..))
    exact explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ rfl rfl
  refine ⟨pull (IdeleCoeff K) (L₂.explicitInfl2 (ideleCoeffEquivIdeleFormation K)
    (ideleCoeffEquivIdeleFormation_smul K) z), (DFunLike.congr_fun hcoeff _).trans <|
      (congrArg (pull (IdeleClassCoeff K)) h.symm).trans ?_⟩
  dsimp only [pull]
  rw [explicitRes2_eq_explicitMap2]
  iterate 3
    rw [← AddMonoidHom.comp_apply]
    refine (DFunLike.congr_fun (explicitMap2_comp ..).symm _).trans ?_
  exact DFunLike.congr_fun
    ((explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ rfl rfl).trans (explicitMap2_id _ _)) c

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
theorem subsingleton_h3_unitsRep_of_numberField :
    Subsingleton (continuousCohomology 3 (unitsRep K)) := by
  -- Found once here, because the search below times out in the larger context.
  have : LocallyCompactSpace (AbsoluteGaloisGroup K) := inferInstance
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
