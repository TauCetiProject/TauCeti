/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.LocalDegrees
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ContinuousCohomology
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.DegreeThree

/-!
# The third cohomology of the multiplicative group of a number field

For a finite Galois extension `K/F` of number fields with group `G`, the exact sequence
`0 → Kˣ → I_K → C_K → 0` gives the exact sequence

```text
H²(G, I_K) → H²(G, C_K) → H³(G, Kˣ) → H³(G, I_K).
```

`H³(G, I_K)` vanishes (`subsingleton_groupCohomology_three_idelesRep`). So `H³(G, Kˣ)` is the
cokernel of `H²(G, I_K) → H²(G, C_K)`, which measures the obstruction to lifting a class of
`H²(G, C_K)` to the ideles. With the order of the image of the ideles, the least common multiple of
the local degrees (`natCard_range_map_idelesToIdeleClass_dvd_iff`), this gives the order of
`H³(G, Kˣ)` and a criterion for its vanishing.

For a number field `K` with absolute Galois group `G_K`, the same sequence in the limit gives
`H³(G_K, (Kˢ)ˣ) = 0` (`subsingleton_h3_unitsRep_of_numberField`). So
`H²(G_K, B) → H²(G_K, C)` is surjective for every short exact sequence
`0 → (Kˢ)ˣ → B → C → 0` of discrete `G_K`-modules. Every class of `H²(Gal(L/F), C_L)` lifts to the
ideles after inflation to a larger layer. So every class of `H³(Gal(L/F), Lˣ)` becomes zero in a
larger layer.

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
* `TauCeti.ClassFieldTheory.explicitCoeff2_ideleClassMk_surjective`:
  `H²(G_K, I_{Kˢ}) → H²(G_K, C_{Kˢ})` is surjective.

* `TauCeti.ClassFieldTheory.surjective_δ_principalIdeleShortComplex_two`: the connecting map
  `H²(G, C_K) → H³(G, Kˣ)` is surjective.
* `TauCeti.ClassFieldTheory.range_map_idelesToIdeleClass_eq_ker_δ`: a class of `H²(G, C_K)` lifts
  to the ideles exactly when its image in `H³(G, Kˣ)` is zero.
* `TauCeti.ClassFieldTheory.quotientRangeMapIdelesToIdeleClassEquiv`: `H³(G, Kˣ)` is the quotient
  of `H²(G, C_K)` by the image of `H²(G, I_K)`.
* `TauCeti.ClassFieldTheory.isAddCyclic_groupCohomology_three_ofAlgebraAutOnUnits`: `H³(G, Kˣ)` is
  cyclic.
* `natCard_range_map_idelesToIdeleClass_mul_natCard_groupCohomology_three_ofAlgebraAutOnUnits`:
  the order of the image of `H²(G, I_K)` in `H²(G, C_K)` times the order of `H³(G, Kˣ)` is
  `[K : F]`.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff_surjective`:
  `H³(G, Kˣ)` vanishes exactly when `H²(G, I_K) → H²(G, C_K)` is surjective.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff`:
  `H³(G, Kˣ)` vanishes exactly when the least common multiple of the local degrees is `[K : F]`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, Chapter I, §4, Corollary 4.18 (the statement
  `H³(G_K, (Kˢ)ˣ) = 0`; its proof there uses Poitou–Tate duality).
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField groupCohomology TauCeti.GlobalNumberFields
open scoped Pointwise

namespace TauCeti.ClassFieldTheory

/-! ### Finite Galois extensions -/

section FiniteExtension

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- For a finite Galois extension `K/F` of number fields with group `G`, the connecting map
`H²(G, C_K) → H³(G, Kˣ)` of the sequence `0 → Kˣ → I_K → C_K → 0` is surjective. -/
theorem surjective_δ_principalIdeleShortComplex_two :
    Function.Surjective (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl) := by
  have := subsingleton_groupCohomology_three_idelesRep F K
  exact (ModuleCat.epi_iff_surjective _).1 (epi_δ_of_isZero
    (principalIdeleShortComplex_shortExact F K) 2
    (ModuleCat.isZero_of_subsingleton (groupCohomology (idelesRep F K) 3)))

/-- For a finite Galois extension `K/F` of number fields with group `G`, the third cohomology
`H³(G, Kˣ)` is cyclic. -/
theorem isAddCyclic_groupCohomology_three_ofAlgebraAutOnUnits :
    IsAddCyclic (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) := by
  have : IsAddCyclic (groupCohomology (principalIdeleShortComplex F K).X₃ 2) :=
    isAddCyclic_groupCohomology_two_ideleClassRep F K
  exact isAddCyclic_of_surjective (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl).hom
    (surjective_δ_principalIdeleShortComplex_two F K)

omit [NumberField F] [IsGalois F K] in
/-- The image of `H²(G, I_K) → H²(G, C_K)` is the kernel of the connecting map
`H²(G, C_K) → H³(G, Kˣ)`: a class of `H²(G, C_K)` lifts to the ideles exactly when its image in
`H³(G, Kˣ)` is zero. -/
theorem range_map_idelesToIdeleClass_eq_ker_δ :
    LinearMap.range (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom =
      LinearMap.ker (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (mapShortComplex₃_exact (principalIdeleShortComplex_shortExact F K) (i := 2) rfl)

/-- For a finite Galois extension `K/F` of number fields with group `G`, the connecting map
induces a linear equivalence from the quotient of `H²(G, C_K)` by the image of `H²(G, I_K)` to
`H³(G, Kˣ)` (`quotientRangeMapIdelesToIdeleClassEquiv_mk`). -/
def quotientRangeMapIdelesToIdeleClassEquiv :
    (groupCohomology (principalIdeleShortComplex F K).X₃ 2 ⧸ LinearMap.range
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom) ≃ₗ[ℤ]
      groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3 :=
  -- The quotient module structure of `Function.Exact.linearEquivOfSurjective` is not reducibly
  -- the `ℤ`-module structure of the additive group, so we pass through `AddEquiv`.
  let e := Function.Exact.linearEquivOfSurjective
    (LinearMap.exact_iff.2 (range_map_idelesToIdeleClass_eq_ker_δ F K).symm)
    (surjective_δ_principalIdeleShortComplex_two F K)
  (AddEquiv.mk' e.toEquiv (map_add e)).toIntLinearEquiv

/-- The inverse of `quotientRangeMapIdelesToIdeleClassEquiv` sends the image of a class of
`H²(G, C_K)` under the connecting map to the class of its coset. -/
theorem quotientRangeMapIdelesToIdeleClassEquiv_symm_δ
    (x : groupCohomology (principalIdeleShortComplex F K).X₃ 2) :
    (quotientRangeMapIdelesToIdeleClassEquiv F K).symm
        (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl x) =
      Submodule.Quotient.mk x :=
  Function.Exact.linearEquivOfSurjective_symm_apply
    (LinearMap.exact_iff.2 (range_map_idelesToIdeleClass_eq_ker_δ F K).symm)
    (surjective_δ_principalIdeleShortComplex_two F K) x

/-- `quotientRangeMapIdelesToIdeleClassEquiv` sends the coset of a class of `H²(G, C_K)` to its
image under the connecting map `H²(G, C_K) → H³(G, Kˣ)`. -/
theorem quotientRangeMapIdelesToIdeleClassEquiv_mk
    (x : groupCohomology (principalIdeleShortComplex F K).X₃ 2) :
    quotientRangeMapIdelesToIdeleClassEquiv F K (Submodule.Quotient.mk x) =
      δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl x :=
  ((LinearEquiv.symm_apply_eq _).1 (quotientRangeMapIdelesToIdeleClassEquiv_symm_δ F K x)).symm

/-- **The order of `H³(G, Kˣ)`.** For a finite Galois extension `K/F` of number fields with group
`G`, the order of the image of `H²(G, I_K) → H²(G, C_K)` times the order of `H³(G, Kˣ)` is
`[K : F]`. With `natCard_range_map_idelesToIdeleClass_dvd_iff`, the order of `H³(G, Kˣ)` is
`[K : F]` divided by the least common multiple of the local degrees. -/
theorem natCard_range_map_idelesToIdeleClass_mul_natCard_groupCohomology_three_ofAlgebraAutOnUnits :
    Nat.card (LinearMap.range
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom) *
      Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) = Module.finrank F K := by
  rw [← Nat.card_congr (quotientRangeMapIdelesToIdeleClassEquiv F K).toEquiv]
  exact (Submodule.card_eq_card_quotient_mul_card _).symm.trans
    (natCard_groupCohomology_two_ideleClassRep F K)

/-- For a finite Galois extension `K/F` of number fields with group `G`, `H³(G, Kˣ)` is zero
exactly when every class of `H²(G, C_K)` lifts to the ideles. -/
theorem subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff_surjective :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) ↔
      Function.Surjective
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2) :=
  ((quotientRangeMapIdelesToIdeleClassEquiv F K).toEquiv.subsingleton_congr.symm.trans
    Submodule.Quotient.subsingleton_iff).trans LinearMap.range_eq_top

/-- **When `H³(G, Kˣ)` vanishes.** For a finite Galois extension `K/F` of number fields with group
`G`, `H³(G, Kˣ)` is zero exactly when every natural number divisible by the orders of the
decomposition groups of all finite and all infinite places of `K` is divisible by `[K : F]`, that
is, when the least common multiple of the local degrees is `[K : F]`. -/
theorem subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) ↔
      ∀ n : ℕ, (∀ w : HeightOneSpectrum (𝓞 K),
          Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ n) →
        (∀ w : InfinitePlace K, Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ n) →
        Module.finrank F K ∣ n :=
  (subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff_surjective F K).trans
    (surjective_map_idelesToIdeleClass_iff F K)

end FiniteExtension

/-! ### Restriction on explicit `H²` -/

section Restriction

open TauCeti.ContCohomology

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]

/-- Restriction to `S` followed by pullback along the inclusion of `T ≤ S` is restriction to `T`. -/
private theorem explicitMap2_subgroupInclusion_explicitRes2 {S T : Subgroup G} (h : T ≤ S)
    (c : ContCohomology.H2 G M) :
    explicitMap2 S M T M (ContinuousMonoidHom.subgroupInclusion h) (AddMonoidHom.id M)
      continuous_id (fun _ _ ↦ rfl) (explicitRes2 G M S c) = explicitRes2 G M T c := by
  rw [explicitRes2_eq_explicitMap2, explicitRes2_eq_explicitMap2, ← AddMonoidHom.comp_apply]
  refine (DFunLike.congr_fun (explicitMap2_comp ..).symm _).trans ?_
  exact DFunLike.congr_fun (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
    (ContinuousMonoidHom.ext fun _ ↦ rfl) rfl) c

/-- Restriction to `S` followed by pullback along a section `j : G → S` of the inclusion is the
identity. Such a `j` exists exactly when `S` is the whole group. -/
private theorem explicitMap2_explicitRes2_of_coe_apply_eq (S : Subgroup G) (j : G →ₜ* S)
    (hj : ∀ g, (j g : G) = g) (c : ContCohomology.H2 G M) :
    explicitMap2 S M G M j (AddMonoidHom.id M) continuous_id
      (fun g m ↦ by simp [Subgroup.smul_def, hj g]) (explicitRes2 G M S c) = c := by
  rw [explicitRes2_eq_explicitMap2, ← AddMonoidHom.comp_apply]
  refine (DFunLike.congr_fun (explicitMap2_comp ..).symm _).trans ?_
  exact DFunLike.congr_fun ((explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
    (ContinuousMonoidHom.ext hj) rfl).trans (explicitMap2_id _ _)) c

end Restriction

/-! ### The layers and the absolute Galois group -/

section Absolute

open TauCeti.ContCohomology

variable (K : Type) [Field K] [NumberField K]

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

/-- **Every class of `H²(G_K, C_{Kˢ})` lifts to the ideles**: it is inflated from a finite layer,
and there it lifts to the ideles after a refinement. -/
theorem explicitCoeff2_ideleClassMk_surjective :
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
    ⟨(MonoidHom.id _).codRestrict L₂.ground.toSubgroup fun g ↦ by simp [hg],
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
  rw [explicitMap2_subgroupInclusion_explicitRes2, explicitMap2_subgroupInclusion_explicitRes2]
  exact explicitMap2_explicitRes2_of_coe_apply_eq _ j (fun _ ↦ rfl) c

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
    obtain ⟨z, rfl⟩ := explicitCoeff2_ideleClassMk_surjective K c
    refine ((ideleShortExact K).longExact_exact₃ 2 _).2
      ⟨explicitH2AddEquivContinuousCohomology _ _ z, ?_⟩
    simp only [ideleShortExact_proj]
    exact explicitH2AddEquivContinuousCohomology_coeffMap _ _ _ (ideleClassMk K) z
  have := ((unitsFormation K).subsingleton_continuousCohomology_ofDiscreteModule_iff_of_addEquiv
    (unitsCoeffEquivUnitsFormation K) (unitsCoeffEquivUnitsFormation_smul K) 3).1 hU
  exact subsingleton_continuousCohomology_unitsRep K 3

end Absolute

end TauCeti.ClassFieldTheory
