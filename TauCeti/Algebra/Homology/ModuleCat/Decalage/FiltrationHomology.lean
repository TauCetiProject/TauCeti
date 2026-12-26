/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Filtration

/-!
# Cohomology of diagonal décalage

In degree `n+1` the cohomology of the diagonal décalage is naturally the image of
the transition map on cohomology from filtration level `n+1` to level `n`. The
indexing uses consecutive integers throughout, including negative degrees.
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex.DecalageFiltration

variable {R : Type u} [CommRing R] (F : DecalageFiltration.{v} R)

lemma d_eq_zero_iff (n : ℤ) (x : F.term n) :
    F.decalage.d n (n + 1) x = 0 ↔ (F.level n).d n (n + 1) x = 0 := by
  change (_ : F.term (n + 1)) = 0 ↔ _
  rw [← Submodule.coe_eq_zero, ← (F.injective n (n + 1)).eq_iff, step_d, map_zero]

lemma exists_d_eq_iff (n : ℤ) (z : F.term (n + 1)) :
    (∃ y, F.decalage.d n (n + 1) y = z) ↔
      ∃ y, (F.level n).d n (n + 1) y = (F.step n).f (n + 1) z := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, (F.step_d n y).symm⟩
  · rintro ⟨y, hy⟩
    let x : F.term n := ⟨y, F.mem_term_iff.mpr ⟨z, hy.symm⟩⟩
    exact ⟨x, Subtype.ext (F.injective n (n + 1) ((F.step_d n x).trans hy))⟩

private noncomputable def reprCycle (n : ℤ) : (F.level n).cycles n →ₗ[R] F.term n :=
  ((F.level n).iCycles n).hom.codRestrict _ fun z ↦
    F.mem_term_of_d_eq_zero ((F.level n).moduleCat_d_iCycles_apply n (n + 1) z)

private lemma reprCycle_val (n : ℤ) (z : (F.level n).cycles n) :
    (F.reprCycle n z).val = (F.level n).iCycles n z := rfl

/-- A cocycle at level `n` determines a degree-`n` class of the diagonal décalage. -/
noncomputable def cycleClass (n : ℤ) : (F.level n).cycles n →ₗ[R] F.decalage.homology n :=
  F.decalage.moduleCatHomologyClass (CochainComplex.next ℤ n) (F.reprCycle n)
    (fun z ↦ (F.d_eq_zero_iff _ _).mpr ((F.level n).moduleCat_d_iCycles_apply n (n + 1) z))

lemma cycleClass_surjective (n : ℤ) : Function.Surjective (F.cycleClass n) :=
  HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x hx ↦
    ⟨(F.level n).moduleCatCyclesMk x.val (n + 1) (CochainComplex.next ℤ n)
      ((F.d_eq_zero_iff n x).mp hx),
      Subtype.ext ((F.level n).iCycles_moduleCatCyclesMk _ _ _ _ _)⟩

lemma cycleClass_eq_zero_iff (n : ℤ) (z : (F.level (n + 1)).cycles (n + 1)) :
    F.cycleClass (n + 1) z = 0 ↔
      homologyMap (F.step n) (n + 1) ((F.level (n + 1)).homologyπ (n + 1) z) = 0 := by
  have hn : (ComplexShape.up ℤ).prev (n + 1) = n := by simp
  rw [cycleClass, moduleCatHomologyClass_eq_zero_iff _ _ _ _ hn, exists_d_eq_iff,
    reprCycle_val]
  conv_rhs => rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply,
    moduleCat_homologyπ_eq_zero_iff _ hn]
  refine exists_congr fun y ↦ ?_
  rw [← ((F.level n).moduleCat_iCycles_injective (n + 1)).eq_iff,
    moduleCat_iCycles_toCycles_apply, ← ModuleCat.comp_apply, ← cyclesMap_i, ModuleCat.comp_apply]

private lemma ker_homologyπ_le_ker_cycleClass (n : ℤ) :
    LinearMap.ker ((F.level n).homologyπ n).hom ≤ LinearMap.ker (F.cycleClass n) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  intro z hz
  change (F.level (i + 1)).homologyπ (i + 1) z = 0 at hz
  rw [LinearMap.mem_ker, cycleClass_eq_zero_iff, hz, map_zero]

/-- The map from level `n` cohomology to cohomology of the décalage. -/
noncomputable def fromLevel (n : ℤ) :
    (F.level n).homology n →ₗ[R] F.decalage.homology n :=
  LinearMap.liftOfSurjective (f := ((F.level n).homologyπ n).hom)
    ((F.level n).moduleCat_homologyπ_surjective n)
    ⟨F.cycleClass n, F.ker_homologyπ_le_ker_cycleClass n⟩

lemma fromLevel_homologyπ (n : ℤ) (z : (F.level n).cycles n) :
    F.fromLevel n ((F.level n).homologyπ n z) = F.cycleClass n z :=
  LinearMap.equivOfSurjective_apply _ _

lemma fromLevel_surjective (n : ℤ) : Function.Surjective (F.fromLevel n) := by
  intro y
  obtain ⟨z, rfl⟩ := F.cycleClass_surjective n y
  exact ⟨_, F.fromLevel_homologyπ n z⟩

lemma ker_fromLevel (n : ℤ) :
    LinearMap.ker (F.fromLevel (n + 1)) =
      LinearMap.ker (homologyMap (F.step n) (n + 1)).hom := by
  ext x
  obtain ⟨z, rfl⟩ := (F.level (n + 1)).moduleCat_homologyπ_surjective (n + 1) x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, fromLevel_homologyπ, cycleClass_eq_zero_iff]

/-- Cohomology of diagonal décalage is the image of the preceding transition. -/
noncomputable def homologyEquivRange (n : ℤ) :
    F.decalage.homology (n + 1) ≃ₗ[R] LinearMap.range (homologyMap (F.step n) (n + 1)).hom :=
  ((F.fromLevel (n + 1)).quotKerEquivOfSurjective (F.fromLevel_surjective _)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (F.ker_fromLevel n)).trans
      (homologyMap (F.step n) (n + 1)).hom.quotKerEquivRange)

lemma homologyEquivRange_fromLevel (n : ℤ) (x : (F.level (n + 1)).homology (n + 1)) :
    (F.homologyEquivRange n (F.fromLevel (n + 1) x)).val = homologyMap (F.step n) (n + 1) x := by
  simp [homologyEquivRange]

variable {F} {G : DecalageFiltration.{v} R}
  (φ : ∀ n, F.level n ⟶ G.level n) (hφ : ∀ n, φ (n + 1) ≫ G.step n = F.step n ≫ φ n)

lemma fromLevel_naturality (n : ℤ) (x : (F.level n).homology n) :
    homologyMap (map φ hφ) n (F.fromLevel n x) = G.fromLevel n (homologyMap (φ n) n x) := by
  obtain ⟨z, rfl⟩ := (F.level n).moduleCat_homologyπ_surjective n x
  conv_rhs => rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply]
  rw [fromLevel_homologyπ, fromLevel_homologyπ, cycleClass, cycleClass]
  refine homologyMap_moduleCatHomologyClass _ _ _ _ _ _ (cyclesMap (φ n) n).hom ?_ z
  intro y
  apply Subtype.ext
  rw [map_f_apply, reprCycle_val, reprCycle_val]
  exact (moduleCat_iCycles_cyclesMap_apply _ _ _ _).symm

lemma homologyEquivRange_naturality (n : ℤ) (x : F.decalage.homology (n + 1)) :
    (G.homologyEquivRange n (homologyMap (map φ hφ) (n + 1) x)).val =
      homologyMap (φ n) (n + 1) (F.homologyEquivRange n x).val := by
  obtain ⟨z, rfl⟩ := F.fromLevel_surjective (n + 1) x
  rw [fromLevel_naturality, homologyEquivRange_fromLevel, homologyEquivRange_fromLevel,
    ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← homologyMap_comp, ← homologyMap_comp, hφ]

/-- Only the two adjacent levels enter the quasi-isomorphism test. -/
lemma quasiIsoAt_map (n : ℤ) [QuasiIsoAt (φ n) (n + 1)] [QuasiIsoAt (φ (n + 1)) (n + 1)] :
    QuasiIsoAt (map φ hφ) (n + 1) := by
  have h₀ := (ConcreteCategory.isIso_iff_bijective _).mp
    ((quasiIsoAt_iff_isIso_homologyMap (φ n) (n + 1)).mp inferInstance)
  have h₁ := (ConcreteCategory.isIso_iff_bijective _).mp
    ((quasiIsoAt_iff_isIso_homologyMap (φ (n + 1)) (n + 1)).mp inferInstance)
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    apply (F.homologyEquivRange n).injective
    apply Subtype.ext
    apply h₀.1
    rw [← homologyEquivRange_naturality φ hφ, ← homologyEquivRange_naturality φ hφ, h]
  · intro y
    obtain ⟨z, rfl⟩ := G.fromLevel_surjective (n + 1) y
    obtain ⟨x, rfl⟩ := h₁.2 z
    exact ⟨_, fromLevel_naturality φ hφ (n + 1) x⟩

lemma quasiIso_map [∀ n, QuasiIso (φ n)] : QuasiIso (map φ hφ) where
  quasiIsoAt n := by
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    exact quasiIsoAt_map φ hφ i

end CochainComplex.DecalageFiltration
