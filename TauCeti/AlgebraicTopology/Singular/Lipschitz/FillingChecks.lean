/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.FillingVolume
import TauCeti.AlgebraicTopology.Singular.Lipschitz.Volume.Checks
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Degree-one filling volume

The augmentation of a Lipschitz zero-chain is its total coefficient. Every boundary has
augmentation zero, so a single point cannot bound. Zero-chain mass detects all nonzero
chains at threshold one. Together these give the degree-one filling function of a nonempty
space.
-/

public section

noncomputable section

open CategoryTheory Convexity MeasureTheory Set
open scoped ENNReal Simplicial

universe u

namespace TauCeti.TopCat

open TauCeti.Convexity.StdSimplex

section Chains

variable {Y : Type u} [PseudoEMetricSpace Y]

/-- The native zero-chain with coefficient one at the given point. -/
def lipschitzPointChain (y : Y) : (lipschitzSingularChainComplex Y).X 0 :=
  let X := _root_.TopCat.of Y
  let f : C(StdSimplex ℝ (Fin 1), Y) := ContinuousMap.const _ y
  let σ := (X.toSSetObjEquiv (.op ⦋0⦌)).symm f
  let s : LipschitzSingularSimplex Y 0 := ⟨σ, by
    rw [mem_lipschitzSingularSubcomplex_iff, Equiv.apply_symm_apply]
    exact lipschitzWeights_iff.2 ⟨0, lipschitzWithWeights_iff.2 fun _ _ ↦ by simp [f]⟩⟩
  (lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
    (R := ModuleCat.of ℤ (ULift.{u} ℤ)) s (ULift.up 1)

/-- Total coefficient of a Lipschitz zero-chain. -/
def lipschitzZeroChainAugmentation : (lipschitzSingularChainComplex Y).X 0 →ₗ[ℤ] ℤ :=
  (Finsupp.lsum ℤ (fun _ ↦ LinearMap.id)).comp lipschitzSingularChainCoefficients.toLinearMap

private theorem lipschitzZeroChainAugmentation_ι (σ : LipschitzSingularSimplex Y 0) (a : ℤ) :
    lipschitzZeroChainAugmentation ((lipschitzSingularSubcomplex Y).toSSet.ιChainComplex
      (R := ModuleCat.of ℤ (ULift.{u} ℤ)) σ (ULift.up a)) = a := by
  rw [lipschitzZeroChainAugmentation, LinearMap.comp_apply, LinearEquiv.coe_coe,
    lipschitzSingularChainCoefficients_ι, Finsupp.lsum_single, LinearMap.id_apply]

/-- The total coefficient of a point chain is one. -/
@[simp] theorem lipschitzZeroChainAugmentation_lipschitzPointChain (y : Y) :
    lipschitzZeroChainAugmentation (lipschitzPointChain y) = 1 := by
  unfold lipschitzPointChain
  exact lipschitzZeroChainAugmentation_ι _ _

/-- Every degree-one boundary has total coefficient zero. -/
theorem lipschitzZeroChainAugmentation_boundary (c : (lipschitzSingularChainComplex Y).X 1) :
    lipschitzZeroChainAugmentation ((lipschitzSingularChainComplex Y).d 1 0 c) = 0 := by
  let L := (lipschitzSingularSubcomplex Y).toSSet
  let R := ModuleCat.of ℤ (ULift.{u} ℤ)
  let ε : (L.chainComplex R).X 0 ⟶ R :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp lipschitzZeroChainAugmentation)
  have hε (σ : L _⦋0⦌) : L.ιChainComplex (R := R) σ ≫ ε = 𝟙 R := by
    ext a
    cases a with
    | up a =>
      -- The target coefficient object is lifted, so extensionality reads its integer component.
      change lipschitzZeroChainAugmentation (L.ιChainComplex (R := R) σ (ULift.up a)) = a
      exact lipschitzZeroChainAugmentation_ι _ _
  have h : (L.chainComplex R).d 1 0 ≫ ε = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, SSet.ιChainComplex_d (n := 0), Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      Preadditive.add_comp, Preadditive.neg_comp, hε, add_neg_cancel, Limits.comp_zero]
  have he := congrArg (fun k ↦ (k c).down) h
  rw [ConcreteCategory.comp_apply] at he
  -- Applying the lifted augmentation and reading its integer component gives the original map.
  exact he

/-- An individual point does not bound a Lipschitz one-chain. -/
theorem not_lipschitzChainFillings_nonempty_lipschitzPointChain (y : Y) :
    ¬ (lipschitzChainFillings (lipschitzPointChain y)).Nonempty := by
  rintro ⟨c, hc⟩
  have h := lipschitzZeroChainAugmentation_boundary c
  rw [mem_lipschitzChainFillings_iff.1 hc, lipschitzZeroChainAugmentation_lipschitzPointChain] at h
  exact one_ne_zero h

end Chains

variable {Y : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A point chain has mass one. -/
@[simp] theorem lipschitzSingularChainMass_lipschitzPointChain (y : Y) :
    lipschitzSingularChainMass (lipschitzPointChain y) = 1 := by
  unfold lipschitzPointChain
  rw [lipschitzSingularChainMass_def, lipschitzSingularChainCoefficients_ι,
    Finsupp.sum_single_index (by simp), lipschitzSimplexVolume_zero_dim]
  norm_num

/-- The filling volume of an individual point is infinite. -/
@[simp] theorem lipschitzChainFillingVolume_lipschitzPointChain (y : Y) :
    lipschitzChainFillingVolume (lipschitzPointChain y) = ⊤ :=
  (lipschitzChainFillingVolume_eq_top_iff _).2
    (not_lipschitzChainFillings_nonempty_lipschitzPointChain y)

/-- A mass allowance of at least one admits a nonbounding zero-cycle in a nonempty space. -/
theorem lipschitzFillingVolumeFunction_zero_eq_top [Nonempty Y] {V : ℝ≥0∞} (hV : 1 ≤ V) :
    lipschitzFillingVolumeFunction Y 0 V = ⊤ := by
  let y : Y := Classical.choice inferInstance
  apply lipschitzFillingVolumeFunction_eq_top_of_no_filling
    (c := lipschitzPointChain y) ?_ (by simpa using hV)
    (not_lipschitzChainFillings_nonempty_lipschitzPointChain y)
  simp

/-- Every nonzero Lipschitz zero-chain has mass at least one. -/
theorem one_le_lipschitzSingularChainMass_zero_dim_of_ne_zero
    {c : (lipschitzSingularChainComplex Y).X 0} (hc : c ≠ 0) :
    1 ≤ lipschitzSingularChainMass c := by
  classical
  let a := lipschitzSingularChainCoefficients c
  have ha : a ≠ 0 := fun h ↦ hc (lipschitzSingularChainCoefficients.injective
    (h.trans (map_zero lipschitzSingularChainCoefficients).symm))
  obtain ⟨σ, hσ⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hpos : 0 < (a σ).natAbs := Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp hσ)
  rw [lipschitzSingularChainMass_zero_dim]
  exact (show (1 : ℝ≥0∞) ≤ ((a σ).natAbs : ℝ≥0∞) by exact_mod_cast hpos).trans
    (Finset.single_le_sum (f := fun i ↦ ((a i).natAbs : ℝ≥0∞)) (fun _ _ ↦ zero_le) hσ)

/-- A mass allowance below one admits only the zero chain in degree zero. -/
theorem lipschitzFillingVolumeFunction_zero_eq_zero {V : ℝ≥0∞} (hV : V < 1) :
    lipschitzFillingVolumeFunction Y 0 V = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [lipschitzFillingVolumeFunction_def]
  refine iSup_le fun c ↦ iSup_le fun _ ↦ iSup_le fun hc ↦ ?_
  have hz : c = 0 := by
    by_contra hne
    exact hV.not_ge ((one_le_lipschitzSingularChainMass_zero_dim_of_ne_zero hne).trans hc)
  rw [hz, lipschitzChainFillingVolume_zero]

end TauCeti.TopCat
