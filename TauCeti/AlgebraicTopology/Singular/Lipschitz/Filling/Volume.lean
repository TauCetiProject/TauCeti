/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Mass
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Filling volumes of Lipschitz singular chains

A chain's filling volume is the infimum of masses of chains with the given boundary.
The infimum is infinite when there is no filling. Taking the supremum over
bounded-mass cycles defines the filling volume function of a space.

See Leuzinger and Young, *Filling functions of arithmetic groups*, §2.4, p. 16.
-/

public section

noncomputable section

open CategoryTheory MeasureTheory Set
open scoped ENNReal NNReal

universe u

namespace TauCeti.TopCat


section Fillings

variable {Y : Type u} [PseudoEMetricSpace Y] {n : ℕ}

/-- A filling of a degree-`n` chain is a degree-`n + 1` chain with that boundary. -/
def lipschitzChainFillings (c : (lipschitzSingularChainComplex Y).X n) :
    Set ((lipschitzSingularChainComplex Y).X (n + 1)) :=
  {b | (lipschitzSingularChainComplex Y).d (n + 1) n b = c}

/-- Membership among fillings is the given boundary equation. -/
@[simp]
theorem mem_lipschitzChainFillings_iff {c : (lipschitzSingularChainComplex Y).X n}
    {b : (lipschitzSingularChainComplex Y).X (n + 1)} :
    b ∈ lipschitzChainFillings c ↔ (lipschitzSingularChainComplex Y).d (n + 1) n b = c := by
  rfl

end Fillings

variable {Y Z : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [EMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {n : ℕ}

/-- The filling volume is the infimum of the masses of all fillings. -/
def lipschitzChainFillingVolume (c : (lipschitzSingularChainComplex Y).X n) : ℝ≥0∞ :=
  ⨅ b : lipschitzChainFillings c, lipschitzSingularChainMass b.val

/-- Filling volume is the infimum indexed by chains with the prescribed boundary. -/
theorem lipschitzChainFillingVolume_def (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzChainFillingVolume c =
      ⨅ b : lipschitzChainFillings c, lipschitzSingularChainMass b.val := (rfl)

/-- A lower bound on filling volume is a lower bound on the mass of every filling. -/
theorem le_lipschitzChainFillingVolume_iff {a : ℝ≥0∞}
    {c : (lipschitzSingularChainComplex Y).X n} :
    a ≤ lipschitzChainFillingVolume c ↔
      ∀ b ∈ lipschitzChainFillings c, a ≤ lipschitzSingularChainMass b := by
  rw [lipschitzChainFillingVolume_def, le_iInf_iff]
  exact ⟨fun h b hb ↦ h ⟨b, hb⟩, fun h b ↦ h b.val b.property⟩

/-- Every filling gives an upper bound on filling volume. -/
theorem lipschitzChainFillingVolume_le {c : (lipschitzSingularChainComplex Y).X n}
    {b : (lipschitzSingularChainComplex Y).X (n + 1)}
    (hb : (lipschitzSingularChainComplex Y).d (n + 1) n b = c) :
    lipschitzChainFillingVolume c ≤ lipschitzSingularChainMass b :=
  iInf_le (fun b : lipschitzChainFillings c ↦ lipschitzSingularChainMass b.val) ⟨b, hb⟩

/-- Filling volume is finite precisely when a filling exists. -/
theorem lipschitzChainFillingVolume_lt_top_iff (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzChainFillingVolume c < ⊤ ↔ (lipschitzChainFillings c).Nonempty := by
  unfold lipschitzChainFillingVolume
  rw [iInf_lt_iff]
  exact ⟨fun ⟨b, _⟩ ↦ ⟨b.val, b.property⟩,
    fun ⟨b, hb⟩ ↦ ⟨⟨b, hb⟩, lipschitzSingularChainMass_lt_top b⟩⟩

/-- A chain without a filling has infinite filling volume. -/
theorem lipschitzChainFillingVolume_eq_top_iff (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzChainFillingVolume c = ⊤ ↔ ¬ (lipschitzChainFillings c).Nonempty := by
  simpa only [lt_top_iff_ne_top, not_ne_iff] using
    not_congr (lipschitzChainFillingVolume_lt_top_iff c)

/-- If the inclusion of Lipschitz chains of `Y` into singular chains is a quasi-isomorphism in
degree `n`, a Lipschitz `n`-cycle has finite filling volume exactly when it is the boundary of a
singular chain, that is, when its class in singular homology vanishes. -/
theorem lipschitzChainFillingVolume_lt_top_iff_exists_d_eq_of_quasiIsoAt
    (hY : QuasiIsoAt (lipschitzSingularChainInclusion Y) n)
    {c : (lipschitzSingularChainComplex Y).X n}
    (hc : (lipschitzSingularChainComplex Y).d n (n - 1) c = 0) :
    lipschitzChainFillingVolume c < ⊤ ↔
      ∃ b, (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (_root_.TopCat.of Y)).d (n + 1) n b =
          (lipschitzSingularChainInclusion Y).f n c := by
  rw [lipschitzChainFillingVolume_lt_top_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨(lipschitzSingularChainInclusion Y).f (n + 1) b, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  · rw [HomologicalComplex.Hom.comm_apply, mem_lipschitzChainFillings_iff.1 hb]
  · have hnext : (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
    exact ((HomologicalComplex.moduleCat_quasiIsoAt_iff _ (ChainComplex.prev ℕ n) hnext).1
      hY).2 c hc b hb

/-- The zero chain has filling volume zero, witnessed by its zero filling. -/
@[simp]
theorem lipschitzChainFillingVolume_zero :
    lipschitzChainFillingVolume (0 : (lipschitzSingularChainComplex Y).X n) = 0 := by
  apply nonpos_iff_eq_zero.mp
  simpa only [lipschitzSingularChainMass_zero] using
    (lipschitzChainFillingVolume_le (c := (0 : (lipschitzSingularChainComplex Y).X n))
      (b := 0) (map_zero _))

/-- Filling volume is subadditive, including for chains with empty filling sets. -/
theorem lipschitzChainFillingVolume_add_le
    (c₁ c₂ : (lipschitzSingularChainComplex Y).X n) :
    lipschitzChainFillingVolume (c₁ + c₂) ≤
      lipschitzChainFillingVolume c₁ + lipschitzChainFillingVolume c₂ := by
  unfold lipschitzChainFillingVolume
  rw [ENNReal.iInf_add]
  refine le_iInf fun b₁ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun b₂ ↦ ?_
  have h₁ := mem_lipschitzChainFillings_iff.1 b₁.property
  have h₂ := mem_lipschitzChainFillings_iff.1 b₂.property
  have h : (lipschitzSingularChainComplex Y).d (n + 1) n (b₁.val + b₂.val) = c₁ + c₂ := by
    rw [map_add, h₁, h₂]
  exact (lipschitzChainFillingVolume_le h).trans (lipschitzSingularChainMass_add_le _ _)

/-- Lipschitz pushforward increases filling volume by at most the Lipschitz factor to
the filling degree. At Lipschitz constant zero this estimate assumes the source chain bounds. -/
theorem _root_.LipschitzWith.lipschitzChainFillingVolume_map_le {K : ℝ≥0} {g : Y → Z}
    (hg : LipschitzWith K g) (c : (lipschitzSingularChainComplex Y).X n)
    (hK : 0 < K ∨ (lipschitzChainFillings c).Nonempty) :
    lipschitzChainFillingVolume ((hg.lipschitzSingularChainMap).f n c) ≤
      (K : ℝ≥0∞) ^ (n + 1) * lipschitzChainFillingVolume c := by
  let C : ℝ≥0∞ := (K : ℝ≥0∞) ^ (n + 1)
  -- Name the power of the Lipschitz constant for the extended-real infimum law.
  change _ ≤ C * lipschitzChainFillingVolume c
  unfold lipschitzChainFillingVolume
  have hfin : C ≠ ⊤ := (ENNReal.pow_lt_top ENNReal.coe_lt_top).ne
  rw [ENNReal.mul_iInf' (fun htop _ ↦ (hfin htop).elim) (fun hzero ↦ ?_)]
  · refine le_iInf fun b ↦ ?_
    have h := congrArg (fun m ↦ m b.val) ((hg.lipschitzSingularChainMap).comm (n + 1) n)
    simp only [ConcreteCategory.comp_apply] at h
    have hb : (lipschitzSingularChainComplex Y).d (n + 1) n b.val = c := b.property
    rw [hb] at h
    exact (lipschitzChainFillingVolume_le h).trans (hg.lipschitzSingularChainMass_map_le b.val)
  · rcases hK with hp | ⟨b, hb⟩
    · exact (pow_ne_zero _ (by exact_mod_cast hp.ne') hzero).elim
    · exact ⟨⟨b, hb⟩⟩

/-- The degree-`n + 1` filling volume function is the supremum of the filling volumes of
degree-`n` cycles with mass at most `V`. -/
def lipschitzFillingVolumeFunction (Y : Type u) [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (n : ℕ) (V : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (c : (lipschitzSingularChainComplex Y).X n)
    (_ : (lipschitzSingularChainComplex Y).d n (n - 1) c = 0)
    (_ : lipschitzSingularChainMass c ≤ V), lipschitzChainFillingVolume c

/-- Compute the filling volume function as a supremum over cycles within the mass bound. -/
theorem lipschitzFillingVolumeFunction_def (Y : Type u) [EMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (n : ℕ) (V : ℝ≥0∞) :
    lipschitzFillingVolumeFunction Y n V =
      ⨆ (c : (lipschitzSingularChainComplex Y).X n)
        (_ : (lipschitzSingularChainComplex Y).d n (n - 1) c = 0)
        (_ : lipschitzSingularChainMass c ≤ V), lipschitzChainFillingVolume c := by
  unfold lipschitzFillingVolumeFunction
  rfl

/-- An upper bound on the filling function bounds every cycle within the mass budget. -/
theorem lipschitzFillingVolumeFunction_le_iff {V W : ℝ≥0∞} :
    lipschitzFillingVolumeFunction Y n V ≤ W ↔
      ∀ c : (lipschitzSingularChainComplex Y).X n,
        (lipschitzSingularChainComplex Y).d n (n - 1) c = 0 →
        lipschitzSingularChainMass c ≤ V → lipschitzChainFillingVolume c ≤ W := by
  simp only [lipschitzFillingVolumeFunction_def, iSup_le_iff]

/-- Any cycle within the mass bound contributes its filling volume to the supremum. -/
theorem lipschitzChainFillingVolume_le_fillingVolumeFunction
    {c : (lipschitzSingularChainComplex Y).X n} {V : ℝ≥0∞}
    (hc : (lipschitzSingularChainComplex Y).d n (n - 1) c = 0)
    (hm : lipschitzSingularChainMass c ≤ V) :
    lipschitzChainFillingVolume c ≤ lipschitzFillingVolumeFunction Y n V :=
  le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le hm le_rfl))

/-- A nonbounding cycle within the mass bound makes the filling volume function infinite. -/
theorem lipschitzFillingVolumeFunction_eq_top_of_no_filling
    {c : (lipschitzSingularChainComplex Y).X n} {V : ℝ≥0∞}
    (hc : (lipschitzSingularChainComplex Y).d n (n - 1) c = 0)
    (hm : lipschitzSingularChainMass c ≤ V) (hb : ¬ (lipschitzChainFillings c).Nonempty) :
    lipschitzFillingVolumeFunction Y n V = ⊤ := by
  have h := lipschitzChainFillingVolume_le_fillingVolumeFunction hc hm
  rwa [(lipschitzChainFillingVolume_eq_top_iff c).2 hb, top_le_iff] at h

/-- The filling volume function is monotone in the permitted cycle mass. -/
theorem monotone_lipschitzFillingVolumeFunction (Y : Type u) [EMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (n : ℕ) :
    Monotone (lipschitzFillingVolumeFunction Y n) := by
  intro V W hVW
  exact lipschitzFillingVolumeFunction_le_iff.2 fun _ hc hm ↦
    lipschitzChainFillingVolume_le_fillingVolumeFunction hc (hm.trans hVW)

end TauCeti.TopCat
