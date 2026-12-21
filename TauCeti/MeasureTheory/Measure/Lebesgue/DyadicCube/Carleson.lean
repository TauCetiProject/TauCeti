/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Dyadic Carleson boxes and the John–Nirenberg lemma for Carleson measures

For a dyadic cube `Q = TauCeti.dyadicCube k m` of side length `2ᵏ` in `ι → ℝ`, its **Carleson
box** in the upper half-space `(ι → ℝ) × ℝ` is `R_Q = Q × (0, 2ᵏ]`
(`TauCeti.dyadicCarlesonBox`). The **dyadic Carleson norm** of a measure `ν` on
`(ι → ℝ) × ℝ` is `‖ν‖_{C,𝒟} = sup_{k, m} ν(R_Q) / |Q|` (`TauCeti.dyadicCarlesonNorm`).

This file develops the basic API for dyadic Carleson boxes and the dyadic Carleson norm, proves
the John–Nirenberg lemma for Carleson measures (Auscher–Hofmann–Lacey–McIntosh–Tchamitchian),
compares the dyadic Carleson norm to Carleson boxes over sup-norm and Euclidean balls, and records
the finite cone covering of the unit sphere in any `ProperSpace` normed space used to reduce
vector-valued Carleson estimates to individual cones.

## Main declarations

* `TauCeti.dyadicCarlesonBox`: the Carleson box `Q × (0, 2ᵏ]` over a dyadic cube.
* `TauCeti.dyadicCarlesonNorm`: the supremum of `ν(R_Q) / |Q|` over all dyadic cubes `Q`.
* `TauCeti.dyadicCarlesonNorm_le_div_of_sawtooth`: the John–Nirenberg lemma for a measure of
  a priori finite dyadic Carleson norm.
* `TauCeti.dyadicCarlesonNorm_le_div_of_sawtooth_of_forall_restrict`: the John–Nirenberg lemma
  for a measure whose restrictions to the horizontal strips `{δ ≤ t ≤ δ⁻¹}` have finite dyadic
  Carleson norm.
* `TauCeti.measure_ball_prod_Ioc_le_dyadicCarlesonNorm` and
  `TauCeti.measure_toLp_preimage_ball_prod_Ioc_le_dyadicCarlesonNorm`: comparison of sup-norm
  and Euclidean Carleson boxes with the dyadic Carleson norm.
* `TauCeti.exists_finset_sphere_cone_cover` and
  `TauCeti.dyadicCarlesonNorm_restrict_support_le_of_cone_cover`: finite covering of the unit
  sphere in a `ProperSpace` normed space by `η`-cones and the resulting Carleson norm reduction.

## References

* P. Auscher, S. Hofmann, M. Lacey, A. McIntosh and Ph. Tchamitchian, *The solution of the Kato
  square root problem for second order elliptic operators on `ℝⁿ`*, Ann. of Math. (2) 156 (2002),
  633–654.
-/

public section

open Metric MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*}

/-! ### Dyadic Carleson boxes -/

/-- The Carleson box `Q × (0, 2ᵏ]` in `(ι → ℝ) × ℝ` over the dyadic cube `dyadicCube k m`. -/
noncomputable def dyadicCarlesonBox (k : ℤ) (m : ι → ℤ) : Set ((ι → ℝ) × ℝ) :=
  dyadicCube k m ×ˢ Ioc 0 (2 ^ k)

/-- Definitional unfolding of `dyadicCarlesonBox`. -/
theorem dyadicCarlesonBox_def (k : ℤ) (m : ι → ℤ) :
    dyadicCarlesonBox k m = dyadicCube k m ×ˢ Ioc 0 (2 ^ k) := (rfl)

/-- Membership criterion for a dyadic Carleson box. -/
@[simp]
theorem mem_dyadicCarlesonBox {k : ℤ} {m : ι → ℤ} {p : (ι → ℝ) × ℝ} :
    p ∈ dyadicCarlesonBox k m ↔ p.1 ∈ dyadicCube k m ∧ 0 < p.2 ∧ p.2 ≤ 2 ^ k := Iff.rfl

/-- Every dyadic Carleson box is measurable. -/
theorem measurableSet_dyadicCarlesonBox [Countable ι] (k : ℤ) (m : ι → ℤ) :
    MeasurableSet (dyadicCarlesonBox k m) :=
  (measurableSet_dyadicCube k m).prod measurableSet_Ioc

/-- Nesting of dyadic Carleson boxes: if `j ≤ k` and `Q(j, m) ⊆ Q(k, m')`, then
`R_{Q(j, m)} ⊆ R_{Q(k, m')}`. -/
theorem dyadicCarlesonBox_subset_dyadicCarlesonBox {j k : ℤ} {m m' : ι → ℤ}
    (hjk : j ≤ k) (hsub : dyadicCube j m ⊆ dyadicCube k m') :
    dyadicCarlesonBox j m ⊆ dyadicCarlesonBox k m' :=
  prod_mono hsub (Ioc_subset_Ioc_right (zpow_le_zpow_right₀ one_le_two hjk))

/-- Disjoint dyadic cubes have disjoint Carleson boxes. -/
theorem disjoint_dyadicCarlesonBox_of_disjoint {j k : ℤ} {m m' : ι → ℤ}
    (hdisj : Disjoint (dyadicCube j m) (dyadicCube k m')) :
    Disjoint (dyadicCarlesonBox j m) (dyadicCarlesonBox k m') :=
  hdisj.set_prod_left _ _

/-- Two dyadic Carleson boxes with `j ≤ k` are either nested or disjoint. -/
theorem dyadicCarlesonBox_subset_or_disjoint {j k : ℤ} (hjk : j ≤ k) (m m' : ι → ℤ) :
    dyadicCarlesonBox j m ⊆ dyadicCarlesonBox k m' ∨
      Disjoint (dyadicCarlesonBox j m) (dyadicCarlesonBox k m') :=
  (dyadicCube_subset_or_disjoint hjk m m').imp
    (dyadicCarlesonBox_subset_dyadicCarlesonBox hjk) disjoint_dyadicCarlesonBox_of_disjoint

/-! ### The dyadic Carleson norm -/

section Fintype

variable [Fintype ι]

/-- The **dyadic Carleson norm** of a measure `ν` on `(ι → ℝ) × ℝ`: the supremum of
`ν(R_Q) / |Q|` over all dyadic cubes `Q`. -/
noncomputable def dyadicCarlesonNorm (ν : Measure ((ι → ℝ) × ℝ)) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (m : ι → ℤ), ν (dyadicCarlesonBox k m) / volume (dyadicCube k m)

/-- Definitional unfolding of `dyadicCarlesonNorm`. -/
theorem dyadicCarlesonNorm_def (ν : Measure ((ι → ℝ) × ℝ)) :
    dyadicCarlesonNorm ν =
      ⨆ (k : ℤ) (m : ι → ℤ), ν (dyadicCarlesonBox k m) / volume (dyadicCube k m) := (rfl)

/-- The dyadic Carleson norm of `ν` is at most `C` if and only if `ν(R_Q) ≤ C |Q|` for every
dyadic cube `Q`. -/
theorem dyadicCarlesonNorm_le_iff {ν : Measure ((ι → ℝ) × ℝ)} {C : ℝ≥0∞} :
    dyadicCarlesonNorm ν ≤ C ↔
      ∀ k m, ν (dyadicCarlesonBox k m) ≤ C * volume (dyadicCube k m) := by
  simp only [dyadicCarlesonNorm, iSup_le_iff]
  refine forall₂_congr fun k m => ?_
  exact ENNReal.div_le_iff_le_mul (Or.inl (volume_dyadicCube_pos k m).ne')
    (Or.inl (volume_dyadicCube_ne_top k m))

/-- Every dyadic Carleson box satisfies `ν(R_Q) ≤ ‖ν‖_{C,𝒟} |Q|`. -/
theorem measure_dyadicCarlesonBox_le (ν : Measure ((ι → ℝ) × ℝ)) (k : ℤ) (m : ι → ℤ) :
    ν (dyadicCarlesonBox k m) ≤ dyadicCarlesonNorm ν * volume (dyadicCube k m) :=
  dyadicCarlesonNorm_le_iff.1 le_rfl k m

/-- The zero measure has dyadic Carleson norm zero. -/
@[simp]
theorem dyadicCarlesonNorm_zero : dyadicCarlesonNorm (0 : Measure ((ι → ℝ) × ℝ)) = 0 := by
  simp [dyadicCarlesonNorm]

/-- The dyadic Carleson norm is monotone in the measure. -/
theorem dyadicCarlesonNorm_mono {ν₁ ν₂ : Measure ((ι → ℝ) × ℝ)} (h : ν₁ ≤ ν₂) :
    dyadicCarlesonNorm ν₁ ≤ dyadicCarlesonNorm ν₂ :=
  dyadicCarlesonNorm_le_iff.2 fun k m =>
    (h _).trans (measure_dyadicCarlesonBox_le ν₂ k m)

/-- Restricting a measure does not increase its dyadic Carleson norm. -/
theorem dyadicCarlesonNorm_restrict_le (ν : Measure ((ι → ℝ) × ℝ)) (s : Set ((ι → ℝ) × ℝ)) :
    dyadicCarlesonNorm (ν.restrict s) ≤ dyadicCarlesonNorm ν :=
  dyadicCarlesonNorm_mono Measure.restrict_le_self

/-- Subadditivity of the dyadic Carleson norm. -/
theorem dyadicCarlesonNorm_add_le (ν₁ ν₂ : Measure ((ι → ℝ) × ℝ)) :
    dyadicCarlesonNorm (ν₁ + ν₂) ≤ dyadicCarlesonNorm ν₁ + dyadicCarlesonNorm ν₂ := by
  refine dyadicCarlesonNorm_le_iff.2 fun k m => ?_
  rw [FunLike.coe_add, Pi.add_apply, add_mul]
  exact add_le_add (measure_dyadicCarlesonBox_le ν₁ k m) (measure_dyadicCarlesonBox_le ν₂ k m)

/-- Positive homogeneity of the dyadic Carleson norm. -/
theorem dyadicCarlesonNorm_smul (c : ℝ≥0∞) (ν : Measure ((ι → ℝ) × ℝ)) :
    dyadicCarlesonNorm (c • ν) = c * dyadicCarlesonNorm ν := by
  simp only [dyadicCarlesonNorm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.mul_iSup]
  refine iSup_congr fun k => iSup_congr fun m => ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]

/-- Finite subadditivity of the dyadic Carleson norm. -/
theorem dyadicCarlesonNorm_sum_le {α : Type*} (s : Finset α)
    (ν : α → Measure ((ι → ℝ) × ℝ)) :
    dyadicCarlesonNorm (∑ a ∈ s, ν a) ≤ ∑ a ∈ s, dyadicCarlesonNorm (ν a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dyadicCarlesonNorm_add_le _ _).trans (by gcongr)

/-- Subadditivity of the dyadic Carleson norm under restriction to a finite union. -/
theorem dyadicCarlesonNorm_restrict_biUnion_le {α : Type*} (s : Finset α)
    (ν : Measure ((ι → ℝ) × ℝ)) (f : α → Set ((ι → ℝ) × ℝ)) :
    dyadicCarlesonNorm (ν.restrict (⋃ a ∈ s, f a)) ≤
      ∑ a ∈ s, dyadicCarlesonNorm (ν.restrict (f a)) := by
  refine dyadicCarlesonNorm_le_iff.2 fun k m => ?_
  rw [Finset.sum_mul, Measure.restrict_apply (measurableSet_dyadicCarlesonBox k m)]
  calc
    ν (dyadicCarlesonBox k m ∩ ⋃ a ∈ s, f a)
        = ν (⋃ a ∈ s, dyadicCarlesonBox k m ∩ f a) := by rw [inter_iUnion₂]
    _ ≤ ∑ a ∈ s, ν (dyadicCarlesonBox k m ∩ f a) := measure_biUnion_finset_le _ _
    _ = ∑ a ∈ s, ν.restrict (f a) (dyadicCarlesonBox k m) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Measure.restrict_apply (measurableSet_dyadicCarlesonBox k m)]
    _ ≤ ∑ a ∈ s, dyadicCarlesonNorm (ν.restrict (f a)) * volume (dyadicCube k m) :=
        Finset.sum_le_sum fun a _ => measure_dyadicCarlesonBox_le _ k m

/-! ### The John–Nirenberg lemma for Carleson measures -/

/-- Per-cube step of the John–Nirenberg lemma: decomposing `R_Q` into the sawtooth and the
subcube boxes yields `ν(R_Q) / |Q| + ‖ν‖_{C,𝒟} η ≤ C₁ + ‖ν‖_{C,𝒟}`. -/
private theorem dyadicCarlesonBox_div_add_mul_le {ν : Measure ((ι → ℝ) × ℝ)} {η C₁ : ℝ≥0∞}
    {k : ℤ} {m : ι → ℤ} {T' : Set (ℤ × (ι → ℤ))}
    (hsub : ∀ p ∈ T', dyadicCube p.1 p.2 ⊆ dyadicCube k m)
    (hdisj : T'.PairwiseDisjoint (fun p => dyadicCube p.1 p.2))
    (hmeas : η * volume (dyadicCube k m) ≤
      volume (dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)))
    (hbox : ν (dyadicCarlesonBox k m \ (⋃ p ∈ T', dyadicCarlesonBox p.1 p.2)) ≤
      C₁ * volume (dyadicCube k m)) :
    ν (dyadicCarlesonBox k m) / volume (dyadicCube k m) + dyadicCarlesonNorm ν * η ≤
      C₁ + dyadicCarlesonNorm ν := by
  set X : ℝ≥0∞ := dyadicCarlesonNorm ν
  have hcount : T'.Countable := Set.to_countable T'
  have hU_meas : MeasurableSet (⋃ p ∈ T', dyadicCube p.1 p.2) :=
    MeasurableSet.biUnion hcount fun p _ => measurableSet_dyadicCube p.1 p.2
  -- Partition `Q` into `Q \ ⋃ Q'` and the disjoint subcubes `Q' ∈ T'`.
  have hvol_sum : volume (dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)) +
      ∑' p : T', volume (dyadicCube p.val.1 p.val.2) = volume (dyadicCube k m) := by
    rw [← measure_biUnion hcount hdisj (fun p _ => measurableSet_dyadicCube p.1 p.2),
      ← measure_union disjoint_sdiff_self_left hU_meas,
      sdiff_union_of_subset (iUnion₂_subset hsub)]
  have hvol_le : η * volume (dyadicCube k m) +
      ∑' p : T', volume (dyadicCube p.val.1 p.val.2) ≤ volume (dyadicCube k m) :=
    (add_le_add_left hmeas _).trans hvol_sum.le
  -- Bound `ν(R_Q)` by the sawtooth plus the sum over subcube Carleson boxes.
  have hν_le : ν (dyadicCarlesonBox k m) ≤
      C₁ * volume (dyadicCube k m) + X * ∑' p : T', volume (dyadicCube p.val.1 p.val.2) := by
    calc
      ν (dyadicCarlesonBox k m)
          ≤ ν (dyadicCarlesonBox k m \ (⋃ p ∈ T', dyadicCarlesonBox p.1 p.2)) +
            ν (⋃ p ∈ T', dyadicCarlesonBox p.1 p.2) :=
        (measure_mono (subset_sdiff_union _ _)).trans (measure_union_le _ _)
      _ ≤ C₁ * volume (dyadicCube k m) + ∑' p : T', ν (dyadicCarlesonBox p.val.1 p.val.2) := by
        refine add_le_add hbox ?_
        rw [biUnion_eq_iUnion]
        exact measure_iUnion_le _
      _ ≤ C₁ * volume (dyadicCube k m) +
            ∑' p : T', X * volume (dyadicCube p.val.1 p.val.2) := by
        gcongr with p
        exact measure_dyadicCarlesonBox_le ν _ _
      _ = C₁ * volume (dyadicCube k m) + X * ∑' p : T', volume (dyadicCube p.val.1 p.val.2) := by
        rw [ENNReal.tsum_mul_left]
  -- Add `X η |Q|` to both sides and divide by `|Q|`.
  have hmul : ν (dyadicCarlesonBox k m) + X * (η * volume (dyadicCube k m)) ≤
      (C₁ + X) * volume (dyadicCube k m) := by
    calc
      ν (dyadicCarlesonBox k m) + X * (η * volume (dyadicCube k m))
          ≤ (C₁ * volume (dyadicCube k m) + X * ∑' p : T', volume (dyadicCube p.val.1 p.val.2)) +
            X * (η * volume (dyadicCube k m)) := by gcongr
      _ = C₁ * volume (dyadicCube k m) +
            X * (η * volume (dyadicCube k m) +
              ∑' p : T', volume (dyadicCube p.val.1 p.val.2)) := by
        rw [add_assoc, mul_add, add_comm (X * _)]
      _ ≤ C₁ * volume (dyadicCube k m) + X * volume (dyadicCube k m) := by gcongr
      _ = (C₁ + X) * volume (dyadicCube k m) := (add_mul _ _ _).symm
  have hpos := (volume_dyadicCube_pos k m).ne'
  have htop := volume_dyadicCube_ne_top k m
  rw [← ENNReal.mul_le_mul_iff_left hpos htop, add_mul, ENNReal.div_mul_cancel hpos htop,
    mul_assoc]
  exact hmul

/-- **John–Nirenberg lemma for Carleson measures (finite-norm form).** Let `ν` be a measure on
`(ι → ℝ) × ℝ` of finite dyadic Carleson norm. If for every dyadic cube `Q` there is a pairwise
disjoint family `T'` of dyadic subcubes of `Q` whose complement in `Q` has measure at least
`η |Q|` (`η ≠ 0`) and whose sawtooth `R_Q \ ⋃_{Q' ∈ T'} R_{Q'}` has `ν`-measure at most
`C₁ |Q|`, then `‖ν‖_{C,𝒟} ≤ C₁ / η`. -/
theorem dyadicCarlesonNorm_le_div_of_sawtooth {ν : Measure ((ι → ℝ) × ℝ)}
    (hfin : dyadicCarlesonNorm ν ≠ ∞) {η C₁ : ℝ≥0∞} (hη : η ≠ 0)
    (hsaw : ∀ k m, ∃ T' : Set (ℤ × (ι → ℤ)),
      (∀ p ∈ T', p.1 ≤ k ∧ dyadicCube p.1 p.2 ⊆ dyadicCube k m) ∧
      T'.PairwiseDisjoint (fun p => dyadicCube p.1 p.2) ∧
      η * volume (dyadicCube k m) ≤
        volume (dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)) ∧
      ν (dyadicCarlesonBox k m \ (⋃ p ∈ T', dyadicCarlesonBox p.1 p.2)) ≤
        C₁ * volume (dyadicCube k m)) :
    dyadicCarlesonNorm ν ≤ C₁ / η := by
  set X : ℝ≥0∞ := dyadicCarlesonNorm ν
  have hη_ne_top : η ≠ ∞ := by
    obtain ⟨T', _, _, hmeas, _⟩ := hsaw 0 0
    have hle : η * volume (dyadicCube (0 : ℤ) (0 : ι → ℤ)) ≤
        volume (dyadicCube (0 : ℤ) (0 : ι → ℤ)) :=
      hmeas.trans (measure_mono sdiff_subset)
    intro htop
    rw [htop, ENNReal.top_mul (volume_dyadicCube_pos 0 0).ne'] at hle
    exact (volume_dyadicCube_ne_top 0 0) (top_unique hle)
  -- Take the supremum over all dyadic cubes, cancel `X < ∞`, and divide by `η`.
  have hX : X + X * η ≤ X + C₁ := by
    rw [add_comm X C₁]
    simp only [X, dyadicCarlesonNorm, ENNReal.iSup_add]
    refine iSup₂_le fun k m => ?_
    obtain ⟨T', hsub, hdisj, hmeas, hbox⟩ := hsaw k m
    exact dyadicCarlesonBox_div_add_mul_le (fun p hp => (hsub p hp).2) hdisj hmeas hbox
  have hmul_le : X * η ≤ C₁ := (ENNReal.add_le_add_iff_left hfin).1 hX
  exact (ENNReal.le_div_iff_mul_le (Or.inl hη) (Or.inl hη_ne_top)).2 hmul_le

/-- **John–Nirenberg lemma for Carleson measures (band-truncation form).** Let `ν` be a measure
on `(ι → ℝ) × ℝ` whose restrictions `ν_δ` to the horizontal strips `{δ ≤ t ≤ δ⁻¹}` have
finite dyadic Carleson norm for every `δ ∈ (0, 1)`. If for every dyadic cube `Q` there is a
pairwise disjoint family `T'` of dyadic subcubes of `Q` with `|Q \ ⋃ Q'| ≥ η |Q|` (`η ≠ 0`)
and `ν(R_Q \ ⋃ R_{Q'}) ≤ C₁ |Q|`, then `‖ν‖_{C,𝒟} ≤ C₁ / η`. -/
theorem dyadicCarlesonNorm_le_div_of_sawtooth_of_forall_restrict {ν : Measure ((ι → ℝ) × ℝ)}
    (hfin : ∀ δ : ℝ, 0 < δ → δ < 1 →
      dyadicCarlesonNorm (ν.restrict (univ ×ˢ Icc δ δ⁻¹)) ≠ ∞)
    {η C₁ : ℝ≥0∞} (hη : η ≠ 0)
    (hsaw : ∀ k m, ∃ T' : Set (ℤ × (ι → ℤ)),
      (∀ p ∈ T', p.1 ≤ k ∧ dyadicCube p.1 p.2 ⊆ dyadicCube k m) ∧
      T'.PairwiseDisjoint (fun p => dyadicCube p.1 p.2) ∧
      η * volume (dyadicCube k m) ≤
        volume (dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)) ∧
      ν (dyadicCarlesonBox k m \ (⋃ p ∈ T', dyadicCarlesonBox p.1 p.2)) ≤
        C₁ * volume (dyadicCube k m)) :
    dyadicCarlesonNorm ν ≤ C₁ / η := by
  -- Apply the finite-norm form to the horizontal strip `{δₙ ≤ t ≤ δₙ⁻¹}` for `δₙ = (n + 2)⁻¹`.
  have hband (n : ℕ) :
      dyadicCarlesonNorm (ν.restrict (univ ×ˢ Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2))) ≤ C₁ / η := by
    have hδ_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hδ_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hfin' :
        dyadicCarlesonNorm (ν.restrict (univ ×ˢ Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2))) ≠ ∞ := by
      simpa only [inv_inv] using hfin _ hδ_pos hδ_lt
    refine dyadicCarlesonNorm_le_div_of_sawtooth hfin' hη fun k m => ?_
    obtain ⟨T', hsub, hdisj, hmeas, hbox⟩ := hsaw k m
    exact ⟨T', hsub, hdisj, hmeas, (Measure.restrict_apply_le _ _).trans hbox⟩
  -- Pass to the limit `n → ∞` by monotone continuity of `ν` on each Carleson box.
  refine dyadicCarlesonNorm_le_iff.2 fun k m => ?_
  let s : ℕ → Set ((ι → ℝ) × ℝ) :=
    fun n => dyadicCarlesonBox k m ∩ (univ ×ˢ Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2))
  have hmono : Monotone s := by
    intro a b hab
    refine inter_subset_inter_right _ (prod_mono Subset.rfl (Icc_subset_Icc ?_ ?_))
    · exact inv_anti₀ (by positivity) (by gcongr)
    · gcongr
  have hunion : ⋃ n, s n = dyadicCarlesonBox k m := by
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) fun p hp => ?_
    have ht : 0 < p.2 := hp.2.1
    obtain ⟨n, hn⟩ := exists_nat_gt (max p.2 p.2⁻¹)
    refine mem_iUnion.2 ⟨n, hp, trivial, ?_, ?_⟩
    · have h1 : p.2⁻¹ < (n : ℝ) + 2 := (le_max_right _ _).trans_lt (hn.trans (by linarith))
      exact (inv_le_comm₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2) ht).2 h1.le
    · exact (le_max_left _ _).trans (hn.le.trans (by linarith))
  rw [← hunion, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hmeas_band : MeasurableSet (univ ×ˢ Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) :
      Set ((ι → ℝ) × ℝ)) := MeasurableSet.univ.prod measurableSet_Icc
  calc
    ν (s n) = ν.restrict (univ ×ˢ Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)) (dyadicCarlesonBox k m) :=
      (Measure.restrict_apply' hmeas_band).symm
    _ ≤ dyadicCarlesonNorm (ν.restrict (univ ×ˢ Icc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2))) *
          volume (dyadicCube k m) := measure_dyadicCarlesonBox_le _ k m
    _ ≤ (C₁ / η) * volume (dyadicCube k m) := by gcongr; exact hband n

/-! ### Comparison with sup-norm and Euclidean Carleson boxes -/

/-- **Dyadic-to-sup-norm Carleson box comparison.** For any `x : ι → ℝ` and `r : ℝ`, the
sup-norm Carleson box `B(x, r) × (0, 2 r]` is covered by at most `2ⁿ` dyadic Carleson boxes of
side length in `[2 r, 4 r)` when `r > 0` (and is empty when `r ≤ 0`), so
`ν(B(x, r) × (0, 2 r]) ≤ 2ⁿ (4 r)ⁿ ‖ν‖_{C,𝒟}`. -/
theorem measure_ball_prod_Ioc_le_dyadicCarlesonNorm (ν : Measure ((ι → ℝ) × ℝ))
    (x : ι → ℝ) (r : ℝ) :
    ν (ball x r ×ˢ Ioc 0 (2 * r)) ≤
      2 ^ Fintype.card ι * ENNReal.ofReal ((4 * r) ^ Fintype.card ι) * dyadicCarlesonNorm ν := by
  by_cases hr : 0 < r
  swap
  · have hEmpty : Ioc (0 : ℝ) (2 * r) = ∅ := Ioc_eq_empty (by linarith)
    simp [hEmpty]
  -- Choose the dyadic level `k = ⌈log₂(2 r)⌉` so that `2 r ≤ 2^k ≤ 4 r`.
  let k : ℤ := ⌈Real.logb 2 (2 * r)⌉
  have h2r : 0 < 2 * r := by positivity
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have hk_ge : 2 * r ≤ (2 : ℝ) ^ k := by
    calc
      2 * r = (2 : ℝ) ^ Real.logb 2 (2 * r) := (Real.rpow_logb two_pos h2ne1 h2r).symm
      _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Int.le_ceil _)
      _ = (2 : ℝ) ^ k := Real.rpow_intCast 2 k
  have hk_le : (2 : ℝ) ^ k ≤ 4 * r := by
    calc
      (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (2 * r) + 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (Int.ceil_lt_add_one _).le
      _ = (2 : ℝ) ^ Real.logb 2 (2 * r) * 2 := by rw [Real.rpow_add two_pos, Real.rpow_one]
      _ = 2 * r * 2 := by rw [Real.rpow_logb two_pos h2ne1 h2r]
      _ = 4 * r := by ring
  -- Cover `ball x r` by at most `2ⁿ` dyadic cubes of level `k` and sum their box measures.
  obtain ⟨Y, hY_card, hY_cov⟩ := exists_card_le_ball_subset_biUnion_dyadicCube x hk_ge
  have hbox_cov : ball x r ×ˢ Ioc 0 (2 * r) ⊆ ⋃ m ∈ Y, dyadicCarlesonBox k m := by
    intro p hp
    obtain ⟨m, hmY, hpm⟩ := mem_iUnion₂.1 (hY_cov hp.1)
    exact mem_iUnion₂.2 ⟨m, hmY, hpm, hp.2.1, hp.2.2.trans hk_ge⟩
  have hvol_le : ∀ m : ι → ℤ,
      volume (dyadicCube k m) ≤ ENNReal.ofReal ((4 * r) ^ Fintype.card ι) := by
    intro m
    rw [volume_dyadicCube]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zpow_pos two_pos k).le hk_le _)
  calc
    ν (ball x r ×ˢ Ioc 0 (2 * r))
        ≤ ν (⋃ m ∈ Y, dyadicCarlesonBox k m) := measure_mono hbox_cov
    _ ≤ ∑ m ∈ Y, ν (dyadicCarlesonBox k m) := measure_biUnion_finset_le Y _
    _ ≤ ∑ m ∈ Y, dyadicCarlesonNorm ν * volume (dyadicCube k m) :=
      Finset.sum_le_sum fun m _ => measure_dyadicCarlesonBox_le ν k m
    _ ≤ ∑ _m ∈ Y, dyadicCarlesonNorm ν * ENNReal.ofReal ((4 * r) ^ Fintype.card ι) := by
      gcongr with m
      exact hvol_le m
    _ = (Y.card : ℝ≥0∞) * (dyadicCarlesonNorm ν * ENNReal.ofReal ((4 * r) ^ Fintype.card ι)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ Fintype.card ι : ℝ≥0∞) *
          (dyadicCarlesonNorm ν * ENNReal.ofReal ((4 * r) ^ Fintype.card ι)) := by
      gcongr
      exact_mod_cast hY_card
    _ = 2 ^ Fintype.card ι * ENNReal.ofReal ((4 * r) ^ Fintype.card ι) * dyadicCarlesonNorm ν := by
      ring

/-- **Dyadic-to-Euclidean Carleson box comparison.** Since a Euclidean ball of radius `r` lies
in the sup-norm ball of the same centre and radius, the Carleson box over a Euclidean ball is
bounded by `2ⁿ (4 r)ⁿ ‖ν‖_{C,𝒟}`. -/
theorem measure_toLp_preimage_ball_prod_Ioc_le_dyadicCarlesonNorm (ν : Measure ((ι → ℝ) × ℝ))
    (x : ι → ℝ) (r : ℝ) :
    ν ((WithLp.toLp 2 ⁻¹' ball (WithLp.toLp 2 x : EuclideanSpace ℝ ι) r) ×ˢ Ioc 0 (2 * r)) ≤
      2 ^ Fintype.card ι * ENNReal.ofReal ((4 * r) ^ Fintype.card ι) * dyadicCarlesonNorm ν := by
  have hsub : (WithLp.toLp 2 ⁻¹' ball (WithLp.toLp 2 x : EuclideanSpace ℝ ι) r) ⊆ ball x r :=
    fun _ hy => PiLp.ball_subset_preimage_ofLp_ball (WithLp.toLp 2 x) r hy
  exact (measure_mono (prod_mono hsub Subset.rfl)).trans
    (measure_ball_prod_Ioc_le_dyadicCarlesonNorm ν x r)

/-! ### Finite cone covering of the unit sphere -/

/-- **Finite cone covering of the unit sphere.** In any proper normed space `E` (such as `ℂⁿ`),
for every `η > 0` there is a finite set `W` of unit vectors such that every nonzero vector
`ζ ∈ E` lies in the `η`-cone `{ζ : ‖‖ζ‖⁻¹ • ζ - w‖ ≤ η}` around some `w ∈ W`. -/
theorem exists_finset_sphere_cone_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {η : ℝ} (hη : 0 < η) :
    ∃ W : Finset E, (∀ w ∈ W, ‖w‖ = 1) ∧
      ∀ ζ : E, ζ ≠ 0 → ∃ w ∈ W, ‖‖ζ‖⁻¹ • ζ - w‖ ≤ η := by
  have hcov : sphere (0 : E) 1 ⊆ ⋃ w ∈ sphere (0 : E) 1, ball w η :=
    fun w hw => mem_iUnion₂.2 ⟨w, hw, mem_ball_self hη⟩
  obtain ⟨W, hWsph, hWfin, hWcov⟩ :=
    (isCompact_sphere (0 : E) 1).elim_finite_subcover_image (fun w _ => isOpen_ball) hcov
  refine ⟨hWfin.toFinset, fun w hw => ?_, fun ζ hζ => ?_⟩
  · have hw' : w ∈ sphere (0 : E) 1 := hWsph (hWfin.mem_toFinset.1 hw)
    simpa [mem_sphere_zero_iff_norm] using hw'
  · have hunit : ‖ζ‖⁻¹ • ζ ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hζ)]
    obtain ⟨w, hwW, hwb⟩ := mem_iUnion₂.1 (hWcov hunit)
    refine ⟨w, hWfin.mem_toFinset.2 hwW, ?_⟩
    rw [mem_ball, dist_eq_norm] at hwb
    exact hwb.le

/-- **Cone reduction for dyadic Carleson norms.** If `W` covers the nonzero vectors of `E` by
`η`-cones and the restriction of `ν` to each cone `{p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η}`
has dyadic Carleson norm at most `B`, then the restriction of `ν` to `{p | γ p ≠ 0}` has
dyadic Carleson norm at most `W.card * B`. -/
theorem dyadicCarlesonNorm_restrict_support_le_of_cone_cover {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure ((ι → ℝ) × ℝ)) (γ : (ι → ℝ) × ℝ → E)
    {W : Finset E} {η : ℝ} {B : ℝ≥0∞}
    (hcov : ∀ ζ : E, ζ ≠ 0 → ∃ w ∈ W, ‖‖ζ‖⁻¹ • ζ - w‖ ≤ η)
    (hcone : ∀ w ∈ W,
      dyadicCarlesonNorm (ν.restrict {p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η}) ≤ B) :
    dyadicCarlesonNorm (ν.restrict {p | γ p ≠ 0}) ≤ W.card * B := by
  have hsub : {p : (ι → ℝ) × ℝ | γ p ≠ 0} ⊆
      ⋃ w ∈ W, {p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η} := by
    intro p hp
    obtain ⟨w, hw, hwp⟩ := hcov (γ p) hp
    exact mem_iUnion₂.2 ⟨w, hw, hp, hwp⟩
  calc
    dyadicCarlesonNorm (ν.restrict {p | γ p ≠ 0})
        ≤ dyadicCarlesonNorm
            (ν.restrict (⋃ w ∈ W, {p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η})) :=
      dyadicCarlesonNorm_mono (Measure.restrict_mono hsub le_rfl)
    _ ≤ ∑ w ∈ W, dyadicCarlesonNorm (ν.restrict {p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η}) :=
      dyadicCarlesonNorm_restrict_biUnion_le W ν _
    _ ≤ ∑ _w ∈ W, B := Finset.sum_le_sum hcone
    _ = W.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

end Fintype

end TauCeti
