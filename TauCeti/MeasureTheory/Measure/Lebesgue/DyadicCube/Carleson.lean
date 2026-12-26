/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import Mathlib.Data.Int.Log
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Dyadic Carleson boxes and the John–Nirenberg lemma for Carleson measures

For a dyadic cube `Q = TauCeti.dyadicCube k m` of side length `2ᵏ` in `ι → ℝ`, its **Carleson
box** in the upper half-space `(ι → ℝ) × ℝ` is `R_Q = Q × (0, 2ᵏ]`
(`TauCeti.dyadicCarlesonBox`). The **dyadic Carleson norm** of a measure `ν` on
`(ι → ℝ) × ℝ` is `‖ν‖_{C,𝒟} = sup_{k, m} ν(R_Q) / |Q|`
(`MeasureTheory.Measure.dyadicCarlesonNorm`).

This file develops the basic API for dyadic Carleson boxes and the dyadic Carleson norm, proves
the John–Nirenberg lemma for Carleson measures (Auscher–Hofmann–Lacey–McIntosh–Tchamitchian)
without any a priori finiteness assumption by iterating the sawtooth decomposition across
generations, compares the dyadic Carleson norm to Carleson boxes over sup-norm and Euclidean
balls, and records the cone reduction for vector-valued Carleson estimates.

## Main declarations

* `TauCeti.dyadicCarlesonBox`: the Carleson box `Q × (0, 2ᵏ]` over a dyadic cube.
* `MeasureTheory.Measure.dyadicCarlesonNorm`: the supremum of `ν(R_Q) / |Q|` over all dyadic
  cubes `Q`.
* `MeasureTheory.Measure.measure_biUnion_dyadicCarlesonBox_le`: the Carleson condition for the
  boxes over an arbitrary family of dyadic cubes.
* `TauCeti.tsum_le_mul_volume_biUnion_dyadicCube`: the Carleson packing condition for weights on the
  dyadic cubes extends from single cubes to arbitrary families.
* `MeasureTheory.Measure.dyadicCarlesonNorm_le_div_of_sawtooth`: the John–Nirenberg lemma for
  Carleson measures.
* `MeasureTheory.Measure.measure_ball_prod_Ioc_le_dyadicCarlesonNorm` and
  `MeasureTheory.Measure.measure_toLp_preimage_ball_prod_Ioc_le_dyadicCarlesonNorm`: comparison of
  sup-norm and Euclidean Carleson boxes with the dyadic Carleson norm.
* `MeasureTheory.Measure.dyadicCarlesonNorm_restrict_support_le_of_cone_cover`: reduction of a
  vector-valued Carleson norm estimate to finitely many `η`-cones.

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

end TauCeti

/-! ### The dyadic Carleson norm -/

namespace MeasureTheory.Measure

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- The **dyadic Carleson norm** of a measure `ν` on `(ι → ℝ) × ℝ`: the supremum of
`ν(R_Q) / |Q|` over all dyadic cubes `Q`. -/
noncomputable def dyadicCarlesonNorm (ν : Measure ((ι → ℝ) × ℝ)) : ℝ≥0∞ :=
  ⨆ (k : ℤ) (m : ι → ℤ), ν (dyadicCarlesonBox k m) / volume (dyadicCube k m)

/-- Definitional unfolding of `dyadicCarlesonNorm`. -/
theorem dyadicCarlesonNorm_def (ν : Measure ((ι → ℝ) × ℝ)) :
    ν.dyadicCarlesonNorm =
      ⨆ (k : ℤ) (m : ι → ℤ), ν (dyadicCarlesonBox k m) / volume (dyadicCube k m) := (rfl)

/-- The dyadic Carleson norm of `ν` is at most `C` if and only if `ν(R_Q) ≤ C |Q|` for every
dyadic cube `Q`. -/
theorem dyadicCarlesonNorm_le_iff {ν : Measure ((ι → ℝ) × ℝ)} {C : ℝ≥0∞} :
    ν.dyadicCarlesonNorm ≤ C ↔
      ∀ k m, ν (dyadicCarlesonBox k m) ≤ C * volume (dyadicCube k m) := by
  simp only [dyadicCarlesonNorm, iSup_le_iff]
  refine forall₂_congr fun k m => ?_
  exact ENNReal.div_le_iff_le_mul (Or.inl (volume_dyadicCube_pos k m).ne')
    (Or.inl (volume_dyadicCube_ne_top k m))

/-- Every dyadic Carleson box satisfies `ν(R_Q) ≤ ‖ν‖_{C,𝒟} |Q|`. -/
theorem measure_dyadicCarlesonBox_le (ν : Measure ((ι → ℝ) × ℝ)) (k : ℤ) (m : ι → ℤ) :
    ν (dyadicCarlesonBox k m) ≤ ν.dyadicCarlesonNorm * volume (dyadicCube k m) :=
  dyadicCarlesonNorm_le_iff.1 le_rfl k m

/-- The zero measure has dyadic Carleson norm zero. -/
@[simp]
theorem dyadicCarlesonNorm_zero : (0 : Measure ((ι → ℝ) × ℝ)).dyadicCarlesonNorm = 0 := by
  simp [dyadicCarlesonNorm]

/-- The dyadic Carleson norm is monotone in the measure. -/
theorem dyadicCarlesonNorm_mono {ν₁ ν₂ : Measure ((ι → ℝ) × ℝ)} (h : ν₁ ≤ ν₂) :
    ν₁.dyadicCarlesonNorm ≤ ν₂.dyadicCarlesonNorm :=
  dyadicCarlesonNorm_le_iff.2 fun k m =>
    (h _).trans (ν₂.measure_dyadicCarlesonBox_le k m)

/-- Restricting a measure does not increase its dyadic Carleson norm. -/
theorem dyadicCarlesonNorm_restrict_le (ν : Measure ((ι → ℝ) × ℝ)) (s : Set ((ι → ℝ) × ℝ)) :
    (ν.restrict s).dyadicCarlesonNorm ≤ ν.dyadicCarlesonNorm :=
  dyadicCarlesonNorm_mono Measure.restrict_le_self

/-- Subadditivity of the dyadic Carleson norm. -/
theorem dyadicCarlesonNorm_add_le (ν₁ ν₂ : Measure ((ι → ℝ) × ℝ)) :
    (ν₁ + ν₂).dyadicCarlesonNorm ≤ ν₁.dyadicCarlesonNorm + ν₂.dyadicCarlesonNorm := by
  refine dyadicCarlesonNorm_le_iff.2 fun k m => ?_
  rw [FunLike.coe_add, Pi.add_apply, add_mul]
  exact add_le_add (ν₁.measure_dyadicCarlesonBox_le k m) (ν₂.measure_dyadicCarlesonBox_le k m)

/-- Positive homogeneity of the dyadic Carleson norm. -/
@[simp]
theorem dyadicCarlesonNorm_smul (c : ℝ≥0∞) (ν : Measure ((ι → ℝ) × ℝ)) :
    (c • ν).dyadicCarlesonNorm = c * ν.dyadicCarlesonNorm := by
  simp only [dyadicCarlesonNorm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.mul_iSup]
  refine iSup_congr fun k => iSup_congr fun m => ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]

/-- Finite subadditivity of the dyadic Carleson norm. -/
theorem dyadicCarlesonNorm_sum_le {α : Type*} (s : Finset α)
    (ν : α → Measure ((ι → ℝ) × ℝ)) :
    (∑ a ∈ s, ν a).dyadicCarlesonNorm ≤ ∑ a ∈ s, (ν a).dyadicCarlesonNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dyadicCarlesonNorm_add_le _ _).trans (by gcongr)

/-- Subadditivity of the dyadic Carleson norm under restriction to a finite union. -/
theorem dyadicCarlesonNorm_restrict_biUnion_le {α : Type*} (s : Finset α)
    (ν : Measure ((ι → ℝ) × ℝ)) (f : α → Set ((ι → ℝ) × ℝ)) :
    (ν.restrict (⋃ a ∈ s, f a)).dyadicCarlesonNorm ≤
      ∑ a ∈ s, (ν.restrict (f a)).dyadicCarlesonNorm := by
  refine dyadicCarlesonNorm_le_iff.2 fun k m => ?_
  rw [Finset.sum_mul, Measure.restrict_apply (measurableSet_dyadicCarlesonBox k m)]
  calc
    ν (dyadicCarlesonBox k m ∩ ⋃ a ∈ s, f a)
        = ν (⋃ a ∈ s, dyadicCarlesonBox k m ∩ f a) := by rw [inter_iUnion₂]
    _ ≤ ∑ a ∈ s, ν (dyadicCarlesonBox k m ∩ f a) := measure_biUnion_finset_le _ _
    _ = ∑ a ∈ s, ν.restrict (f a) (dyadicCarlesonBox k m) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Measure.restrict_apply (measurableSet_dyadicCarlesonBox k m)]
    _ ≤ ∑ a ∈ s, (ν.restrict (f a)).dyadicCarlesonNorm * volume (dyadicCube k m) :=
        Finset.sum_le_sum fun a _ => (ν.restrict (f a)).measure_dyadicCarlesonBox_le k m

/-- **The Carleson condition on unions of dyadic cubes.** For every measure `ν` on `(ι → ℝ) × ℝ`
and every set `T` of dyadic cubes, `ν(⋃_{Q ∈ T} R_Q) ≤ ‖ν‖_{C,𝒟} |⋃_{Q ∈ T} Q|`. -/
theorem measure_biUnion_dyadicCarlesonBox_le (ν : Measure ((ι → ℝ) × ℝ))
    (T : Set (ℤ × (ι → ℤ))) :
    ν (⋃ q ∈ T, dyadicCarlesonBox q.1 q.2) ≤
      ν.dyadicCarlesonNorm * volume (⋃ q ∈ T, dyadicCube q.1 q.2) := by
  classical
  -- In a finite family, a cube of least level lies in another cube or is disjoint from all others.
  have key (s : Finset T) : ν (⋃ q ∈ s, dyadicCarlesonBox q.val.1 q.val.2) ≤
      ν.dyadicCarlesonNorm * volume (⋃ q ∈ s, dyadicCube q.val.1 q.val.2) := by
    induction s using Finset.induction_on_min_value (fun q : T => q.val.1) with
    | empty => simp
    | insert q s _ hmin ih =>
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
      by_cases h : ∃ q' ∈ s, dyadicCube q.val.1 q.val.2 ⊆ dyadicCube q'.val.1 q'.val.2
      · obtain ⟨q', hq', hsub⟩ := h
        rw [union_eq_right.2 (subset_iUnion₂_of_subset q' hq'
          (dyadicCarlesonBox_subset_dyadicCarlesonBox (hmin q' hq') hsub))]
        exact ih.trans (by gcongr; exact subset_union_right)
      · push Not at h
        rw [measure_union' (disjoint_iUnion₂_right.2 fun q' hq' =>
          (dyadicCube_subset_or_disjoint (hmin q' hq') _ _).resolve_left (h q' hq'))
          (measurableSet_dyadicCube _ _), mul_add]
        exact (measure_union_le _ _).trans (add_le_add (ν.measure_dyadicCarlesonBox_le _ _) ih)
  have hdir : Directed (· ⊆ ·) fun s : Finset T => ⋃ q ∈ s, dyadicCarlesonBox q.val.1 q.val.2 :=
    directed_of_isDirected_le fun _ _ h => biUnion_subset_biUnion_left (Finset.coe_subset.2 h)
  rw [biUnion_eq_iUnion, iUnion_eq_iUnion_finset, hdir.measure_iUnion]
  refine iSup_le fun s => (key s).trans ?_
  gcongr
  rw [biUnion_eq_iUnion T]
  exact iUnion₂_subset_iUnion _ _

/-- **The Carleson packing condition on families of dyadic cubes.** If `∑_{Q' ⊆ Q} a_{Q'} ≤ A |Q|`
for every dyadic cube `Q`, then `∑_{Q ∈ T} a_Q ≤ A |⋃_{Q ∈ T} Q|` for every set `T` of dyadic
cubes. -/
theorem _root_.TauCeti.tsum_le_mul_volume_biUnion_dyadicCube {a : ℤ × (ι → ℤ) → ℝ≥0∞} {A : ℝ≥0∞}
    (ha : ∀ k m, ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube k m}, a q ≤
      A * volume (dyadicCube k m)) (T : Set (ℤ × (ι → ℤ))) :
    ∑' q : T, a q ≤ A * volume (⋃ q ∈ T, dyadicCube q.1 q.2) := by
  -- Put the mass `a_Q` at a point of the Carleson box of `Q` that is in no box of lower level.
  let z : ℤ × (ι → ℤ) → (ι → ℝ) × ℝ := fun q => (fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1, 2 ^ q.1)
  let ν := Measure.sum fun q => a q • Measure.dirac (z q)
  have hν {S : Set ((ι → ℝ) × ℝ)} (hS : MeasurableSet S) : ν S = ∑' q : z ⁻¹' S, a q := by
    rw [tsum_subtype, Measure.sum_apply _ hS]
    refine tsum_congr fun q => ?_
    rw [_root_.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    by_cases h : z q ∈ S <;> simp [h]
  have hA : ν.dyadicCarlesonNorm ≤ A := by
    refine Measure.dyadicCarlesonNorm_le_iff.2 fun k m => ?_
    rw [hν (measurableSet_dyadicCarlesonBox k m)]
    refine (tsum_mono_subtype a fun q hq => ?_).trans (ha k m)
    obtain ⟨hqm, -, hqk⟩ := mem_dyadicCarlesonBox.1 (mem_preimage.1 hq)
    have h := dyadicCube_subset_dyadicCube ((zpow_le_zpow_iff_right₀ one_lt_two).1 hqk)
      (centre_mem_dyadicCube q.1 q.2)
    rwa [mem_dyadicCube.1 hqm] at h
  have hT : T ⊆ z ⁻¹' ⋃ q ∈ T, dyadicCarlesonBox q.1 q.2 := fun q hq => mem_biUnion hq <|
    mem_dyadicCarlesonBox.2 ⟨centre_mem_dyadicCube q.1 q.2, zpow_pos two_pos q.1, le_rfl⟩
  calc ∑' q : T, a q ≤ ν (⋃ q ∈ T, dyadicCarlesonBox q.1 q.2) :=
        (tsum_mono_subtype a hT).trans_eq (hν (.biUnion T.to_countable
          fun q _ => measurableSet_dyadicCarlesonBox q.1 q.2)).symm
    _ ≤ A * _ := (ν.measure_biUnion_dyadicCarlesonBox_le T).trans (by gcongr)

/-! ### The John–Nirenberg lemma for Carleson measures -/

/-- Any subcube `Q'` in a sawtooth family `T'` with `|Q \ ⋃ T'| ≥ η |Q|` (`η ≠ 0`) has strictly
smaller dyadic level than `Q`. -/
private theorem sawtooth_subcube_level_lt {η : ℝ≥0∞} (hη : η ≠ 0) {k : ℤ} {m : ι → ℤ}
    {T' : Set (ℤ × (ι → ℤ))} (hsub : ∀ p ∈ T', dyadicCube p.1 p.2 ⊆ dyadicCube k m)
    (hmeas : η * volume (dyadicCube k m) ≤
      volume (dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)))
    {p : ℤ × (ι → ℤ)} (hp : p ∈ T') : p.1 < k := by
  have hQ_pos : 0 < volume (dyadicCube k m) := volume_dyadicCube_pos k m
  have hgood_pos : 0 < volume (dyadicCube k m \ (⋃ q ∈ T', dyadicCube q.1 q.2)) :=
    (ENNReal.mul_pos hη hQ_pos.ne').trans_le hmeas
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    have hU : (⋃ q ∈ T', dyadicCube q.1 q.2) = univ :=
      eq_univ_of_subset (subset_biUnion_of_mem hp) (dyadicCube_eq_univ p.1 p.2)
    rw [hU] at hgood_pos
    simp at hgood_pos
  have hdisj_p : Disjoint (dyadicCube p.1 p.2)
      (dyadicCube k m \ (⋃ q ∈ T', dyadicCube q.1 q.2)) :=
    disjoint_left.2 fun x hxp hx => hx.2 (mem_iUnion₂.2 ⟨p, hp, hxp⟩)
  have hsum_le : volume (dyadicCube p.1 p.2) +
      volume (dyadicCube k m \ (⋃ q ∈ T', dyadicCube q.1 q.2)) ≤ volume (dyadicCube k m) := by
    rw [← measure_union hdisj_p ((measurableSet_dyadicCube k m).diff
      (MeasurableSet.biUnion (Set.to_countable T') fun q _ => measurableSet_dyadicCube q.1 q.2))]
    exact measure_mono (union_subset (hsub p hp) sdiff_subset)
  have hvol_lt : volume (dyadicCube p.1 p.2) < volume (dyadicCube k m) :=
    lt_of_lt_of_le (ENNReal.lt_add_right (volume_dyadicCube_ne_top p.1 p.2) hgood_pos.ne') hsum_le
  by_contra hle
  push Not at hle
  have hvol_ge : volume (dyadicCube k m) ≤ volume (dyadicCube p.1 p.2) := by
    rw [volume_dyadicCube, volume_dyadicCube]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zpow_pos two_pos k).le
      (zpow_le_zpow_right₀ one_le_two hle) _)
  exact not_lt_of_ge hvol_ge hvol_lt

/-- Generation-`n` volume contraction for an iterated sawtooth family `T'`: if each step
leaves complement measure at least `η |Q|`, then the `n`-th generation has total volume at most
`(1 - η)^n |Q|`. -/
private theorem sawtooth_gen_vol_le {η : ℝ≥0∞} (hη_le_one : η ≤ 1)
    {T' : ℤ → (ι → ℤ) → Set (ℤ × (ι → ℤ))}
    (hsub : ∀ k m, ∀ p ∈ T' k m, dyadicCube p.1 p.2 ⊆ dyadicCube k m)
    (hdisj : ∀ k m, (T' k m).PairwiseDisjoint (fun p => dyadicCube p.1 p.2))
    (hmeas : ∀ k m, η * volume (dyadicCube k m) ≤
      volume (dyadicCube k m \ (⋃ p ∈ T' k m, dyadicCube p.1 p.2)))
    (k : ℤ) (m : ι → ℤ) (n : ℕ) :
    let gen : ℕ → Set (ℤ × (ι → ℤ)) := Nat.rec {(k, m)} fun _ S => ⋃ p ∈ S, T' p.1 p.2
    ∑' p : gen n, volume (dyadicCube p.val.1 p.val.2) ≤
      (1 - η) ^ n * volume (dyadicCube k m) := by
  intro gen
  -- Single-step volume contraction: disjoint subcubes have total volume at most `(1 - η) |Q|`.
  have hstep (j : ℤ) (l : ι → ℤ) :
      ∑' q : T' j l, volume (dyadicCube q.val.1 q.val.2) ≤
        (1 - η) * volume (dyadicCube j l) := by
    have hcount : (T' j l).Countable := Set.to_countable _
    have hU_meas : MeasurableSet (⋃ q ∈ T' j l, dyadicCube q.1 q.2) :=
      MeasurableSet.biUnion hcount fun q _ => measurableSet_dyadicCube q.1 q.2
    have hpart : volume (dyadicCube j l \ (⋃ q ∈ T' j l, dyadicCube q.1 q.2)) +
        ∑' q : T' j l, volume (dyadicCube q.val.1 q.val.2) = volume (dyadicCube j l) := by
      rw [← measure_biUnion hcount (hdisj j l) (fun q _ => measurableSet_dyadicCube q.1 q.2),
        ← measure_union disjoint_sdiff_self_left hU_meas,
        sdiff_union_of_subset (iUnion₂_subset (hsub j l))]
    have hadd : η * volume (dyadicCube j l) + ∑' q : T' j l, volume (dyadicCube q.val.1 q.val.2) ≤
        η * volume (dyadicCube j l) + (1 - η) * volume (dyadicCube j l) := by
      rw [← add_mul, add_tsub_cancel_of_le hη_le_one, one_mul]
      exact (add_le_add_left (hmeas j l) _).trans hpart.le
    exact (ENNReal.add_le_add_iff_left
      (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hη_le_one)
        (volume_dyadicCube_ne_top j l))).1 hadd
  -- Induct on the generation `n`, bounding the union sum via `tsum_biUnion_le_tsum`.
  induction n with
  | zero => simp [gen]
  | succ n ih =>
    have hsucc : gen (n + 1) = ⋃ p ∈ gen n, T' p.1 p.2 := rfl
    calc
      ∑' q : gen (n + 1), volume (dyadicCube q.val.1 q.val.2)
          ≤ ∑' p : gen n, ∑' q : T' p.val.1 p.val.2, volume (dyadicCube q.val.1 q.val.2) := by
            rw [hsucc]
            exact tsum_biUnion_le_tsum (fun q => volume (dyadicCube q.1 q.2)) (gen n)
              (fun p => T' p.1 p.2)
      _ ≤ ∑' p : gen n, (1 - η) * volume (dyadicCube p.val.1 p.val.2) :=
            tsum_le_tsum fun p => hstep p.val.1 p.val.2
      _ = (1 - η) * ∑' p : gen n, volume (dyadicCube p.val.1 p.val.2) := ENNReal.tsum_mul_left
      _ ≤ (1 - η) * ((1 - η) ^ n * volume (dyadicCube k m)) := by gcongr
      _ = (1 - η) ^ (n + 1) * volume (dyadicCube k m) := by rw [pow_succ', mul_assoc]

/-- Every point of `R_Q` falls into the sawtooth of some generation when each step strictly
decreases dyadic levels. -/
private theorem sawtooth_box_subset_iUnion {η : ℝ≥0∞} (hη : η ≠ 0)
    {T' : ℤ → (ι → ℤ) → Set (ℤ × (ι → ℤ))}
    (hsub : ∀ k m, ∀ p ∈ T' k m, dyadicCube p.1 p.2 ⊆ dyadicCube k m)
    (hmeas : ∀ k m, η * volume (dyadicCube k m) ≤
      volume (dyadicCube k m \ (⋃ p ∈ T' k m, dyadicCube p.1 p.2)))
    (k : ℤ) (m : ι → ℤ) :
    let gen : ℕ → Set (ℤ × (ι → ℤ)) := Nat.rec {(k, m)} fun _ S => ⋃ p ∈ S, T' p.1 p.2
    dyadicCarlesonBox k m ⊆
      ⋃ n : ℕ, ⋃ p ∈ gen n,
        dyadicCarlesonBox p.1 p.2 \ (⋃ q ∈ T' p.1 p.2, dyadicCarlesonBox q.1 q.2) := by
  intro gen z hz
  -- Each generation strictly decreases dyadic levels.
  have hgen_level : ∀ n, ∀ p ∈ gen n, p.1 ≤ k - n := by
    intro n
    induction n with
    | zero =>
      intro p hp
      have : p = (k, m) := hp
      simp [this]
    | succ n ih =>
      intro p hp
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hp
      have hlt : p.1 < q.1 := sawtooth_subcube_level_lt hη (hsub q.1 q.2) (hmeas q.1 q.2) hpq
      have hqle := ih q hq
      omega
  -- If `z` avoids every sawtooth, it descends through all generations, forcing `z.2 ≤ 2^{k - n}`.
  by_contra hnot
  have hdesc : ∀ n : ℕ, ∃ p ∈ gen n, z ∈ dyadicCarlesonBox p.1 p.2 := by
    intro n
    induction n with
    | zero => exact ⟨(k, m), rfl, hz⟩
    | succ n ih =>
      obtain ⟨p, hp, hzp⟩ := ih
      have hnot_saw :
          z ∉ dyadicCarlesonBox p.1 p.2 \ (⋃ q ∈ T' p.1 p.2, dyadicCarlesonBox q.1 q.2) :=
        fun hs => hnot (mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨p, hp, hs⟩⟩)
      have hmemU : z ∈ ⋃ q ∈ T' p.1 p.2, dyadicCarlesonBox q.1 q.2 := by
        by_contra hnu
        exact hnot_saw ⟨hzp, hnu⟩
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hmemU
      exact ⟨q, mem_iUnion₂.2 ⟨p, hp, hq⟩, hzq⟩
  have ht : 0 < z.2 := hz.2.1
  obtain ⟨n, hn⟩ := exists_nat_gt (2 ^ k / z.2)
  obtain ⟨p, hp, hzp⟩ := hdesc n
  have hzt : z.2 ≤ (2 : ℝ) ^ (k - n : ℤ) :=
    hzp.2.2.trans (zpow_le_zpow_right₀ one_le_two (hgen_level n p hp))
  have hpow : (2 : ℝ) ^ (k - n : ℤ) = (2 : ℝ) ^ k / (2 : ℝ) ^ n := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast]
  have hlt_n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h2n : (2 : ℝ) ^ k / z.2 < (2 : ℝ) ^ n := hn.trans hlt_n
  rw [div_lt_iff₀ ht, ← div_lt_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at h2n
  linarith

/-- **John–Nirenberg lemma for Carleson measures.** Let `ν` be a measure on `(ι → ℝ) × ℝ`. If
for every dyadic cube `Q` there is a pairwise disjoint family `T'` of dyadic subcubes of `Q`
whose complement in `Q` has measure at least `η |Q|` (`η ≠ 0`) and whose sawtooth
`R_Q \ ⋃_{Q' ∈ T'} R_{Q'}` has `ν`-measure at most `C₁ |Q|`, then `‖ν‖_{C,𝒟} ≤ C₁ / η`. -/
theorem dyadicCarlesonNorm_le_div_of_sawtooth (ν : Measure ((ι → ℝ) × ℝ))
    {η C₁ : ℝ≥0∞} (hη : η ≠ 0)
    (hsaw : ∀ k m, ∃ T' : Set (ℤ × (ι → ℤ)),
      (∀ p ∈ T', dyadicCube p.1 p.2 ⊆ dyadicCube k m) ∧
      T'.PairwiseDisjoint (fun p => dyadicCube p.1 p.2) ∧
      η * volume (dyadicCube k m) ≤
        volume (dyadicCube k m \ (⋃ p ∈ T', dyadicCube p.1 p.2)) ∧
      ν (dyadicCarlesonBox k m \ (⋃ p ∈ T', dyadicCarlesonBox p.1 p.2)) ≤
        C₁ * volume (dyadicCube k m)) :
    ν.dyadicCarlesonNorm ≤ C₁ / η := by
  classical
  choose T' hsub hdisj hmeas hbox using hsaw
  have hη_le_one : η ≤ 1 := by
    have hle : η * volume (dyadicCube (0 : ℤ) (0 : ι → ℤ)) ≤
        1 * volume (dyadicCube (0 : ℤ) (0 : ι → ℤ)) := by
      simpa only [one_mul] using (hmeas 0 0).trans (measure_mono sdiff_subset)
    exact (ENNReal.mul_le_mul_iff_left (volume_dyadicCube_pos 0 0).ne'
      (volume_dyadicCube_ne_top 0 0)).1 hle
  refine dyadicCarlesonNorm_le_iff.2 fun k m => ?_
  let gen : ℕ → Set (ℤ × (ι → ℤ)) := Nat.rec {(k, m)} fun _ S => ⋃ p ∈ S, T' p.1 p.2
  calc
    ν (dyadicCarlesonBox k m)
        ≤ ∑' n : ℕ, ν (⋃ p ∈ gen n,
            dyadicCarlesonBox p.1 p.2 \ (⋃ q ∈ T' p.1 p.2, dyadicCarlesonBox q.1 q.2)) :=
          (measure_mono (sawtooth_box_subset_iUnion hη hsub hmeas k m)).trans (measure_iUnion_le _)
    _ ≤ ∑' n : ℕ, ∑' p : gen n,
          ν (dyadicCarlesonBox p.val.1 p.val.2 \
            (⋃ q ∈ T' p.val.1 p.val.2, dyadicCarlesonBox q.1 q.2)) := by
          refine tsum_le_tsum fun n => ?_
          rw [biUnion_eq_iUnion]
          exact measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ∑' p : gen n, C₁ * volume (dyadicCube p.val.1 p.val.2) :=
          tsum_le_tsum fun n => tsum_le_tsum fun p => hbox p.val.1 p.val.2
    _ = ∑' n : ℕ, C₁ * ∑' p : gen n, volume (dyadicCube p.val.1 p.val.2) := by
          simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' n : ℕ, C₁ * ((1 - η) ^ n * volume (dyadicCube k m)) :=
          tsum_le_tsum fun n =>
            mul_le_mul_right (sawtooth_gen_vol_le hη_le_one hsub hdisj hmeas k m n) C₁
    _ = C₁ * ((∑' n : ℕ, (1 - η) ^ n) * volume (dyadicCube k m)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = C₁ / η * volume (dyadicCube k m) := by
          rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hη_le_one,
            ENNReal.div_eq_inv_mul]
          ring

/-! ### Comparison with sup-norm and Euclidean Carleson boxes -/

/-- **Dyadic-to-sup-norm Carleson box comparison.** For any `x : ι → ℝ` and `r : ℝ`, the
sup-norm Carleson box `B(x, r) × (0, 2 r]` is covered by at most `2ⁿ` dyadic Carleson boxes of
side length in `[2 r, 4 r)` when `r > 0` (and is empty when `r ≤ 0`), so
`ν(B(x, r) × (0, 2 r]) ≤ 2ⁿ (4 r)ⁿ ‖ν‖_{C,𝒟}`. -/
theorem measure_ball_prod_Ioc_le_dyadicCarlesonNorm (ν : Measure ((ι → ℝ) × ℝ))
    (x : ι → ℝ) (r : ℝ) :
    ν (ball x r ×ˢ Ioc 0 (2 * r)) ≤
      2 ^ Fintype.card ι * ENNReal.ofReal ((4 * r) ^ Fintype.card ι) * ν.dyadicCarlesonNorm := by
  by_cases hr : 0 < r
  swap
  · have hEmpty : Ioc (0 : ℝ) (2 * r) = ∅ := Ioc_eq_empty (by linarith)
    simp [hEmpty]
  -- Choose the dyadic level `k = Int.clog 2 (2 * r)` so that `2 r ≤ 2^k < 4 r`.
  let k : ℤ := Int.clog 2 (2 * r)
  have h2r : 0 < 2 * r := by positivity
  have hk_ge : 2 * r ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Int.self_le_zpow_clog (by decide : 1 < 2) (2 * r)
  have hk_le : (2 : ℝ) ^ k ≤ 4 * r := by
    have hlt : (2 : ℝ) ^ (k - 1) < 2 * r := by
      exact_mod_cast Int.zpow_pred_clog_lt_self (by decide : 1 < 2) h2r
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← zpow_add_one₀ two_ne_zero, sub_add_cancel]
    linarith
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
    _ ≤ ∑ m ∈ Y, ν.dyadicCarlesonNorm * volume (dyadicCube k m) :=
      Finset.sum_le_sum fun m _ => ν.measure_dyadicCarlesonBox_le k m
    _ ≤ ∑ _m ∈ Y, ν.dyadicCarlesonNorm * ENNReal.ofReal ((4 * r) ^ Fintype.card ι) := by
      gcongr with m
      exact hvol_le m
    _ = (Y.card : ℝ≥0∞) * (ν.dyadicCarlesonNorm * ENNReal.ofReal ((4 * r) ^ Fintype.card ι)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ Fintype.card ι : ℝ≥0∞) *
          (ν.dyadicCarlesonNorm * ENNReal.ofReal ((4 * r) ^ Fintype.card ι)) := by
      gcongr
      exact_mod_cast hY_card
    _ = 2 ^ Fintype.card ι * ENNReal.ofReal ((4 * r) ^ Fintype.card ι) * ν.dyadicCarlesonNorm := by
      ring

/-- **Dyadic-to-Euclidean Carleson box comparison.** Since a Euclidean ball of radius `r` lies
in the sup-norm ball of the same centre and radius, the Carleson box over a Euclidean ball is
bounded by `2ⁿ (4 r)ⁿ ‖ν‖_{C,𝒟}`. -/
theorem measure_toLp_preimage_ball_prod_Ioc_le_dyadicCarlesonNorm (ν : Measure ((ι → ℝ) × ℝ))
    (x : ι → ℝ) (r : ℝ) :
    ν ((WithLp.toLp 2 ⁻¹' ball (WithLp.toLp 2 x : EuclideanSpace ℝ ι) r) ×ˢ Ioc 0 (2 * r)) ≤
      2 ^ Fintype.card ι * ENNReal.ofReal ((4 * r) ^ Fintype.card ι) * ν.dyadicCarlesonNorm := by
  have hsub : (WithLp.toLp 2 ⁻¹' ball (WithLp.toLp 2 x : EuclideanSpace ℝ ι) r) ⊆ ball x r :=
    fun _ hy => PiLp.ball_subset_preimage_ofLp_ball (WithLp.toLp 2 x) r hy
  exact (measure_mono (Set.prod_mono hsub Subset.rfl)).trans
    (ν.measure_ball_prod_Ioc_le_dyadicCarlesonNorm x r)

/-! ### Cone reduction for dyadic Carleson norms -/

/-- **Cone reduction for dyadic Carleson norms.** If `W` covers the nonzero vectors of `E` by
`η`-cones and the restriction of `ν` to each cone `{p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η}`
has dyadic Carleson norm at most `B`, then the restriction of `ν` to `{p | γ p ≠ 0}` has
dyadic Carleson norm at most `W.card * B`. -/
theorem dyadicCarlesonNorm_restrict_support_le_of_cone_cover {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure ((ι → ℝ) × ℝ)) (γ : (ι → ℝ) × ℝ → E)
    {W : Finset E} {η : ℝ} {B : ℝ≥0∞}
    (hcov : ∀ ζ : E, ζ ≠ 0 → ∃ w ∈ W, ‖‖ζ‖⁻¹ • ζ - w‖ ≤ η)
    (hcone : ∀ w ∈ W,
      (ν.restrict {p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η}).dyadicCarlesonNorm ≤ B) :
    (ν.restrict {p | γ p ≠ 0}).dyadicCarlesonNorm ≤ W.card * B := by
  have hsub : {p : (ι → ℝ) × ℝ | γ p ≠ 0} ⊆
      ⋃ w ∈ W, {p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η} := by
    intro p hp
    obtain ⟨w, hw, hwp⟩ := hcov (γ p) hp
    exact mem_iUnion₂.2 ⟨w, hw, hp, hwp⟩
  calc
    (ν.restrict {p | γ p ≠ 0}).dyadicCarlesonNorm
        ≤ (ν.restrict (⋃ w ∈ W, {p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η})).dyadicCarlesonNorm :=
      dyadicCarlesonNorm_mono (Measure.restrict_mono hsub le_rfl)
    _ ≤ ∑ w ∈ W, (ν.restrict {p | γ p ≠ 0 ∧ ‖‖γ p‖⁻¹ • γ p - w‖ ≤ η}).dyadicCarlesonNorm :=
      dyadicCarlesonNorm_restrict_biUnion_le W ν _
    _ ≤ ∑ _w ∈ W, B := Finset.sum_le_sum hcone
    _ = W.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

end MeasureTheory.Measure
