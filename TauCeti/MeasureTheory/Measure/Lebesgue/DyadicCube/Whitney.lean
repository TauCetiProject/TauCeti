/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Order.Interval.Set.Union
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.WLOG

/-!
# Dyadic Whitney cubes in frequency space

The half-open cubic shell between radii `2 ^ k` and `2 ^ (k + 1)` is a disjoint union
of cubes of side `2 ^ k`. A shape is a vector with entries in `Fin 4`, interpreted as
lower corners with coordinates `-2, -1, 0, 1`, excluding the central shapes whose
coordinates are all `-1` or `0`. There are exactly `2 ^ d * (2 ^ d - 1)` shapes.

Each shape has a coordinate separated from zero. The same coordinate works at every
scale, as required when localizing Fourier multipliers to rectangular frequency bands.
Half-open boundaries give unique membership even on the coordinate faces. The cubes use
`TauCeti.dyadicCube`; only their finite set of positions is new.

A dilation by `2 ^ j` composed with reflections of some coordinates maps each open Whitney cube
into an open Whitney cube, whose shape reverses the indices of the reflected coordinates
(`TauCeti.mem_interior_dyadicCube_reflectDyadicWhitneyShape`); reflections map noncentral
shapes to noncentral shapes (`TauCeti.reflectDyadicWhitneyShape_mem_dyadicWhitneyShapes`).

A point of a noncentral Whitney cube determines its scale and its shape
(`TauCeti.eq_and_eq_of_mem_dyadicCube_whitneyPosition`). Dividing by the side length `2 ^ k`
places each coordinate of a Whitney cube in a unit interval depending only on its shape
(`TauCeti.div_mem_Ico_of_mem_dyadicCube_whitneyPosition`).

In finite dimension a frequency none of whose coordinates has absolute value `2 ^ k` is not on
the frontier of the central cube of radius `2 ^ k`, and similarly for the shells
(`TauCeti.notMem_frontier_dyadicFrequencyCube`, `TauCeti.notMem_frontier_dyadicFrequencyShell`):
such frequencies are continuity points of the corresponding frequency projections.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5, pp. 434–446.
-/

public noncomputable section

open Set

namespace TauCeti

variable {ι : Type*}

/-- The half-open cube centered at zero with coordinate radius `2 ^ k`. -/
def dyadicFrequencyCube (k : ℤ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun _ ↦ Ico (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k)

/-- The central frequency cube is a product of half-open intervals. -/
theorem dyadicFrequencyCube_eq_pi (k : ℤ) :
    dyadicFrequencyCube (ι := ι) k =
      Set.pi univ fun _ ↦ Ico (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k) := (rfl)

/-- The cubic frequency shell with inner radius `2 ^ k` and outer radius `2 ^ (k + 1)`. -/
def dyadicFrequencyShell (k : ℤ) : Set (ι → ℝ) :=
  dyadicFrequencyCube (k + 1) \ dyadicFrequencyCube k

/-- A cubic frequency shell is the difference of the outer and inner central cubes. -/
theorem dyadicFrequencyShell_eq_sdiff (k : ℤ) :
    dyadicFrequencyShell (ι := ι) k =
      dyadicFrequencyCube (k + 1) \ dyadicFrequencyCube k := (rfl)

/-- The integer position of a shape in the standard dyadic grid. The four indices
`0, 1, 2, 3` correspond to lower-corner coordinates `-2, -1, 0, 1`. -/
def dyadicWhitneyPosition (s : ι → Fin 4) : ι → ℤ := fun i ↦ (s i : ℤ) - 2

/-- The integer coordinate represented by a shape index. -/
@[simp] theorem dyadicWhitneyPosition_apply (s : ι → Fin 4) (i : ι) :
    dyadicWhitneyPosition s i = (s i : ℤ) - 2 := (rfl)

/-- Different shapes have different positions in the dyadic grid. -/
theorem dyadicWhitneyPosition_injective : Function.Injective (dyadicWhitneyPosition (ι := ι)) := by
  intro s t h
  funext i
  have hi := congrFun h i
  simp only [dyadicWhitneyPosition_apply, sub_left_inj] at hi
  exact Fin.ext (by exact_mod_cast hi)

/-- Membership in the central frequency cube is a coordinatewise half-open bound. -/
@[simp] theorem mem_dyadicFrequencyCube {k : ℤ} {x : ι → ℝ} :
    x ∈ dyadicFrequencyCube k ↔ ∀ i, -(2 : ℝ) ^ k ≤ x i ∧ x i < (2 : ℝ) ^ k := by
  simp [dyadicFrequencyCube]

/-- A point lies in the shell exactly when it lies in the outer cube and some coordinate
lies outside the inner half-open interval. -/
theorem mem_dyadicFrequencyShell {k : ℤ} {x : ι → ℝ} :
    x ∈ dyadicFrequencyShell k ↔
      (∀ i, -(2 : ℝ) ^ (k + 1) ≤ x i ∧ x i < (2 : ℝ) ^ (k + 1)) ∧
        ∃ i, x i < -(2 : ℝ) ^ k ∨ (2 : ℝ) ^ k ≤ x i := by
  simp only [dyadicFrequencyShell, mem_sdiff, mem_dyadicFrequencyCube, not_forall,
    not_and_or, not_le, not_lt]

/-- Membership in a Whitney cube is a coordinatewise half-open bound. -/
theorem mem_dyadicCube_whitneyPosition {k : ℤ} {s : ι → Fin 4} {x : ι → ℝ} :
    x ∈ dyadicCube k (dyadicWhitneyPosition s) ↔ ∀ i,
      (2 : ℝ) ^ k * ((s i : ℝ) - 2) ≤ x i ∧
        x i < (2 : ℝ) ^ k * ((s i : ℝ) - 1) := by
  simp only [dyadicCube_eq_pi, dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast,
    Int.cast_ofNat, mem_univ_pi, mem_Ico]
  have h (a : ℝ) : a - 2 + 1 = a - 1 := by ring
  simp only [h, mul_comm]

/-- The shape of the Whitney cube onto which the coordinate reflections `σ`, with `|σ i| = 1`, map
the cube of shape `s`: the coordinates with `σ i ≠ 1` are reflected, which reverses their index. -/
def reflectDyadicWhitneyShape (σ : ι → ℝ) (s : ι → Fin 4) : ι → Fin 4 :=
  fun i ↦ if σ i = 1 then s i else (s i).rev

/-- A coordinate of a reflected shape is kept when `σ i = 1` and reversed otherwise. -/
@[simp] theorem reflectDyadicWhitneyShape_apply (σ : ι → ℝ) (s : ι → Fin 4) (i : ι) :
    reflectDyadicWhitneyShape σ s i = if σ i = 1 then s i else (s i).rev := (rfl)

/-- The dilation by `2 ^ j` composed with the reflections `σ` of the coordinates, `|σ i| = 1`,
maps the open Whitney cube of scale `2 ^ k` and shape `s` into the one of scale `2 ^ (k + j)` and
shape `reflectDyadicWhitneyShape σ s`. -/
theorem mem_interior_dyadicCube_reflectDyadicWhitneyShape [Finite ι] {σ : ι → ℝ}
    (hσ : ∀ i, |σ i| = 1) (j : ℤ) {k : ℤ} {s : ι → Fin 4} {x : ι → ℝ}
    (hx : x ∈ interior (dyadicCube k (dyadicWhitneyPosition s))) :
    (fun i ↦ (2 : ℝ) ^ j * σ i * x i) ∈
      interior (dyadicCube (k + j) (dyadicWhitneyPosition (reflectDyadicWhitneyShape σ s))) := by
  rw [interior_dyadicCube] at hx ⊢
  intro i _
  obtain ⟨hl, hr⟩ := hx i (mem_univ i)
  have hj : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  simp only [dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hl hr
  simp only [dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    zpow_add₀ (two_ne_zero' ℝ), reflectDyadicWhitneyShape_apply, mem_Ioo]
  rcases (abs_eq zero_le_one).mp (hσ i) with h | h
  · simp only [h, ↓reduceIte, mul_one]
    constructor <;> nlinarith [mul_lt_mul_of_pos_right hl hj, mul_lt_mul_of_pos_right hr hj]
  · have hne : σ i ≠ 1 := by rw [h]; norm_num
    have hrev : ((Fin.rev (s i) : ℕ) : ℝ) = 3 - (s i : ℕ) := by
      rw [Fin.val_rev]
      have := (s i).isLt
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [hne, ↓reduceIte, hrev]
    rw [h]
    constructor <;> nlinarith [mul_lt_mul_of_pos_right hl hj, mul_lt_mul_of_pos_right hr hj]

variable [Fintype ι] [DecidableEq ι]

/-- The noncentral shapes in the four-by-four-by-… subdivision of the outer cube. -/
def dyadicWhitneyShapes : Finset (ι → Fin 4) :=
  Finset.univ \ Fintype.piFinset (fun _ : ι ↦ ({1, 2} : Finset (Fin 4)))

/-- A shape is noncentral exactly when it has an outer coordinate. -/
@[simp] theorem mem_dyadicWhitneyShapes {s : ι → Fin 4} :
    s ∈ dyadicWhitneyShapes ↔ ∃ i, s i = 0 ∨ s i = 3 := by
  simp only [dyadicWhitneyShapes, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, not_forall]
  apply exists_congr
  intro i
  have hi := (s i).isLt
  simp only [not_or]
  constructor
  · intro h
    have h1 : (s i).val ≠ 1 := by simpa [Fin.ext_iff] using h.1
    have h2 : (s i).val ≠ 2 := by simpa [Fin.ext_iff] using h.2
    simp only [Fin.ext_iff]
    omega
  · rintro (h | h) <;> simp [h]

/-- In dimension `d`, the number of Whitney shapes is `2 ^ d * (2 ^ d - 1)`. -/
@[simp] theorem card_dyadicWhitneyShapes :
    (dyadicWhitneyShapes (ι := ι)).card = 2 ^ Fintype.card ι * (2 ^ Fintype.card ι - 1) := by
  rw [dyadicWhitneyShapes, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hc : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_piFinset, hc, Finset.prod_const, Finset.card_univ]
  rw [Nat.mul_sub_one, ← mul_pow]
  norm_num

/-- Coordinate reflections map noncentral shapes to noncentral shapes. -/
theorem reflectDyadicWhitneyShape_mem_dyadicWhitneyShapes (σ : ι → ℝ) {s : ι → Fin 4}
    (hs : s ∈ dyadicWhitneyShapes) : reflectDyadicWhitneyShape σ s ∈ dyadicWhitneyShapes := by
  obtain ⟨i, hi⟩ := mem_dyadicWhitneyShapes.mp hs
  refine mem_dyadicWhitneyShapes.mpr ⟨i, ?_⟩
  rw [reflectDyadicWhitneyShape_apply]
  split_ifs <;> rcases hi with hi | hi <;> simp [hi]

omit [Fintype ι] [DecidableEq ι] in
/-- Every point of the outer frequency cube lies in a unique cube of its fourfold
coordinate subdivision, including the central cubes. -/
theorem existsUnique_mem_dyadicCube_whitneyPosition {k : ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicFrequencyCube (k + 1)) :
    ∃! s : ι → Fin 4, x ∈ dyadicCube k (dyadicWhitneyPosition s) := by
  have hx' := mem_dyadicFrequencyCube.mp hx
  simp only [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hx'
  have hcover (i : ι) : ∃ j : Fin 4,
      (2 : ℝ) ^ k * ((j : ℝ) - 2) ≤ x i ∧ x i < (2 : ℝ) ^ k * ((j : ℝ) - 1) := by
    have hxint : x i ∈ Ico ((2 : ℝ) ^ k * ((0 : ℕ) - 2 : ℝ))
        ((2 : ℝ) ^ k * ((4 : ℕ) - 2 : ℝ)) := by
      norm_num
      constructor <;> linarith [(hx' i).1, (hx' i).2]
    obtain ⟨j, hj, hji⟩ := mem_iUnion₂.mp
      (Ico_subset_biUnion_Ico 4 (fun n : ℕ ↦ (2 : ℝ) ^ k * ((n : ℝ) - 2)) hxint)
    have he : ((j + 1 : ℕ) : ℝ) - 2 = (j : ℝ) - 1 := by push_cast; ring
    exact ⟨⟨j, Finset.mem_range.mp hj⟩, by simpa only [he, mem_Ico] using hji⟩
  choose s hs using hcover
  refine ⟨s, mem_dyadicCube_whitneyPosition.mpr hs, ?_⟩
  intro t ht
  exact dyadicWhitneyPosition_injective
    ((mem_dyadicCube.mp ht).symm.trans (mem_dyadicCube.mp (mem_dyadicCube_whitneyPosition.mpr hs)))

omit [Fintype ι] [DecidableEq ι] in
/-- Every subdivision cube lies in the outer frequency cube. -/
theorem dyadicWhitneyCube_subset_frequencyCube (k : ℤ) (s : ι → Fin 4) :
    dyadicCube k (dyadicWhitneyPosition s) ⊆ dyadicFrequencyCube (k + 1) := by
  intro x hx
  have hr : 0 < (2 : ℝ) ^ k := by positivity
  rw [mem_dyadicFrequencyCube]
  intro i
  have hi := mem_dyadicCube_whitneyPosition.mp hx i
  have hs3 : (s i : ℝ) ≤ 3 := by exact_mod_cast (by omega : (s i).val ≤ 3)
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  constructor <;> nlinarith

/-- A cube's points belong to the inner frequency cube exactly when its shape is central. -/
theorem mem_frequencyCube_iff_of_mem_dyadicCube_whitneyPosition {k : ℤ} {s : ι → Fin 4}
    {x : ι → ℝ} (hx : x ∈ dyadicCube k (dyadicWhitneyPosition s)) :
    x ∈ dyadicFrequencyCube k ↔ s ∉ dyadicWhitneyShapes := by
  have hr : 0 < (2 : ℝ) ^ k := by positivity
  rw [mem_dyadicFrequencyCube, mem_dyadicWhitneyShapes, not_exists]
  constructor
  · intro h i
    have hi := mem_dyadicCube_whitneyPosition.mp hx i
    rintro (h0 | h3)
    · simp only [h0] at hi
      norm_num at hi
      linarith [(h i).1]
    · simp only [h3] at hi
      norm_num at hi
      linarith [(h i).2]
  · intro h i
    have hi := mem_dyadicCube_whitneyPosition.mp hx i
    have h0 := h i
    generalize s i = j at hi h0
    fin_cases j <;> simp_all <;> constructor <;> linarith

/-- The frequency shell is the union of exactly the noncentral Whitney cubes. -/
theorem dyadicFrequencyShell_eq_biUnion (k : ℤ) :
    dyadicFrequencyShell (ι := ι) k =
      ⋃ s ∈ dyadicWhitneyShapes, dyadicCube k (dyadicWhitneyPosition s) := by
  ext x
  rw [dyadicFrequencyShell, mem_sdiff]
  constructor
  · rintro ⟨hout, hin⟩
    obtain ⟨s, hs, _⟩ := existsUnique_mem_dyadicCube_whitneyPosition hout
    refine mem_iUnion₂.mpr ⟨s, ?_, hs⟩
    exact not_not.mp ((mem_frequencyCube_iff_of_mem_dyadicCube_whitneyPosition hs).not.mp hin)
  · intro hx
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp hx
    exact ⟨dyadicWhitneyCube_subset_frequencyCube k s hx,
      (mem_frequencyCube_iff_of_mem_dyadicCube_whitneyPosition hx).not.mpr (not_not.mpr hs)⟩

/-- Each noncentral shape has one fixed coordinate whose entire cube stays at distance
at least its side length from the coordinate hyperplane, at every scale. -/
theorem exists_coordinate_separated_dyadicWhitneyCube {s : ι → Fin 4}
    (hs : s ∈ dyadicWhitneyShapes) :
    ∃ i, ∀ k : ℤ, ∀ x ∈ dyadicCube k (dyadicWhitneyPosition s), (2 : ℝ) ^ k ≤ |x i| := by
  obtain ⟨i, hi⟩ := mem_dyadicWhitneyShapes.mp hs
  refine ⟨i, fun k x hx ↦ ?_⟩
  have hx := mem_dyadicCube_whitneyPosition.mp hx i
  rcases hi with hi | hi
  · simp only [hi] at hx
    norm_num at hx
    exact le_abs.mpr (Or.inr (by linarith))
  · simp only [hi] at hx
    norm_num at hx
    exact le_abs.mpr (Or.inl hx.1)

omit [Fintype ι] [DecidableEq ι] in
/-- Central frequency cubes are nested in their integer scale. -/
theorem dyadicFrequencyCube_mono {j k : ℤ} (hjk : j ≤ k) :
    dyadicFrequencyCube (ι := ι) j ⊆ dyadicFrequencyCube k := by
  intro x hx
  have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk
  exact mem_dyadicFrequencyCube.mpr fun i ↦
    ⟨by linarith [(mem_dyadicFrequencyCube.mp hx i).1],
      (mem_dyadicFrequencyCube.mp hx i).2.trans_le hpow⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Frequency shells at distinct integer scales are disjoint, including their faces. -/
theorem pairwise_disjoint_dyadicFrequencyShell :
    Pairwise (fun j k : ℤ ↦ Disjoint
      (dyadicFrequencyShell (ι := ι) j) (dyadicFrequencyShell k)) := by
  intro j k hjk
  wlog h : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (le_of_not_gt h) hjk.symm)).symm
  apply Set.disjoint_left.mpr
  intro x hxj hxk
  rw [dyadicFrequencyShell, mem_sdiff] at hxj hxk
  exact hxk.2 (dyadicFrequencyCube_mono (by omega : j + 1 ≤ k) hxj.1)

omit [Fintype ι] [DecidableEq ι] in
/-- Every nonzero frequency belongs to exactly one half-open cubic shell. -/
theorem existsUnique_mem_dyadicFrequencyShell [Finite ι] {x : ι → ℝ} (hx : x ≠ 0) :
    ∃! k : ℤ, x ∈ dyadicFrequencyShell k := by
  classical
  let := Fintype.ofFinite ι
  have hcoord : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    ext i
    simpa using not_exists.mp h i
  obtain ⟨i, hi⟩ := hcoord
  obtain ⟨b, hb, _⟩ := exists_mem_Ico_zpow (abs_pos.mpr hi) (by norm_num : (1 : ℝ) < 2)
  have hbounded : ∃ b : ℤ, ∀ k : ℤ, x ∈ dyadicFrequencyCube k → b ≤ k := by
    refine ⟨b, fun k hk ↦ ?_⟩
    by_contra h
    have hpow := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (lt_of_not_ge h)
    have hxi := mem_dyadicFrequencyCube.mp hk i
    have habs : |x i| ≤ (2 : ℝ) ^ k := abs_le.mpr ⟨by linarith, hxi.2.le⟩
    linarith
  have hnonempty : ∃ k : ℤ, x ∈ dyadicFrequencyCube k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, mem_dyadicFrequencyCube.mpr fun i ↦ ?_⟩
    have hi : |x i| < (2 : ℝ) ^ (n : ℤ) := by
      simpa only [zpow_natCast, Real.norm_eq_abs] using (norm_le_pi_norm x i).trans_lt hn
    exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩
  obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd hbounded hnonempty
  have hs : x ∈ dyadicFrequencyShell (k - 1) := by
    rw [dyadicFrequencyShell, mem_sdiff]
    refine ⟨by simpa using hk, fun h ↦ ?_⟩
    have := hmin (k - 1) h
    omega
  refine ⟨k - 1, hs, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_dyadicFrequencyShell hne) hj hs

/-- A nonzero frequency has a unique Whitney cube, with both its scale and shape determined. -/
theorem existsUnique_mem_dyadicCube_whitneyPosition_nonzero {x : ι → ℝ} (hx : x ≠ 0) :
    ∃! q : ℤ × (ι → Fin 4),
      q.2 ∈ dyadicWhitneyShapes ∧ x ∈ dyadicCube q.1 (dyadicWhitneyPosition q.2) := by
  obtain ⟨k, hk, hku⟩ := existsUnique_mem_dyadicFrequencyShell hx
  rw [dyadicFrequencyShell, mem_sdiff] at hk
  obtain ⟨s, hs, hsu⟩ := existsUnique_mem_dyadicCube_whitneyPosition hk.1
  have hshape : s ∈ dyadicWhitneyShapes := by
    exact not_not.mp ((mem_frequencyCube_iff_of_mem_dyadicCube_whitneyPosition hs).not.mp hk.2)
  refine ⟨(k, s), ⟨hshape, hs⟩, ?_⟩
  rintro ⟨j, t⟩ ⟨ht, hxt⟩
  have hj : x ∈ dyadicFrequencyShell j := by
    rw [dyadicFrequencyShell_eq_biUnion]
    exact mem_iUnion₂.mpr ⟨t, ht, hxt⟩
  have hjk := hku j hj
  subst j
  exact Prod.ext rfl (hsu t hxt)

/-- The distance of a noncentral Whitney cube from zero in the supremum norm is exactly
its side length. Distance is an infimum, since the nearest face may be excluded. -/
theorem infDist_zero_dyadicWhitneyCube (k : ℤ) {s : ι → Fin 4}
    (hs : s ∈ dyadicWhitneyShapes) :
    Metric.infDist (0 : ι → ℝ) (dyadicCube k (dyadicWhitneyPosition s)) = (2 : ℝ) ^ k := by
  have hr : 0 < (2 : ℝ) ^ k := by positivity
  apply le_antisymm
  · let y : ι → ℝ := fun i ↦ (2 : ℝ) ^ k *
      (if s i = 0 then -1 else if s i = 3 then 1 else 0)
    have hy : y ∈ closure (dyadicCube k (dyadicWhitneyPosition s)) := by
      rw [dyadicCube_eq_pi, closure_pi_set]
      apply mem_pi.mpr
      intro i _
      rw [closure_Ico (mul_lt_mul_of_pos_right (lt_add_one _) hr).ne]
      simp only [dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
      dsimp only [y]
      generalize s i = j
      fin_cases j <;> norm_num <;> linarith
    have hyn : ‖y‖ ≤ (2 : ℝ) ^ k := by
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro i
      simp only [y, norm_mul, Real.norm_eq_abs]
      split_ifs <;> simp [abs_of_pos hr, hr.le]
    rw [← Metric.infDist_closure]
    exact (Metric.infDist_le_dist_of_mem hy).trans (by simpa using hyn)
  · apply (Metric.le_infDist (dyadicCube_nonempty k (dyadicWhitneyPosition s))).mpr
    intro x hx
    obtain ⟨i, hi⟩ := exists_coordinate_separated_dyadicWhitneyCube hs
    simpa only [dist_zero_left, Real.norm_eq_abs] using
      (hi k x hx).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)


omit [Fintype ι] [DecidableEq ι] in
/-- On the Whitney cube of shape `s` at scale `2 ^ k`, the rescaled coordinate `x i / 2 ^ k`
lies in the half-open unit interval `[s i - 2, s i - 1)`. -/
theorem div_mem_Ico_of_mem_dyadicCube_whitneyPosition {s : ι → Fin 4} {i : ι} {k : ℤ}
    {x : ι → ℝ} (hx : x ∈ dyadicCube k (dyadicWhitneyPosition s)) :
    x i / 2 ^ k ∈ Ico ((s i : ℝ) - 2) ((s i : ℝ) - 1) := by
  have h := congrFun (mem_dyadicCube.mp hx) i
  rw [dyadicIndex_apply] at h
  replace h := Int.floor_eq_iff.mp h
  simp only [dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at h
  exact ⟨h.1, by linarith [h.2]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- On the open Whitney cube of shape `s` at scale `2 ^ k`, the rescaled coordinate `x i / 2 ^ k`
lies in the open unit interval `(s i - 2, s i - 1)`. -/
theorem div_mem_Ioo_of_mem_interior_dyadicCube_whitneyPosition [Finite ι] {s : ι → Fin 4}
    {i : ι} {k : ℤ} {x : ι → ℝ} (hx : x ∈ interior (dyadicCube k (dyadicWhitneyPosition s))) :
    x i / 2 ^ k ∈ Ioo ((s i : ℝ) - 2) ((s i : ℝ) - 1) := by
  rw [interior_dyadicCube] at hx
  obtain ⟨hl, hr⟩ := hx i (mem_univ i)
  have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  simp only [dyadicWhitneyPosition_apply, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hl hr
  constructor
  · rw [lt_div_iff₀ h2]
    exact hl
  · rw [div_lt_iff₀ h2]
    linarith

omit [DecidableEq ι] in
/-- The points of a Whitney cube at scale `2 ^ k` have supremum norm at most `2 ^ (k + 1)`. -/
theorem norm_le_of_mem_dyadicCube_whitneyPosition {s : ι → Fin 4} {k : ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k (dyadicWhitneyPosition s)) : ‖x‖ ≤ (2 : ℝ) ^ (k + 1) := by
  have hx := mem_dyadicFrequencyCube.mp (dyadicWhitneyCube_subset_frequencyCube k s hx)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(hx j).1, (hx j).2.le⟩

/-- A point of a noncentral Whitney cube determines its scale and its shape. -/
theorem eq_and_eq_of_mem_dyadicCube_whitneyPosition {s s' : ι → Fin 4}
    (hs : s ∈ dyadicWhitneyShapes) (hs' : s' ∈ dyadicWhitneyShapes) {j k : ℤ} {x : ι → ℝ}
    (hj : x ∈ dyadicCube j (dyadicWhitneyPosition s))
    (hk : x ∈ dyadicCube k (dyadicWhitneyPosition s')) : j = k ∧ s = s' := by
  obtain ⟨l, hl⟩ := exists_coordinate_separated_dyadicWhitneyCube hs
  have hx : x ≠ 0 := by
    rintro rfl
    have h := hl j 0 hj
    rw [Pi.zero_apply, abs_zero] at h
    exact (zpow_pos two_pos j).not_ge h
  have h := (existsUnique_mem_dyadicCube_whitneyPosition_nonzero hx).unique
    (y₁ := (j, s)) (y₂ := (k, s')) ⟨hs, hj⟩ ⟨hs', hk⟩
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Distinct scale and shape pairs give disjoint noncentral Whitney cubes. -/
theorem pairwise_disjoint_dyadicWhitney :
    Pairwise fun i j : ℤ × ↥(dyadicWhitneyShapes (ι := ι)) ↦
      Disjoint (dyadicCube i.1 (dyadicWhitneyPosition i.2.val))
        (dyadicCube j.1 (dyadicWhitneyPosition j.2.val)) := by
  intro i j hij
  refine disjoint_left.mpr fun _ hi hj ↦ hij ?_
  obtain ⟨hk, hs⟩ := eq_and_eq_of_mem_dyadicCube_whitneyPosition i.2.property j.2.property hi hj
  exact Prod.ext hk (Subtype.ext hs)

/-- Groups of Whitney cubes, each in a single shell, are disjoint if each shape occurs
at most once at each scale. -/
theorem pairwise_disjoint_biUnion_dyadicWhitney {α : Type*} {k : α → ℤ}
    {S : α → Finset (ι → Fin 4)} (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i}) :
    Pairwise fun i j ↦ Disjoint (⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s))
      (⋃ s ∈ S j, dyadicCube (k j) (dyadicWhitneyPosition s)) := by
  intro i j hij
  refine disjoint_left.mpr fun _ hi hj ↦ hij ?_
  obtain ⟨s, hsi, hξ⟩ := mem_iUnion₂.mp hi
  obtain ⟨r, hrj, hξ'⟩ := mem_iUnion₂.mp hj
  obtain ⟨he, rfl⟩ := eq_and_eq_of_mem_dyadicCube_whitneyPosition
    (hS i hsi) (hS j hrj) hξ hξ'
  exact hk s (hS i hsi) hsi hrj he

open Function in
/-- A central frequency cube is disjoint from groups at or above its cutoff scale.
Each shape may occur only once per scale among the groups. -/
theorem pairwise_disjoint_cube_biUnion_dyadicWhitney
    {n : ℕ} {l : ℤ} {k : Fin n → ℤ} {S : Fin n → Finset (ι → Fin 4)}
    (hS : ∀ i, S i ⊆ dyadicWhitneyShapes)
    (hk : ∀ s ∈ dyadicWhitneyShapes, InjOn k {i | s ∈ S i}) (hl : ∀ i, l ≤ k i) :
    Pairwise (Disjoint on Fin.cons (dyadicFrequencyCube (ι := ι) l)
      (fun i ↦ ⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s))) := by
  have hd (i : Fin n) : Disjoint (dyadicFrequencyCube l)
      (⋃ s ∈ S i, dyadicCube (k i) (dyadicWhitneyPosition s)) := by
    refine disjoint_left.mpr fun _ h₀ hi ↦ ?_
    obtain ⟨s, hs, hξ⟩ := mem_iUnion₂.mp hi
    exact (mem_frequencyCube_iff_of_mem_dyadicCube_whitneyPosition hξ).mp
      (dyadicFrequencyCube_mono (hl i) h₀) (hS i hs)
  simp only [pairwise_fin_succ_iff]
  exact ⟨fun i ↦ (hd i).symm, hd, pairwise_disjoint_biUnion_dyadicWhitney hS hk⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A frequency off the faces `ξᵢ = ±2 ^ k` is not on the frontier of the central cube of
radius `2 ^ k`: it lies either in its interior or in the interior of its complement. -/
theorem notMem_frontier_dyadicFrequencyCube [Finite ι] {k : ℤ} {x : ι → ℝ}
    (hx : ∀ i, |x i| ≠ (2 : ℝ) ^ k) : x ∉ frontier (dyadicFrequencyCube (ι := ι) k) := by
  have hne : -(2 : ℝ) ^ k ≠ (2 : ℝ) ^ k := by
    have := zpow_pos (two_pos : (0 : ℝ) < 2) k
    linarith
  rintro ⟨hcl, hint⟩
  rw [dyadicFrequencyCube, closure_pi_set, closure_Ico hne] at hcl
  apply hint
  rw [dyadicFrequencyCube, interior_pi_set finite_univ, interior_Ico]
  intro i _
  obtain ⟨hlo, hhi⟩ := hcl i (mem_univ i)
  have hi := hx i
  rw [Ne, abs_eq (zpow_pos two_pos k).le, not_or] at hi
  exact ⟨lt_of_le_of_ne hlo (Ne.symm hi.2), lt_of_le_of_ne hhi hi.1⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A frequency off the faces `ξᵢ = ±2 ^ k` and `ξᵢ = ±2 ^ (k + 1)` is not on the frontier
of the cubic shell between these radii. -/
theorem notMem_frontier_dyadicFrequencyShell [Finite ι] {k : ℤ} {x : ι → ℝ}
    (hx : ∀ i, |x i| ≠ (2 : ℝ) ^ k ∧ |x i| ≠ (2 : ℝ) ^ (k + 1)) :
    x ∉ frontier (dyadicFrequencyShell (ι := ι) k) := by
  intro h
  rw [dyadicFrequencyShell, sdiff_eq] at h
  rcases frontier_inter_subset _ _ h with h | h
  · exact notMem_frontier_dyadicFrequencyCube (fun i ↦ (hx i).2) h.1
  · exact notMem_frontier_dyadicFrequencyCube (fun i ↦ (hx i).1)
      (by simpa only [frontier_compl] using h.2)

end TauCeti
