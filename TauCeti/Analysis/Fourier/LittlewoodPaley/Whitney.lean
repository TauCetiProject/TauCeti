/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Dyadic Whitney cubes around the origin

The half-open shell `[-2^(k+1), 2^(k+1))ⁱ \ [-2^k, 2^k)ⁱ` is partitioned into
cubes of side `2^k`. Their positions have coordinates in `{-2, -1, 0, 1}`, with at least
one coordinate equal to `-2` or `1`. There are exactly `2^d (2^d - 1)` such shapes in
dimension `d`. Dilating a shape uses the same coordinate separated from zero at every scale.

These cubes partition the punctured coordinate space, including their half-open faces.
The ambient space `ι → ℝ` carries the sup norm. Each cube has distance `2^k` from the
origin. This geometry organizes sharp rectangular frequency projections and localization
of multiplier symbols to a fixed finite set of shapes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.5, pp. 434–446.
-/

public noncomputable section

open Set Metric

namespace TauCeti.DyadicWhitney

variable {ι : Type*}

/-- A Whitney shape is a choice of one of four coordinate intervals, with at least one
coordinate outside the central two intervals. The integer positions are obtained by
subtracting two. -/
def Shape (ι : Type*) := {a : ι → Fin 4 // ¬ ∀ i, a i = 1 ∨ a i = 2}

namespace Shape

/-- The integer position of a Whitney shape in the dyadic grid. -/
def position (s : Shape ι) (i : ι) : ℤ := (s.val i : ℕ) - 2

/-- The position has coordinates between `-2` and `1`. -/
theorem position_bounds (s : Shape ι) (i : ι) :
    -2 ≤ s.position i ∧ s.position i ≤ 1 := by
  have h := (s.val i).isLt
  dsimp [position]
  omega

/-- Some coordinate of a shape is one of the two outer intervals. This coordinate depends
only on the shape, so can be held fixed along its entire dilation orbit. -/
theorem exists_position_eq_neg_two_or_one (s : Shape ι) :
    ∃ i, s.position i = -2 ∨ s.position i = 1 := by
  have hs := s.property
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  refine ⟨i, ?_⟩
  have h := (s.val i).isLt
  have h₁ : (s.val i : ℕ) ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
  have h₂ : (s.val i : ℕ) ≠ 2 := fun h ↦ hi.2 (Fin.ext h)
  dsimp [position]
  omega

/-- Shapes are determined by their integer positions. -/
@[ext] theorem ext {s t : Shape ι} (h : s.position = t.position) : s = t := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp [position] at hi
  omega

/-- Integer vectors represent shapes exactly when all their coordinates are between `-2`
and `1` and at least one coordinate is outer. -/
theorem mem_range_position_iff (m : ι → ℤ) :
    m ∈ range (position (ι := ι)) ↔
      (∀ i, -2 ≤ m i ∧ m i ≤ 1) ∧ ∃ i, m i = -2 ∨ m i = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.position_bounds, s.exists_position_eq_neg_two_or_one⟩
  · rintro ⟨hb, i, hi⟩
    let a : ι → Fin 4 := fun j ↦ ⟨(m j + 2).toNat, by
      have := hb j
      omega⟩
    have ha (j : ι) : (a j : ℤ) = m j + 2 := by
      exact Int.toNat_of_nonneg (by have := hb j; omega)
    refine ⟨⟨a, ?_⟩, ?_⟩
    · intro h
      have h' := h i
      have h'' := ha i
      rcases h' with h' | h' <;> rw [h'] at h'' <;> omega
    · funext j
      have := ha j
      dsimp [position]
      omega

instance [Fintype ι] : Fintype (Shape ι) := by
  classical
  exact inferInstanceAs (Fintype {a : ι → Fin 4 // ¬ ∀ i, a i = 1 ∨ a i = 2})

/-- There are `2^d (2^d - 1)` Whitney shapes in dimension `d`, including zero shapes in
dimension zero. -/
theorem card [Fintype ι] : Fintype.card (Shape ι) =
    2 ^ Fintype.card ι * (2 ^ Fintype.card ι - 1) := by
  classical
  have hc : Fintype.card {a : ι → Fin 4 // ∀ i, a i = 1 ∨ a i = 2} =
      2 ^ Fintype.card ι := by
    rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun (_ : ι) (a : Fin 4) ↦
      a = 1 ∨ a = 2)), Fintype.card_pi]
    simp only [show Fintype.card {a : Fin 4 // a = 1 ∨ a = 2} = 2 from by decide,
      Finset.prod_const, Finset.card_univ]
  calc
    Fintype.card (Shape ι) = Fintype.card (ι → Fin 4) -
        Fintype.card {a : ι → Fin 4 // ∀ i, a i = 1 ∨ a i = 2} :=
      Fintype.card_subtype_compl _
    _ = 2 ^ Fintype.card ι * (2 ^ Fintype.card ι - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, hc,
        show (4 : ℕ) = 2 * 2 from rfl, mul_pow, Nat.mul_sub_left_distrib, mul_one]

/-- An outer coordinate of a shape lies outside the central interval on its whole cube. -/
theorem lt_neg_or_le_of_mem_dyadicCube (s : Shape ι) {k : ℤ} {x : ι → ℝ} {i : ι}
    (hx : x ∈ dyadicCube k s.position) (hi : s.position i = -2 ∨ s.position i = 1) :
    x i < -(2 : ℝ) ^ k ∨ (2 : ℝ) ^ k ≤ x i := by
  have h := (dyadicCube_eq_pi k s.position ▸ hx) i (mem_univ i)
  rcases hi with hi | hi
  · left
    simpa only [hi, Int.cast_neg, Int.cast_ofNat,
      show (-2 : ℝ) + 1 = -1 by ring, neg_one_mul] using h.2
  · right
    simpa only [hi, Int.cast_one, one_mul] using h.1

end Shape

/-- The half-open central cube of radius `2^k`. -/
def centralCube (k : ℤ) : Set (ι → ℝ) :=
  univ.pi fun _ ↦ Ico (-(2 : ℝ) ^ k) ((2 : ℝ) ^ k)

/-- The half-open dyadic shell between the central cubes of radii `2^k` and `2^(k+1)`. -/
def shell (k : ℤ) : Set (ι → ℝ) := centralCube (k + 1) \ centralCube k

/-- A shell is the difference of two successive central cubes. -/
theorem shell_eq_diff (k : ℤ) :
    shell (ι := ι) k = centralCube (k + 1) \ centralCube k := (rfl)

/-- Membership in a central cube is a coordinatewise condition. -/
@[simp] theorem mem_centralCube {k : ℤ} {x : ι → ℝ} :
    x ∈ centralCube k ↔ ∀ i, -(2 : ℝ) ^ k ≤ x i ∧ x i < (2 : ℝ) ^ k := by
  simp [centralCube]

/-- A point of a shell lies in the outer cube and has a coordinate outside the inner one. -/
@[simp] theorem mem_shell {k : ℤ} {x : ι → ℝ} :
    x ∈ shell k ↔
      (∀ i, -(2 : ℝ) ^ (k + 1) ≤ x i ∧ x i < (2 : ℝ) ^ (k + 1)) ∧
        ∃ i, x i < -(2 : ℝ) ^ k ∨ (2 : ℝ) ^ k ≤ x i := by
  simp only [shell, mem_sdiff, mem_centralCube]
  push Not
  simp only [not_lt, or_iff_not_imp_left]

/-- Central cubes increase with the scale. -/
theorem centralCube_mono : Monotone (centralCube (ι := ι)) := by
  intro j k hjk x hx
  have hpow : (2 : ℝ) ^ j ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hjk
  exact mem_centralCube.mpr fun i ↦
    ⟨(neg_le_neg hpow).trans ((mem_centralCube.mp hx i).1),
      ((mem_centralCube.mp hx i).2).trans_le hpow⟩

/-- The origin belongs to every central cube. -/
theorem zero_mem_centralCube (k : ℤ) : (0 : ι → ℝ) ∈ centralCube k := by
  simp only [mem_centralCube, Pi.zero_apply]
  exact fun _ ↦ ⟨neg_nonpos.mpr (zpow_pos two_pos k).le, zpow_pos two_pos k⟩

/-- No shell contains the origin. -/
theorem zero_notMem_shell (k : ℤ) : (0 : ι → ℝ) ∉ shell k := by
  exact fun h ↦ h.2 (zero_mem_centralCube k)

/-- Half-open central cubes are measurable. -/
theorem measurableSet_centralCube [Countable ι] (k : ℤ) : MeasurableSet (centralCube (ι := ι) k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Half-open dyadic shells are measurable. -/
theorem measurableSet_shell [Countable ι] (k : ℤ) : MeasurableSet (shell (ι := ι) k) :=
  (measurableSet_centralCube (k + 1)).diff (measurableSet_centralCube k)

/-- Every shape cube belongs to its corresponding shell. -/
theorem dyadicCube_subset_shell (k : ℤ) (s : Shape ι) :
    dyadicCube k s.position ⊆ shell k := by
  intro x hx
  have hxpi := dyadicCube_eq_pi k s.position ▸ hx
  rw [mem_shell, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hr : 0 < (2 : ℝ) ^ k := by positivity
  constructor
  · intro i
    have hb := s.position_bounds i
    have hlo : (-2 : ℝ) ≤ s.position i := by exact_mod_cast hb.1
    have hhi : (s.position i : ℝ) ≤ 1 := by exact_mod_cast hb.2
    have hi := hxpi i (mem_univ i)
    constructor <;> nlinarith [hi.1, hi.2]
  · obtain ⟨i, hi⟩ := s.exists_position_eq_neg_two_or_one
    exact ⟨i, s.lt_neg_or_le_of_mem_dyadicCube hx hi⟩

/-- Each shell is exactly the union of its shape cubes. -/
theorem iUnion_dyadicCube (k : ℤ) :
    ⋃ s : Shape ι, dyadicCube k s.position = shell k := by
  apply Subset.antisymm (iUnion_subset fun s ↦ dyadicCube_subset_shell k s)
  intro x hx
  have hx' := mem_shell.mp hx
  have hr : 0 < (2 : ℝ) ^ k := by positivity
  let m := dyadicIndex k x
  have hm (i : ι) : -2 ≤ m i ∧ m i ≤ 1 := by
    dsimp only [m]
    rw [dyadicIndex_apply]
    have hi := hx'.1 i
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hi
    constructor
    · apply Int.le_floor.mpr
      rw [le_div_iff₀ hr]
      simp only [Int.cast_neg, Int.cast_ofNat]
      nlinarith [hi.1]
    · have hlt : x i / (2 : ℝ) ^ k < 2 := by
        rw [div_lt_iff₀ hr]
        nlinarith [hi.2]
      have hf : ⌊x i / (2 : ℝ) ^ k⌋ < (2 : ℤ) := Int.floor_lt.mpr hlt
      omega
  obtain ⟨i, hi⟩ := hx'.2
  have hmouter : m i = -2 ∨ m i = 1 := by
    have hb := hm i
    simp only [m, dyadicIndex_apply] at hb ⊢
    rcases hi with hi | hi
    · have hf : ⌊x i / (2 : ℝ) ^ k⌋ < (-1 : ℤ) := by
        apply Int.floor_lt.mpr
        rw [div_lt_iff₀ hr]
        simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using hi
      omega
    · have hf : (1 : ℤ) ≤ ⌊x i / (2 : ℝ) ^ k⌋ := by
        apply Int.le_floor.mpr
        rw [le_div_iff₀ hr]
        simpa using hi
      omega
  obtain ⟨s, hs⟩ := (Shape.mem_range_position_iff m).mpr ⟨hm, i, hmouter⟩
  exact mem_iUnion.mpr ⟨s, hs ▸ mem_dyadicCube_dyadicIndex k x⟩

/-- Distinct shells are disjoint, with no exception for their faces. -/
theorem pairwise_disjoint_shell : Pairwise (fun j k ↦ Disjoint (shell (ι := ι) j) (shell k)) := by
  have hdisj {j k : ℤ} (h : j < k) : Disjoint (shell (ι := ι) j) (shell k) :=
    Set.disjoint_left.mpr fun _ hxj hxk ↦
      hxk.2 (centralCube_mono (by omega : j + 1 ≤ k) hxj.1)
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hdisj h
  · exact (hdisj h).symm

/-- All the Whitney cubes, indexed by scale and shape, are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicCube :
    Pairwise (fun q r : ℤ × Shape ι ↦
      Disjoint (dyadicCube q.1 q.2.position) (dyadicCube r.1 r.2.position)) := by
  intro q r hqr
  by_cases hk : q.1 = r.1
  · have hs : q.2.position ≠ r.2.position := fun h ↦
      hqr (Prod.ext hk (Shape.ext h))
    simpa only [hk] using (disjoint_dyadicCube.mpr hs :
      Disjoint (dyadicCube q.1 q.2.position) (dyadicCube q.1 r.2.position))
  · exact (pairwise_disjoint_shell hk).mono
      (dyadicCube_subset_shell _ _) (dyadicCube_subset_shell _ _)

variable [Fintype ι]

/-- The norm of a point in a central cube is at most its radius. Equality is possible on
negative faces, which belong to the half-open cube. -/
theorem norm_le_of_mem_centralCube {k : ℤ} {x : ι → ℝ} (hx : x ∈ centralCube k) :
    ‖x‖ ≤ (2 : ℝ) ^ k := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact abs_le.mpr ⟨(mem_centralCube.mp hx i).1, (mem_centralCube.mp hx i).2.le⟩

/-- The open sup-norm ball of radius `2^k` belongs to the central cube of that radius. -/
theorem mem_centralCube_of_norm_lt {k : ℤ} {x : ι → ℝ} (hx : ‖x‖ < (2 : ℝ) ^ k) :
    x ∈ centralCube k := by
  apply mem_centralCube.mpr
  intro i
  have hi : |x i| < (2 : ℝ) ^ k := (norm_le_pi_norm x i).trans_lt hx
  exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩

omit [Fintype ι] in
/-- Every nonzero point belongs to a dyadic shell. On a negative face it can lie one shell
closer to the origin than the ordinary norm annulus. -/
theorem exists_mem_shell [Finite ι] {x : ι → ℝ} (hx : x ≠ 0) : ∃ k : ℤ, x ∈ shell k := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨k, hlo, hhi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) (by norm_num : (1 : ℝ) < 2)
  by_cases hk : x ∈ centralCube k
  · refine ⟨k - 1, ?_⟩
    refine ⟨by simpa only [sub_add_cancel] using hk, fun h ↦ ?_⟩
    have hp : (2 : ℝ) ^ (k - 1) < 2 ^ k :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    exact (hlo.trans (norm_le_of_mem_centralCube h)).not_gt hp
  · exact ⟨k, mem_centralCube_of_norm_lt hhi, hk⟩

omit [Fintype ι] in
/-- The shells cover exactly the punctured space, including every half-open face. Together with
`pairwise_disjoint_shell`, they partition it. -/
theorem iUnion_shell [Finite ι] : ⋃ k : ℤ, shell (ι := ι) k = {0}ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun ⟨k, hk⟩ hx ↦ zero_notMem_shell k (hx ▸ hk), exists_mem_shell⟩

omit [Fintype ι] in
/-- The dyadic Whitney cubes cover exactly the complement of the origin. Together with
`pairwise_disjoint_dyadicCube`, this gives a genuine partition of punctured frequency space. -/
theorem iUnion_iUnion_dyadicCube [Finite ι] :
    ⋃ k : ℤ, ⋃ s : Shape ι, dyadicCube k s.position = {0}ᶜ := by
  simp only [iUnion_dyadicCube, iUnion_shell]

omit [Fintype ι] in
/-- A nonzero frequency belongs to exactly one cube, with a unique scale and shape. -/
theorem existsUnique_mem_dyadicCube [Finite ι] {x : ι → ℝ} (hx : x ≠ 0) :
    ∃! q : ℤ × Shape ι, x ∈ dyadicCube q.1 q.2.position := by
  have hmem : x ∈ ⋃ k : ℤ, ⋃ s : Shape ι, dyadicCube k s.position := by
    rw [iUnion_iUnion_dyadicCube]
    exact hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
  obtain ⟨s, hs⟩ := mem_iUnion.mp hk
  refine ⟨(k, s), hs, fun q hq ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_dyadicCube hne) hq hs

omit [Fintype ι] in
/-- One coordinate is separated from zero by the side length on every dilate of a fixed
shape. No coordinate choice depends on the scale or on the point in the cube. -/
theorem exists_coordinate_separated (s : Shape ι) :
    ∃ i, ∀ (k : ℤ) (x : ι → ℝ), x ∈ dyadicCube k s.position →
      (2 : ℝ) ^ k ≤ |x i| := by
  obtain ⟨i, hi⟩ := s.exists_position_eq_neg_two_or_one
  refine ⟨i, fun k x hx ↦ ?_⟩
  rcases s.lt_neg_or_le_of_mem_dyadicCube hx hi with h | h
  · exact le_abs.mpr (Or.inr (by linarith))
  · exact h.trans (le_abs_self _)

/-- Every point of a Whitney cube has sup norm at least the side length. -/
theorem le_norm_of_mem_dyadicCube {k : ℤ} {s : Shape ι} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k s.position) : (2 : ℝ) ^ k ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ := exists_coordinate_separated s
  exact (hi k x hx).trans (norm_le_pi_norm x i)

/-- The distance from the origin to a Whitney cube is exactly its side length. Distance is
unchanged by closure, so excluded faces cause no loss in the equality. -/
theorem infDist_zero_dyadicCube (k : ℤ) (s : Shape ι) :
    infDist (0 : ι → ℝ) (dyadicCube k s.position) = (2 : ℝ) ^ k := by
  have hr : 0 < (2 : ℝ) ^ k := by positivity
  apply le_antisymm
  · let y : ι → ℝ := fun i ↦
      if s.position i = -2 then -(2 : ℝ) ^ k else if s.position i = 1 then (2 : ℝ) ^ k else 0
    have hy : y ∈ closure (dyadicCube k s.position) := by
      rw [closure_dyadicCube, mem_closedBall, dist_pi_le_iff (by positivity)]
      intro i
      have hb := s.position_bounds i
      have hc : s.position i = -2 ∨ s.position i = -1 ∨
          s.position i = 0 ∨ s.position i = 1 := by omega
      rcases hc with h | h | h | h
      · simp only [Int.reduceNeg, h, ↓reduceIte, Int.cast_neg, Int.cast_ofNat, Real.dist_eq,
          abs_le, neg_le_sub_iff_le_add, le_neg_add_iff_add_le, tsub_le_iff_right, y]
        constructor <;> linarith
      · simp only [Int.reduceNeg, h, neg_inj, OfNat.one_ne_ofNat, ↓reduceIte, reduceCtorEq,
          Int.cast_neg, Int.cast_one, Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_zpow,
          Nat.abs_ofNat, ge_iff_le, y]
        linarith
      · simp only [Int.reduceNeg, h, zero_eq_neg, OfNat.ofNat_ne_zero, ↓reduceIte, zero_ne_one,
          Int.cast_zero, zero_add, Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_inv,
          Nat.abs_ofNat, abs_zpow, ge_iff_le, y]
        linarith
      · simp only [Int.reduceNeg, h, reduceCtorEq, ↓reduceIte, Int.cast_one, Real.dist_eq,
          abs_le, neg_le_sub_iff_le_add, tsub_le_iff_right, y]
        constructor <;> linarith
    have hynorm : ‖y‖ ≤ (2 : ℝ) ^ k := by
      apply (pi_norm_le_iff_of_nonneg hr.le).mpr
      intro i
      simp only [y]
      split_ifs <;> simp [hr.le]
    rw [← infDist_closure]
    exact (infDist_le_dist_of_mem hy).trans (by simpa only [dist_zero_left] using hynorm)
  · apply (le_infDist (dyadicCube_nonempty k s.position)).mpr
    intro x hx
    simpa only [dist_zero_left] using le_norm_of_mem_dyadicCube hx

end TauCeti.DyadicWhitney
