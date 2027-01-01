/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Euclidean.HamSandwich
import TauCeti.MeasureTheory.Measure.HalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Examples for the ham sandwich theorem

`TauCeti.ham_sandwich` bisects at most `d` finite measures that vanish on hyperplanes, in a real
inner product space of dimension `d ≥ 1`, by one hyperplane.

* A hyperplane bisects the uniform measure on a ball exactly when it passes through the centre
  (`TauCeti.volume_restrict_ball_inner_lt_eq_iff`). So for balls the theorem finds a hyperplane
  through at most `d` given centres. Two discs in the plane with different centres are bisected by
  exactly one line, the line through their centres.
* The bound on the number of measures is sharp: `d + 1` balls whose centres do not lie on a common
  hyperplane have no common bisecting hyperplane
  (`TauCeti.exists_forall_not_forall_volume_restrict_ball_inner_lt_eq`).
* In dimension one the theorem gives a median. That of the unit interval is `1 / 2`.
* On the line, no point bisects the finite measure `2 δ₀ + δ₁`, which has atoms, or the infinite
  measure `volume.restrict (Set.Ici 0)`, which has none. So both conditions on the measures are
  needed.

## References

* E. Roldán-Pensado and P. Soberón, *A survey of mass partitions*, arXiv:2010.00478v3, §1.2.
-/

public section

open MeasureTheory Measure Metric Module Set

namespace TauCeti

/-! ### Uniform measures on balls -/

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A hyperplane bisects the uniform measure on a ball exactly when it contains the centre. -/
theorem volume_restrict_ball_inner_lt_eq_iff {a c : E} {b r : ℝ} (hr : 0 < r) :
    volume.restrict (ball c r) {x | inner ℝ a x < b} =
      volume.restrict (ball c r) {x | b < inner ℝ a x} ↔ inner ℝ a c = b :=
  (measurePreserving_pointReflection volume c).restrict_setOf_inner_lt_eq_iff_of_pointReflection
    (by simp [support_eq_univ]) measure_ball_lt_top.ne
    (by ext; simp [mem_ball, dist_eq_norm, Equiv.pointReflection_apply, norm_sub_rev c])
    (ball_mem_nhds c hr)

/-- The uniform measures on at most `dim E` balls are bisected by a common hyperplane. It
contains all the centres. -/
theorem exists_forall_volume_restrict_ball_inner_lt_eq [Nontrivial E] {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι ≤ finrank ℝ E) (c : ι → E) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ a : E, a ≠ 0 ∧ ∃ b : ℝ, ∀ i, inner ℝ a (c i) = b ∧
      volume.restrict (ball (c i) (r i)) {x | inner ℝ a x < b} =
        volume.restrict (ball (c i) (r i)) {x | b < inner ℝ a x} := by
  have (i : ι) : IsFiniteMeasure (volume.restrict (ball (c i) (r i))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨a, ha, b, hb⟩ := ham_sandwich (fun i ↦ volume.restrict (ball (c i) (r i)))
    (fun i a ha b ↦ absolutelyContinuous_restrict <| by
      simpa only [real_inner_comm] using addHaar_setOf_inner_eq volume ha b) fun _ ↦ hι
  exact ⟨a, ha, b, fun i ↦ ⟨(volume_restrict_ball_inner_lt_eq_iff (hr i)).1 (hb i), hb i⟩⟩

/-- Balls whose centres span `E` affinely have no common bisecting hyperplane. -/
theorem not_forall_volume_restrict_ball_inner_lt_eq {ι : Type*} {c : ι → E}
    (hc : affineSpan ℝ (range c) = ⊤) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {a : E} (ha : a ≠ 0)
    (b : ℝ) :
    ¬ ∀ i, volume.restrict (ball (c i) (r i)) {x | inner ℝ a x < b} =
      volume.restrict (ball (c i) (r i)) {x | b < inner ℝ a x} := by
  intro h
  -- The functional `⟪a, ·⟫` is constant on the centres, hence on the whole space.
  have hconst : (innerₛₗ ℝ a).toAffineMap = AffineMap.const ℝ E b :=
    AffineMap.ext_on hc <| by
      rintro _ ⟨i, rfl⟩
      simpa using (volume_restrict_ball_inner_lt_eq_iff (hr i)).1 (h i)
  have hx (x : E) : inner ℝ a x = b := by simpa using DFunLike.congr_fun hconst x
  exact ha (inner_self_eq_zero.1 ((hx a).trans ((hx 0).symm.trans (inner_zero_right a))))

/-- **The number of measures in the ham sandwich theorem is sharp.** In every dimension `d` there
are `d + 1` balls whose uniform measures have no common bisecting hyperplane. -/
theorem exists_forall_not_forall_volume_restrict_ball_inner_lt_eq :
    ∃ c : Fin (finrank ℝ E + 1) → E, ∀ a : E, a ≠ 0 → ∀ b : ℝ,
      ¬ ∀ i, volume.restrict (ball (c i) 1) {x | inner ℝ a x < b} =
        volume.restrict (ball (c i) 1) {x | b < inner ℝ a x} := by
  obtain ⟨c⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (P := E)
    (Fintype.card_fin (finrank ℝ E + 1))
  exact ⟨c, fun a ha b ↦
    not_forall_volume_restrict_ball_inner_lt_eq c.tot (fun _ ↦ one_pos) ha b⟩

end Ball

/-- A line bisects two discs in the plane with different centres exactly when it is the line through
their centres. -/
theorem volume_restrict_two_discs_inner_lt_eq_iff {a c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hc : c₁ ≠ c₂) (ha : a ≠ 0) {b r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    (volume.restrict (ball c₁ r₁) {x | inner ℝ a x < b} =
        volume.restrict (ball c₁ r₁) {x | b < inner ℝ a x} ∧
      volume.restrict (ball c₂ r₂) {x | inner ℝ a x < b} =
        volume.restrict (ball c₂ r₂) {x | b < inner ℝ a x}) ↔
      {x | inner ℝ a x = b} = (line[ℝ, c₁, c₂] : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [volume_restrict_ball_inner_lt_eq_iff h₁, volume_restrict_ball_inner_lt_eq_iff h₂]
  refine ⟨?_, fun h ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hb₁, hb₂⟩
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
    have hmem {x : EuclideanSpace ℝ (Fin 2)} (hx : inner ℝ a x = b) : x - c₁ ∈ (ℝ ∙ a)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hx, hb₁, sub_self]
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · -- `x - c₁` and `c₂ - c₁ ≠ 0` lie on the line orthogonal to `a`.
      have hne : (⟨c₂ - c₁, hmem hb₂⟩ : (ℝ ∙ a)ᗮ) ≠ 0 := by
        simpa [Subtype.ext_iff, sub_eq_zero] using hc.symm
      obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1
        (Submodule.finrank_orthogonal_span_singleton ha) ⟨x - c₁, hmem hx⟩
      simpa using (vadd_left_mem_affineSpan_pair (p₁ := c₁) (p₂ := c₂)).2
        ⟨t, congrArg Subtype.val ht⟩
    · obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hx
      simp [AffineMap.lineMap_apply, inner_add_right, inner_smul_right, inner_sub_right, hb₁, hb₂]
  · exact h.ge (left_mem_affineSpan_pair ℝ c₁ c₂)
  · exact h.ge (right_mem_affineSpan_pair ℝ c₁ c₂)

/-- Three balls in space are bisected by one plane, a plane through their centres. -/
example (c : Fin 3 → EuclideanSpace ℝ (Fin 3)) {r : Fin 3 → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧ ∃ b : ℝ, ∀ i, inner ℝ a (c i) = b ∧
      volume.restrict (ball (c i) (r i)) {x | inner ℝ a x < b} =
        volume.restrict (ball (c i) (r i)) {x | b < inner ℝ a x} :=
  exists_forall_volume_restrict_ball_inner_lt_eq (by simp) c hr

/-! ### Dimension one -/

/-- On the line, a cut with normal `a ≠ 0` and offset `b` is a cut at the point `b / a`. -/
private lemma measure_setOf_inner_lt_eq_iff_Iio_eq_Ioi (μ : Measure ℝ) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) : μ {x | inner ℝ a x < b} = μ {x | b < inner ℝ a x} ↔
      μ (Iio (b / a)) = μ (Ioi (b / a)) := by
  simp only [RCLike.inner_apply, conj_trivial]
  rcases ha.lt_or_gt with ha | ha
  · simp only [← lt_div_iff_of_neg ha, ← div_lt_iff_of_neg ha]
    exact eq_comm
  · simp only [← lt_div_iff₀ ha, ← div_lt_iff₀ ha]
    rfl

/-- In dimension one the ham sandwich theorem gives a median: a finite measure on the line that
vanishes on points has equal mass on the two sides of some point. -/
example (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    ∃ m, μ (Iio m) = μ (Ioi m) := by
  obtain ⟨a, ha, b, h⟩ := ham_sandwich (fun _ : Unit ↦ μ)
    (fun _ a ha b ↦ Set.Subsingleton.measure_zero (fun x hx y hy ↦ by
      simpa [ha] using (show inner ℝ a x = inner ℝ a y from hx.trans hy.symm)) μ) (by simp)
  exact ⟨b / a, (measure_setOf_inner_lt_eq_iff_Iio_eq_Ioi μ ha b).1 (h ())⟩

/-- The median of the unit interval is `1 / 2`. -/
example {m : ℝ} : volume.restrict (Icc (0 : ℝ) 1) (Iio m) = volume.restrict (Icc 0 1) (Ioi m) ↔
    m = 1 / 2 := by
  have h := (measurePreserving_pointReflection volume (1 / 2 : ℝ))
    |>.restrict_setOf_inner_lt_eq_iff_of_pointReflection (s := Icc 0 1) (a := 1) (b := m)
    (by simp [support_eq_univ]) (by simp)
    (by
      ext x
      simp only [mem_preimage, mem_Icc, Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith)
    (Icc_mem_nhds (by norm_num) (by norm_num))
  rw [measure_setOf_inner_lt_eq_iff_Iio_eq_Ioi _ one_ne_zero, div_one] at h
  rw [h, RCLike.inner_apply, conj_trivial, mul_one, eq_comm]

/-- Without the condition on hyperplanes the theorem fails: the finite measure `2 δ₀ + δ₁` on the
line has atoms at `0` and `1`, and no point bisects it. -/
example {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (2 • dirac 0 + dirac 1 : Measure ℝ) {x | inner ℝ a x < b} ≠
      (2 • dirac 0 + dirac 1 : Measure ℝ) {x | b < inner ℝ a x} := by
  rw [Ne, measure_setOf_inner_lt_eq_iff_Iio_eq_Ioi _ ha]
  generalize b / a = m
  rcases lt_trichotomy m 0 with h | rfl | h
  · have h1 : m < 1 := h.trans one_pos
    simp [h, h1, h.not_gt, h1.not_gt]
    norm_num
  · simp
  · rcases lt_trichotomy m 1 with h1 | rfl | h1 <;> simp [*, h.not_gt, lt_asymm]

/-- Finiteness is needed: Lebesgue measure on `[0, ∞)` vanishes on points, and no point
bisects it. -/
example : (∀ b : ℝ, volume.restrict (Ici (0 : ℝ)) {b} = 0) ∧ ∀ a : ℝ, a ≠ 0 → ∀ b : ℝ,
    volume.restrict (Ici (0 : ℝ)) {x | inner ℝ a x < b} ≠
      volume.restrict (Ici (0 : ℝ)) {x | b < inner ℝ a x} := by
  refine ⟨fun b ↦ measure_singleton b, fun a ha b ↦ ?_⟩
  rw [Ne, measure_setOf_inner_lt_eq_iff_Iio_eq_Ioi _ ha, Measure.restrict_apply measurableSet_Iio,
    Measure.restrict_apply measurableSet_Ioi, Iio_inter_Ici, Real.volume_Ico]
  have hsub : Ioi (max (b / a) 0) ⊆ Ioi (b / a) ∩ Ici 0 := fun x hx ↦
    ⟨(le_max_left _ _).trans_lt hx, ((le_max_right _ _).trans_lt hx).le⟩
  rw [measure_mono_top hsub Real.volume_Ioi]
  exact ENNReal.ofReal_ne_top

end TauCeti
