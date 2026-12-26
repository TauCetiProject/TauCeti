/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.CategoryTheory.Triangulated.Slicing.Interval

/-!
# The generalised metric on slicings

Two slicings `s` and `t` of a pretriangulated category are within `ε` of each other when every
slice `t.P φ` lies in the interval subcategory `s.interval (Icc (φ - ε) (φ + ε))` and every slice
`s.P φ` lies in `t.interval (Icc (φ - ε) (φ + ε))`. The distance `edist s t : ℝ≥0∞` is the
infimum of these `ε ≥ 0`, and `∞` when there is none. It makes the slicings of `C` an extended
metric space, the one from which Bridgeland builds the topology on stability conditions.

## Main results

* `TauCeti.Slicing.edist_le_coe_iff`: Bridgeland's Lemma 6.1 in its infimum form. Each of the two
  conditions on the slices implies the other, so either one alone bounds the distance.
* `TauCeti.Slicing.edist_le_coe_of_phiPlus_le`: the distance is at most `ε` when `φ⁺` of every
  semistable object of either slicing, for the other, exceeds its phase by at most `ε`.
* `TauCeti.Slicing.edist_eq_iSup_P`: Bayer's Lemma 2.8. The distance is the supremum, over the
  objects `E` of the slices of `s`, of the distances between the extreme phases `φ⁺(E)` and
  between `φ⁻(E)` for `s` and for `t`.
* `TauCeti.Slicing.edist_eq_iSup`: Bridgeland's Lemma 6.1. The same supremum, taken over all
  objects of `C`.
* `TauCeti.Slicing.instEMetricSpace`: the extended metric space of slicings.
* `TauCeti.Slicing.lipschitzWith_phiPlus`, `TauCeti.Slicing.lipschitzWith_phiMinus`: at every
  object, the extreme phases are `1`-Lipschitz functions of the slicing.
* `TauCeti.Slicing.edist_smul_smul_le`: a bound for the distance between `f • s` and `g • t`, for
  invertible lifts `f` and `g` of degree one circle maps, from the distances `|f a - g b|` at phases
  `a` and `b` which are no further apart than `s` and `t`.
* `TauCeti.Slicing.interval_le_interval_of_edist_le`: within distance `ε`, an interval subcategory
  of `t` lies in the interval subcategory of `s` widened by `ε`.
* `TauCeti.Slicing.lipschitzWith_shift`, `TauCeti.Slicing.edist_shift_cancel_right`:
  `c ↦ s.shift c` is `1`-Lipschitz, and shifting two slicings by the same `c` keeps their distance.
* `TauCeti.Slicing.isometry_shift`: when `C` has a nonzero object, `c ↦ s.shift c` is an isometry
  from `ℝ`, so `edist (s.shift c) s = |c|` (`TauCeti.Slicing.edist_shift_left`).

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §6, the paragraph before Lemma 6.1 and Lemma 6.1.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §2, Lemma 2.8.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, files `GLTilde/Action/Continuous.lean` and `GLTilde/Action/JointContinuous.lean` of
  the folder `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Symmetry/` (MIT licence),
  whose `exists_slicingDist_relabel_control` and `slicingDist_smul_le_of_displacement` are the
  counterparts of `edist_smul_smul_le` for `f = g` and for `g = 1`.
-/

public section

namespace TauCeti.Slicing

open CategoryTheory Limits Set
open scoped ENNReal NNReal

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (s t : Slicing C) {E : C}

/-- Bridgeland's generalised distance between slicings: the infimum of the `ε ≥ 0` such that each
slice `t.P φ` lies in `s.interval (Icc (φ - ε) (φ + ε))` and each slice `s.P φ` lies in
`t.interval (Icc (φ - ε) (φ + ε))`, and `∞` when there is no such `ε`. -/
@[no_expose]
noncomputable instance : EDist (Slicing C) where
  edist s t := ⨅ (ε : ℝ≥0) (_ : (∀ φ, t.P φ ≤ s.interval (Icc (φ - ε) (φ + ε))) ∧
    ∀ φ, s.P φ ≤ t.interval (Icc (φ - ε) (φ + ε))), (ε : ℝ≥0∞)

/-- The distance is the infimum of the `ε ≥ 0` such that each slice of either slicing lies within
`ε` of its phase for the other. -/
lemma edist_def : edist s t = ⨅ (ε : ℝ≥0) (_ : (∀ φ, t.P φ ≤ s.interval (Icc (φ - ε) (φ + ε))) ∧
    ∀ φ, s.P φ ≤ t.interval (Icc (φ - ε) (φ + ε))), (ε : ℝ≥0∞) :=
  -- The `EDist` instance above is defined as this infimum. `(rfl)` rather than `rfl`: the instance
  -- is `@[no_expose]`, and this lemma is the supported unfolding interface instead.
  (rfl)

/-- If every slice of `s` lies within `ε` of its phase for `t`, then every slice of `t` lies within
`ε` of its phase for `s`. -/
private theorem forall_P_le_interval_Icc_symm {ε : ℝ}
    (h : ∀ φ, s.P φ ≤ t.interval (Icc (φ - ε) (φ + ε))) (φ : ℝ) :
    t.P φ ≤ s.interval (Icc (φ - ε) (φ + ε)) := by
  intro X hX
  by_cases hX₀ : IsZero X
  · exact (s.interval _).prop_of_isZero hX₀
  have hXt : t.interval {φ} X := t.P_le_interval (mem_singleton φ) X hX
  rw [s.interval_Icc_iff hX₀]
  constructor
  · -- `X` maps nonzero to its last factor for `s`, whose phases for `t` lie below `φ` otherwise.
    by_contra! hlt
    obtain ⟨B, f, hB, hf⟩ := (s.isLeast_phiMinus hX₀).1
    refine hf (t.hom_eq_zero_of_interval (fun x hx y hy ↦ ?_) hXt (h _ B hB) f)
    rw [mem_singleton_iff.1 hx]
    linarith [hy.2]
  · -- The first factor of `X` for `s` maps nonzero to `X`, and lies above `φ` for `t` otherwise.
    by_contra! hlt
    obtain ⟨A, f, hA, hf⟩ := (s.isGreatest_phiPlus hX₀).1
    refine hf (t.hom_eq_zero_of_interval (fun x hx y hy ↦ ?_) (h _ A hA) hXt f)
    rw [mem_singleton_iff.1 hy]
    linarith [hx.1]

/-- The values of `φ⁺` and of `φ⁻` at `E` for `s` and `t` are within `ε` of each other exactly when
`E` lies within `ε` of its phases for `t` as an object for `s`, and within `ε` of its phases for `s`
as an object for `t`. -/
private theorem max_edist_le_coe_iff {ε : ℝ≥0} :
    max (edist (s.phiPlus E) (t.phiPlus E)) (edist (s.phiMinus E) (t.phiMinus E)) ≤ ε ↔
      s.interval (Icc (t.phiMinus E - ε) (t.phiPlus E + ε)) E ∧
        t.interval (Icc (s.phiMinus E - ε) (s.phiPlus E + ε)) E := by
  by_cases hE : IsZero E
  · simp [hE, (s.interval _).prop_of_isZero hE, (t.interval _).prop_of_isZero hE]
  -- On `ℝ`, the closed `ε`-ball about `y` is `Icc (y - ε) (y + ε)`.
  simp only [max_le_iff, ← Metric.mem_closedEBall, Metric.closedEBall_coe, Real.closedBall_eq_Icc,
    mem_Icc, s.interval_Icc_iff hE, t.interval_Icc_iff hE]
  grind

/-- The supremum of Bayer's Lemma 2.8 is at most `ε` exactly when every slice of `s` lies within
`ε` of its phase for `t`. -/
private theorem iSup_P_le_iff {ε : ℝ≥0} :
    ⨆ (φ : ℝ) (E : C) (_ : s.P φ E),
        max (edist (s.phiPlus E) (t.phiPlus E)) (edist (s.phiMinus E) (t.phiMinus E)) ≤ ε ↔
      ∀ φ, s.P φ ≤ t.interval (Icc (φ - ε) (φ + ε)) := by
  simp only [iSup_le_iff, ObjectProperty.le_def, max_edist_le_coe_iff]
  refine forall_congr' fun φ ↦ forall₂_congr fun E hE ↦ ?_
  by_cases hE₀ : IsZero E
  · simp [(s.interval _).prop_of_isZero hE₀, (t.interval _).prop_of_isZero hE₀]
  rw [s.phiPlus_eq_of_mem hE₀ hE, s.phiMinus_eq_of_mem hE₀ hE]
  -- As `E ∈ s.P φ`, the bound on its phases for `s` follows from the one for `t`.
  refine and_iff_right_of_imp fun h ↦ s.P_le_interval ?_ E hE
  have := t.phiMinus_le_phiPlus E
  rw [t.interval_Icc_iff hE₀] at h
  constructor <;> linarith [h.1, h.2]

/-- **Bayer, Lemma 2.8.** The distance can be computed on the slices of `s` alone: it is the
supremum, over the objects `E` of the slices `s.P φ`, of the larger of `|φ⁺_s(E) - φ⁺_t(E)|` and
`|φ⁻_s(E) - φ⁻_t(E)|`. A zero object contributes `0`, so this is the supremum over the
semistable objects of `s`. Bayer writes the summands as the signed `φ⁺_t(E) - φ` and
`φ - φ⁻_t(E)`; they give the same supremum, since `φ⁻_t(E) ≤ φ⁺_t(E)`. -/
theorem edist_eq_iSup_P : edist s t = ⨆ (φ : ℝ) (E : C) (_ : s.P φ E),
    max (edist (s.phiPlus E) (t.phiPlus E)) (edist (s.phiMinus E) (t.phiMinus E)) := by
  -- The condition on the slices of `t` follows from the one on the slices of `s`.
  simp only [edist_def, and_iff_right_of_imp (forall_P_le_interval_Icc_symm s t)]
  simp only [← iSup_P_le_iff]
  exact le_antisymm ((WithTop.forall_le_coe_iff_le (α := ℝ≥0)).mp fun ε hε ↦ iInf₂_le ε hε)
    (le_iInf₂ fun _ h ↦ h)

/-- **Bridgeland, Lemma 6.1**, as an infimum. The distance is at most `ε` exactly when every slice
`t.P φ` lies in `s.interval (Icc (φ - ε) (φ + ε))`: the condition on the slices of `s` follows. -/
theorem edist_le_coe_iff {ε : ℝ≥0} :
    edist s t ≤ ε ↔ ∀ φ, t.P φ ≤ s.interval (Icc (φ - ε) (φ + ε)) := by
  rw [edist_eq_iSup_P, iSup_P_le_iff]
  exact ⟨forall_P_le_interval_Icc_symm s t, forall_P_le_interval_Icc_symm t s⟩

/-- The distance between two slicings is at most `ε` when the largest phase of every semistable
object of either slicing for the other exceeds its phase by at most `ε`. It is enough to test phases
in one interval `(c, c + 1]` of length one. No bound on the smallest phases is needed. -/
theorem edist_le_coe_of_phiPlus_le {ε : ℝ≥0} (c : ℝ)
    (hs : ∀ φ ∈ Ioc c (c + 1), ∀ E, s.P φ E → ¬ IsZero E → t.phiPlus E ≤ φ + ε)
    (ht : ∀ φ ∈ Ioc c (c + 1), ∀ E, t.P φ E → ¬ IsZero E → s.phiPlus E ≤ φ + ε) :
    edist s t ≤ ε := by
  -- a phase `φ` is moved into `(c, c + 1]` by an integer, shifting the object
  have key (s t : Slicing C)
      (h : ∀ φ ∈ Ioc c (c + 1), ∀ E, s.P φ E → ¬ IsZero E → t.phiPlus E ≤ φ + ε)
      {φ : ℝ} {E : C} (hE : s.P φ E) (hE₀ : ¬ IsZero E) : t.phiPlus E ≤ φ + ε := by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc one_pos φ c
    have := h _ (by simpa using hn) _ ((s.shift_int_iff φ n E).2 hE)
      (fun h₀ ↦ hE₀ (.of_full_of_faithful_of_isZero (shiftFunctor C n) E h₀))
    rw [t.phiPlus_shift hE₀] at this
    linarith
  rw [edist_le_coe_iff]
  intro φ E hE
  by_cases hE₀ : IsZero E
  · exact (s.interval _).prop_of_isZero hE₀
  refine (s.interval_Icc_iff hE₀).2 ⟨?_, key t s ht hE hE₀⟩
  -- `E` maps nonzero to an object of `s.P (φ⁻_s(E))`, so its `t`-phase `φ` is at most `φ⁺_t` there
  obtain ⟨B, f, hB, hf⟩ := (s.isLeast_phiMinus hE₀).1
  have := t.le_phiPlus_of_hom_ne_zero hE hf
  linarith [key s t hs hB fun h₀ ↦ hf (h₀.eq_of_tgt _ _)]

/-- Within distance `ε`, the interval subcategory `t.interval I` lies in `s.interval J` for every
`J` such that `s.interval J` is closed under extensions and `J` contains `[φ - ε, φ + ε]` for
each `φ ∈ I`. -/
theorem interval_le_interval_of_edist_le {ε : ℝ≥0} (h : edist s t ≤ ε) {I J : Set ℝ}
    [(s.interval J).IsTriangulatedClosed₂] (hIJ : ∀ φ ∈ I, Icc (φ - ε) (φ + ε) ⊆ J) :
    t.interval I ≤ s.interval J := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rw [interval_empty]
    exact fun X hX ↦ (s.interval _).prop_of_isZero hX
  exact (t.interval_le_iff hI).2 fun φ hφ ↦
    ((s.edist_le_coe_iff t).1 h φ).trans (s.interval_mono (hIJ φ hφ))

/-- Within distance `ε`, closed intervals of phases widen by at most `ε`: if `edist s t ≤ ε`, then
`t.interval (Icc a b)` lies in `s.interval (Icc (a - ε) (b + ε))`. -/
theorem interval_Icc_le_interval_Icc_of_edist_le {ε : ℝ≥0} (h : edist s t ≤ ε) (a b : ℝ) :
    t.interval (Icc a b) ≤ s.interval (Icc (a - ε) (b + ε)) :=
  s.interval_le_interval_of_edist_le t h fun _ hφ ↦
    Icc_subset_Icc (by linarith [hφ.1]) (by linarith [hφ.2])

/-- **Bridgeland, Lemma 6.1.** The distance between two slicings is Bridgeland's supremum, over
all objects `E`, of the larger of `|φ⁺_s(E) - φ⁺_t(E)|` and `|φ⁻_s(E) - φ⁻_t(E)|`. A zero object
contributes `0`, so this is the supremum over the nonzero objects. -/
theorem edist_eq_iSup : edist s t = ⨆ E : C,
    max (edist (s.phiPlus E) (t.phiPlus E)) (edist (s.phiMinus E) (t.phiMinus E)) := by
  refine le_antisymm ?_ (iSup_le fun E ↦
    (WithTop.forall_le_coe_iff_le (α := ℝ≥0)).mp fun ε (hc : edist s t ≤ ε) ↦ ?_)
  · -- Bayer's supremum runs over fewer objects.
    rw [edist_eq_iSup_P]
    exact iSup₂_le fun _ E ↦ iSup_le fun _ ↦ le_iSup_of_le E le_rfl
  have hts : edist t s ≤ ε := by simpa only [edist_def, and_comm] using hc
  -- `E` lies between its extreme phases for either slicing, and widening by `ε` bounds those for
  -- the other.
  exact (s.max_edist_le_coe_iff t).2
    ⟨s.interval_Icc_le_interval_Icc_of_edist_le t hc _ _ E (t.interval_Icc_phiMinus_phiPlus E),
      t.interval_Icc_le_interval_Icc_of_edist_le s hts _ _ E (s.interval_Icc_phiMinus_phiPlus E)⟩

/-- The values of `φ⁺` at one object for two slicings are at most their distance apart. -/
theorem edist_phiPlus_le_edist : edist (s.phiPlus E) (t.phiPlus E) ≤ edist s t :=
  (s.edist_eq_iSup t).ge.trans' (le_iSup_of_le E (le_max_left _ _))

/-- The values of `φ⁻` at one object for two slicings are at most their distance apart. -/
theorem edist_phiMinus_le_edist : edist (s.phiMinus E) (t.phiMinus E) ≤ edist s t :=
  (s.edist_eq_iSup t).ge.trans' (le_iSup_of_le E (le_max_right _ _))

/-- The slicings of `C` form an extended metric space under Bridgeland's generalised distance
`edist`. -/
noncomputable instance instEMetricSpace : EMetricSpace (Slicing C) where
  edist_self s := by simp [edist_eq_iSup]
  edist_comm s t := by simp only [edist_def, and_comm]
  edist_triangle s t u := by
    rw [edist_eq_iSup s u]
    exact iSup_le fun E ↦ max_le
      ((edist_triangle _ _ _).trans
        (add_le_add (s.edist_phiPlus_le_edist t) (t.edist_phiPlus_le_edist u)))
      ((edist_triangle _ _ _).trans
        (add_le_add (s.edist_phiMinus_le_edist t) (t.edist_phiMinus_le_edist u)))
  eq_of_edist_eq_zero {s t} h := by
    -- At distance `0` every slice of each slicing lies in the same slice of the other.
    have h₀ : edist s t ≤ (0 : ℝ≥0) := by simp [h]
    have hts := (s.edist_le_coe_iff t).1 h₀
    have hst := forall_P_le_interval_Icc_symm t s hts
    simp only [NNReal.coe_zero, sub_zero, add_zero, Icc_self, interval_singleton] at hts hst
    exact Slicing.ext (funext fun φ ↦ le_antisymm (hst φ) (hts φ))

/-- At every object `E`, `s ↦ φ⁺_s(E)` is `1`-Lipschitz for the distance between slicings. -/
theorem lipschitzWith_phiPlus (E : C) : LipschitzWith 1 fun s : Slicing C ↦ s.phiPlus E :=
  .of_edist_le fun s t ↦ s.edist_phiPlus_le_edist t

/-- At every object `E`, `s ↦ φ⁻_s(E)` is `1`-Lipschitz for the distance between slicings. -/
theorem lipschitzWith_phiMinus (E : C) : LipschitzWith 1 fun s : Slicing C ↦ s.phiMinus E :=
  .of_edist_le fun s t ↦ s.edist_phiMinus_le_edist t

variable {s t} in
/-- The distance between `f • s` and `g • t` is at most `ε` when `f a` and `g b` are at most `ε`
apart for all phases `a` and `b` which are no further apart than `s` and `t`. -/
theorem edist_smul_smul_le {f g : CircleDeg1Liftˣ} {ε : ℝ≥0∞}
    (h : ∀ a b, edist a b ≤ edist s t → edist (f a) (g b) ≤ ε) :
    edist (f • s) (g • t) ≤ ε := by
  rw [edist_eq_iSup]
  refine iSup_le fun E ↦ ?_
  by_cases hE : IsZero E
  · simp [hE]
  rw [phiPlus_smul _ _ hE, phiPlus_smul _ _ hE, phiMinus_smul _ _ hE, phiMinus_smul _ _ hE]
  exact max_le (h _ _ (s.edist_phiPlus_le_edist t)) (h _ _ (s.edist_phiMinus_le_edist t))

/-- `c ↦ s.shift c` is `1`-Lipschitz from `ℝ` to the slicings of `C`. -/
theorem lipschitzWith_shift : LipschitzWith 1 s.shift := .of_edist_le fun a b ↦ by
  rw [← translate_inv_smul, ← translate_inv_smul]
  refine edist_smul_smul_le fun x y hxy ↦ ?_
  obtain rfl : x = y := by simpa using hxy
  simp [edist_dist, Real.dist_eq, neg_add_eq_sub, abs_sub_comm]

/-- When `C` has a nonzero object, `c ↦ s.shift c` is an isometry from `ℝ` to the slicings
of `C`. -/
theorem isometry_shift (hE : ¬ IsZero E) : Isometry s.shift := fun a b ↦
  le_antisymm (by simpa using s.lipschitzWith_shift.edist_le_mul a b) (by
    simpa [s.shift_phiPlus _ hE, edist_dist, Real.dist_eq, abs_sub_comm] using
      (s.shift a).edist_phiPlus_le_edist (s.shift b) (E := E))

/-- Shifting two slicings by the same real number does not change their distance. -/
@[simp]
theorem edist_shift_cancel_right (c : ℝ) : edist (s.shift c) (t.shift c) = edist s t := by
  have h (s t : Slicing C) (c : ℝ) : edist (s.shift c) (t.shift c) ≤ edist s t := by
    rw [← translate_inv_smul, ← translate_inv_smul]
    exact edist_smul_smul_le fun a b hab ↦ by simpa [edist_dist, Real.dist_eq] using hab
  exact (h s t c).antisymm (by simpa using h (s.shift c) (t.shift c) (-c))

/-- When `C` has a nonzero object, shifting a slicing by `c` moves it by `|c|`. -/
theorem edist_shift_left (hE : ¬ IsZero E) (c : ℝ) : edist (s.shift c) s = ENNReal.ofReal |c| := by
  simpa [edist_dist, Real.dist_0_eq_abs] using (s.isometry_shift hE).edist_eq c 0

end TauCeti.Slicing
