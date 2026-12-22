/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.Discrepancy
public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.WorstCaseError
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Finset.Sort
public import TauCeti.Data.Finset.Update
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Fin.Tuple
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Hlawka–Zaremba identity

The error of an equal-weight rule on the closed unit cube is a signed sum of integrals
over its upper faces. Each integrand pairs a mixed derivative with the local discrepancy
on that face. Bounding the latter by star discrepancy gives the smooth Koksma–Hlawka
inequality, with one contribution to the variation per nonempty set of coordinates.

We expand from the upper corner by the fundamental theorem of calculus, processing
coordinates in decreasing order. This puts the directions of every iterated derivative
in increasing order, even on the boundary where derivatives are taken within the cube.
The argument uses the coordinate integration method of
`TauCeti.MeasureTheory.Integral.FaceExpansion`, with upper faces and ordered derivatives.

## References

* J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo
  way*, Acta Numerica 22 (2013), §3.5, pp. 175–176, Theorem 3.9.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace TauCeti

open NumericalAnalysis

noncomputable section

variable {s n : ℕ} {f : (Fin s → ℝ) → ℝ} {x : Fin s → ℝ}

/-- The point on the upper face indexed by `u` with free coordinates `y`. -/
def facePoint (u : Finset (Fin s)) (y : u → ℝ) : Fin s → ℝ :=
  updateFinset 1 u y

theorem facePoint_def (u : Finset (Fin s)) (y : u → ℝ) :
    facePoint u y = updateFinset (1 : Fin s → ℝ) u y := (rfl)

@[simp] theorem facePoint_apply_of_mem {u : Finset (Fin s)} {i : Fin s}
    (hi : i ∈ u) (y : u → ℝ) : facePoint u y i = y ⟨i, hi⟩ := by
  simp [facePoint_def, hi]

@[simp] theorem facePoint_apply_of_notMem {u : Finset (Fin s)} {i : Fin s}
    (hi : i ∉ u) (y : u → ℝ) : facePoint u y i = 1 := by
  simp [facePoint_def, hi]

@[simp] theorem facePoint_empty (y : (∅ : Finset (Fin s)) → ℝ) : facePoint ∅ y = 1 := by
  ext
  simp

@[fun_prop] theorem continuous_facePoint (u : Finset (Fin s)) : Continuous (facePoint u) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ u
  · simp only [facePoint_apply_of_mem hi]
    exact continuous_apply _
  · simp only [facePoint_apply_of_notMem hi]
    exact continuous_const

theorem mapsTo_facePoint (u : Finset (Fin s)) : MapsTo (facePoint u) (Icc 0 1) (Icc 0 1) := by
  intro y hy
  rw [facePoint_def]
  exact updateFinset_mem_Icc (right_mem_Icc.mpr zero_le_one) fun j ↦ ⟨hy.1 j, hy.2 j⟩

/-- The mixed derivative within the closed cube, once in each coordinate in `u`,
with directions listed in increasing order. -/
def faceDerivative (f : (Fin s → ℝ) → ℝ) (u : Finset (Fin s)) (x : Fin s → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ u.card f (Icc 0 1) x (fun k ↦ Pi.single (u.orderEmbOfFin rfl k) 1)

theorem faceDerivative_def (f : (Fin s → ℝ) → ℝ) (u : Finset (Fin s)) (x : Fin s → ℝ) :
    faceDerivative f u x = iteratedFDerivWithin ℝ u.card f (Icc 0 1) x
      (fun k ↦ Pi.single (u.orderEmbOfFin rfl k) 1) := (rfl)

@[simp] theorem faceDerivative_empty (f : (Fin s → ℝ) → ℝ) : faceDerivative f ∅ = f := by
  ext x
  exact iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := f) (s := Icc 0 1) (x := x) _

/-- The smooth Hardy–Krause variation anchored at the upper corner. -/
def smoothVariation (f : (Fin s → ℝ) → ℝ) : ℝ≥0∞ :=
  ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
    ∫⁻ y in Icc (0 : u → ℝ) 1, ‖faceDerivative f u (facePoint u y)‖ₑ

theorem smoothVariation_eq_sum (f : (Fin s → ℝ) → ℝ) :
    smoothVariation f = ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
      ∫⁻ y in Icc (0 : u → ℝ) 1, ‖faceDerivative f u (facePoint u y)‖ₑ := (rfl)

theorem continuousOn_faceDerivative (hf : ContDiffOn ℝ s f (Icc 0 1)) (u : Finset (Fin s)) :
    ContinuousOn (faceDerivative f u) (Icc 0 1) := by
  have hu : u.card ≤ s := by simpa using u.card_le_univ
  have hd : UniqueDiffOn ℝ (Icc (0 : Fin s → ℝ) 1) := by
    rw [← pi_univ_Icc]
    exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc_zero_one
  unfold faceDerivative
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ _).continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (Nat.cast_le.mpr hu) hd)

/-- The mixed derivative restricted to its upper face is integrable. -/
theorem integrableOn_faceDerivative_facePoint (hf : ContDiffOn ℝ s f (Icc 0 1))
    (u : Finset (Fin s)) :
    IntegrableOn (fun y ↦ faceDerivative f u (facePoint u y)) (Icc 0 1) :=
  ((continuousOn_faceDerivative hf u).comp (continuous_facePoint u).continuousOn
    (mapsTo_facePoint u)).integrableOn_compact isCompact_Icc

/-- Smoothness on the closed cube ensures that the variation is finite. -/
theorem smoothVariation_lt_top (hf : ContDiffOn ℝ s f (Icc 0 1)) : smoothVariation f < ∞ := by
  rw [smoothVariation_eq_sum, ENNReal.sum_lt_top]
  exact fun u _ ↦ (integrableOn_faceDerivative_facePoint hf u).hasFiniteIntegral

private theorem faceDerivative_insert_min {u : Finset (Fin s)} {i : Fin s}
    (hi : ∀ j ∈ u, i < j) (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ) :
    faceDerivative f (insert i u) x =
      fderivWithin ℝ (iteratedFDerivWithin ℝ u.card f (Icc 0 1)) (Icc 0 1) x
        (Pi.single i 1) (fun k ↦ Pi.single (u.orderEmbOfFin rfl k) 1) := by
  have hc := Finset.card_insert_of_notMem (fun h ↦ lt_irrefl i (hi i h))
  have he : Fin.cons i (u.orderEmbOfFin rfl) = ⇑((insert i u).orderEmbOfFin hc) := by
    refine Finset.orderEmbOfFin_unique hc ?_ (Fin.strictMono_cons.mpr
      ⟨fun k ↦ hi _ (u.orderEmbOfFin_mem rfl k), (u.orderEmbOfFin rfl).strictMono⟩)
    intro k
    cases k using Fin.cases with
    | zero => simp
    | succ k => simp [u.orderEmbOfFin_mem rfl k]
  have hrepr (m : ℕ) (hm : (insert i u).card = m) :
      faceDerivative f (insert i u) x = iteratedFDerivWithin ℝ m f (Icc 0 1) x
        (fun k ↦ Pi.single ((insert i u).orderEmbOfFin hm k) 1) := by
    subst m
    rw [faceDerivative_def]
  rw [hrepr _ hc, ← he, iteratedFDerivWithin_succ_apply_left]
  simp [Fin.tail_def]

/-- Differentiating a face derivative in a smaller coordinate inserts that direction
at the head of its ordered list. The slice can lie entirely on the boundary. -/
theorem hasDerivWithinAt_faceDerivative_update (hf : ContDiffOn ℝ s f (Icc 0 1))
    {u : Finset (Fin s)} {i : Fin s} (hi : ∀ j ∈ u, i < j) (hx : x ∈ Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun r ↦ faceDerivative f u (update x i r))
      (faceDerivative f (insert i u) (update x i t)) (Icc 0 1) t := by
  have hu : u.card < s := by
    have h := (insert i u).card_le_univ
    rw [Finset.card_insert_of_notMem (fun h ↦ lt_irrefl i (hi i h)), Fintype.card_fin] at h
    exact h
  have hd : UniqueDiffOn ℝ (Icc (0 : Fin s → ℝ) 1) := by
    rw [← pi_univ_Icc]
    exact UniqueDiffOn.univ_pi fun _ ↦ uniqueDiffOn_Icc_zero_one
  have hm : MapsTo (update x i) (Icc 0 1) (Icc 0 1) := by
    rw [← pi_univ_Icc] at hx ⊢
    exact fun _ hr ↦ (update_mem_pi_iff_of_mem hx).mpr fun _ ↦ hr
  have h := hf.differentiableOn_iteratedFDerivWithin (Nat.cast_lt.mpr hu) hd _ (hm ht)
  rw [faceDerivative_insert_min hi]
  exact (h.hasFDerivWithinAt.continuousMultilinear_apply_const
    (fun k ↦ Pi.single (u.orderEmbOfFin rfl k) 1)).comp_hasDerivWithinAt t
      (hasDerivAt_update x i t).hasDerivWithinAt hm

private theorem integral_faceDerivative_insert (hf : ContDiffOn ℝ s f (Icc 0 1))
    {u : Finset (Fin s)} {i : Fin s} (hi : ∀ j ∈ u, i < j) (hx : x ∈ Icc 0 1) :
    (∫ t in Icc (0 : ℝ) 1, if x i ≤ t then faceDerivative f (insert i u) (update x i t)
      else 0) = faceDerivative f u (update x i 1) - faceDerivative f u x := by
  have h0 : 0 ≤ x i := hx.1 i
  have h1 : x i ≤ 1 := hx.2 i
  have hc (v : Finset (Fin s)) :
      ContinuousOn (fun t ↦ faceDerivative f v (update x i t)) (Icc (x i) 1) := by
    apply (continuousOn_faceDerivative hf v).comp (by fun_prop : ContinuousOn (update x i) _)
    rw [← pi_univ_Icc] at hx ⊢
    exact fun _ hr ↦ (update_mem_pi_iff_of_mem hx).mpr fun _ ↦ ⟨h0.trans hr.1, hr.2⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1 (hc u)
    (fun t ht ↦ (hasDerivWithinAt_faceDerivative_update hf hi hx
      ⟨h0.trans ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds (h0.trans_lt ht.1) ht.2))
    ((hc _).intervalIntegrable_of_Icc h1)
  rw [intervalIntegral.integral_of_le h1, ← integral_Icc_eq_integral_Ioc, update_eq_self] at h
  have he : Icc 0 1 ∩ Ici (x i) = Icc (x i) 1 := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    grind
  rw [← he, ← setIntegral_indicator measurableSet_Ici] at h
  simpa only [indicator, mem_Ici] using h

/-! ### Expansion from the upper corner -/

/-- When the coordinates in `S` have been expanded, the term indexed by `u ⊆ S` integrates
in `u`, fixes `S ∖ u` at one and leaves the remaining coordinates at `x`. -/
private def upperTerm (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ)
    (S u : Finset (Fin s)) (y : Fin s → ℝ) : ℝ :=
  if ∀ j ∈ u, x j ≤ y j then faceDerivative f u (u.piecewise y (S.piecewise 1 x)) else 0

private theorem integrable_upperTerm (hf : ContDiffOn ℝ s f (Icc 0 1)) (hx : x ∈ Icc 0 1)
    (S u : Finset (Fin s)) :
    IntegrableOn (upperTerm f x S u) (Icc 0 1) := by
  have hc : Continuous (fun y ↦ u.piecewise y (S.piecewise (1 : Fin s → ℝ) x)) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j ∈ u
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hj]
      exact continuous_apply _
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hj]
      exact continuous_const
  have hm : MapsTo (fun y ↦ u.piecewise y (S.piecewise 1 x)) (Icc 0 1) (Icc 0 1) := by
    intro y hy
    exact u.piecewise_mem_Icc_of_mem_of_mem hy
      (S.piecewise_mem_Icc_of_mem_of_mem (right_mem_Icc.mpr zero_le_one) hx)
  have hset : MeasurableSet {y : Fin s → ℝ | ∀ j ∈ u, x j ≤ y j} := by
    simp only [ofPred_forall]
    exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le measurable_const
      (measurable_pi_apply j)
  have hint := (((continuousOn_faceDerivative hf u).comp hc.continuousOn hm).integrableOn_compact
    isCompact_Icc (μ := volume)).indicator hset
  refine Integrable.congr hint (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [upperTerm, indicator]

private theorem integral_update_upperTerm (hf : ContDiffOn ℝ s f (Icc 0 1))
    (hx : x ∈ Icc 0 1) {S u : Finset (Fin s)} {i : Fin s} (hiS : i ∉ S)
    (hi : ∀ j ∈ u, i < j) {y : Fin s → ℝ} (hy : y ∈ Icc 0 1) :
    (∫ t in Icc (0 : ℝ) 1, upperTerm f x (insert i S) (insert i u) (update y i t)) =
      upperTerm f x (insert i S) u y - upperTerm f x S u y := by
  have hiu : i ∉ u := fun h ↦ lt_irrefl i (hi i h)
  let z := u.piecewise y (S.piecewise 1 x)
  have hz : z ∈ Icc 0 1 :=
    u.piecewise_mem_Icc_of_mem_of_mem hy
      (S.piecewise_mem_Icc_of_mem_of_mem (right_mem_Icc.mpr zero_le_one) hx)
  have hcut (t : ℝ) : (∀ j ∈ insert i u, x j ≤ update y i t j) ↔
      x i ≤ t ∧ ∀ j ∈ u, x j ≤ y j := by
    rw [Finset.forall_mem_insert, update_self]
    refine and_congr_right' (forall₂_congr fun j hj ↦ ?_)
    rw [update_of_ne (hi j hj).ne']
  have hbase : u.piecewise y ((insert i S).piecewise 1 x) = update z i 1 := by
    ext j
    by_cases h : j = i
    · subst j
      simp [hiu]
    · simp [z, Finset.piecewise, h]
  have hnew (t : ℝ) : (insert i u).piecewise (update y i t) ((insert i S).piecewise 1 x) =
      update z i t := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [z, Finset.piecewise, h]
  simp only [upperTerm, hcut, hbase, hnew]
  by_cases h : ∀ j ∈ u, x j ≤ y j
  · have hzi : z i = x i := by simp [z, hiu, hiS]
    simpa only [eq_true h, and_true, ite_true, hzi] using integral_faceDerivative_insert hf hi hz
  · simp [h]

private theorem integral_upperTerm_insert (hf : ContDiffOn ℝ s f (Icc 0 1))
    (hx : x ∈ Icc 0 1) {S u : Finset (Fin s)} {i : Fin s} (hiS : i ∉ S)
    (hi : ∀ j ∈ u, i < j) :
    (∫ y in Icc 0 1, upperTerm f x (insert i S) (insert i u) y) =
      (∫ y in Icc 0 1, upperTerm f x (insert i S) u y) -
        ∫ y in Icc 0 1, upperTerm f x S u y := by
  rw [← integral_sub (integrable_upperTerm hf hx _ _) (integrable_upperTerm hf hx _ _)]
  have h := integrable_upperTerm hf hx (insert i S) (insert i u)
  unfold IntegrableOn at h
  -- Refresh coordinate i by an independent uniform variable before applying the slice formula.
  have hμ : volume.restrict (Icc (0 : Fin s → ℝ) 1) =
      Measure.pi fun _ : Fin s ↦ volume.restrict (Icc (0 : ℝ) 1) := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    simp only [Pi.zero_apply, Pi.one_apply]
  rw [hμ] at h ⊢
  rw [← integral_integral_update_pi _ i h, ← hμ]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact integral_update_upperTerm hf hx hiS hi hy

private theorem eq_sum_upperTerm (hf : ContDiffOn ℝ s f (Icc 0 1)) (hx : x ∈ Icc 0 1)
    (S : Finset (Fin s)) :
    f x = ∑ u ∈ S.powerset, (-1 : ℝ) ^ u.card * ∫ y in Icc 0 1, upperTerm f x S u y := by
  induction S using Finset.induction_on_min with
  | empty => simp [upperTerm, measureReal_def, Real.volume_Icc_pi]
  | insert i S hi ih =>
    have hiS : i ∉ S := fun h ↦ lt_irrefl i (hi i h)
    rw [Finset.sum_powerset_insert hiS, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hiu : ∀ j ∈ u, i < j := fun j hj ↦ hi j (Finset.mem_powerset.mp hu hj)
    rw [integral_upperTerm_insert hf hx hiS hiu,
      Finset.card_insert_of_notMem (fun h ↦ lt_irrefl i (hiu i h)), pow_succ]
    ring

/-- A face contributes its mixed derivative at `y` precisely when the closed box
below that face point contains the evaluation point `x`. -/
private def faceIntegrand (f : (Fin s → ℝ) → ℝ) (u : Finset (Fin s))
    (x : Fin s → ℝ) (y : u → ℝ) : ℝ :=
  (Icc 0 (facePoint u y)).indicator (fun _ ↦ faceDerivative f u (facePoint u y)) x

private theorem integrable_faceIntegrand (hf : ContDiffOn ℝ s f (Icc 0 1))
    (u : Finset (Fin s)) (x : Fin s → ℝ) :
    IntegrableOn (faceIntegrand f u x) (Icc 0 1) := by
  have h : MeasurableSet {y : u → ℝ | x ∈ Icc 0 (facePoint u y)} :=
    (isClosed_const.inter (isClosed_le continuous_const (continuous_facePoint u))).measurableSet
  have hi := integrableOn_faceDerivative_facePoint hf u
  refine Integrable.congr (hi.indicator h) (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [faceIntegrand, indicator]

private theorem integral_upperTerm_univ (hf : ContDiffOn ℝ s f (Icc 0 1))
    (hx : x ∈ Icc 0 1) (u : Finset (Fin s)) :
    (∫ y in Icc 0 1, upperTerm f x Finset.univ u y) =
      ∫ y in Icc 0 1, faceIntegrand f u x y := by
  have hp : MeasurePreserving (fun y : Fin s → ℝ ↦ fun j : u ↦ y j)
      (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) := by
    simp only [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, Pi.zero_apply, Pi.one_apply]
    exact measurePreserving_pi_comp_embedding (fun _ ↦ volume.restrict (Icc (0 : ℝ) 1))
      (Function.Embedding.subtype fun j ↦ j ∈ u)
  rw [← hp.hasLaw.integral_comp (integrable_faceIntegrand hf u x).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have he : facePoint u (fun j ↦ y j) = u.piecewise y 1 := by
    ext j
    by_cases hj : j ∈ u <;> simp [hj]
  have hcut : x ∈ Icc 0 (u.piecewise y 1) ↔ ∀ j ∈ u, x j ≤ y j := by
    refine ⟨fun h j hj ↦ ?_, fun h ↦ ⟨hx.1, fun j ↦ ?_⟩⟩
    · simpa [hj] using h.2 j
    · by_cases hj : j ∈ u
      · simpa [hj] using h j hj
      · simpa [hj] using hx.2 j
  simp only [comp_apply, upperTerm, Finset.piecewise_univ, faceIntegrand, he, indicator, hcut]

/-- The upper-face expansion of a smooth function on the closed cube.
The term for the empty face is the value at the upper corner. -/
theorem eq_sum_integral_faceDerivative (hf : ContDiffOn ℝ s f (Icc 0 1)) (hx : x ∈ Icc 0 1) :
    f x = ∑ u : Finset (Fin s), (-1 : ℝ) ^ u.card *
      ∫ y in Icc (0 : u → ℝ) 1, (Icc 0 (facePoint u y)).indicator
        (fun _ ↦ faceDerivative f u (facePoint u y)) x := by
  rw [eq_sum_upperTerm hf hx Finset.univ, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_upperTerm_univ hf hx]
  simp only [faceIntegrand]

/-! ### Averaging the expansion -/

private theorem integrable_uncurry_faceIntegrand (hf : ContDiffOn ℝ s f (Icc 0 1))
    (u : Finset (Fin s)) :
    Integrable (uncurry (faceIntegrand f u))
      ((volume.restrict (Icc 0 1)).prod (volume.restrict (Icc 0 1))) := by
  have hi := integrableOn_faceDerivative_facePoint hf u
  have hm : MeasurableSet {p : (Fin s → ℝ) × (u → ℝ) | p.1 ∈ Icc 0 (facePoint u p.2)} :=
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst ((continuous_facePoint u).comp continuous_snd))).measurableSet
  have : IsFiniteMeasure (volume.restrict (Icc (0 : Fin s → ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  unfold IntegrableOn at hi
  refine Integrable.congr ((hi.comp_snd _).indicator hm) (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [uncurry, faceIntegrand, indicator]

private theorem faceIntegrand_error (P : Fin n → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (u : Finset (Fin s)) {y : u → ℝ} (hy : y ∈ Icc 0 1) :
    (∑ i, faceIntegrand f u (P i) y) / n - (∫ x in Icc 0 1, faceIntegrand f u x y) =
      faceDerivative f u (facePoint u y) * localDiscrepancy P (facePoint u y) := by
  classical
  have hz := mapsTo_facePoint u hy
  unfold faceIntegrand
  rw [setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (Icc_subset_Icc_right hz.2), setIntegral_const]
  rw [measureReal_def, Real.volume_Icc_pi_toReal hz.1, smul_eq_mul,
    localDiscrepancy_eq_card_div_sub_prod]
  simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Pi.zero_apply, sub_zero]
  ring

private theorem integral_faceIntegrand_error (P : Fin n → Fin s → ℝ)
    (hf : ContDiffOn ℝ s f (Icc 0 1)) (u : Finset (Fin s)) :
    (∑ i, ∫ y in Icc 0 1, faceIntegrand f u (P i) y) / n -
        (∫ x in Icc 0 1, ∫ y in Icc 0 1, faceIntegrand f u x y) =
      ∫ y in Icc (0 : u → ℝ) 1,
        faceDerivative f u (facePoint u y) * localDiscrepancy P (facePoint u y) := by
  have h := integrable_uncurry_faceIntegrand hf u
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (faceIntegrand f u (P i)) (volume.restrict (Icc 0 1)) :=
    integrable_faceIntegrand hf u _
  have hr := h.integral_prod_right
  simp only [uncurry] at hr
  rw [integral_integral_swap h, ← integral_finsetSum _ hi, ← integral_div,
    ← integral_sub ((integrable_finsetSum _ hi).div_const _) hr]
  exact setIntegral_congr_fun measurableSet_Icc fun _ hy ↦ faceIntegrand_error P f u hy

/-- **Hlawka–Zaremba identity** for a nonempty indexed sample in the closed unit cube.
Upper faces use closed boxes, so points with coordinates equal to one are counted. -/
theorem hlawkaZaremba (hn : 0 < n) (P : Fin n → Fin s → ℝ) (hP : ∀ i, P i ∈ Icc 0 1)
    (f : (Fin s → ℝ) → ℝ) (hf : ContDiffOn ℝ s f (Icc 0 1)) :
    qmcRule P f - (∫ x in Icc 0 1, f x) =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).erase ∅,
        (-1 : ℝ) ^ u.card * ∫ y in Icc (0 : u → ℝ) 1,
          faceDerivative f u (facePoint u y) * localDiscrepancy P (facePoint u y) := by
  have hexp (x : Fin s → ℝ) (hx : x ∈ Icc 0 1) :
      f x = ∑ u : Finset (Fin s), (-1 : ℝ) ^ u.card *
        ∫ y in Icc 0 1, faceIntegrand f u x y :=
    eq_sum_integral_faceDerivative hf hx
  have hi (u : Finset (Fin s)) (_ : u ∈ Finset.univ) :
      Integrable (fun x ↦ (-1 : ℝ) ^ u.card * ∫ y in Icc 0 1, faceIntegrand f u x y)
        (volume.restrict (Icc 0 1)) :=
    (integrable_uncurry_faceIntegrand hf u).integral_prod_left.const_mul _
  have htop : localDiscrepancy P 1 = 0 := by
    rw [localDiscrepancy_eq_card_div_sub_prod, Finset.filter_true_of_mem (fun i _ ↦ hP i)]
    simp [hn.ne']
  -- The empty face contributes zero because every sample point lies below the upper corner.
  rw [Finset.sum_erase _ (by simp [htop]), qmcRule_def]
  rw [setIntegral_congr_fun measurableSet_Icc hexp, integral_finsetSum _ hi]
  rw [Finset.sum_congr rfl (fun i _ ↦ hexp _ (hP i)), Finset.sum_comm,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum, integral_const_mul, mul_div_assoc, ← mul_sub,
    integral_faceIntegrand_error P hf]

/-- **Smooth Koksma–Hlawka inequality**. Star discrepancy controls the integration error
with the smooth Hardy–Krause variation as the factor depending on the integrand. -/
theorem koksmaHlawka_of_contDiffOn (hn : 0 < n) (P : Fin n → Fin s → ℝ)
    (hP : ∀ i, P i ∈ Icc 0 1) (f : (Fin s → ℝ) → ℝ) (hf : ContDiffOn ℝ s f (Icc 0 1)) :
    ENNReal.ofReal |qmcRule P f - (∫ x in Icc 0 1, f x)| ≤
      starDiscrepancy P * smoothVariation f := by
  rw [← Real.eNorm_eq_ofReal_abs, hlawkaZaremba hn P hP f hf, smoothVariation_eq_sum,
    Finset.mul_sum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  simp only [eNorm_mul, eNorm_pow, eNorm_neg, eNorm_one, one_pow, one_mul]
  rw [← lintegral_const_mul' _ _ (starDiscrepancy_ne_top P)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [eNorm_mul, mul_comm, Real.eNorm_eq_ofReal_abs]
  exact mul_le_mul_left (ofReal_abs_localDiscrepancy_le_starDiscrepancy P
    (mapsTo_facePoint u hy)) _

end

end TauCeti
