/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Zeros

/-!
# Kac's counting formula

Let `T` be a compact subset of a finite-dimensional real inner product space, `F` a map to the
same space that is continuous on `T` and `C¹` on its interior, `g` a mark continuous on `T`, `B` a
set of marks and `u` a level. Suppose that every solution of `F t = u` in `T` is an interior point
of `T` at which the derivative of `F` is invertible and whose mark `g t` lies off the frontier of
`B`. Then these solutions are finitely many, and for every small `ε > 0` the number of them whose
mark lies in `B` is

`∫_T δ_ε(F t - u) 1_B(g t) |det DF(t)| dt`,

where `δ_ε = |B(0, ε)|⁻¹ 1_{B(0, ε)}` is the normalized indicator of the ball of radius `ε`. This
is Kac's counting formula, the deterministic step of the Kac–Rice formula.

The proof combines two facts. The area formula with multiplicity
(`TauCeti.setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul`) turns the integral into
the average over the ball `B(u, ε)` of the number of marked solutions of `F t = v`. By the inverse
function theorem this number does not depend on `v` near `u`
(`IsCompact.eventually_encard_sep_eq_and_mem_eq`), since near each solution the marks stay inside,
respectively outside, the set `B`.

## Main results

* `TauCeti.integral_bump_abs_det_fderiv_eq_ncard_levelSet`: Kac's counting formula, for a
  self-map of a finite-dimensional real inner product space.
* `TauCeti.integral_bump_eq_ncard_levelSet`: the same for maps of `ℝⁿ`, with the determinant of
  the matrix `TauCeti.derivMatrix F t` of partial derivatives.
* `IsCompact.lintegral_bump_abs_det_fderiv_eq_encard_levelSet`: the lower-integral form of
  `TauCeti.integral_bump_abs_det_fderiv_eq_ncard_levelSet` under the same local hypotheses,
  equal to the `Set.encard` of the
  marked solutions, the form used by the Kac–Rice formula.
* `TauCeti.lintegral_bump_abs_det_fderiv_eq_setLAverage_encard`: for every ball `B(u, ε)` this lower
  integral is the average over `v` in the ball of the number of marked solutions of `F t = v`. The
  map must be differentiable at marked points of `T`. Unlike the eventual formula, this requires
  `T` to be null-measurable and the mark preimage to be null-measurable on `T`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, Theorem 11.2.3, (11.2.9), p. 269. The source takes `T` closed; compactness is what makes
  the solutions finitely many.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

section Stability

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] {F : E → E}
  {g : E → Y} {T : Set E} {B : Set Y} {u : E}

/-- The stability step of Kac's counting formula: under its hypotheses the solutions of `F t = u`
in `T` are finitely many, and for some `ε₀ > 0` every level `v` in the ball `B(u, ε₀)` has as many
solutions in `T` with mark in `B` as `u`, and only solutions in `T` satisfying the regularity
hypothesis made at `u`. -/
private theorem finite_and_exists_pos_forall_mem_ball (hT : IsCompact T) (hFc : ContinuousOn F T)
    (hF : ContDiffOn ℝ 1 F (interior T)) (hg : ContinuousOn g T)
    (hreg : ∀ t ∈ T, F t = u → t ∈ interior T ∧ g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0) :
    {t ∈ T | F t = u}.Finite ∧ ∃ ε₀ > 0, ∀ v ∈ ball u ε₀,
      {t ∈ T | F t = v ∧ g t ∈ B}.encard = {t ∈ T | F t = u ∧ g t ∈ B}.ncard ∧
        ∀ t ∈ T, F t = v → t ∈ interior T ∧ g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0 := by
  have hinv (t : E) (htT : t ∈ T) (ht : F t = u) : (fderiv ℝ F t).IsInvertible := by
    obtain ⟨hint, -, hdet⟩ := hreg t htT ht
    -- A solution is an interior point of the compact set `T`, so the space is finite-dimensional.
    have := hT.locallyCompactSpace_of_mem_nhds_of_addGroup (mem_interior_iff_mem_nhds.1 hint)
    have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
    exact ⟨_, (fderiv ℝ F t).coe_toContinuousLinearEquivOfDetNeZero hdet⟩
  have hfin : (T ∩ F ⁻¹' {u}).Finite :=
    hT.finite_inter_preimage_of_isInvertible_fderiv hFc fun t ht ↦ hinv t ht.1 ht.2
  have hcount := hT.eventually_encard_sep_eq_and_mem_eq (𝕜 := ℝ) (y := u) (B := B) hFc hg
    (fun t htT ht ↦ (hreg t htT ht).2.1) fun t htT ht _ ↦
      have hint := (hreg t htT ht).1
      ⟨hint, (hF.contDiffAt (isOpen_interior.mem_nhds hint)).hasStrictFDerivAt_fderiv one_ne_zero,
        hinv t htT ht⟩
  -- The points satisfying the regularity hypothesis form an open set `O`, which contains every
  -- solution in `T`; so the solutions in `T` of `F t = v`, for `v` near `u`, also lie in `O`.
  set O := interior T ∩ g ⁻¹' (frontier B)ᶜ ∩
    (interior T ∩ fderiv ℝ F ⁻¹' {L : E →L[ℝ] E | L.det ≠ 0})
  have hO : IsOpen O :=
    ((hg.mono interior_subset).isOpen_inter_preimage isOpen_interior
      isClosed_frontier.isOpen_compl).inter
      (isOpen_inter_preimage_fderiv_det_ne_zero isOpen_interior hF)
  obtain ⟨N, hN, hNO⟩ := hT.exists_mem_nhds_inter_preimage_subset_of_forall_eq hFc hO
    fun t htT ht ↦
      have h := hreg t htT ht
      ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 (hcount.and hN)
  refine ⟨hfin, ε₀, hε₀, fun v hv ↦ ⟨?_, fun t htT ht ↦ ?_⟩⟩
  · have hfinB : {t ∈ T | F t = u ∧ g t ∈ B}.Finite := hfin.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
    rw [(hball hv).1, hfinB.cast_ncard_eq]
  · have htO : t ∈ O := hNO ⟨htT, mem_preimage.2 (ht ▸ (hball hv).2)⟩
    exact ⟨htO.1.1, htO.1.2, htO.2.2⟩

end Stability

section Kac

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Y] {F : E → E} {g : E → Y} {T : Set E}
  {B : Set Y} {u : E}

/-- If every level in the ball `B(u, ε)` has exactly `N` solutions in a set `S` of regular points,
then the integral over `S` of `|det DF|` times the indicator of `F t ∈ B(u, ε)` is `N` times the
volume of the ball, by the area formula. -/
private theorem setIntegral_abs_det_fderiv_smul_indicator_eq {S : Set E} {ε : ℝ} {N : ℕ}
    (hS : NullMeasurableSet S) (hdet : ∀ t ∈ S, (fderiv ℝ F t).det ≠ 0)
    (hfib : ∀ v ∈ ball u ε, (S ∩ F ⁻¹' {v}).encard = N) :
    ∫ t in S, |(fderiv ℝ F t).det| • (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) =
      volume.real (ball u ε) * N := by
  have hfin (v : E) (hv : (ball u ε).indicator (fun _ ↦ (1 : ℝ)) v ≠ 0) :
      (S ∩ F ⁻¹' {v}).Finite := by
    rw [← Set.encard_lt_top_iff, hfib v (mem_of_indicator_ne_zero hv)]
    exact ENat.natCast_lt_top N
  have harea := setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul hS hdet
    (measurable_const.indicator measurableSet_ball).aestronglyMeasurable (.of_forall hfin)
  have hcount : (fun v ↦ ((S ∩ F ⁻¹' {v}).ncard : ℝ) • (ball u ε).indicator (fun _ ↦ (1 : ℝ)) v) =
      (ball u ε).indicator fun _ ↦ (N : ℝ) := by
    ext v
    by_cases hv : v ∈ ball u ε
    · simp [hv, Set.ncard_def, hfib v hv]
    · simp [hv]
  rw [harea, hcount, integral_indicator_const _ measurableSet_ball, smul_eq_mul]

/-- **Kac's counting formula.** Let `T` be a compact subset of a finite-dimensional real inner
product space, `F` a map to the same space that is continuous on `T` and `C¹` on the interior of
`T`, `g` a mark, continuous on `T`, with values in a topological space, and `B` a set of marks. If
every solution of `F t = u` in `T` is an interior point of `T` whose mark lies off the frontier of
`B` and at which `det DF(t) ≠ 0`, then these solutions are finitely many, and for every small
`ε > 0` the number of them with mark in `B` is
`∫_T |B(u, ε)|⁻¹ 1_{B(u, ε)}(F t) 1_B(g t) |det DF(t)| dt`. -/
theorem integral_bump_abs_det_fderiv_eq_ncard_levelSet (hT : IsCompact T)
    (hFc : ContinuousOn F T) (hF : ContDiffOn ℝ 1 F (interior T)) (hg : ContinuousOn g T)
    (hreg : ∀ t ∈ T, F t = u →
      t ∈ interior T ∧ g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0) :
    {t ∈ T | F t = u}.Finite ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t in T, (volume.real (ball u ε))⁻¹ * (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) *
          B.indicator (fun _ ↦ (1 : ℝ)) (g t) * |(fderiv ℝ F t).det| =
        ({t ∈ T | F t = u ∧ g t ∈ B}.ncard : ℝ) := by
  obtain ⟨hfin, ε₀, hε₀, hball⟩ := finite_and_exists_pos_forall_mem_ball hT hFc hF hg hreg
  refine ⟨hfin, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hball' (v : E) (hv : v ∈ ball u ε) := hball v (ball_subset_ball hε.2.le hv)
  set N := {t ∈ T | F t = u ∧ g t ∈ B}.ncard
  set G : E → ℝ := (ball u ε).indicator fun _ ↦ 1
  -- The regular points of `T` with mark in the interior of `B`.
  set S := interior T ∩ g ⁻¹' interior B ∩
    (interior T ∩ fderiv ℝ F ⁻¹' {L : E →L[ℝ] E | L.det ≠ 0})
  have hS : MeasurableSet S := (((hg.mono interior_subset).isOpen_inter_preimage isOpen_interior
    isOpen_interior).inter
      (isOpen_inter_preimage_fderiv_det_ne_zero isOpen_interior hF)).measurableSet
  have hST : S ⊆ T := fun t ht ↦ interior_subset ht.1.1
  -- Over the ball, `S` contains all solutions with mark in `B`.
  have hmem (t : E) (htT : t ∈ T) (hFt : F t ∈ ball u ε) (hgB : g t ∈ B) : t ∈ S := by
    obtain ⟨hint, hfr, hdet⟩ := (hball' (F t) hFt).2 t htT rfl
    exact ⟨⟨hint, (mem_interior_iff_notMem_frontier hgB).2 hfr⟩, hint, hdet⟩
  have hfib (v : E) (hv : v ∈ ball u ε) : (S ∩ F ⁻¹' {v}).encard = N := by
    rw [← (hball' v hv).1]
    congr 1
    ext t
    refine ⟨fun ⟨htS, htv⟩ ↦ ⟨hST htS, htv, interior_subset htS.1.2⟩, fun ⟨htT, htv, hgB⟩ ↦ ?_⟩
    exact ⟨hmem t htT (htv ▸ hv) hgB, htv⟩
  -- Off `S`, the integrand vanishes; on `S`, the indicator of `B` is `1`.
  have hrestrict : ∫ t in T, (volume.real (ball u ε))⁻¹ * G (F t) *
      B.indicator (fun _ ↦ (1 : ℝ)) (g t) * |(fderiv ℝ F t).det| =
        ∫ t in S, (volume.real (ball u ε))⁻¹ * (|(fderiv ℝ F t).det| • G (F t)) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT.measurableSet hST]
    · refine setIntegral_congr_fun hS fun t ht ↦ ?_
      simp only [indicator_of_mem (interior_subset ht.1.2), smul_eq_mul]
      ring
    · rintro t ⟨htT, htS⟩
      by_cases hFt : F t ∈ ball u ε
      · simp [indicator_of_notMem fun hgB ↦ htS (hmem t htT hFt hgB)]
      · simp [G, indicator_of_notMem hFt]
  have hpos : 0 < volume.real (ball u ε) :=
    ENNReal.toReal_pos (measure_ball_pos volume u hε.1).ne' measure_ball_lt_top.ne
  rw [hrestrict, integral_const_mul, setIntegral_abs_det_fderiv_smul_indicator_eq
    hS.nullMeasurableSet (fun t ht ↦ ht.2.2) hfib, inv_mul_cancel_left₀ hpos.ne']

omit [TopologicalSpace Y] in
/-- **The integral of Kac's counting formula is an average of counts.** If `F` is differentiable at
each marked point of a null-measurable `T` and the mark preimage is null-measurable on `T`, then
`|B(u, ε)|⁻¹ ∫⁻_T 1_{B(u, ε)}(F t) |det DF(t)| 1_B(g t) dt` is the average over `v` in the ball
`B(u, ε)` of the number of solutions of `F t = v` in `T` with mark in `B`, by the area formula. -/
theorem lintegral_bump_abs_det_fderiv_eq_setLAverage_encard
    (hF : ∀ t ∈ g ⁻¹' B ∩ T, DifferentiableAt ℝ F t) (hT : NullMeasurableSet T)
    (hB : NullMeasurableSet (g ⁻¹' B) (volume.restrict T))
    (u : E) (ε : ℝ) :
    (volume (ball u ε))⁻¹ * ∫⁻ t in T, (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t) *
        ENNReal.ofReal |(fderiv ℝ F t).det| * B.indicator (fun _ ↦ 1) (g t) =
      ⨍⁻ v in ball u ε, ({t ∈ T | F t = v ∧ g t ∈ B}.encard : ℝ≥0∞) := by
  have harea := setLIntegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul
    ((nullMeasurableSet_restrict hT).1 hB) hF
    (measurable_const.indicator (measurableSet_ball (x := u) (ε := ε))
      (f := fun _ ↦ (1 : ℝ≥0∞))).aemeasurable
  rw [← setLIntegral_indicator₀ _ hB] at harea
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ← lintegral_indicator measurableSet_ball]
  congr 1
  refine (lintegral_congr fun t ↦ ?_).trans (harea.trans (lintegral_congr fun v ↦ ?_))
  · by_cases h : g t ∈ B <;> simp [h, mul_comm]
  · have hset : {t ∈ T | F t = v ∧ g t ∈ B} = g ⁻¹' B ∩ T ∩ F ⁻¹' {v} := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      tauto
    by_cases hv : v ∈ ball u ε
    · rw [indicator_of_mem hv, indicator_of_mem hv, mul_one, hset]
    · simp [hv]

/-- **Kac's counting formula** as a lower integral, with the same local hypotheses as
`integral_bump_abs_det_fderiv_eq_ncard_levelSet`. No measurability of the mark set is needed:
near the target level, marked solutions lie in the interior of both the domain and the mark
condition. -/
theorem _root_.IsCompact.lintegral_bump_abs_det_fderiv_eq_encard_levelSet (hT : IsCompact T)
    (hFc : ContinuousOn F T) (hF : ContDiffOn ℝ 1 F (interior T)) (hg : ContinuousOn g T)
    (hreg : ∀ t ∈ T, F t = u → t ∈ interior T ∧ g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (volume (ball u ε))⁻¹ * ∫⁻ t in T,
        (ball u ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (F t) * ENNReal.ofReal |(fderiv ℝ F t).det| *
          B.indicator (fun _ ↦ 1) (g t) =
      ({t ∈ T | F t = u ∧ g t ∈ B}.encard : ℝ≥0∞) := by
  obtain ⟨-, r, hr, hball⟩ := finite_and_exists_pos_forall_mem_ball hT hFc hF hg hreg
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hnear (v : E) (hv : v ∈ ball u ε) := hball v (ball_subset_ball hε.2.le hv)
  let S := interior T ∩ g ⁻¹' interior B
  have hS : IsOpen S :=
    (hg.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_interior
  have hmem (t : E) (ht : t ∈ T) (hv : F t ∈ ball u ε) : t ∈ S ↔ g t ∈ B := by
    obtain ⟨hi, hf, -⟩ := (hnear _ hv).2 t ht rfl
    exact ⟨fun h ↦ interior_subset h.2, fun h ↦ ⟨hi, (mem_interior_iff_notMem_frontier h).2 hf⟩⟩
  have havg := lintegral_bump_abs_det_fderiv_eq_setLAverage_encard (F := F) (g := id) (B := S)
    (fun t ht ↦ (hF.contDiffAt (isOpen_interior.mem_nhds ht.1.1)).differentiableAt one_ne_zero)
    hT.measurableSet.nullMeasurableSet hS.measurableSet.nullMeasurableSet u ε
  refine Eq.trans ?_ (havg.trans ?_)
  · congr 1
    refine setLIntegral_congr_fun hT.measurableSet fun t ht ↦ ?_
    by_cases hv : F t ∈ ball u ε
    · by_cases hb : g t ∈ B
      · simp [hb, (hmem t ht hv).2 hb]
      · simp [hb, mt (hmem t ht hv).1 hb]
    · simp [hv]
  · refine (setLAverage_congr_fun measurableSet_ball ?_).trans
      (setLAverage_const (measure_ball_pos _ u hε.1).ne' measure_ball_lt_top.ne _)
    intro v hv
    have heq : {t ∈ T | F t = v ∧ id t ∈ S} = {t ∈ T | F t = v ∧ g t ∈ B} := by
      ext t
      simp only [mem_ofPred_eq, id_eq]
      exact and_congr_right fun ht ↦ and_congr_right fun h ↦ hmem t ht (h ▸ hv)
    dsimp only
    rw [heq, (hnear v hv).1, (hball u (mem_ball_self hr)).1]

end Kac

/-- **Kac's counting formula** on `ℝⁿ`. Let `T ⊆ ℝⁿ` be compact, `F : ℝⁿ → ℝⁿ` continuous on `T`
and `C¹` on its interior, `g` a mark, continuous on `T`, with values in a topological space, and
`B` a set of marks. If every solution of `F t = u` in `T` is an interior point of `T` whose mark
lies off the frontier of `B` and at which the matrix of partial derivatives is nonsingular, then
these solutions are finitely many, and for every small `ε > 0` the number of them with mark in `B`
is
`∫_T |B(u, ε)|⁻¹ 1_{B(u, ε)}(F t) 1_B(g t) |det (∂ⱼ Fᵢ(t))| dt`. -/
theorem integral_bump_eq_ncard_levelSet {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsCompact T) {B : Set Y}
    {u : EuclideanSpace ℝ (Fin n)} (hFc : ContinuousOn F T) (hF : ContDiffOn ℝ 1 F (interior T))
    (hg : ContinuousOn g T)
    (hreg : ∀ t ∈ T, F t = u →
      t ∈ interior T ∧ g t ∉ frontier B ∧ (Matrix.of (derivMatrix F t)).det ≠ 0) :
    {t ∈ T | F t = u}.Finite ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t in T, (volume.real (ball u ε))⁻¹ * (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) *
          B.indicator (fun _ ↦ (1 : ℝ)) (g t) * |(Matrix.of (derivMatrix F t)).det| =
        ({t ∈ T | F t = u ∧ g t ∈ B}.ncard : ℝ) := by
  simp only [det_derivMatrix] at hreg ⊢
  exact integral_bump_abs_det_fderiv_eq_ncard_levelSet hT hFc hF hg hreg

end TauCeti
