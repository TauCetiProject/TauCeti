/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Zeros
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity

/-!
# Kac's counting formula

For a `C¹` map `F` of a finite-dimensional real inner product space to itself, a compact set `T`
and a level `u`, suppose that every solution of `F t = u` in `T` is an interior point of `T` at
which the derivative of `F` is invertible, and at which a continuous mark `g t` lies off the
frontier of a set `B` of marks. Then these solutions are finitely many, and for every small
`ε > 0` the number of them whose mark lies in `B` is

`∫_T δ_ε(F t - u) 1_B(g t) |det DF(t)| dt`,

where `δ_ε = |B(0, ε)|⁻¹ 1_{B(0, ε)}` is the normalized indicator of the ball of radius `ε`. This
is Kac's counting formula, the deterministic step of the Kac–Rice formula.

The proof combines two facts. The area formula with multiplicity
(`TauCeti.setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul`) turns the integral into
the average over the ball `B(u, ε)` of the number of marked solutions of `F t = v`. By the inverse
function theorem this number does not depend on `v` near `u`
(`IsCompact.eventually_encard_inter_preimage_singleton_eq`), since near each solution the marks
stay inside, respectively outside, the set `B`.

For self-maps of `EuclideanSpace ℝ (Fin n)`, `TauCeti.derivMatrix F t` represents `fderiv ℝ F t`
in the standard basis. At points where `F` is differentiable, this is the matrix of partial
derivatives `(∂ⱼ Fᵢ(t))ᵢⱼ`. Elsewhere it is the zero matrix by the convention for `fderiv`.

## Main definitions

* `TauCeti.derivMatrix F t`: the matrix of `fderiv ℝ F t` in the standard basis of `ℝⁿ`.

## Main results

* `TauCeti.det_derivMatrix`: its determinant equals `(fderiv ℝ F t).det`.
* `TauCeti.integral_bump_abs_det_fderiv_eq_ncard_levelSet`: Kac's counting formula, for a
  self-map of a finite-dimensional real inner product space.
* `TauCeti.integral_bump_eq_ncard_levelSet`: the same for maps of `ℝⁿ`, with the determinant of
  the matrix of partial derivatives.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  2007, Theorem 11.2.3, (11.2.9), p. 269. The source takes `T` closed; compactness is what makes
  the solutions finitely many.
-/

public section

open Filter Metric MeasureTheory Set
open scoped Topology

namespace TauCeti

/-! ### The matrix of the Fréchet derivative -/

section DerivMatrix

variable {n : ℕ}

/-- The matrix of `fderiv ℝ F t` in the standard basis. If `F` is differentiable at `t`, this
is the matrix of first partial derivatives `(∂ⱼ Fᵢ(t))ᵢⱼ`. Otherwise it is the zero matrix. -/
noncomputable def derivMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) : Fin n → Fin n → ℝ :=
  fun i j ↦ fderiv ℝ F t (EuclideanSpace.single j 1) i

/-- Entry `(i, j)` is the `i`-th coordinate of `fderiv ℝ F t` applied to the `j`-th basis vector.
If `F` is differentiable at `t`, this entry is the partial derivative `∂ⱼ Fᵢ(t)`. -/
@[simp]
theorem derivMatrix_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    derivMatrix F t i j = fderiv ℝ F t (EuclideanSpace.single j 1) i :=
  (rfl)

/-- `derivMatrix F t` is the matrix of `fderiv ℝ F t` in the standard basis. -/
theorem of_derivMatrix_eq_toMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) :
    Matrix.of (derivMatrix F t) = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ F t : _ →ₗ[ℝ] _) := by
  ext i j
  simp [LinearMap.toMatrix_apply]

/-- The determinant of `derivMatrix F t` equals `(fderiv ℝ F t).det`. At differentiable points
this is the determinant of the matrix of partial derivatives `(∂ⱼ Fᵢ(t))ᵢⱼ`. -/
theorem det_derivMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of (derivMatrix F t)).det = (fderiv ℝ F t).det := by
  rw [of_derivMatrix_eq_toMatrix, LinearMap.det_toMatrix]

end DerivMatrix

/-! ### Kac's counting formula -/

section Stability

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] {F : E → E}
  {g : E → Y} {T : Set E} {B : Set Y} {u : E}

/-- The stability step of Kac's counting formula: under its hypotheses the solutions of `F t = u`
in `T` are finitely many, and for some `ε₀ > 0` every level `v` in the ball `B(u, ε₀)` has as many
solutions in `T` with mark in the interior of `B` and nonsingular derivative as `u` has solutions
with mark in `B`, and no solution in `T` with mark on the frontier of `B`. -/
private theorem finite_and_exists_pos_forall_mem_ball (hT : IsCompact T) (hF : ContDiff ℝ 1 F)
    (hg : Continuous g)
    (hreg : ∀ t ∈ T, F t = u → t ∈ interior T ∧ g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0) :
    {t ∈ T | F t = u}.Finite ∧ ∃ ε₀ > 0, ∀ v ∈ ball u ε₀,
      (T ∩ g ⁻¹' interior B ∩ {t | (fderiv ℝ F t).det ≠ 0} ∩ F ⁻¹' {v}).encard =
        {t ∈ T | F t = u ∧ g t ∈ B}.ncard ∧ v ∉ F '' (T ∩ g ⁻¹' frontier B) := by
  -- A solution is an interior point of the compact set `T`, so the space is finite-dimensional.
  have hfd (t : E) (ht : t ∈ T ∩ F ⁻¹' {u}) : FiniteDimensional ℝ E :=
    have := hT.locallyCompactSpace_of_mem_nhds_of_addGroup
      (mem_interior_iff_mem_nhds.1 (hreg t ht.1 ht.2).1)
    .of_locallyCompactSpace ℝ
  have hinv (t : E) (ht : t ∈ T ∩ F ⁻¹' {u}) : (fderiv ℝ F t).IsInvertible :=
    have := hfd t ht
    ⟨_, (fderiv ℝ F t).coe_toContinuousLinearEquivOfDetNeZero (hreg t ht.1 ht.2).2.2⟩
  -- The marked regular points of `T`: near each solution they are all or none of the points.
  set S := T ∩ g ⁻¹' interior B ∩ {t | (fderiv ℝ F t).det ≠ 0}
  have hmark (t : E) (ht : t ∈ T ∩ F ⁻¹' {u}) : S ∈ 𝓝 t ∨ Sᶜ ∈ 𝓝 t := by
    have := hfd t ht
    obtain ⟨hint, hfr, hdet⟩ := hreg t ht.1 ht.2
    by_cases hgB : g t ∈ interior B
    · exact .inl (inter_mem (inter_mem (mem_interior_iff_mem_nhds.1 hint)
        (hg.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hgB)))
        ((ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).continuousAt
          |>.eventually_ne hdet))
    · have hcl : g t ∉ closure B := fun h ↦ hfr ⟨h, hgB⟩
      exact .inr (mem_of_superset (hg.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hcl))
        fun s hs hsS ↦ hs (interior_subset_closure hsS.1.2))
  have hcount := hT.eventually_encard_inter_preimage_singleton_eq (S := S) (y := u)
    hF.continuous.continuousOn (fun t ht ↦ ht.1.1) hmark fun t ht ↦
      ⟨hF.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero, hinv t ⟨ht.1.1.1, ht.2⟩⟩
  -- At the level `u` these are exactly the solutions with mark in `B`.
  have hlev : S ∩ F ⁻¹' {u} = {t ∈ T | F t = u ∧ g t ∈ B} := by
    ext t
    simp only [S, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun h ↦ ⟨h.1.1.1, h.2, interior_subset h.1.1.2⟩, fun h ↦ ?_⟩
    obtain ⟨-, hfr, hdet⟩ := hreg t h.1 h.2.1
    exact ⟨⟨⟨h.1, by_contra fun hgB ↦ hfr ⟨subset_closure h.2.2, hgB⟩⟩, hdet⟩, h.2.1⟩
  have hfin : (T ∩ F ⁻¹' {u}).Finite :=
    hT.finite_inter_preimage_of_isInvertible_fderiv hF.continuous.continuousOn hinv
  -- Near `u`, no point of `T` with mark on the frontier of `B` is a solution.
  have hfr : (F '' (T ∩ g ⁻¹' frontier B))ᶜ ∈ 𝓝 u :=
    ((hT.inter_right (isClosed_frontier.preimage hg)).image hF.continuous).isClosed.compl_mem_nhds
      fun ⟨t, ⟨htT, htB⟩, hFt⟩ ↦ (hreg t htT hFt).2.1 htB
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 (hcount.and hfr)
  refine ⟨hfin, ε₀, hε₀, fun v hv ↦ ⟨?_, (hball hv).2⟩⟩
  have hfinB : {t ∈ T | F t = u ∧ g t ∈ B}.Finite :=
    hlev ▸ hfin.subset fun t ht ↦ ⟨ht.1.1.1, ht.2⟩
  rw [(hball hv).1, hlev, hfinB.cast_ncard_eq]

end Stability

section Kac

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Y] {F : E → E} {g : E → Y} {T : Set E}
  {B : Set Y} {u : E}

/-- **Kac's counting formula.** Let `F` be a `C¹` self-map of a finite-dimensional real inner
product space, `g` a continuous mark with values in a topological space, `T` a compact set and
`B` a set of marks. If every solution of `F t = u` in `T` is an interior point of `T` whose mark
lies off the frontier of `B` and at which `det DF(t) ≠ 0`, then these solutions are finitely many,
and for every small `ε > 0` the number of them with mark in `B` is
`∫_T |B(u, ε)|⁻¹ 1_{B(u, ε)}(F t) 1_B(g t) |det DF(t)| dt`. -/
theorem integral_bump_abs_det_fderiv_eq_ncard_levelSet (hT : IsCompact T) (hF : ContDiff ℝ 1 F)
    (hg : Continuous g)
    (hreg : ∀ t ∈ T, F t = u →
      t ∈ interior T ∧ g t ∉ frontier B ∧ (fderiv ℝ F t).det ≠ 0) :
    {t ∈ T | F t = u}.Finite ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t in T, (volume.real (ball u ε))⁻¹ * (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) *
          B.indicator (fun _ ↦ (1 : ℝ)) (g t) * |(fderiv ℝ F t).det| =
        ({t ∈ T | F t = u ∧ g t ∈ B}.ncard : ℝ) := by
  obtain ⟨hfin, ε₀, hε₀, hball⟩ := finite_and_exists_pos_forall_mem_ball hT hF hg hreg
  refine ⟨hfin, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hball' (v : E) (hv : v ∈ ball u ε) := hball v (ball_subset_ball hε.2.le hv)
  set N := {t ∈ T | F t = u ∧ g t ∈ B}.ncard
  set S := T ∩ g ⁻¹' interior B ∩ {t | (fderiv ℝ F t).det ≠ 0}
  set G : E → ℝ := (ball u ε).indicator fun _ ↦ 1
  set s := S ∩ F ⁻¹' ball u ε
  have hs : MeasurableSet s := ((hT.isClosed.measurableSet.inter
    (isOpen_interior.preimage hg).measurableSet).inter (isOpen_ne_fun
      (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero))
        continuous_const).measurableSet).inter (isOpen_ball.preimage hF.continuous).measurableSet
  have hsT : s ⊆ T := fun t ht ↦ ht.1.1.1
  -- Off `s`, the integrand vanishes; on `s`, both indicators are `1`.
  have h1 : ∫ t in T, (volume.real (ball u ε))⁻¹ * G (F t) * B.indicator (fun _ ↦ (1 : ℝ)) (g t) *
      |(fderiv ℝ F t).det| = ∫ t in s, (volume.real (ball u ε))⁻¹ *
        (|(fderiv ℝ F t).det| • G (F t)) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT.measurableSet hsT]
    · refine setIntegral_congr_fun hs fun t ht ↦ ?_
      simp only [indicator_of_mem (interior_subset ht.1.1.2), smul_eq_mul]
      ring
    · rintro t ⟨htT, hts⟩
      by_cases hFt : F t ∈ ball u ε
      · by_cases hdet : (fderiv ℝ F t).det = 0
        · simp [hdet]
        have hgB : g t ∉ B := fun hgB ↦ hts ⟨⟨⟨htT, by_contra fun hint ↦
          (hball' (F t) hFt).2 ⟨t, ⟨htT, subset_closure hgB, hint⟩, rfl⟩⟩, hdet⟩, hFt⟩
        simp [indicator_of_notMem hgB]
      · simp [G, indicator_of_notMem hFt]
  -- In the ball, the fibres of `s` are those of `S`, with `N` points.
  have hfib (v : E) (hv : v ∈ ball u ε) : (s ∩ F ⁻¹' {v}).encard = N := by
    rw [← (hball' v hv).1]
    congr 1
    ext t
    simp only [s, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by rwa [h.2]⟩, h.2⟩⟩
  have h2 := setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul hs.nullMeasurableSet
    (fun t ht ↦ ht.1.2) (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    (g := G) (Eventually.of_forall fun v hv ↦ Set.encard_lt_top_iff.1 (by
      rw [hfib v (mem_of_indicator_ne_zero hv)]
      exact ENat.natCast_lt_top N))
  have h3 : (fun v ↦ ((s ∩ F ⁻¹' {v}).ncard : ℝ) • G v) = (ball u ε).indicator fun _ ↦ (N : ℝ) := by
    ext v
    by_cases hv : v ∈ ball u ε
    · simp [G, hv, Set.ncard_def, hfib v hv]
    · simp [G, hv]
  have hpos : 0 < volume.real (ball u ε) :=
    ENNReal.toReal_pos (measure_ball_pos volume u hε.1).ne' measure_ball_lt_top.ne
  rw [h1, integral_const_mul, h2, h3, integral_indicator measurableSet_ball, setIntegral_const,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

end Kac

/-- **Kac's counting formula** on `ℝⁿ`. Let `F : ℝⁿ → ℝⁿ` be `C¹`, `g` a continuous mark with
values in a topological space, `T` a compact set and `B` a set of marks. If every solution of
`F t = u` in `T` is an interior point of `T` whose mark lies off the frontier of `B` and at which
the matrix of partial derivatives is nonsingular, then these solutions are finitely many, and for
every small `ε > 0` the number of them with mark in `B` is
`∫_T |B(u, ε)|⁻¹ 1_{B(u, ε)}(F t) 1_B(g t) |det (∂ⱼ Fᵢ(t))| dt`. -/
theorem integral_bump_eq_ncard_levelSet {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → Y}
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsCompact T) {B : Set Y}
    {u : EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F) (hg : Continuous g)
    (hreg : ∀ t ∈ T, F t = u →
      t ∈ interior T ∧ g t ∉ frontier B ∧ (Matrix.of (derivMatrix F t)).det ≠ 0) :
    {t ∈ T | F t = u}.Finite ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ t in T, (volume.real (ball u ε))⁻¹ * (ball u ε).indicator (fun _ ↦ (1 : ℝ)) (F t) *
          B.indicator (fun _ ↦ (1 : ℝ)) (g t) * |(Matrix.of (derivMatrix F t)).det| =
        ({t ∈ T | F t = u ∧ g t ∈ B}.ncard : ℝ) := by
  simp only [det_derivMatrix] at hreg ⊢
  exact integral_bump_abs_det_fderiv_eq_ncard_levelSet hT hF hg hreg

end TauCeti
