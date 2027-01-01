/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pullback
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The pair of pants and its end charts in real coordinates

Integrals over the pair of pants `S = ℂ ∖ {0, 1}` are computed in the real coordinates
`ℝ × ℝ ≃ ℂ`, where the coordinate formulas of `TauCeti.Geometry.Symplectic.Floer.Energy` and
`TauCeti.Geometry.Symplectic.Floer.Pullback` live. This file transports `S`
(`TauCeti.Floer.thricePuncturedSphereReal`), the pair-of-pants perturbation and the cylindrical
end lifts of `S` to these coordinates. The end chart `φ_q` (`TauCeti.Floer.endChart q`) is the end
lift of the end `q` in real coordinates, a holomorphic change of coordinates from the cylinder of
the end to `S`. On the strip `±s > 1/2`, `t ∈ [-1/2, 1/2)` (`TauCeti.Floer.endStrip q`) it is
injective, and it preserves orientation, so the change of variables formula applies on the images
of the three strips; these images are disjoint and measurable. Along the end chart, the
pair-of-pants perturbation pulls back to its components in the end coordinates.

The sign-normalized charts and their Hamiltonians are developed in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive`.

## Main definitions

* `TauCeti.Floer.thricePuncturedSphereReal`: the pair of pants `S` in the real coordinates
  `ℝ × ℝ ≃ ℂ`.
* `TauCeti.Floer.endChart q`: the end lift of `q` in the real coordinates `ℝ × ℝ ≃ ℂ`.
* `TauCeti.Floer.endStrip q`: the part `±s > 1/2`, `t ∈ [-1/2, 1/2)` of the cylinder of the end `q`.
* `TauCeti.Floer.positiveEndCoord q`: the coordinates of a point in the positive end chart of `q`.

## Main results

* `TauCeti.Floer.continuousAt_endSign_mul_re_endCoord`,
  `TauCeti.Floer.isOpen_inter_preimage_fst_positiveEndCoord`: in real coordinates the signed
  longitudinal coordinate of an end is continuous away from its center, and the part of `S` where it
  lies in an open set is open; in particular the parts where it is less or greater than a bound
  (`TauCeti.Floer.isOpen_fst_positiveEndCoord_lt`, `TauCeti.Floer.isOpen_lt_fst_positiveEndCoord`).
* `TauCeti.Floer.isOpen_setOf_forall_fst_positiveEndCoord_lt`: the part of `S` below a height `R`
  of every end is open.
* `TauCeti.Floer.lt_fst_positiveEndCoord_inf_iff`: away from `0`, the output end lies beyond `r`
  exactly off the disc `‖w‖ ≤ 2 exp (2πr)`; so beyond the height `1` it lies off the disc
  `‖w‖ ≤ 8` (`TauCeti.Floer.eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf`), and off the disc
  `‖w‖ ≤ 2` it lies in `S` (`TauCeti.Floer.mem_thricePuncturedSphereReal_of_two_le_norm`). The
  exchange `w ↦ 1 - w` maps `S` onto itself
  (`TauCeti.Floer.const_sub_mem_thricePuncturedSphereReal_iff`).
* `TauCeti.Floer.isConnected_thricePuncturedSphereReal`,
  `TauCeti.Floer.finite_compl_thricePuncturedSphereReal`: `S` is connected, and its complement in
  the plane is finite.
* `TauCeti.Floer.isCompact_preimage_truncation`,
  `TauCeti.Floer.preimage_truncation_subset_thricePuncturedSphereReal`,
  `TauCeti.Floer.exists_lt_fst_positiveEndCoord_of_notMem_truncation`: in real coordinates the
  truncation `S_R` is compact and lies in `S`, and every other point of `S` lies beyond `R` on some
  end.
* `TauCeti.Floer.eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm`: a perturbation equal
  to `H_r(t) dt` far out on an end `r` is the pair-of-pants perturbation there.
* `TauCeti.Floer.subset_preimage_truncation_of_isOpen`: an open set on which every signed
  longitudinal coordinate is at most `R` lies in `S_R`.
* `TauCeti.Floer.setIntegral_thricePuncturedSphereReal_eq_setIntegral_truncation`: the integral over
  `S` of a function vanishing beyond `R` on every end is its integral over `S_R`.
* `TauCeti.Floer.contDiffOn_uncurry_pairOfPantsPerturbation` and
  `TauCeti.Floer.contMDiffAt_uncurry_pairOfPantsPerturbation`: in real coordinates the
  perturbation has the regularity of the end Hamiltonians on vector-space and manifold targets.
* `TauCeti.Floer.contMDiffAt_of_forall_contMDiffAt_apply`: a perturbation whose components are `Cⁿ`
  in real coordinates is `Cⁿ` as a map into the covectors of `ℂ`.
* `TauCeti.Floer.endChart_mem_thricePuncturedSphereReal`, `TauCeti.Floer.re_endCoord_endChart`,
  and `TauCeti.Floer.fst_positiveEndCoord_endChart_nonpos_of_ne`: the closed end maps into `S`,
  preserves its longitudinal coordinate, and has nonpositive height in each other end.
* `TauCeti.Floer.endChart_mem_thricePuncturedSphereReal_of_nonneg` and
  `TauCeti.Floer.continuous_apply_endChart_of_nonneg`: on an input end, the circles at heights
  `x ≥ 0` lie in `S`, so the loops of a map continuous on `S` along them are continuous.
* `TauCeti.Floer.endChart_inf_mem_thricePuncturedSphereReal_of_nonpos` and
  `TauCeti.Floer.continuous_apply_endChart_inf_of_nonpos`: on the output end, the circles at
  heights `x ≤ 0` lie in `S`, so the loops of a map continuous on `S` along them are continuous.
* `TauCeti.Floer.contMDiffOn_comp_endChart_of_ne_inf` and
  `TauCeti.Floer.contMDiffOn_comp_endChart_inf_comp_neg`: the input ends and the output end of a
  `C^n` map of `S`, read with the height growing towards the puncture, are `C^n` at positive
  heights.
* `TauCeti.Floer.norm_equivRealProdCLM_symm_endChart_zero_sub_endCenter` and
  `TauCeti.Floer.norm_equivRealProdCLM_symm_endChart_zero_le`: the circle at height zero has
  radius `‖p.endScale‖` about its end center and lies in the closed disc of radius two about zero.
* `TauCeti.Floer.injOn_endChart_univ_prod_Ico` and `TauCeti.Floer.det_fderiv_endChart`: the chart
  is injective on bands of angular width one and has Jacobian `4π² |φ_q - c_q|²`.
* `TauCeti.Floer.pairwise_disjoint_image_endChart` and `TauCeti.Floer.mem_image_endChart`:
  the three strip images are disjoint and cover the part of `S` beyond signed height `1/2`.
* `TauCeti.Floer.preimage_truncation_inter_eq_image_endChart` identifies the part of the end
  between heights `c` and `R` with the image of the corresponding cylindrical band.
* `TauCeti.Floer.perturbationPullback_endChart`: the standard perturbation pulls back to
  `TauCeti.Floer.pairOfPantsEndComponent`. Where the datum is `H_q(t) dt`, its pullback sends
  the longitudinal direction to zero
  (`TauCeti.Floer.perturbationPullback_endChart_stdComplexLineReal_of_le`)
  and the angular direction to `H_q(t)` for periodic `H_q`
  (`TauCeti.Floer.perturbationPullback_endChart_stdComplexLineImag_of_le`); along the end lift
  itself it sends `v` to `Im v · H_q(t)`
  (`TauCeti.Floer.apply_cylindricalEndLift_of_eq_smul_endAngularForm`).
* `TauCeti.Floer.contDiffAt_uncurry_comp_positiveEndCoord` and
  `TauCeti.Floer.contDiffAt_comp_positiveEndCoord`: a `Cⁿ` function on the cylinder of period one
  in `t`, read in the positive end coordinates, is `Cⁿ` away from the center of the end.
* `TauCeti.Floer.contDiffAt_fst_positiveEndCoord`,
  `TauCeti.Floer.contDiffAt_fst_positiveEndCoord_of_mem`,
  `TauCeti.Floer.fst_positiveEndCoord_nonpos_of_ne`: the longitudinal positive end coordinate is
  smooth away from the center of the end, in particular on `S`, and is positive on at most one end.
* `TauCeti.Floer.fst_positiveEndCoord_mem_of_mem_tsupport`: the support of a function of the
  longitudinal positive end coordinate, in terms of that of the function.
* `TauCeti.Floer.contMDiffAt_coe_snd_positiveEndCoord`: the angular positive end coordinate, read
  in the circle `ℝ / ℤ`, is smooth away from the center of the end.
* `TauCeti.Floer.mem_preimage_truncation_iff`, `TauCeti.Floer.mem_preimage_truncationAt_iff`: a
  point lies in the truncation `S_T`, or in the truncation at heights `R`, exactly when it lies in
  `S` and its longitudinal positive end coordinate on each end `q` is at most `T`, or at most `R q`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 4, on the
  cylindrical end coordinates of a punctured Riemann surface.
-/

public section

open Set Real Filter Function MeasureTheory Manifold TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture

open scoped Topology

namespace TauCeti

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Puncture → ℝ → V → ℝ}

/-- The pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`. -/
@[expose] def thricePuncturedSphereReal : Set (ℝ × ℝ) :=
  {z | Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1}

/-- The defining equation of `S` in real coordinates, for rewriting between `S` and the set of
points that are neither `0` nor `1` as complex numbers. -/
theorem thricePuncturedSphereReal_def : thricePuncturedSphereReal =
    {z | Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1} := (rfl)

/-- A point lies in `S` when, as a complex number, it is neither `0` nor `1`. -/
@[simp]
theorem mem_thricePuncturedSphereReal_iff {z : ℝ × ℝ} :
    z ∈ thricePuncturedSphereReal ↔
      Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1 := Iff.rfl

/-- The exchange `z ↦ (1, 0) - z`, which is `w ↦ 1 - w` on `ℂ`, maps `S` onto itself. -/
theorem const_sub_mem_thricePuncturedSphereReal_iff (z : ℝ × ℝ) :
    (1, 0) - z ∈ thricePuncturedSphereReal ↔ z ∈ thricePuncturedSphereReal := by
  simp only [mem_thricePuncturedSphereReal_iff, Complex.equivRealProdCLM_symm_prodMk_zero_sub,
    Complex.ofReal_one, ne_eq, sub_eq_zero, sub_eq_self]
  tauto

/-- A point at distance at least `2` from `0` lies in `S`. -/
theorem mem_thricePuncturedSphereReal_of_two_le_norm {z : ℝ × ℝ}
    (hz : 2 ≤ ‖Complex.equivRealProdCLM.symm z‖) : z ∈ thricePuncturedSphereReal := by
  refine mem_thricePuncturedSphereReal_iff.2 ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [h0, norm_zero] at hz
    linarith
  · rw [h1, norm_one] at hz
    linarith

/-- The pair of pants is open in real coordinates. -/
theorem isOpen_thricePuncturedSphereReal : IsOpen thricePuncturedSphereReal :=
  (isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const).inter
    (isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const)

/-- The pair of pants is the complement of its two punctures `0` and `1`, in real coordinates. -/
private theorem thricePuncturedSphereReal_eq_compl :
    thricePuncturedSphereReal =
      ({Complex.equivRealProdCLM 0, Complex.equivRealProdCLM 1} : Set (ℝ × ℝ))ᶜ := by
  ext z
  simp [mem_thricePuncturedSphereReal_iff, ContinuousLinearEquiv.symm_apply_eq, Prod.mk_zero_zero]

/-- The pair of pants `S = ℂ ∖ {0, 1}` is connected in real coordinates: it is the complement of
two points in the plane. -/
theorem isConnected_thricePuncturedSphereReal : IsConnected thricePuncturedSphereReal := by
  rw [thricePuncturedSphereReal_eq_compl]
  exact (Set.toFinite _).countable.isConnected_compl_of_one_lt_rank (by simp [one_add_one_eq_two])

/-- The pair of pants `S = ℂ ∖ {0, 1}` is the plane minus finitely many points, its two punctures.
So the Newton iteration of a conformal metric applies on `S` with the bound on the reference map
required on `S` only
(`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`). -/
theorem finite_compl_thricePuncturedSphereReal : thricePuncturedSphereRealᶜ.Finite := by
  rw [thricePuncturedSphereReal_eq_compl, compl_compl]
  exact Set.toFinite _

/-- The signed longitudinal coordinate `±s` of the end `q` is continuous in real coordinates away
from the center of the end. -/
theorem continuousAt_endSign_mul_re_endCoord (q : Puncture) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContinuousAt (fun z : ℝ × ℝ ↦ q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re)
      z :=
  continuousAt_const.mul ((q.contDiffAt_re_endCoord hz (n := 0)).continuousAt.comp
    Complex.equivRealProdCLM.symm.continuous.continuousAt)

/-! ### Coordinates of the positive end chart -/

/-- The coordinates of a point in the positive end chart of `q`: `(±s, ±t)` for the end coordinate
`s + i t` of the point (`TauCeti.ThricePuncturedSphere.Puncture.endCoord`), with the sign of the
end. The inverse relations with the positive chart, including angular periodicity, are proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive`. -/
noncomputable def positiveEndCoord (q : Puncture) (z : ℝ × ℝ) : ℝ × ℝ :=
  q.endSign • Complex.equivRealProdCLM (q.endCoord (Complex.equivRealProdCLM.symm z))

theorem positiveEndCoord_apply (q : Puncture) (z : ℝ × ℝ) :
    positiveEndCoord q z =
      q.endSign • Complex.equivRealProdCLM (q.endCoord (Complex.equivRealProdCLM.symm z)) := (rfl)

/-- The first positive end coordinate is the signed longitudinal coordinate `±s`. -/
theorem fst_positiveEndCoord (q : Puncture) (z : ℝ × ℝ) :
    (positiveEndCoord q z).1 = q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  simp [positiveEndCoord_apply]

/-- A perturbation which is `H_r(t) dt` beyond the height `T₀` on the end `r` agrees, at the points
of that end of height at least `T₀` and `2`, with the pair-of-pants perturbation built from the
end Hamiltonians. -/
theorem eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm {M : Type*}
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {r : Puncture}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w) {z : ℝ × ℝ}
    (hz : max T₀ 2 ≤ (positiveEndCoord r z).1) :
    K (Complex.equivRealProdCLM.symm z) =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) := by
  rw [fst_positiveEndCoord] at hz
  exact funext fun x ↦ (hKH _ x ((le_max_left _ _).trans hz)).trans
    (pairOfPantsPerturbation_eq_smul_endAngularForm ((le_max_right _ _).trans hz) x).symm

/-- Away from `0`, the first positive end coordinate `-s` of the output end exceeds `r` exactly off
the closed disc `‖w‖ ≤ 2 exp (2πr)` bounded by the circle `s = -r` of that end. -/
theorem lt_fst_positiveEndCoord_inf_iff {r : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    r < (positiveEndCoord inf z).1 ↔ 2 * exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ := by
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul, lt_neg_re_endCoord_inf_iff hz]

/-- Beyond the height `1` of the output end, points are at distance more than `8` from `0`. -/
theorem eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf {z : ℝ × ℝ}
    (hz : 1 < (positiveEndCoord inf z).1) : 8 < ‖Complex.equivRealProdCLM.symm z‖ := by
  have hz0 : Complex.equivRealProdCLM.symm z ≠ 0 := by
    intro h
    rw [fst_positiveEndCoord, h, ← endCenter_inf, re_endCoord_endCenter, mul_zero] at hz
    linarith
  have h := (lt_fst_positiveEndCoord_inf_iff hz0).1 hz
  rw [mul_one] at h
  linarith [fourteen_le_two_mul_exp_two_pi]

/-- The second positive end coordinate is the signed angular coordinate `±t`. -/
theorem snd_positiveEndCoord (q : Puncture) (z : ℝ × ℝ) :
    (positiveEndCoord q z).2 = q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im := by
  simp [positiveEndCoord_apply]

/-- The positive end coordinates are measurable. -/
theorem measurable_positiveEndCoord (q : Puncture) : Measurable (positiveEndCoord q) := by
  have h : Measurable fun z : ℝ × ℝ ↦ q.endCoord (Complex.equivRealProdCLM.symm z) := by
    simp_rw [endCoord_def]
    exact ((Complex.measurable_log.comp ((Complex.equivRealProdCLM.symm.continuous.sub
      continuous_const).div_const _).measurable).neg.div_const _)
  rw [funext (positiveEndCoord_apply q)]
  exact (Complex.equivRealProdCLM.continuous.measurable.comp h).const_smul q.endSign

/-- A `Cⁿ` family `F p x` of functions on the cylinder of period one in the angular coordinate, read
in the positive end coordinates of the end `q`, is `Cⁿ` away from the center of the end, jointly
with the parameter `x`. The angular coordinate jumps by `1` across a ray, and periodicity removes
the jump. -/
theorem contDiffAt_uncurry_comp_positiveEndCoord {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Puncture) {n : WithTop ℕ∞}
    {F : ℝ × ℝ → X → E} (hF : ContDiff ℝ n (uncurry F)) (hFp : ∀ p, F (p + (0, 1)) = F p)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) (x : X) :
    ContDiffAt ℝ n (uncurry (F ∘ positiveEndCoord q)) (z, x) := by
  -- Read `F` as a function of the angular coordinate `t`, with parameters `s` and `x`.
  set f : ℝ → ℝ × X → E := fun t p ↦ F (q.endSign * p.1, q.endSign * t) p.2
  have hf : Periodic f 1 := by
    intro t
    funext p
    rcases q.endSign_eq_one_or_eq_neg_one with hσ | hσ
    · simpa [f, hσ] using congrFun (hFp (p.1, t)) p.2
    · have h := hFp (-p.1, -(t + 1))
      rw [Prod.mk_add_mk, add_zero, show -(t + 1) + 1 = -t by ring] at h
      simpa [f, hσ] using (congrFun h p.2).symm
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × X)) 𝓘(ℝ, E) n (uncurry f) :=
    contMDiff_prod_modelWithCornersSelf_iff.2 (hF.comp (f := fun p : ℝ × ℝ × X ↦
      (((q.endSign * p.2.1, q.endSign * p.1) : ℝ × ℝ), p.2.2)) (by fun_prop)).contMDiff
  have hg : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × X) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ × X)) n
      (fun p : (ℝ × ℝ) × X ↦ (Complex.equivRealProdCLM.symm p.1,
        ((q.endCoord (Complex.equivRealProdCLM.symm p.1)).re, p.2))) (z, x) := by
    have hw : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × X ↦ Complex.equivRealProdCLM.symm p.1) (z, x) :=
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (z, x) contDiffAt_fst
    exact hw.contMDiffAt.prodMk
      (((q.contDiffAt_re_endCoord hz).comp (z, x) hw).prodMk contDiffAt_snd).contMDiffAt
  have h := (q.contMDiffAt_comp_im_endCoord hf hfs hz _).comp (z, x) hg
  rw [contMDiffAt_iff_contDiffAt] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [f, positiveEndCoord_apply, uncurry]

/-- A `Cⁿ` function `F` on the cylinder of period one in the angular coordinate, read in the
positive end coordinates of the end `q`, is `Cⁿ` away from the center of the end. This is
`TauCeti.Floer.contDiffAt_uncurry_comp_positiveEndCoord` without a parameter. -/
theorem contDiffAt_comp_positiveEndCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Puncture) {n : WithTop ℕ∞} {F : ℝ × ℝ → E} (hF : ContDiff ℝ n F)
    (hFp : ∀ p, F (p + (0, 1)) = F p) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContDiffAt ℝ n (F ∘ positiveEndCoord q) z :=
  (contDiffAt_uncurry_comp_positiveEndCoord q (X := ℝ) (F := fun p _ ↦ F p)
    (hF.comp contDiff_fst) (fun p ↦ funext fun _ ↦ hFp p) hz 0).comp (f := fun w ↦ (w, 0)) z
    (contDiffAt_id.prodMk contDiffAt_const)

/-- The longitudinal positive end coordinate is smooth away from the center of the end. -/
theorem contDiffAt_fst_positiveEndCoord (q : Puncture) {n : WithTop ℕ∞} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContDiffAt ℝ n (fun w ↦ (positiveEndCoord q w).1) z :=
  contDiffAt_comp_positiveEndCoord q contDiff_fst (fun _ ↦ by simp) hz

/-- The longitudinal positive end coordinate is continuous away from the center of the end. -/
theorem continuousAt_fst_positiveEndCoord (q : Puncture) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContinuousAt (fun w ↦ (positiveEndCoord q w).1) z :=
  (contDiffAt_fst_positiveEndCoord q (n := 0) hz).continuousAt

/-- Let a function `χ` of the longitudinal positive end coordinate of `q` vanish off a closed set
`T` of heights. Then the height of every point of its support, other than the center of the end,
lies in `T`. -/
theorem fst_positiveEndCoord_mem_of_mem_tsupport {M : Type*} [Zero M] {q : Puncture} {χ : ℝ → M}
    {T : Set ℝ} (hT : IsClosed T) (hχ : ∀ s ∉ T, χ s = 0) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : z ∈ tsupport fun z ↦ χ (positiveEndCoord q z).1) : (positiveEndCoord q z).1 ∈ T := by
  by_contra hzT
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ h
  filter_upwards [(continuousAt_fst_positiveEndCoord q hz) (hT.isOpen_compl.mem_nhds hzT)] with w hw
  exact hχ _ hw

/-- The longitudinal positive end coordinate is smooth on `S`. -/
theorem contDiffAt_fst_positiveEndCoord_of_mem (q : Puncture) {n : WithTop ℕ∞} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) : ContDiffAt ℝ n (fun w ↦ (positiveEndCoord q w).1) z :=
  contDiffAt_fst_positiveEndCoord q (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)

/-- The angular coordinate `±t` of the positive end coordinates of the end `q`, as a point of the
circle `ℝ / ℤ`, is smooth away from the centre of the end. As a real number it jumps by `1` across
a ray. -/
theorem contMDiffAt_coe_snd_positiveEndCoord (q : Puncture) {n : WithTop ℕ∞} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) n
      (fun w ↦ ((positiveEndCoord q w).2 : AddCircle (1 : ℝ))) z := by
  -- The signed angle `±t`, read in the circle, is a periodic smooth family with a dummy parameter.
  set f : ℝ → ℝ → AddCircle (1 : ℝ) := fun t _ ↦ ((q.endSign * t : ℝ) : AddCircle (1 : ℝ))
  have hf : Periodic f 1 := fun t ↦ by
    funext y
    rcases q.endSign_eq_one_or_eq_neg_one with h | h
    · simp [f, h]
    · simp only [f, h, neg_one_mul, neg_add, ← sub_eq_add_neg]
      rw [← AddCircle.coe_add_period (1 : ℝ) (-t - 1), sub_add_cancel]
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) n (uncurry f) :=
    (AddCircle.contMDiff_coe 1 n).comp
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)
  have h := (q.contMDiffAt_comp_im_endCoord hf hfs hz 0).comp z
    ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.prodMk contMDiff_const).contMDiffAt)
  refine h.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  simp [f, snd_positiveEndCoord]

/-- The part of `S` whose heights on the end `q` lie in an open set is open in real coordinates. -/
theorem isOpen_inter_preimage_fst_positiveEndCoord (q : Puncture) {O : Set ℝ} (hO : IsOpen O) :
    IsOpen (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' O) :=
  ContinuousOn.isOpen_inter_preimage (fun _ hz ↦
    (contDiffAt_fst_positiveEndCoord_of_mem q (n := 0) hz).continuousAt.continuousWithinAt)
    isOpen_thricePuncturedSphereReal hO

/-- The part of `S` below the height `a` of the end `q` is open in real coordinates. -/
theorem isOpen_fst_positiveEndCoord_lt (q : Puncture) (a : ℝ) :
    IsOpen (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Iio a) :=
  isOpen_inter_preimage_fst_positiveEndCoord q isOpen_Iio

/-- The part of `S` below the height `R` of every end is open in real coordinates. -/
theorem isOpen_setOf_forall_fst_positiveEndCoord_lt (R : ℝ) :
    IsOpen {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < R} := by
  have h : {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < R} =
      ⋂ q : Puncture, thricePuncturedSphereReal ∩
        (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Iio R := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage, mem_Iio]
    exact ⟨fun h q ↦ ⟨h.1, h.2 q⟩, fun h ↦ ⟨(h .inf).1, fun q ↦ (h q).2⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite fun q ↦ isOpen_fst_positiveEndCoord_lt q R

/-- The part of `S` beyond the height `a` of the end `q` is open in real coordinates. -/
theorem isOpen_lt_fst_positiveEndCoord (q : Puncture) (a : ℝ) :
    IsOpen (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Ioi a) :=
  isOpen_inter_preimage_fst_positiveEndCoord q isOpen_Ioi

/-- If a function vanishes on `S` beyond the height `R₀` of an end `q`, it vanishes near every
point of `S` strictly beyond the height `R₀` of `q`. -/
theorem eventuallyEq_zero_of_lt_fst_positiveEndCoord {M : Type*} [Zero M] {d : ℝ × ℝ → M}
    {R₀ : ℝ} {q : Puncture}
    (hd₀ : ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 → d z = 0)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hR : R₀ < (positiveEndCoord q z).1) : d =ᶠ[nhds z] 0 := by
  filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz,
    (contDiffAt_fst_positiveEndCoord_of_mem q (n := 0) hz).continuousAt.eventually
      (lt_mem_nhds hR)] with w hw hwR using hd₀ w hw hwR.le

/-- If a map vanishes on `S` beyond the height `R₀` of an end `q`, it vanishes with its derivative
at every point of `S` strictly beyond the height `R₀` of `q`. -/
theorem eq_zero_and_fderiv_eq_zero_of_lt_fst_positiveEndCoord {d : ℝ × ℝ → V} {R₀ : ℝ}
    {q : Puncture}
    (hd₀ : ∀ z ∈ thricePuncturedSphereReal, R₀ ≤ (positiveEndCoord q z).1 → d z = 0)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hR : R₀ < (positiveEndCoord q z).1) : d z = 0 ∧ fderiv ℝ d z = 0 := by
  have hev := eventuallyEq_zero_of_lt_fst_positiveEndCoord hd₀ hz hR
  exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; simp⟩

/-- In real coordinates, a point lies in the truncation `S_T` exactly when it lies in `S` and its
longitudinal positive end coordinate on every end is at most `T`. -/
theorem mem_preimage_truncation_iff {T : ℝ} {z : ℝ × ℝ} :
    z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T ↔
      z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 ≤ T := by
  simp only [mem_preimage, mem_truncation, mem_thricePuncturedSphereReal_iff, fst_positiveEndCoord,
    and_assoc]

/-- In real coordinates, a point lies in the truncation at heights `R` exactly when it lies in `S`
and its longitudinal positive end coordinate on every end `q` is at most `R q`. -/
theorem mem_preimage_truncationAt_iff {R : Puncture → ℝ} {z : ℝ × ℝ} :
    z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncationAt R ↔
      z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 ≤ R q := by
  simp only [mem_preimage, mem_truncationAt, mem_thricePuncturedSphereReal_iff,
    fst_positiveEndCoord, and_assoc]

/-- A point lies beyond `0` on at most one end. -/
theorem fst_positiveEndCoord_nonpos_of_ne {q r : Puncture} (hqr : q ≠ r) {z : ℝ × ℝ}
    (h : 0 < (positiveEndCoord q z).1) : (positiveEndCoord r z).1 ≤ 0 :=
  endSign_mul_re_endCoord_nonpos hqr h

/-- The truncation at heights `R` is compact in real coordinates. -/
theorem isCompact_preimage_truncationAt (R : Puncture → ℝ) :
    IsCompact (Complex.equivRealProdCLM.symm ⁻¹' truncationAt R) :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_truncationAt R)

/-- The truncation at heights `R`, in real coordinates, lies in `S`. -/
theorem preimage_truncationAt_subset_thricePuncturedSphereReal (R : Puncture → ℝ) :
    Complex.equivRealProdCLM.symm ⁻¹' truncationAt R ⊆ thricePuncturedSphereReal :=
  fun _ hz ↦ mem_thricePuncturedSphereReal_iff.2 ⟨(mem_truncationAt.1 hz).1,
    (mem_truncationAt.1 hz).2.1⟩

/-- In real coordinates, cutting the truncation `S_R` along the circle `±s = c` of the end `q`, for
`c ≤ R`, gives the truncation at the height `c` on `q` and `R` on the other two ends. -/
theorem preimage_truncation_inter_eq_preimage_truncationAt (q : Puncture) {c R : ℝ}
    (hcR : c ≤ R) :
    Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c} =
      Complex.equivRealProdCLM.symm ⁻¹' truncationAt (Function.update (fun _ ↦ R) q c) := by
  rw [← truncation_inter_eq_truncationAt q hcR, preimage_inter,
    preimage_ofPred_eq (p := fun w ↦ q.endSign * (q.endCoord w).re ≤ c)]

/-- The truncation `S_R` is compact in real coordinates. -/
theorem isCompact_preimage_truncation (R : ℝ) :
    IsCompact (Complex.equivRealProdCLM.symm ⁻¹' truncation R) :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_truncation R)

/-- The truncation `S_R`, in real coordinates, lies in `S`. -/
theorem preimage_truncation_subset_thricePuncturedSphereReal (R : ℝ) :
    Complex.equivRealProdCLM.symm ⁻¹' truncation R ⊆ thricePuncturedSphereReal :=
  fun _ hz ↦ mem_thricePuncturedSphereReal_iff.2 ⟨(mem_truncation.1 hz).1,
    (mem_truncation.1 hz).2.1⟩

/-- An open set on which the signed longitudinal coordinate `±s` of every end is at most `R`
lies in the truncation `S_R`, in real coordinates. -/
theorem subset_preimage_truncation_of_isOpen {U : Set (ℝ × ℝ)} (hU : IsOpen U) {R : ℝ}
    (h : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ R) :
    U ⊆ Complex.equivRealProdCLM.symm ⁻¹' truncation R := by
  have hV := subset_truncation_of_isOpen (hU.preimage Complex.equivRealProdCLM.continuous)
    fun w hw q ↦ by
      simpa only [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply] using h _ hw q
  exact fun z hz ↦ hV (by simpa using hz)

/-- A point of `S` outside the truncation `S_R` lies beyond `R` on some end. -/
theorem exists_lt_fst_positiveEndCoord_of_notMem_truncation {R : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hzR : Complex.equivRealProdCLM.symm z ∉ truncation R) :
    ∃ q : Puncture, R < (positiveEndCoord q z).1 := by
  by_contra! h
  exact hzR (mem_truncation.2 ⟨(mem_thricePuncturedSphereReal_iff.1 hz).1,
    (mem_thricePuncturedSphereReal_iff.1 hz).2, h⟩)

/-- The integral over `S` of a function vanishing at every point of `S` beyond `R` on some end is
its integral over the truncation `S_R`. -/
theorem setIntegral_thricePuncturedSphereReal_eq_setIntegral_truncation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E} {R : ℝ}
    (hf : ∀ z ∈ thricePuncturedSphereReal, ∀ q : Puncture,
      R < (positiveEndCoord q z).1 → f z = 0) :
    ∫ z in thricePuncturedSphereReal, f z =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, f z := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    isOpen_thricePuncturedSphereReal.measurableSet
    (preimage_truncation_subset_thricePuncturedSphereReal R) fun z hz ↦ ?_
  obtain ⟨q, hq⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz.1 hz.2
  exact hf z hz.1 q hq

/-- Almost every point of the plane lies in the pair of pants: the two punctures form a null set. -/
theorem ae_mem_thricePuncturedSphereReal : ∀ᵐ z : ℝ × ℝ, z ∈ thricePuncturedSphereReal := by
  refine measure_mono_null (t := {Complex.equivRealProdCLM 0, Complex.equivRealProdCLM 1})
    (fun z hz ↦ ?_) ?_
  · rcases not_and_or.1 (mem_thricePuncturedSphereReal_iff.not.1 hz) with h | h
    · exact Or.inl (by rw [← not_not.1 h, ContinuousLinearEquiv.apply_symm_apply])
    · exact Or.inr (by
        rw [Set.mem_singleton_iff, ← not_not.1 h, ContinuousLinearEquiv.apply_symm_apply])
  · rw [Measure.volume_eq_prod]
    exact (Set.toFinite _).measure_zero _

/-- In the real coordinates of `S`, the components of the pair-of-pants perturbation are `Cⁿ`
jointly in the domain and target points, for `Cⁿ` Hamiltonians. -/
theorem contDiffAt_uncurry_pairOfPantsPerturbation {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ n (uncurry (H q))) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (x : V) (v : ℂ) :
    ContDiffAt ℝ n
      (uncurry fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (z, x) :=
  ((contDiffAt_pairOfPantsPerturbation_prod hH hHs hz x).comp
    (f := fun p : (ℝ × ℝ) × V ↦ (Complex.equivRealProdCLM.symm p.1, p.2)) (z, x)
    ((Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contDiffAt).clm_apply contDiffAt_const

/-- In the real coordinates of `S`, the components of the pair-of-pants perturbation are `Cⁿ`
jointly on `S × V`, for `Cⁿ` Hamiltonians. -/
theorem contDiffOn_uncurry_pairOfPantsPerturbation {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ n (uncurry (H q))) (v : ℂ) :
    ContDiffOn ℝ n
      (uncurry fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) := by
  rintro ⟨z, x⟩ ⟨hz, -⟩
  exact (contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x v).contDiffWithinAt

/-- In the real coordinates of `S`, the components of the pair-of-pants perturbation are
differentiable in the target point, for `C¹` Hamiltonians. -/
theorem differentiableAt_pairOfPantsPerturbation_target (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (x : V) (v : ℂ) :
    DifferentiableAt ℝ (fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y v)
      x :=
  ((contDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x v).differentiableAt
    one_ne_zero).comp _ ((differentiableAt_const _).prodMk differentiableAt_id)

section Manifold

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- A perturbation one-form `K` on `ℂ` which is `C¹` at every point of `S × M` has components
`(z, x) ↦ K(z, x)(v)`, in the real coordinates of `S`, that are `C¹` jointly on `S × M`. -/
theorem contMDiffOn_thricePuncturedSphereReal_prod_univ_of_forall_contMDiffAt
    {K : ℂ → M → ℂ →L[ℝ] ℝ}
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x)) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) := by
  rintro ⟨z, x⟩ ⟨hz, -⟩
  have hφ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, ℂ).prod I) 1
      (fun p : (ℝ × ℝ) × M ↦ (Complex.equivRealProdCLM.symm p.1, p.2)) (z, x) :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk
      contMDiffAt_snd
  exact (((hK ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x).comp (z, x) hφ).clm_apply
    contMDiffAt_const).contMDiffWithinAt

/-- **A perturbation is smooth when its components are.** If at a point the components
`(z, x) ↦ K(z, x)(v)` of a perturbation one-form `K` on `ℂ`, in real coordinates, are `Cⁿ` jointly
in the domain and target points, then so is `K` as a map into the covectors of `ℂ`. -/
theorem contMDiffAt_of_forall_contMDiffAt_apply {n : WithTop ℕ∞} {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {z : ℝ × ℝ} {x : M}
    (hK : ∀ v : ℂ, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x)) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n (fun p : ℂ × M ↦ K p.1 p.2)
      (Complex.equivRealProdCLM.symm z, x) := by
  have he : ContMDiffAt (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) n
      (fun p : ℂ × M ↦ (Complex.equivRealProdCLM p.1, p.2))
      (Complex.equivRealProdCLM.symm z, x) :=
    ((Complex.equivRealProdCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffAt
  refine contMDiffAt_clm_apply.2 fun v ↦ ?_
  have h := ContMDiffAt.comp (Complex.equivRealProdCLM.symm z, x)
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hK v) he
  simpa only [comp_def, uncurry_apply_pair, ContinuousLinearEquiv.symm_apply_apply] using h

/-- In the real coordinates of `S`, the components of the pair-of-pants perturbation are `Cⁿ`
jointly in the domain point and the target point of a manifold, for `Cⁿ` Hamiltonians. -/
theorem contMDiffAt_uncurry_pairOfPantsPerturbation {H : Puncture → ℝ → M → ℝ} {n : ℕ∞}
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v) (z, x) :=
  ((contMDiffAt_pairOfPantsPerturbation hH hHs ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x).comp
    (z, x) ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffAt).clm_apply contMDiffAt_const

/-- The components of the perturbation in real coordinates are differentiable in the domain
point, at points of `S`, for `C¹` Hamiltonians on a manifold. -/
theorem differentiableAt_pairOfPantsPerturbation_domain {H : Puncture → ℝ → M → ℝ}
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    DifferentiableAt ℝ
      (fun z' => pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z') x v) z := by
  have hK : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1 (fun w ↦ pairOfPantsPerturbation H w x)
      (Complex.equivRealProdCLM.symm z) :=
    (contMDiffAt_pairOfPantsPerturbation hH hHs
      ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x).comp (f := fun w : ℂ ↦ (w, x)) _
      (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((hK.contDiffAt.differentiableAt one_ne_zero).comp z
    Complex.equivRealProdCLM.symm.differentiableAt).clm_apply (differentiableAt_const v)

/-- The components of the perturbation are differentiable in the target point, at points
of `S`, for `C¹` Hamiltonians on a manifold. -/
theorem mdifferentiableAt_pairOfPantsPerturbation_target {H : Puncture → ℝ → M → ℝ}
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    MDifferentiableAt I 𝓘(ℝ)
      (fun y => pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) y v) x :=
  (((contMDiffAt_pairOfPantsPerturbation hH hHs
    ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x).comp
      (f := fun y : M ↦ (Complex.equivRealProdCLM.symm z, y)) x
      (contMDiffAt_const.prodMk contMDiffAt_id)).clm_apply contMDiffAt_const).mdifferentiableAt
    one_ne_zero

end Manifold

/-- The end lift of `q`, in the real coordinates `ℝ × ℝ ≃ ℂ`. -/
noncomputable def endChart (q : Puncture) (z : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (q.cylindricalEndLift (Complex.equivRealProdCLM.symm z))

theorem endChart_apply (q : Puncture) (z : ℝ × ℝ) :
    endChart q z =
      Complex.equivRealProdCLM (q.cylindricalEndLift (Complex.equivRealProdCLM.symm z)) := (rfl)

/-- The end chart is the end lift read in the real coordinates. -/
theorem endChart_eq_realChart (q : Puncture) :
    endChart q = TauCeti.Complex.realChart q.cylindricalEndLift :=
  funext fun z ↦ (TauCeti.Complex.realChart_apply _ z).symm

/-- The end chart at a point `(s, t)` of the cylinder is the end lift at `s + i t`. -/
theorem endChart_mk (q : Puncture) (s t : ℝ) :
    endChart q (s, t) = Complex.equivRealProdCLM (q.cylindricalEndLift (↑s + ↑t * Complex.I)) := by
  simp [endChart_apply, Complex.equivRealProdCLM_symm_apply]

/-- The end chart is `1`-periodic in the angular coordinate. -/
theorem endChart_add_one (q : Puncture) (s t : ℝ) :
    endChart q (s, t + 1) = endChart q (s, t) := by
  rw [endChart_mk, endChart_mk]
  exact congrArg Complex.equivRealProdCLM (by exact_mod_cast q.periodic_cylindricalEndLift s t)

/-- A map read in the end chart is `1`-periodic in the angular coordinate. -/
theorem periodic_comp_endChart {α : Type*} (q : Puncture) (f : ℝ × ℝ → α) (s : ℝ) :
    Periodic (fun t ↦ (f ∘ endChart q) (s, t)) 1 := fun t ↦ by
  simp only [comp_apply, endChart_add_one]

/-- The end charts at `0` and at `∞` differ by a translation of the cylinder: the end chart at `0`
is the end chart at `∞` shifted by `log 4 / (2π)` (`Puncture.cylindricalEndLift_zero_eq_inf_add`).
-/
theorem endChart_zero_eq_inf_add (s t : ℝ) :
    endChart .zero (s, t) = endChart .inf (s + Real.log 4 / (2 * Real.pi), t) := by
  rw [endChart_mk, endChart_mk, Puncture.cylindricalEndLift_zero_eq_inf_add]
  congr 2
  push_cast
  ring

/-- A map whose loops converge along the ends `q ≠ 1`, read in the end charts `φ_q`, converges
along both of them when read in the end chart of `0`: as `s → ∞` along the end at `0`, and as
`s → -∞` along the end at `∞`, since `φ_0(s, t) = φ_∞(s + log 4 / (2π), t)`
(`endChart_zero_eq_inf_add`). -/
theorem tendsto_endChart_zero_of_forall_tendsto_endChart {α : Type*} [TopologicalSpace α]
    {f : ℝ × ℝ → α} {x : Puncture → ℝ → α} (h : ∀ q, q ≠ .one → ∀ t,
      Tendsto (fun s ↦ f (endChart q (q.endSign * s, t))) atTop (𝓝 (x q t)))
    (t : ℝ) : Tendsto (fun s ↦ f (endChart .zero (s, t))) atTop (𝓝 (x .zero t)) ∧
      Tendsto (fun s ↦ f (endChart .zero (s, t))) atBot (𝓝 (x .inf t)) := by
  refine ⟨by simpa only [Puncture.endSign_zero, one_mul] using h .zero (by decide) t, ?_⟩
  have hc : Tendsto (fun s : ℝ ↦ -(s + Real.log 4 / (2 * Real.pi))) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  refine ((h .inf (by decide) t).comp hc).congr fun s ↦ ?_
  rw [comp_apply, Puncture.endSign_inf, neg_one_mul, neg_neg, endChart_zero_eq_inf_add]

/-- In complex coordinates the end chart is the end lift. -/
@[simp]
theorem equivRealProdCLM_symm_endChart (q : Puncture) (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (endChart q z) =
      q.cylindricalEndLift (Complex.equivRealProdCLM.symm z) := by
  rw [endChart_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The circle at height `0` of the end `p` is the circle of radius `‖p.endScale‖` about its
center. -/
theorem norm_equivRealProdCLM_symm_endChart_zero_sub_endCenter (p : Puncture) (t : ℝ) :
    ‖Complex.equivRealProdCLM.symm (endChart p (0, t)) - p.endCenter‖ = ‖p.endScale‖ := by
  rw [endChart_mk, ContinuousLinearEquiv.symm_apply_apply, norm_cylindricalEndLift_sub_endCenter]
  simp [endRadius_def]

/-- The circles at height `0` of the three ends lie in the disc `‖w‖ ≤ 2`. -/
theorem norm_equivRealProdCLM_symm_endChart_zero_le (p : Puncture) (t : ℝ) :
    ‖Complex.equivRealProdCLM.symm (endChart p (0, t))‖ ≤ 2 := by
  calc ‖Complex.equivRealProdCLM.symm (endChart p (0, t))‖
      ≤ ‖p.endCenter‖ + ‖Complex.equivRealProdCLM.symm (endChart p (0, t)) - p.endCenter‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ = ‖p.endCenter‖ + ‖p.endScale‖ := by
        rw [norm_equivRealProdCLM_symm_endChart_zero_sub_endCenter]
    _ ≤ 2 := by cases p <;> norm_num

/-- The end chart of `q` avoids the center of the end. -/
theorem equivRealProdCLM_symm_endChart_ne_endCenter (q : Puncture) (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (endChart q z) ≠ q.endCenter :=
  equivRealProdCLM_symm_endChart q z ▸ sub_ne_zero.1 (q.cylindricalEndLift_sub_endCenter_ne_zero _)

/-- The end chart of `0` lands in `ℂ ∖ {0}`. -/
theorem equivRealProdCLM_symm_endChart_zero_ne_zero (z : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (endChart .zero z) ≠ 0 := by
  simpa only [Puncture.endCenter_zero] using equivRealProdCLM_symm_endChart_ne_endCenter .zero z

/-- The longitudinal coordinate of the end `q` at the image of `(s, t)` is `s`. -/
theorem re_endCoord_endChart (q : Puncture) (z : ℝ × ℝ) :
    (q.endCoord (Complex.equivRealProdCLM.symm (endChart q z))).re = z.1 := by
  rw [equivRealProdCLM_symm_endChart, re_endCoord_cylindricalEndLift]
  simp [Complex.equivRealProdCLM_symm_apply]

/-- The longitudinal positive end coordinate at the image of a cylinder point under the end chart
is its signed longitudinal coordinate. -/
@[simp]
theorem fst_positiveEndCoord_endChart (q : Puncture) (ζ : ℝ × ℝ) :
    (positiveEndCoord q (endChart q ζ)).1 = q.endSign * ζ.1 := by
  rw [fst_positiveEndCoord, re_endCoord_endChart]

/-- The end chart sends the part `±s ≥ 0` of the end into `S`. -/
theorem endChart_mem_thricePuncturedSphereReal {q : Puncture} {z : ℝ × ℝ}
    (hz : 0 ≤ q.endSign * z.1) : endChart q z ∈ thricePuncturedSphereReal := by
  rw [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_endChart]
  obtain hz | hz := hz.lt_or_eq
  · exact cylindricalEndLift_ne_zero_and_ne_one q (by simpa using hz)
  have hd := q.norm_cylindricalEndLift_sub_endCenter (Complex.equivRealProdCLM.symm z)
  have h0 := (mul_eq_zero.1 hz.symm).resolve_left q.endSign_ne_zero
  rw [Complex.equivRealProdCLM_symm_apply_re, h0, endRadius_zero] at hd
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rw [h] at hd <;> cases q <;> norm_num at hd

/-- The part `±s > 1/2`, `t ∈ [-1/2, 1/2)` of the end `q` in its cylinder coordinates. It
contains the support of the curvature of the end, and the end lift is injective on it. -/
noncomputable def endStrip (q : Puncture) : Set (ℝ × ℝ) :=
  {s | 1 / 2 < q.endSign * s} ×ˢ Ico (-1 / 2) (1 / 2)

theorem endStrip_def (q : Puncture) :
    endStrip q = {s | 1 / 2 < q.endSign * s} ×ˢ Ico (-1 / 2) (1 / 2) := (rfl)

/-- A point lies in the strip of the end `q` when its signed longitudinal coordinate exceeds `1/2`
and its angular coordinate lies in `[-1/2, 1/2)`. -/
@[simp]
theorem mem_endStrip_iff {q : Puncture} {z : ℝ × ℝ} :
    z ∈ endStrip q ↔ 1 / 2 < q.endSign * z.1 ∧ z.2 ∈ Ico (-1 / 2) (1 / 2) := Iff.rfl

/-- Points of the strip of an end have positive signed longitudinal coordinate. -/
theorem endSign_mul_pos_of_mem_endStrip {q : Puncture} {z : ℝ × ℝ}
    (hz : z ∈ endStrip q) : 0 < q.endSign * z.1 := lt_trans (by norm_num) hz.1

/-- The derivative of the end chart is multiplication by the derivative of the end lift. -/
theorem hasFDerivAt_endChart (q : Puncture) (z : ℝ × ℝ) :
    HasFDerivAt (endChart q)
      ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
        (((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv q.cylindricalEndLift (Complex.equivRealProdCLM.symm z))).restrictScalars ℝ).comp
            (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ))) z := by
  have h := ((q.hasDerivAt_cylindricalEndLift
    (Complex.equivRealProdCLM.symm z)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  exact Complex.equivRealProdCLM.hasFDerivAt.comp z
    (h.comp z Complex.equivRealProdCLM.symm.hasFDerivAt)

/-- The derivative of the end chart is multiplication by the derivative of the end lift, in real
coordinates. -/
theorem fderiv_endChart_apply (q : Puncture) (z v : ℝ × ℝ) :
    fderiv ℝ (endChart q) z v = Complex.equivRealProdCLM
      (deriv q.cylindricalEndLift (Complex.equivRealProdCLM.symm z) *
        Complex.equivRealProdCLM.symm v) := by
  simp [(hasFDerivAt_endChart q z).fderiv, mul_comm]

/-- The end charts are holomorphic: their derivatives are complex linear. -/
theorem isComplexLinearMap_fderiv_endChart (q : Puncture) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (endChart q) z : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, fderiv_endChart_apply,
    AlmostComplexStructure.product_apply]
  apply Prod.ext <;>
    simp [Complex.equivRealProdCLM_symm_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem contDiff_endChart (q : Puncture) (n : WithTop ℕ∞) : ContDiff ℝ n (endChart q) := by
  exact Complex.equivRealProdCLM.contDiff.comp
    (((q.contDiff_cylindricalEndLift n).restrict_scalars ℝ).comp
      Complex.equivRealProdCLM.symm.contDiff)

/-- The point of an input end at a height `x ≥ 0` lies in the pair of pants. -/
theorem endChart_mem_thricePuncturedSphereReal_of_nonneg {q : Puncture} (hq : q ≠ inf) {x : ℝ}
    (hx : 0 ≤ x) (t : ℝ) : endChart q (x, t) ∈ thricePuncturedSphereReal :=
  endChart_mem_thricePuncturedSphereReal (by rw [endSign_eq_one hq, one_mul]; exact hx)

/-- The point of the output end at a height `x ≤ 0` lies in the pair of pants. -/
theorem endChart_inf_mem_thricePuncturedSphereReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (t : ℝ) :
    endChart inf (x, t) ∈ thricePuncturedSphereReal :=
  endChart_mem_thricePuncturedSphereReal (by simp; linarith)

/-- The point `φ_∞(x, t)` of the output end lies on the circle of radius `R_∞(x)` about `0`. -/
theorem norm_equivRealProdCLM_symm_endChart_inf_eq_endRadius (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (endChart inf z)‖ = inf.endRadius z.1 := by
  simpa [equivRealProdCLM_symm_endChart] using
    norm_cylindricalEndLift_sub_endCenter inf (Complex.equivRealProdCLM.symm z)

/-- The loop `t ↦ u(φ_q(x, t))` of a map `u` continuous on the pair of pants, along an input end
`q` at a height `x ≥ 0`, is continuous. -/
theorem continuous_apply_endChart_of_nonneg {X : Type*} [TopologicalSpace X] {u : ℝ × ℝ → X}
    (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ inf) {x : ℝ}
    (hx : 0 ≤ x) : Continuous fun t : ℝ ↦ u (endChart q (x, t)) :=
  hu.comp_continuous ((contDiff_endChart q 0).continuous.comp (by fun_prop))
    (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hx)

/-- The loop `t ↦ u(φ_∞(x, t))` of a map `u` continuous on the pair of pants, along the output end
at a height `x ≤ 0`, is continuous. -/
theorem continuous_apply_endChart_inf_of_nonpos {X : Type*} [TopologicalSpace X] {u : ℝ × ℝ → X}
    (hu : ContinuousOn u thricePuncturedSphereReal) {x : ℝ} (hx : x ≤ 0) :
    Continuous fun t : ℝ ↦ u (endChart inf (x, t)) :=
  hu.comp_continuous ((contDiff_endChart inf 0).continuous.comp (by fun_prop))
    (endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hx)

/-- An input end `q` of a `C^n` map of the pair of pants is `C^n` at the heights `s > 0`. -/
theorem contMDiffOn_comp_endChart_of_ne_inf {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : WithTop ℕ∞} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ inf) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ endChart q) {z | 0 < z.1} :=
  hu.comp (contDiff_endChart q n).contMDiff.contMDiffOn fun z hz ↦
    endChart_mem_thricePuncturedSphereReal_of_nonneg hq (le_of_lt hz) z.2

/-- The output end of a `C^n` map of the pair of pants, read with the height `s` growing towards the
puncture, is `C^n` at the heights `s > 0`. -/
theorem contMDiffOn_comp_endChart_inf_comp_neg {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : WithTop ℕ∞} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) {z | 0 < z.1} :=
  hu.comp ((contDiff_endChart inf n).comp
    (contDiff_neg.prodMap contDiff_id)).contMDiff.contMDiffOn fun z hz ↦
      endChart_inf_mem_thricePuncturedSphereReal_of_nonpos (neg_nonpos.2 (le_of_lt hz)) z.2

/-- On the closed half-cylinder `±s ≥ 0` of an end `q`, the signed longitudinal coordinate of every
other end `r ≠ q` is nonpositive. -/
theorem fst_positiveEndCoord_endChart_nonpos_of_ne {q r : Puncture} (hr : r ≠ q)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ q.endSign * ζ.1) : (positiveEndCoord r (endChart q ζ)).1 ≤ 0 := by
  have hcont : ContinuousAt (fun w ↦ (positiveEndCoord r (endChart q w)).1) ζ :=
    (contDiffAt_fst_positiveEndCoord_of_mem r
      (endChart_mem_thricePuncturedSphereReal hζ) (n := 0)).continuousAt.comp
        (contDiff_endChart q 1).continuous.continuousAt
  -- Approach the closed end through larger signed heights, where distinct ends are separated.
  have hpath : Tendsto (fun s : ℝ ↦ (q.endSign * s, ζ.2)) (𝓝[>] (q.endSign * ζ.1)) (𝓝 ζ) := by
    have hc : Continuous (fun s : ℝ ↦ (q.endSign * s, ζ.2)) :=
      (continuous_const.mul continuous_id).prodMk continuous_const
    simpa only [← mul_assoc, q.endSign_mul_self, one_mul] using
      (hc.continuousAt (x := q.endSign * ζ.1)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (hcont.tendsto.comp hpath) (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  apply fst_positiveEndCoord_nonpos_of_ne hr.symm
  rw [fst_positiveEndCoord_endChart]
  simpa only [← mul_assoc, q.endSign_mul_self, one_mul] using! hζ.trans_lt hs

/-- **Perturbation data in end coordinates.** Let `K` be a perturbation one-form on `ℂ`, with
`ds` and `dt` components `K(z)(1)` and `K(z)(i)` in the global coordinate `z = s + i t`. Its
pullback along the end chart of `q`, evaluated on a tangent vector `v` of the cylinder, is `K` at
the image point evaluated on the image `φ'(z) v` of `v` under the end lift `φ`. -/
theorem perturbationPullback_endChart_eq_cylindricalEndLift {X : Type*}
    (K : ℂ → X → ℂ →L[ℝ] ℝ) (q : Puncture) (v : ℝ × ℝ) :
    perturbationPullback (endChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v =
      fun z x ↦ K (q.cylindricalEndLift (Complex.equivRealProdCLM.symm z)) x
        (deriv q.cylindricalEndLift (Complex.equivRealProdCLM.symm z) *
          Complex.equivRealProdCLM.symm v) := by
  -- A real-linear functional `L` on `ℂ` satisfies `L w = Re w · L 1 + Im w · L i`.
  have hL (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
      (Complex.equivRealProdCLM w).1 * L 1 + (Complex.equivRealProdCLM w).2 * L Complex.I =
        L w := by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp
    conv_rhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp
  funext z x
  rw [perturbationPullback_apply, fderiv_endChart_apply, equivRealProdCLM_symm_endChart, hL]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The pullback of the perturbation along the end chart of `q`, evaluated on a tangent vector
`v`, is its component `TauCeti.Floer.pairOfPantsEndComponent` along `v` in the end coordinates. -/
theorem perturbationPullback_endChart (q : Puncture) (v : ℝ × ℝ) :
    perturbationPullback (endChart q)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) v =
      pairOfPantsEndComponent H q (Complex.equivRealProdCLM.symm v) := by
  rw [perturbationPullback_endChart_eq_cylindricalEndLift (pairOfPantsPerturbation H)]
  funext z x
  rw [pairOfPantsEndComponent_def, Complex.equivRealProdCLM_symm_apply, ← Complex.mk_eq_add_mul_I]

/-- On an end `q` on which `K` is `h(t) dt` beyond the height `T₀`, with `h` of period one, the
pullback of `K` along the end lift sends `v` to `Im v · h(t)`. -/
theorem apply_cylindricalEndLift_of_eq_smul_endAngularForm {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {h : ℝ → X → ℝ} {q : Puncture} {T₀ : ℝ}
    (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = h (q.endCoord w).im x • q.endAngularForm w)
    (hh : Periodic h 1) {z : ℂ} (hz : T₀ ≤ q.endSign * z.re) (x : X) (v : ℂ) :
    K (q.cylindricalEndLift z) x (deriv q.cylindricalEndLift z * v) = v.im * h z.im x := by
  rw [hK _ x (by rwa [re_endCoord_cylindricalEndLift]), smul_apply,
    endAngularForm_cylindricalEndLift, apply_im_endCoord_cylindricalEndLift hh, smul_eq_mul,
    mul_comm]

/-- Where `K = H_q(t) dt` on the end `q`, its pullback along the end chart sends `∂_t` to
`H_q(t)`. -/
theorem perturbationPullback_endChart_stdComplexLineImag_of_le {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ q.endSign * ζ.1) (x : X) :
    perturbationPullback (endChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag ζ x =
      H q ζ.2 x := by
  have hI : Complex.equivRealProdCLM.symm stdComplexLineImag = Complex.I := by
    apply Complex.ext <;> simp [stdComplexLineImag_eq]
  rw [perturbationPullback_endChart_eq_cylindricalEndLift K, hI]
  beta_reduce
  rw [apply_cylindricalEndLift_of_eq_smul_endAngularForm hKH hH
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hζ), Complex.I_im, one_mul]
  simp [Complex.equivRealProdCLM_symm_apply]

/-- Where `K = H_q(t) dt` on the end `q`, its pullback along the end chart sends `∂_s` to `0`. -/
theorem perturbationPullback_endChart_stdComplexLineReal_of_le {X : Type*}
    {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ q.endSign * ζ.1) (x : X) :
    perturbationPullback (endChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal ζ x =
      0 := by
  have h1 : Complex.equivRealProdCLM.symm stdComplexLineReal = 1 := by
    apply Complex.ext <;> simp [stdComplexLineReal_eq]
  rw [perturbationPullback_endChart_eq_cylindricalEndLift K, h1]
  beta_reduce
  have hre : (q.endCoord (q.cylindricalEndLift (Complex.equivRealProdCLM.symm ζ))).re = ζ.1 := by
    rw [re_endCoord_cylindricalEndLift]
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [hKH _ x (by rwa [hre]), smul_apply, endAngularForm_cylindricalEndLift, Complex.one_im,
    smul_zero]

/-- The end chart is injective on every band `ℝ × [t₀, t₀ + 1)` of angular width one: two points
with the same image differ by an integer multiple of `i`. -/
theorem injOn_endChart_univ_prod_Ico (q : Puncture) (t₀ : ℝ) :
    InjOn (endChart q) (univ ×ˢ Ico t₀ (t₀ + 1)) := fun _ ha _ hb hab ↦
  Complex.equivRealProdCLM.symm.injective <| q.injOn_cylindricalEndLift t₀ (by simpa using ha.2)
    (by simpa using hb.2) (Complex.equivRealProdCLM.injective hab)

/-- The end lift is injective on the strip `endStrip q`, whose angular coordinate ranges over one
period. -/
theorem injOn_endChart (q : Puncture) : InjOn (endChart q) (endStrip q) :=
  (injOn_endChart_univ_prod_Ico q (-1 / 2)).mono (prod_mono (subset_univ _) (by norm_num))

/-- Every point other than the center of the end `q` is the image under the end chart of its end
coordinate on `q`, in real coordinates. -/
theorem endChart_equivRealProdCLM_endCoord {q : Puncture} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    endChart q (Complex.equivRealProdCLM (q.endCoord (Complex.equivRealProdCLM.symm z))) = z := by
  rw [endChart_apply, ContinuousLinearEquiv.symm_apply_apply, q.cylindricalEndLift_endCoord hz,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Every point of `S` where some end has signed longitudinal coordinate greater than `1/2` is the
image of a point of that end's strip. -/
theorem mem_image_endChart {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    {q : Puncture} (hq : 1 / 2 < (positiveEndCoord q z).1) :
    z ∈ endChart q '' endStrip q := by
  refine ⟨Complex.equivRealProdCLM (q.endCoord (Complex.equivRealProdCLM.symm z)),
    ⟨by simpa [fst_positiveEndCoord] using hq, by simpa using q.im_endCoord_mem_Ico _⟩,
    endChart_equivRealProdCLM_endCoord (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)⟩

/-- Every point other than the center of the end `q` is the image under the end chart of the
point `(s, t)` whose longitudinal coordinate `s` is that of the end at the point and whose angular
coordinate `t` is the fractional part of the angular coordinate there, in `[0, 1)`. -/
theorem endChart_re_endCoord_fract_im_endCoord {q : Puncture} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    endChart q ((q.endCoord (Complex.equivRealProdCLM.symm z)).re,
      Int.fract (q.endCoord (Complex.equivRealProdCLM.symm z)).im) = z := by
  set w := q.endCoord (Complex.equivRealProdCLM.symm z)
  -- Move the angular coordinate into `[0, 1)` by an integer shift.
  have hper := (q.periodic_cylindricalEndLift w.re).sub_int_mul_eq (x := w.im) ⌊w.im⌋
  rw [mul_one] at hper
  rw [endChart_apply, Complex.equivRealProdCLM_symm_apply, Int.fract, hper, Complex.re_add_im,
    q.cylindricalEndLift_endCoord hz, ContinuousLinearEquiv.apply_symm_apply]

/-- The points of `S` at which the longitudinal coordinate of the end `q` lies in a set `P` of
positive signed values are exactly the images under the end chart of `P × [0, 1)`. -/
theorem image_endChart_prod_Ico {q : Puncture} {P : Set ℝ} (hP : ∀ s ∈ P, 0 < q.endSign * s) :
    endChart q '' (P ×ˢ Ico 0 1) =
      {z | z ∈ thricePuncturedSphereReal ∧
        (q.endCoord (Complex.equivRealProdCLM.symm z)).re ∈ P} := by
  refine Set.ext fun z ↦ ⟨?_, ?_⟩
  · rintro ⟨ζ, ⟨hζ, -⟩, rfl⟩
    exact ⟨endChart_mem_thricePuncturedSphereReal (hP _ hζ).le, by rwa [re_endCoord_endChart]⟩
  · rintro ⟨hz, hzP⟩
    exact ⟨_, ⟨hzP, Int.fract_nonneg _, Int.fract_lt_one _⟩,
      endChart_re_endCoord_fract_im_endCoord
        (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)⟩

/-- Closing a band of angular width one does not change its image under the end chart: the
circles `t = 0` and `t = 1` have the same image. -/
theorem image_endChart_prod_Icc_zero_one (q : Puncture) (P : Set ℝ) :
    endChart q '' (P ×ˢ Icc 0 1) = endChart q '' (P ×ˢ Ico 0 1) := by
  refine Subset.antisymm ?_ (image_mono (prod_mono subset_rfl Ico_subset_Icc_self))
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  rcases ht.2.eq_or_lt with rfl | ht₁
  · exact ⟨(s, 0), ⟨hs, left_mem_Ico.2 one_pos⟩, by simpa using (endChart_add_one q s 0).symm⟩
  · exact ⟨(s, t), ⟨hs, ht.1, ht₁⟩, rfl⟩

/-- A compact set of points other than the center of the end `q` lies in the image under the end
chart of a finite band `[-N, N] × [0, 1)`. -/
theorem exists_subset_image_endChart_Icc_prod_Ico {q : Puncture} {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hDq : ∀ z ∈ D, Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ∃ N, D ⊆ endChart q '' (Icc (-N) N ×ˢ Ico 0 1) := by
  have hre : ContinuousOn (fun z ↦ (q.endCoord (Complex.equivRealProdCLM.symm z)).re) D :=
    fun z hz ↦ ((q.contDiffAt_re_endCoord (hDq z hz) (n := 0)).continuousAt.comp
      Complex.equivRealProdCLM.symm.continuous.continuousAt).continuousWithinAt
  obtain ⟨N, hN⟩ := hD.exists_bound_of_continuousOn hre
  exact ⟨N, fun z hz ↦ ⟨_, ⟨abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hN z hz)),
    Int.fract_nonneg _, Int.fract_lt_one _⟩, endChart_re_endCoord_fract_im_endCoord (hDq z hz)⟩⟩

/-- A set of points other than the center of the end `q` is the image under the end chart of the
part of the band `ℝ × [0, 1)` lying over it. -/
theorem image_endChart_preimage_inter_univ_prod_Ico {q : Puncture} {Ω : Set (ℝ × ℝ)}
    (hΩ : ∀ z ∈ Ω, Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    endChart q '' (endChart q ⁻¹' Ω ∩ univ ×ˢ Ico 0 1) = Ω := by
  rw [image_preimage_inter, inter_eq_left]
  exact fun z hz ↦ ⟨_, ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩,
    endChart_re_endCoord_fract_im_endCoord (hΩ z hz)⟩

/-- For `0 ≤ c`, the part `±s > c` of the end `q` in the truncation `S_R` is the image under the
end chart of `c < ±s ≤ R`, `t ∈ [0, 1)`. -/
theorem preimage_truncation_inter_eq_image_endChart (q : Puncture) {c : ℝ} (hc : 0 ≤ c)
    (R : ℝ) :
    Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
        {z | c < q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re} =
      endChart q '' ({s : ℝ | c < q.endSign * s ∧ q.endSign * s ≤ R} ×ˢ Ico 0 1) := by
  rw [image_endChart_prod_Ico fun s hs ↦ by linarith [hs.1]]
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_truncation, mem_ofPred_eq,
    mem_thricePuncturedSphereReal_iff]
  constructor
  · rintro ⟨⟨h₀, h₁, hR⟩, h⟩
    exact ⟨⟨h₀, h₁⟩, h, hR q⟩
  · rintro ⟨⟨h₀, h₁⟩, h, hR⟩
    refine ⟨⟨h₀, h₁, fun r ↦ ?_⟩, h⟩
    by_cases hr : q = r
    · exact hr ▸ hR
    · linarith [endSign_mul_re_endCoord_nonpos hr (by linarith : 0 < q.endSign *
        (q.endCoord (Complex.equivRealProdCLM.symm z)).re)]

/-- The strip of an end is measurable. -/
theorem measurableSet_endStrip (q : Puncture) : MeasurableSet (endStrip q) :=
  endStrip_def q ▸ (measurableSet_lt measurable_const (measurable_const.mul measurable_id)).prod
    measurableSet_Ico

/-- The end charts preserve orientation. -/
theorem det_fderiv_endChart_nonneg (q : Puncture) (ζ : ℝ × ℝ) :
    0 ≤ (fderiv ℝ (endChart q) ζ).det := by
  rw [endChart_eq_realChart]
  exact TauCeti.Complex.det_fderiv_realChart_nonneg
    (q.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt

/-- The end charts are local diffeomorphisms: their Jacobian determinants are positive. -/
theorem det_fderiv_endChart_pos (q : Puncture) (ζ : ℝ × ℝ) :
    0 < (fderiv ℝ (endChart q) ζ).det := by
  rw [endChart_eq_realChart, TauCeti.Complex.det_fderiv_realChart
    (q.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt]
  exact Complex.normSq_pos.2 (q.deriv_cylindricalEndLift_ne_zero _)

/-- The Jacobian of the end chart of `q` at `z` is `4π² |φ_q(z) - c_q|²`. -/
theorem det_fderiv_endChart (q : Puncture) (z : ℝ × ℝ) :
    (fderiv ℝ (endChart q) z).det =
      4 * π ^ 2 * ‖Complex.equivRealProdCLM.symm (endChart q z) - q.endCenter‖ ^ 2 := by
  rw [endChart_eq_realChart, TauCeti.Complex.det_fderiv_realChart
    (q.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt, deriv_cylindricalEndLift,
    ← endChart_eq_realChart, equivRealProdCLM_symm_endChart, Complex.normSq_eq_norm_sq]
  simp only [norm_neg, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs,
    abs_of_pos pi_pos]
  ring

/-- The three end strips have disjoint images. -/
theorem pairwise_disjoint_image_endChart :
    Pairwise (Disjoint on fun q ↦ endChart q '' endStrip q) := by
  refine fun q r hqr ↦ Set.disjoint_left.2 ?_
  rintro z ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', h⟩
  rw [endChart_apply, endChart_apply] at h
  refine cylindricalEndLift_ne_cylindricalEndLift hqr ?_ ?_
    (Complex.equivRealProdCLM.injective h).symm
  · simpa using endSign_mul_pos_of_mem_endStrip hζ
  · simpa using endSign_mul_pos_of_mem_endStrip hζ'

end Floer

end TauCeti
