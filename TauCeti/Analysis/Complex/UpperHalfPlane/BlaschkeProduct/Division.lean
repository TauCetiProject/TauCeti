/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Analytic.Division
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

/-!
# Dividing a bounded holomorphic function by the Blaschke product of its zeros

Let `θ` be holomorphic on the upper half-plane `ℂ₊` with `|θ| ≤ 1`, and not identically zero. Let
`(aᵢ)` be a family of zeros of `θ` in `ℂ₊`, repeated at most according to multiplicity: each `z` in
`ℂ₊` is `aᵢ` for at most `ord_z θ` indices `i`. Then the `aᵢ` satisfy the **Blaschke condition**
`∑ Im aᵢ / (1 + |aᵢ|²) < ∞` (`TauCeti.summable_im_div_of_encard_le_analyticOrderAt`), and `θ = B φ`
on `ℂ₊` with `B` their Blaschke product and `φ` holomorphic, `|φ| ≤ 1`
(`TauCeti.exists_eqOn_upperHalfPlaneBlaschkeProduct_mul`). If the family lists all zeros of `θ` in
`ℂ₊` with their multiplicities, then `φ` has no zeros.

The Schwarz lemma on `ℂ₊`, `|θ| ≤ |b_l|` for `θ(l) = 0` and the Blaschke factor `b_l`
(`TauCeti.norm_le_norm_upperHalfPlaneBlaschkeFactor`), shows that dividing by one factor keeps the
bound `1`. So `|θ| ≤ ∏ |b_{aᵢ}|` for finite products
(`TauCeti.norm_le_prod_norm_upperHalfPlaneBlaschkeFactor`), and at a point where `θ` does not
vanish this bounds the finite sums of `1 - |b_{aᵢ}|`, which are comparable to the sums of
`Im aᵢ / (1 + |aᵢ|²)`.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

namespace TauCeti

variable {θ : ℂ → ℂ} {l z : ℂ}

/-! ### One factor -/

/-- **The Schwarz lemma on the upper half-plane**: a holomorphic `θ` with `|θ| ≤ 1` and
`θ(l) = 0` is bounded by the Blaschke factor with zero `l`. -/
theorem norm_le_norm_upperHalfPlaneBlaschkeFactor (hd : DifferentiableOn ℂ θ upperHalfPlaneSet)
    (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1) (hl : 0 < l.im) (h0 : θ l = 0) (hz : 0 < z.im) :
    ‖θ z‖ ≤ ‖upperHalfPlaneBlaschkeFactor l z‖ := by
  let L : UpperHalfPlane := ⟨l, hl⟩
  let Z : UpperHalfPlane := ⟨z, hz⟩
  -- `g` is the inverse of the disc coordinate `w ↦ (w - l) / (w - conj l)`
  set g : ℂ → ℂ := fun w ↦ ((L : ℂ) - conj (L : ℂ) * w) / (1 - w)
  have hg : MapsTo g (ball 0 1) upperHalfPlaneSet := fun w hw ↦ by
    lift w to UnitDisc using mem_ball_zero_iff.1 hw
    exact UpperHalfPlane.im_discCoordinateInv_pos L w
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm L).differentiableOn
  have hgz : g (UpperHalfPlane.discCoordinate L Z) = z := by
    have h := congrArg ((↑) : UpperHalfPlane → ℂ)
      ((UpperHalfPlane.discCoordinateHomeomorph L).symm_apply_apply Z)
    rwa [UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply,
      UpperHalfPlane.coe_discCoordinateHomeomorph_apply] at h
  have h := norm_le_norm_of_mapsTo_ball (hd.comp hgd hg)
    (fun w hw ↦ mem_closedBall_zero_iff.2 (hb _ (hg hw))) (by simpa [g, L] using h0)
    (UpperHalfPlane.norm_discCoordinate_lt_one L Z)
  rwa [Function.comp_apply, hgz, UpperHalfPlane.discCoordinate_def, norm_div,
    ← norm_upperHalfPlaneBlaschkeFactor hl] at h

/-- **Division by a Blaschke factor**: a holomorphic `θ` with `|θ| ≤ 1` and `θ(l) = 0` is
`b_l φ` on the upper half-plane, with `φ` holomorphic and `|φ| ≤ 1`. -/
theorem exists_eqOn_upperHalfPlaneBlaschkeFactor_mul
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (hl : 0 < l.im) (h0 : θ l = 0) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet ∧ (∀ w ∈ upperHalfPlaneSet, ‖φ w‖ ≤ 1) ∧
      EqOn θ (fun w ↦ upperHalfPlaneBlaschkeFactor l w * φ w) upperHalfPlaneSet := by
  -- `u` is the unimodular constant in `b_l(w) = u (w - l) / (w - conj l)`
  set u : ℂ := if l = I then 1 else ‖l ^ 2 + 1‖ / (l ^ 2 + 1) with hu
  have hu0 : u ≠ 0 := fun h ↦ by
    simpa [upperHalfPlaneBlaschkeFactor_def, ← hu, h] using
      norm_upperHalfPlaneBlaschkeFactor_ofReal hl 0
  have hl' : upperHalfPlaneSet ∈ 𝓝 l := isOpen_upperHalfPlaneSet.mem_nhds hl
  set φ : ℂ → ℂ := fun w ↦ u⁻¹ * (w - conj l) * dslope θ l w
  have hφ : DifferentiableOn ℂ φ upperHalfPlaneSet :=
    DifferentiableOn.mul (by fun_prop) ((differentiableOn_dslope hl').2 hd)
  have heq : EqOn θ (fun w ↦ upperHalfPlaneBlaschkeFactor l w * φ w) upperHalfPlaneSet := by
    intro w hw
    have h1 : w - conj l ≠ 0 := sub_conj_ne_zero_of_im_nonneg (le_of_lt hw) hl
    have h2 : (w - l) * dslope θ l w = θ w := by
      simpa [h0] using sub_smul_dslope θ l w
    dsimp only [φ]
    rw [upperHalfPlaneBlaschkeFactor_def, ← hu, ← h2]
    field_simp
  -- off `l` the bound is the Schwarz lemma, and it extends to `l` by continuity
  have hne (w : ℂ) (hw : w ∈ upperHalfPlaneSet) (hwl : w ≠ l) : ‖φ w‖ ≤ 1 := by
    have hw' : 0 < w.im := hw
    have hb0 : 0 < ‖upperHalfPlaneBlaschkeFactor l w‖ := norm_pos_iff.2 fun h ↦ hwl <|
      (upperHalfPlaneBlaschkeFactor_eq_zero_iff hl
        (sub_ne_zero.1 (sub_conj_ne_zero_of_im_nonneg hw'.le hl))).1 h
    have h := norm_le_norm_upperHalfPlaneBlaschkeFactor hd hb hl h0 hw'
    rw [heq hw, norm_mul] at h
    exact le_of_mul_le_mul_left (by simpa using h) hb0
  refine ⟨φ, hφ, fun w hw ↦ ?_, heq⟩
  rcases eq_or_ne w l with rfl | hwl
  · refine le_of_tendsto (((hφ.continuousOn.continuousAt hl').norm.tendsto).mono_left
      (nhdsWithin_le_nhds (s := {w}ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hl'] with v hv hv'
      using hne v hv' hv
  · exact hne w hw hwl

/-! ### Finite products -/

variable {ι : Type*} {a : ι → ℂ}

/-- The order at `z` of `b_l φ` is the order of `φ`, plus `1` if `z = l`. -/
private theorem analyticOrderAt_of_eqOn_upperHalfPlaneBlaschkeFactor_mul {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) (hl : 0 < l.im)
    (h : EqOn θ (fun w ↦ upperHalfPlaneBlaschkeFactor l w * φ w) upperHalfPlaneSet)
    (hz : 0 < z.im) :
    analyticOrderAt θ z = (if l = z then 1 else 0) + analyticOrderAt φ z := by
  have hzU : upperHalfPlaneSet ∈ 𝓝 z := isOpen_upperHalfPlaneSet.mem_nhds hz
  have hzl : z ≠ conj l := sub_ne_zero.1 (sub_conj_ne_zero_of_im_nonneg hz.le hl)
  have hb : AnalyticAt ℂ (upperHalfPlaneBlaschkeFactor l) z :=
    DifferentiableOn.analyticAt (s := {conj l}ᶜ)
      (fun w hw ↦ (differentiableAt_upperHalfPlaneBlaschkeFactor hw).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hzl)
  rw [analyticOrderAt_congr (h.eventuallyEq_of_mem hzU),
    ← analyticOrderAt_upperHalfPlaneBlaschkeFactor hl hzl]
  exact analyticOrderAt_mul hb (hφ.analyticAt hzU)

/-- A finite Blaschke product formed with zeros of `θ`, repeated at most according to multiplicity,
divides `θ` with a quotient that is still bounded by `1`. -/
private theorem exists_eqOn_prod_mul (s : Finset ι) (ha : ∀ i, 0 < (a i).im) (θ : ℂ → ℂ)
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (hord : ∀ z : ℂ, 0 < z.im → {i | i ∈ s ∧ a i = z}.encard ≤ analyticOrderAt θ z) :
    ∃ φ : ℂ → ℂ, (∀ w ∈ upperHalfPlaneSet, ‖φ w‖ ≤ 1) ∧
      EqOn θ (fun w ↦ (∏ i ∈ s, upperHalfPlaneBlaschkeFactor (a i) w) * φ w)
        upperHalfPlaneSet := by
  classical
  induction s using Finset.induction_on generalizing θ with
  | empty => exact ⟨θ, hb, fun w _ ↦ by simp⟩
  | insert j s hj ih =>
    have hdiv := hord (a j) (ha j)
    have h0 : θ (a j) = 0 := by
      refine apply_eq_zero_of_analyticOrderAt_ne_zero fun h ↦ ?_
      rw [h, nonpos_iff_eq_zero, encard_eq_zero] at hdiv
      exact (hdiv ▸ (⟨Finset.mem_insert_self j s, rfl⟩ :
        j ∈ {i | i ∈ insert j s ∧ a i = a j}) : j ∈ (∅ : Set ι))
    obtain ⟨θ', hd', hb', h'⟩ := exists_eqOn_upperHalfPlaneBlaschkeFactor_mul hd hb (ha j) h0
    obtain ⟨φ, hφ, hφ'⟩ := ih θ' hd' hb' fun z hz ↦ by
      have h1 := analyticOrderAt_of_eqOn_upperHalfPlaneBlaschkeFactor_mul hd' (ha j) h' hz
      have h2 := hord z hz
      rw [h1] at h2
      split_ifs at h2 with hjz
      · have h3 : {i | i ∈ insert j s ∧ a i = z} = insert j {i | i ∈ s ∧ a i = z} := by
          ext i
          simp only [Finset.mem_insert, mem_ofPred_eq, mem_insert_iff]
          constructor
          · rintro ⟨rfl | hi, hi'⟩
            exacts [.inl rfl, .inr ⟨hi, hi'⟩]
          · rintro (rfl | hi)
            exacts [⟨.inl rfl, hjz⟩, ⟨.inr hi.1, hi.2⟩]
        rw [h3, encard_insert_of_notMem (fun h : j ∈ s ∧ a j = z ↦ hj h.1), add_comm] at h2
        exact (ENat.add_le_add_iff_left ENat.one_ne_top).1 h2
      · rw [zero_add] at h2
        refine le_trans (encard_le_encard ?_) h2
        rintro i ⟨hi, hi'⟩
        exact ⟨Finset.mem_insert_of_mem hi, hi'⟩
    refine ⟨φ, hφ, fun w hw ↦ ?_⟩
    rw [h' hw]
    dsimp only
    rw [hφ' hw, Finset.prod_insert hj, mul_assoc]

/-- **A function is bounded by the finite Blaschke products of its zeros**: if `θ` is holomorphic on
`ℂ₊` with `|θ| ≤ 1` and the zeros `aᵢ` are repeated at most according to multiplicity, then
`|θ(z)| ≤ ∏_{i ∈ s} |b_{aᵢ}(z)|`. -/
theorem norm_le_prod_norm_upperHalfPlaneBlaschkeFactor
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (ha : ∀ i, 0 < (a i).im) (hord : ∀ z : ℂ, 0 < z.im → {i | a i = z}.encard ≤ analyticOrderAt θ z)
    (s : Finset ι) (hz : 0 < z.im) :
    ‖θ z‖ ≤ ∏ i ∈ s, ‖upperHalfPlaneBlaschkeFactor (a i) z‖ := by
  obtain ⟨φ, hφ, h⟩ := exists_eqOn_prod_mul s ha θ hd hb fun w hw ↦ by
    refine le_trans (encard_le_encard ?_) (hord w hw)
    rintro i ⟨-, hi⟩
    exact hi
  rw [h hz, norm_mul, norm_prod]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hφ z hz)

/-! ### The Blaschke condition -/

/-- A holomorphic function on the upper half-plane that is not identically zero vanishes to finite
order at each point. -/
theorem analyticOrderAt_ne_top_of_differentiableOn_upperHalfPlaneSet
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (h0 : ∃ w : ℂ, 0 < w.im ∧ θ w ≠ 0)
    (hz : 0 < z.im) : analyticOrderAt θ z ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ θ upperHalfPlaneSet := hd.analyticOnNhd isOpen_upperHalfPlaneSet
  obtain ⟨w, hw, hw0⟩ := h0
  refine ha.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
    (x := w) hw hz ?_
  rw [(ha w hw).analyticOrderAt_eq_zero.2 hw0]
  exact ENat.zero_ne_top

/-- For fixed `z` in `ℂ₊`, `Im l / (1 + |l|²)` is at most a multiple of `1 - |b_l(z)|`. -/
private theorem im_div_le_mul_one_sub_norm (hz : 0 < z.im) (hl : 0 < l.im) :
    l.im / (1 + ‖l‖ ^ 2) ≤
      (1 + ‖z‖) ^ 2 / z.im * (1 - ‖upperHalfPlaneBlaschkeFactor l z‖) := by
  set t := ‖upperHalfPlaneBlaschkeFactor l z‖
  have ht0 : 0 ≤ t := norm_nonneg _
  have hd : 0 < ‖z - conj l‖ := norm_pos_iff.2 (sub_conj_ne_zero_of_im_nonneg hz.le hl)
  have ht2 : 1 - t ^ 2 = 4 * z.im * l.im / ‖z - conj l‖ ^ 2 := by
    have h : ‖z - conj l‖ ^ 2 - ‖z - l‖ ^ 2 = 4 * z.im * l.im := by
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, conj_re, conj_im]
      ring
    simp only [t]
    rw [norm_upperHalfPlaneBlaschkeFactor hl, div_pow, ← h]
    field_simp
  have hq : 0 < 4 * z.im * l.im / ‖z - conj l‖ ^ 2 := by positivity
  have ht1 : t ≤ 1 := by nlinarith
  have h1 : 2 * z.im * l.im / ‖z - conj l‖ ^ 2 ≤ 1 - t := by
    have : 2 * z.im * l.im / ‖z - conj l‖ ^ 2 = 4 * z.im * l.im / ‖z - conj l‖ ^ 2 / 2 := by ring
    rw [this, ← ht2]
    nlinarith [ht1]
  have h2 : ‖z - conj l‖ ^ 2 ≤ 2 * (1 + ‖z‖) ^ 2 * (1 + ‖l‖ ^ 2) := by
    have h3 : ‖z - conj l‖ ≤ ‖z‖ + ‖l‖ := (norm_sub_le _ _).trans_eq (by simp)
    have h4 : ‖z - conj l‖ ^ 2 ≤ (‖z‖ + ‖l‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖z‖ - ‖l‖), norm_nonneg z, norm_nonneg l,
      mul_nonneg (norm_nonneg z) (sq_nonneg ‖l‖), mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖l‖)]
  calc l.im / (1 + ‖l‖ ^ 2)
      = (1 + ‖z‖) ^ 2 / z.im *
          (2 * z.im * l.im / (2 * (1 + ‖z‖) ^ 2 * (1 + ‖l‖ ^ 2))) := by
        have : 0 < 1 + ‖z‖ := by positivity
        field_simp
    _ ≤ (1 + ‖z‖) ^ 2 / z.im * (2 * z.im * l.im / ‖z - conj l‖ ^ 2) := by gcongr
    _ ≤ _ := by gcongr

/-- **The Blaschke condition.** Let `θ` be holomorphic on the upper half-plane with `|θ| ≤ 1`, and
not identically zero. A family `(aᵢ)` of zeros of `θ` in `ℂ₊`, repeated at most according to
multiplicity, satisfies `∑ Im aᵢ / (1 + |aᵢ|²) < ∞`. -/
theorem summable_im_div_of_encard_le_analyticOrderAt
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (h0 : ∃ w : ℂ, 0 < w.im ∧ θ w ≠ 0) (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → {i | a i = z}.encard ≤ analyticOrderAt θ z) :
    Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2) := by
  obtain ⟨w, hw, hw0⟩ := h0
  refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (ha i).le (by positivity))
    (fun i ↦ im_div_le_mul_one_sub_norm hw (ha i)) (Summable.mul_left _ ?_)
  refine summable_of_sum_le (c := -Real.log ‖θ w‖)
    (fun i ↦ sub_nonneg.2 (norm_upperHalfPlaneBlaschkeFactor_lt_one (ha i) hw).le) fun s ↦ ?_
  have h := norm_le_prod_norm_upperHalfPlaneBlaschkeFactor hd hb ha hord s hw
  have h1 : ∏ i ∈ s, ‖upperHalfPlaneBlaschkeFactor (a i) w‖ ≤
      Real.exp (-∑ i ∈ s, (1 - ‖upperHalfPlaneBlaschkeFactor (a i) w‖)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    linarith [Real.add_one_le_exp (-(1 - ‖upperHalfPlaneBlaschkeFactor (a i) w‖))]
  have h2 := Real.log_le_log (norm_pos_iff.2 hw0) (h.trans h1)
  rw [Real.log_exp] at h2
  linarith

/-! ### The full product -/

/-- **Division by a Blaschke product.** Let `θ` be holomorphic on the upper half-plane with
`|θ| ≤ 1`, and not identically zero, and let `(aᵢ)` be a family of zeros of `θ` in `ℂ₊`, repeated at
most according to multiplicity, with Blaschke product `B`. Then `θ = B φ` on `ℂ₊` with `φ`
holomorphic and `|φ| ≤ 1`; and `φ(z) ≠ 0` at each `z` that is `aᵢ` for exactly `ord_z θ` indices. -/
theorem exists_eqOn_upperHalfPlaneBlaschkeProduct_mul
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (h0 : ∃ w : ℂ, 0 < w.im ∧ θ w ≠ 0) (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → {i | a i = z}.encard ≤ analyticOrderAt θ z) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet ∧ (∀ w ∈ upperHalfPlaneSet, ‖φ w‖ ≤ 1) ∧
      EqOn θ (fun w ↦ upperHalfPlaneBlaschkeProduct a w * φ w) upperHalfPlaneSet ∧
      ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard → φ z ≠ 0 := by
  set B := upperHalfPlaneBlaschkeProduct a
  have hs := summable_im_div_of_encard_le_analyticOrderAt hd hb h0 ha hord
  have hmem {z : ℂ} (hz : 0 < z.im) : z ∉ closure (range fun i ↦ conj (a i)) :=
    notMem_closure_range_conj_of_im_nonneg (fun i ↦ (ha i).le) hz
  have hBa {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ B z :=
    (differentiableOn_upperHalfPlaneBlaschkeProduct ha hs).analyticAt
      (isClosed_closure.isOpen_compl.mem_nhds (hmem hz))
  have hBo {z : ℂ} (hz : 0 < z.im) : analyticOrderAt B z = {i | a i = z}.encard :=
    analyticOrderAt_upperHalfPlaneBlaschkeProduct ha hs (hmem hz)
  have hBt {z : ℂ} (hz : 0 < z.im) : analyticOrderAt B z ≠ ⊤ :=
    ne_top_of_le_ne_top (analyticOrderAt_ne_top_of_differentiableOn_upperHalfPlaneSet hd h0 hz)
      ((hBo hz).trans_le (hord z hz))
  obtain ⟨φ, hφ, heq, hφ0⟩ :=
    (hd.analyticOnNhd isOpen_upperHalfPlaneSet).exists_eventuallyEq_smul_of_analyticOrderAt_le
      (g := B) (fun _ hz ↦ hBa hz) (fun _ hz ↦ hBt hz) fun z hz ↦ (hBo hz).trans_le (hord z hz)
  refine ⟨φ, fun z hz ↦ (hφ z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_,
    fun z hz ↦ (heq z hz).eq_of_nhds, fun z hz h ↦ (hφ0 z hz).2 (h.trans (hBo hz).symm)⟩
  -- the bound holds off the zeros of `B`, by passing to the limit in the finite products
  have hle (w : ℂ) (hw : 0 < w.im) : ‖θ w‖ ≤ ‖B w‖ :=
    ge_of_tendsto (hasProd_upperHalfPlaneBlaschkeProduct ha hs (hmem hw)).norm
      (.of_forall fun s ↦
        (norm_le_prod_norm_upperHalfPlaneBlaschkeFactor hd hb ha hord s hw).trans
          (norm_prod _ _).ge)
  have hB0 : ∀ᶠ w in 𝓝[≠] z, B w ≠ 0 :=
    (hBa hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h ↦
      hBt hz (analyticOrderAt_eq_top.2 h)
  refine le_of_tendsto ((hφ z hz).continuousAt.norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
  filter_upwards [hB0, mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)]
    with w hw0 hw
  have h := hle w hw
  rw [(heq w hw).eq_of_nhds, smul_eq_mul, norm_mul] at h
  exact le_of_mul_le_mul_left (by simpa using h) (norm_pos_iff.2 hw0)

end TauCeti
