/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Analytic.Division
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem

/-!
# Dividing a bounded holomorphic function by the Blaschke product of its zeros

Let `θ` be holomorphic on the upper half-plane `ℂ₊`, with values in a complete complex normed space
such as `ℂ`. Suppose that `|θ| ≤ 1`, where `|·|` is the norm, and that `θ` is not identically zero.
Let `(aᵢ)` be a family of zeros of `θ` in `ℂ₊`, repeated at most according to multiplicity: each `z`
in `ℂ₊` is `aᵢ` for at most `ord_z θ` indices `i`. Then the `aᵢ` satisfy the **Blaschke condition**
`∑ Im aᵢ / (1 + |aᵢ|²) < ∞`
(`DifferentiableOn.summable_im_div_of_encard_le_analyticOrderAt`), and `θ = B φ` on `ℂ₊` with `B`
their Blaschke product and `φ` holomorphic, `|φ| ≤ 1`
(`DifferentiableOn.exists_eqOn_upperHalfPlaneBlaschkeProduct_smul`). If the family lists all zeros
of `θ` in `ℂ₊` with their multiplicities, then `φ` has no zeros.

The Schwarz lemma on `ℂ₊`, `|θ| ≤ |b_l|` for `θ(l) = 0` and the Blaschke factor `b_l`
(`DifferentiableOn.norm_le_norm_upperHalfPlaneBlaschkeFactor`), shows that dividing by one factor
keeps the bound `1`. So `|θ| ≤ ∏ |b_{aᵢ}|` for finite products
(`DifferentiableOn.norm_le_prod_norm_upperHalfPlaneBlaschkeFactor`), and at a point where `θ` does
not vanish this bounds the finite sums of `1 - |b_{aᵢ}|`, which are comparable to the sums of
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {θ : ℂ → E} {l z : ℂ}

/-! ### One factor -/

/-- **The Schwarz lemma on the upper half-plane**: a holomorphic `θ` with `|θ| ≤ 1` and
`θ(l) = 0` is bounded by the Blaschke factor with zero `l`. -/
theorem _root_.DifferentiableOn.norm_le_norm_upperHalfPlaneBlaschkeFactor
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (hl : 0 < l.im) (h0 : θ l = 0) (hz : 0 < z.im) :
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

variable [CompleteSpace E]

/-- **Division by a Blaschke factor**: a holomorphic `θ` with `|θ| ≤ 1` and `θ(l) = 0` is
`b_l φ` on the upper half-plane, with `φ` holomorphic and `|φ| ≤ 1`. -/
theorem _root_.DifferentiableOn.exists_eqOn_upperHalfPlaneBlaschkeFactor_smul
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (hl : 0 < l.im) (h0 : θ l = 0) :
    ∃ φ : ℂ → E, DifferentiableOn ℂ φ upperHalfPlaneSet ∧ (∀ w ∈ upperHalfPlaneSet, ‖φ w‖ ≤ 1) ∧
      EqOn θ (fun w ↦ upperHalfPlaneBlaschkeFactor l w • φ w) upperHalfPlaneSet := by
  have hba (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
      AnalyticAt ℂ (upperHalfPlaneBlaschkeFactor l) z :=
    analyticAt_upperHalfPlaneBlaschkeFactor
      (sub_ne_zero.1 (sub_conj_ne_zero_of_im_nonneg (le_of_lt hz) hl))
  have hbt (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
      analyticOrderAt (upperHalfPlaneBlaschkeFactor l) z ≠ ⊤ := by
    rw [analyticOrderAt_upperHalfPlaneBlaschkeFactor hl
      (sub_ne_zero.1 (sub_conj_ne_zero_of_im_nonneg (le_of_lt hz) hl))]
    split_ifs
    exacts [ENat.one_ne_top, ENat.zero_ne_top]
  obtain ⟨φ, hφ, hφ1, h, -⟩ := (hd.analyticOnNhd isOpen_upperHalfPlaneSet
    ).exists_eqOn_smul_of_norm_le hba isOpen_upperHalfPlaneSet hbt
      fun z hz ↦ hd.norm_le_norm_upperHalfPlaneBlaschkeFactor hb hl h0 hz
  exact ⟨φ, hφ.differentiableOn, hφ1, h⟩

/-! ### Finite products -/

variable {ι : Type*} {a : ι → ℂ}

/-- The order at `z` of `b_l φ` is the order of `φ`, plus `1` if `z = l`. -/
private theorem analyticOrderAt_of_eqOn_upperHalfPlaneBlaschkeFactor_smul {φ : ℂ → E}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) (hl : 0 < l.im)
    (h : EqOn θ (fun w ↦ upperHalfPlaneBlaschkeFactor l w • φ w) upperHalfPlaneSet)
    (hz : 0 < z.im) :
    analyticOrderAt θ z = (if l = z then 1 else 0) + analyticOrderAt φ z := by
  have hzU : upperHalfPlaneSet ∈ 𝓝 z := isOpen_upperHalfPlaneSet.mem_nhds hz
  have hzl : z ≠ conj l := sub_ne_zero.1 (sub_conj_ne_zero_of_im_nonneg hz.le hl)
  rw [analyticOrderAt_congr (h.eventuallyEq_of_mem hzU),
    ← analyticOrderAt_upperHalfPlaneBlaschkeFactor hl hzl]
  exact analyticOrderAt_smul (analyticAt_upperHalfPlaneBlaschkeFactor hzl) (hφ.analyticAt hzU)

/-- A finite Blaschke product formed with zeros of `θ`, repeated at most according to multiplicity,
divides `θ` with a quotient that is still bounded by `1`. -/
private theorem exists_eqOn_prod_smul (s : Finset ι) (ha : ∀ i ∈ s, 0 < (a i).im) (θ : ℂ → E)
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (hord : ∀ z : ℂ, 0 < z.im → (↑s ∩ {i | a i = z}).encard ≤ analyticOrderAt θ z) :
    ∃ φ : ℂ → E, (∀ w ∈ upperHalfPlaneSet, ‖φ w‖ ≤ 1) ∧
      EqOn θ (fun w ↦ (∏ i ∈ s, upperHalfPlaneBlaschkeFactor (a i) w) • φ w)
        upperHalfPlaneSet := by
  classical
  induction s using Finset.induction_on generalizing θ with
  | empty => exact ⟨θ, hb, fun w _ ↦ by simp⟩
  | insert j s hj ih =>
    have haj := ha j (Finset.mem_insert_self j s)
    have h0 : θ (a j) = 0 := by
      refine apply_eq_zero_of_analyticOrderAt_ne_zero fun h ↦ ?_
      have hdiv := hord (a j) haj
      rw [h, nonpos_iff_eq_zero, encard_eq_zero] at hdiv
      exact notMem_empty j (hdiv ▸ ⟨Finset.mem_coe.2 (Finset.mem_insert_self j s), rfl⟩)
    obtain ⟨θ', hd', hb', h'⟩ := hd.exists_eqOn_upperHalfPlaneBlaschkeFactor_smul hb haj h0
    obtain ⟨φ, hφ, hφ'⟩ := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)) θ' hd' hb'
      fun z hz ↦ by
        have h2 := hord z hz
        rw [analyticOrderAt_of_eqOn_upperHalfPlaneBlaschkeFactor_smul hd' haj h' hz,
          Finset.coe_insert] at h2
        split_ifs at h2 with hjz
        · rw [insert_inter_of_mem (mem_ofPred (p := fun i ↦ a i = z) |>.2 hjz),
            encard_insert_of_notMem fun h ↦ hj (Finset.mem_coe.1 (mem_of_mem_inter_left h)),
            add_comm] at h2
          exact (ENat.add_le_add_iff_left ENat.one_ne_top).1 h2
        · rwa [insert_inter_of_notMem (mem_ofPred (p := fun i ↦ a i = z) |>.not.2 hjz),
            zero_add] at h2
    refine ⟨φ, hφ, fun w hw ↦ ?_⟩
    rw [h' hw]
    dsimp only
    rw [hφ' hw, Finset.prod_insert hj, mul_smul]

/-- **A function is bounded by the finite Blaschke products of its zeros**: if `θ` is holomorphic on
`ℂ₊` with `|θ| ≤ 1` and the zeros `aᵢ`, `i ∈ s`, are repeated at most according to multiplicity,
then `|θ(z)| ≤ ∏_{i ∈ s} |b_{aᵢ}(z)|`. -/
theorem _root_.DifferentiableOn.norm_le_prod_norm_upperHalfPlaneBlaschkeFactor
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (s : Finset ι) (ha : ∀ i ∈ s, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → (↑s ∩ {i | a i = z}).encard ≤ analyticOrderAt θ z)
    (hz : 0 < z.im) :
    ‖θ z‖ ≤ ∏ i ∈ s, ‖upperHalfPlaneBlaschkeFactor (a i) z‖ := by
  obtain ⟨φ, hφ, h⟩ := exists_eqOn_prod_smul s ha θ hd hb hord
  rw [h hz, norm_smul, norm_prod]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hφ z hz)

/-! ### The Blaschke condition -/

/-- **The Blaschke condition.** Let `θ` be holomorphic on the upper half-plane with `|θ| ≤ 1`, and
not identically zero. A family `(aᵢ)` of zeros of `θ` in `ℂ₊`, repeated at most according to
multiplicity, satisfies `∑ Im aᵢ / (1 + |aᵢ|²) < ∞`. -/
theorem _root_.DifferentiableOn.summable_im_div_of_encard_le_analyticOrderAt
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (h0 : ∃ w : ℂ, 0 < w.im ∧ θ w ≠ 0) (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → {i | a i = z}.encard ≤ analyticOrderAt θ z) :
    Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2) := by
  obtain ⟨w, hw, hw0⟩ := h0
  refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (ha i).le (by positivity))
    (fun i ↦ im_div_le_mul_one_sub_norm_upperHalfPlaneBlaschkeFactor hw (ha i))
    (Summable.mul_left _ ?_)
  refine summable_of_sum_le (c := -Real.log ‖θ w‖)
    (fun i ↦ sub_nonneg.2 (norm_upperHalfPlaneBlaschkeFactor_lt_one (ha i) hw).le) fun s ↦ ?_
  have h := hd.norm_le_prod_norm_upperHalfPlaneBlaschkeFactor hb s (fun i _ ↦ ha i)
    (fun z hz ↦ (encard_le_encard inter_subset_right).trans (hord z hz)) hw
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
theorem _root_.DifferentiableOn.exists_eqOn_upperHalfPlaneBlaschkeProduct_smul
    (hd : DifferentiableOn ℂ θ upperHalfPlaneSet) (hb : ∀ w ∈ upperHalfPlaneSet, ‖θ w‖ ≤ 1)
    (h0 : ∃ w : ℂ, 0 < w.im ∧ θ w ≠ 0) (ha : ∀ i, 0 < (a i).im)
    (hord : ∀ z : ℂ, 0 < z.im → {i | a i = z}.encard ≤ analyticOrderAt θ z) :
    ∃ φ : ℂ → E, DifferentiableOn ℂ φ upperHalfPlaneSet ∧ (∀ w ∈ upperHalfPlaneSet, ‖φ w‖ ≤ 1) ∧
      EqOn θ (fun w ↦ upperHalfPlaneBlaschkeProduct a w • φ w) upperHalfPlaneSet ∧
      ∀ z : ℂ, 0 < z.im → analyticOrderAt θ z = {i | a i = z}.encard → φ z ≠ 0 := by
  set B := upperHalfPlaneBlaschkeProduct a
  have hs := hd.summable_im_div_of_encard_le_analyticOrderAt hb h0 ha hord
  have hmem {z : ℂ} (hz : 0 < z.im) : z ∉ closure (range fun i ↦ conj (a i)) :=
    notMem_closure_range_conj_of_im_nonneg (fun i ↦ (ha i).le) hz
  have hBo {z : ℂ} (hz : 0 < z.im) : analyticOrderAt B z = {i | a i = z}.encard :=
    analyticOrderAt_upperHalfPlaneBlaschkeProduct ha hs (hmem hz)
  obtain ⟨φ, hφ, hφ1, heq, hφ0⟩ :=
    (hd.analyticOnNhd isOpen_upperHalfPlaneSet).exists_eqOn_smul_of_norm_le (g := B)
      (fun z hz ↦ (differentiableOn_upperHalfPlaneBlaschkeProduct ha hs).analyticAt
        (isClosed_closure.isOpen_compl.mem_nhds (hmem hz))) isOpen_upperHalfPlaneSet
      (fun z hz ↦ ne_top_of_le_ne_top (hd.analyticOrderAt_ne_top_of_upperHalfPlaneSet h0 hz)
        ((hBo hz).trans_le (hord z hz)))
      -- the bound `|θ| ≤ |B|` is the limit of the bounds by finite products
      fun w hw ↦ ge_of_tendsto (hasProd_upperHalfPlaneBlaschkeProduct ha hs (hmem hw)).norm
        (.of_forall fun s ↦ (hd.norm_le_prod_norm_upperHalfPlaneBlaschkeFactor hb s
          (fun i _ ↦ ha i) (fun z hz ↦ (encard_le_encard inter_subset_right).trans (hord z hz))
            hw).trans (norm_prod _ _).ge)
  exact ⟨φ, hφ.differentiableOn, hφ1, heq, fun z hz h ↦ (hφ0 z hz).2 (h.trans (hBo hz).symm)⟩

end TauCeti
