/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
public import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.ThricePuncturedSphere.Exchange
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.Topology.Separation.Basic
import TauCeti.Topology.Separation.Hausdorff

/-!
# The end charts of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`. In real coordinates its ends are charted by
`realChart (z ↦ c i + a i φ₀(z))` for the input end `i` and by the positive end chart `φ'_∞` of the
output end. This file records how these charts sit relative to the centers and to the truncation
`Σ_T` (`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`).

Both kinds of chart are the positive end chart `φ'_q` of a puncture `q` of the pair of pants,
followed by an affine map `A(w) = c + a w` of the domain: `q = 0` with `A(w) = c i + a i w` for the
input end `i` (`TauCeti.Floer.realChart_add_mul_positiveEndChart_zero`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine`), and `q = ∞` with `A = id` for the
output end. Far enough out, the end read through `A` avoids any given finite set of points
(`TauCeti.Floer.exists_forall_realChart_add_mul_positiveEndChart_notMem`), such as the centers of
the other ends and the bubbling points of a limit of Floer solutions.

## Main results

In the namespace `TauCeti.Floer`:

* `movingEndsDomain c` is the plane minus the centers, in real coordinates; it is open
  (`isOpen_movingEndsDomain`), and so are the pairs of a parameter and a point off centers which
  move continuously with the parameter (`isOpen_setOf_mem_movingEndsDomain`). With input ends at
  `0` and `1` it is the pair of pants (`movingEndsDomain_zero_one`). With one input end at `0` it
  is the capped plane `ℂ ∖ {0}`, which contains the pair of pants
  (`thricePuncturedSphereReal_subset_movingEndsDomain_zero`) and the puncture `1`
  (`equivRealProdCLM_endCenter_one_mem_movingEndsDomain_zero`), and is the pair of pants up to a
  null set (`movingEndsDomain_zero_ae_eq_thricePuncturedSphereReal`).
* `movingEndCoord` and `movingEndChart` give the longitudinal coordinate and chart for each
  input end (`some i`) and the output end (`none`). The coordinate recovers the height of a
  chart point, and `exists_movingEndChart_eq` recovers a point of positive height in its chart.
  On the pair of pants the charts are the positive end charts (`movingEndChart_zero_one`).
* `movingEndCenter` gives the center of each end: `c i` for the input end `i` and `0` for the
  output end.
* `movingEndCoord_some_eq_fst_positiveEndCoord` reads the coordinate of an input end through the
  positive end coordinate of the end `0` of the pair of pants, and
  `realChart_sub_div_movingEndChart_some` reads the chart of an input end through
  `w ↦ (w - c i) / a i` as the positive end chart of the end `0`.
* `measurable_movingEndCoord`: the coordinate of every end is measurable.
* `contDiff_movingEndChart`, `isComplexLinearMap_fderiv_movingEndChart` and
  `movingEndChart_add_one`: the end charts are smooth, holomorphic and `1`-periodic in `t`;
  `det_fderiv_movingEndChart_nonneg` and, for nonzero scales, `det_fderiv_movingEndChart_pos` say
  that they preserve the orientation,
  `injOn_movingEndChart` makes them injective on every band `P × [0, 1)`, and
  `exists_mem_Ico_movingEndChart_eq` recovers a point of positive height in such a band.
* `movingEndCutoff c a e s₀ s₁` is the cutoff `ψ((s_e - s₀) / (s₁ - s₀))` of the end `e` along the
  neck `[s₀, s₁]`, for the smooth transition function `ψ`: smooth on the sphere for `s₀ > 0`, `0`
  below the neck, `1` beyond it, and locally constant off the image of the neck. Near `0`, where
  the coordinate of the output end is not continuous, it vanishes
  (`movingEndCutoff_eventuallyEq_zero_or_ne_zero`).
* `integrableOn_sobolevDensity_covectorPullback_movingEndChart`: read in an end chart, the energy
  density of a covector field with compact support in the plane minus the centers is integrable
  on every half-cylinder.
* `movingEndCoord_some_le_iff` characterizes an input height bound by distance from the center.
  `movingEndCoord_some_eq_zero` gives the height at the center or at zero scale.
* `movingEndCoord_le_one_of_ne` separates the ends beyond height one, and
  `movingEndCoord_movingEndChart_le_of_ne` reads this in the end charts.
  `mem_preimage_puncturedSphereTruncation_iff` bounds the height on every end to describe `Σ_T`.
* `subset_preimage_puncturedSphereTruncation_union`: the sphere is covered by `Σ_T` and the images
  of the bands `(T, ∞) × [0, 1)` of its ends.
* `exists_forall_realChart_add_mul_positiveEndChart_notMem`: an end read through an affine map
  avoids a finite set of points beyond some height.
* `exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff`: an end read through an affine map
  lies in the plane minus the centres and a finite set beyond some height.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Set Function Filter Real MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology
open TauCeti.Complex (realChart realChart_apply realChart_sub_div_realChart_add_mul
  equivRealProdCLM_symm_realChart contDiff_realChart)

namespace TauCeti.Floer

variable {ι : Type*} {c a : ι → ℂ}

/-! ### The domain of a sphere with moving input ends -/

/-- The sphere with moving input ends minus its output puncture, in real coordinates: the plane
minus the centers `c i` of its input ends. -/
abbrev movingEndsDomain (c : ι → ℂ) : Set (ℝ × ℝ) :=
  {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}

/-- A point lies in the domain of a sphere with moving input ends exactly when it is none of the
centers. -/
@[simp]
theorem mem_movingEndsDomain {z : ℝ × ℝ} :
    z ∈ movingEndsDomain c ↔ ∀ i, Complex.equivRealProdCLM.symm z ≠ c i :=
  Iff.rfl

/-- The plane minus finitely many centers is open. -/
theorem isOpen_movingEndsDomain [Finite ι] (c : ι → ℂ) : IsOpen (movingEndsDomain c) :=
  isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous

/-- For centers `c p` which are continuous on an open set `O` of parameters, the pairs of a
parameter `p ∈ O` and a point off the centers `c p i` form an open set. -/
theorem isOpen_setOf_mem_movingEndsDomain [Finite ι] {P : Type*} [TopologicalSpace P] {O : Set P}
    {c : P → ι → ℂ} (hO : IsOpen O) (hc : ContinuousOn c O) :
    IsOpen {q : P × (ℝ × ℝ) | q.1 ∈ O ∧ q.2 ∈ movingEndsDomain (c q.1)} := by
  have hg : ContinuousOn (fun q : P × (ℝ × ℝ) ↦ (c q.1, Complex.equivRealProdCLM.symm q.2))
      (O ×ˢ univ) :=
    (hc.comp continuousOn_fst mapsTo_fst_prod).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd).continuousOn
  have h := hg.isOpen_inter_preimage (hO.prod isOpen_univ)
    (isOpen_forall_ne_fun continuous_snd continuous_fst)
  convert h using 1
  ext q
  simp

/-- The sphere with input ends centered at `0` and `1` is the pair of pants `ℂ ∖ {0, 1}`. -/
@[simp]
theorem movingEndsDomain_zero_one : movingEndsDomain ![0, 1] = thricePuncturedSphereReal := by
  ext z
  simp [mem_thricePuncturedSphereReal_iff]

/-- The pair of pants lies in the capped plane `ℂ ∖ {0}`. -/
theorem thricePuncturedSphereReal_subset_movingEndsDomain_zero :
    thricePuncturedSphereReal ⊆ movingEndsDomain fun _ : Unit ↦ 0 :=
  fun _ hz _ ↦ hz.1

/-- The puncture `1` of the pair of pants lies in the capped plane `ℂ ∖ {0}`. -/
theorem equivRealProdCLM_endCenter_one_mem_movingEndsDomain_zero :
    Complex.equivRealProdCLM Puncture.one.endCenter ∈ movingEndsDomain fun _ : Unit ↦ 0 := by
  simp

/-- Up to the null set `{1}`, the capped plane `ℂ ∖ {0}` is the pair of pants. -/
theorem movingEndsDomain_zero_ae_eq_thricePuncturedSphereReal :
    (movingEndsDomain fun _ : Unit ↦ 0) =ᵐ[volume] thricePuncturedSphereReal :=
  Filter.eventuallyEqSet_iff.2 <| ae_mem_thricePuncturedSphereReal.mono fun _ hz ↦
    iff_of_true (thricePuncturedSphereReal_subset_movingEndsDomain_zero hz) hz

/-! ### The ends of a sphere with moving input ends -/

/-- The longitudinal coordinate `s` of the end `e` of a sphere with moving input ends: on the
input end `i` the first coordinate of the chart `z ↦ c i + a i φ₀(z)`, on the output end (`none`)
the first positive end coordinate of the end at `∞` of the pair of pants. -/
noncomputable def movingEndCoord (c a : ι → ℂ) : Option ι → ℝ × ℝ → ℝ
  | none, z => (positiveEndCoord inf z).1
  | some i, z => (zero.endCoord ((Complex.equivRealProdCLM.symm z - c i) / a i)).re

/-- The longitudinal coordinate of the output end is the first positive end coordinate at `∞`. -/
@[simp]
theorem movingEndCoord_none (c a : ι → ℂ) (z : ℝ × ℝ) :
    movingEndCoord c a none z = (positiveEndCoord inf z).1 :=
  (rfl)

/-- The longitudinal coordinate of the input end `i` is the real part of the end coordinate at `0`
of `(w - c i) / a i`. -/
@[simp]
theorem movingEndCoord_some (c a : ι → ℂ) (i : ι) (z : ℝ × ℝ) :
    movingEndCoord c a (some i) z =
      (zero.endCoord ((Complex.equivRealProdCLM.symm z - c i) / a i)).re :=
  (rfl)

/-- The longitudinal coordinate of the input end `i` is the positive end coordinate of the end `0`
of the pair of pants read through `w ↦ (w - c i) / a i`. -/
theorem movingEndCoord_some_eq_fst_positiveEndCoord (c a : ι → ℂ) (i : ι) (z : ℝ × ℝ) :
    movingEndCoord c a (some i) z =
      (positiveEndCoord zero (realChart (fun w ↦ (w - c i) / a i) z)).1 := by
  rw [fst_positiveEndCoord, endSign_zero, one_mul, equivRealProdCLM_symm_realChart,
    movingEndCoord_some]

/-- The longitudinal coordinate of an end of a sphere with moving input ends is measurable. -/
@[fun_prop]
theorem measurable_movingEndCoord (c a : ι → ℂ) (e : Option ι) :
    Measurable (movingEndCoord c a e) := by
  cases e with
  | none =>
    rw [funext (movingEndCoord_none c a)]
    exact (measurable_positiveEndCoord inf).fst
  | some i =>
    rw [funext (movingEndCoord_some_eq_fst_positiveEndCoord c a i)]
    exact (measurable_positiveEndCoord zero).fst.comp
      (contDiff_realChart (n := 0) (by fun_prop)).continuous.measurable

/-- The chart of the end `e` of a sphere with moving input ends. -/
noncomputable def movingEndChart (c a : ι → ℂ) : Option ι → ℝ × ℝ → ℝ × ℝ
  | none => positiveEndChart inf
  | some i => realChart fun z ↦ c i + a i * zero.cylindricalEndLift z

/-- The chart of the output end is the positive end chart at `∞`. -/
@[simp]
theorem movingEndChart_none (c a : ι → ℂ) : movingEndChart c a none = positiveEndChart inf :=
  (rfl)

/-- The chart of the input end `i` is `realChart (z ↦ c i + a i φ₀(z))`. -/
@[simp]
theorem movingEndChart_some (c a : ι → ℂ) (i : ι) :
    movingEndChart c a (some i) = realChart fun z ↦ c i + a i * zero.cylindricalEndLift z :=
  (rfl)

/-- For input ends centered at `0` and `1`, of scales `1` and `-1`, the end charts are the positive
end charts of the pair of pants: `φ'_0` and `φ'_1` for the input ends and `φ'_∞` for the output
end. -/
theorem movingEndChart_zero_one (e : Option (Fin 2)) :
    movingEndChart ![0, 1] ![1, -1] e = positiveEndChart (e.elim inf ![zero, one]) := by
  rcases e with _ | i
  · simp
  · funext z
    fin_cases i
    · simp [realChart_apply, positiveEndChart_apply, endChart_apply]
    · simp [realChart_apply, positiveEndChart_apply, endChart_apply,
        ← one_sub_cylindricalEndLift_zero, ← sub_eq_add_neg, -cylindricalEndLift_zero,
        -cylindricalEndLift_one]

/-- The center of the end `e` of a sphere with moving input ends: the center `c i` of the input
end `i`, and `0` for the output end, the center of the positive end chart `φ'_∞`. -/
def movingEndCenter (c : ι → ℂ) : Option ι → ℂ
  | none => 0
  | some i => c i

/-- The output end is centered at `0`. -/
@[simp]
theorem movingEndCenter_none (c : ι → ℂ) : movingEndCenter c none = 0 :=
  (rfl)

/-- The input end `i` is centered at `c i`. -/
@[simp]
theorem movingEndCenter_some (c : ι → ℂ) (i : ι) : movingEndCenter c (some i) = c i :=
  (rfl)

/-- Read in the chart of the input end `i`, the point `(w - c i) / a i` is the point of the input
end chart of the pair of pants at `0`. -/
theorem realChart_sub_div_movingEndChart_some {i : ι} (ha : a i ≠ 0) (ζ : ℝ × ℝ) :
    realChart (fun w ↦ (w - c i) / a i) (movingEndChart c a (some i) ζ) =
      positiveEndChart zero ζ := by
  rw [movingEndChart_some, ← realChart_add_mul_positiveEndChart_zero]
  exact TauCeti.Complex.realChart_sub_div_realChart_add_mul ha _

/-- The chart of the input end `i` avoids the moved centre `c i + a i e_0` of the end. -/
theorem equivRealProdCLM_symm_movingEndChart_some_ne {i : ι} (hai : a i ≠ 0) (ζ : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) ≠ c i + a i * zero.endCenter :=
  equivRealProdCLM_symm_ne_add_mul_endCenter hai (by
    rw [realChart_sub_div_movingEndChart_some hai]
    exact equivRealProdCLM_symm_positiveEndChart_ne_endCenter zero ζ)

/-- Beyond the height `0` of the input end `i`, its chart stays within `|a i| / 2` of the center
`c i`. -/
theorem norm_equivRealProdCLM_symm_movingEndChart_some_sub_le {i : ι} {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) :
    ‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c i‖ ≤ ‖a i‖ / 2 := by
  have he : Real.exp (-(2 * π * ζ.1)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  rw [movingEndChart_some, equivRealProdCLM_symm_realChart, norm_add_mul_cylindricalEndLift_sub,
    Complex.equivRealProdCLM_symm_apply_re]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) he

/-- The longitudinal coordinate recovers the first coordinate of a point of the end chart. -/
theorem movingEndCoord_movingEndChart {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0) (ζ : ℝ × ℝ) :
    movingEndCoord c a e (movingEndChart c a e ζ) = ζ.1 := by
  cases e with
  | none => exact fst_positiveEndCoord_positiveEndChart inf ζ
  | some i =>
    simp only [movingEndCoord_some, movingEndChart_some, equivRealProdCLM_symm_realChart,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (ha i rfl), re_endCoord_cylindricalEndLift]
    simp [Complex.equivRealProdCLM_symm_apply]

/-- On the output end, the longitudinal coordinate of a point of the disc `‖w‖ ≤ 2 exp (2πr)`,
`r ≥ 0`, is at most `r`. -/
theorem movingEndCoord_none_le {r : ℝ} (hr : 0 ≤ r) {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * Real.exp (2 * π * r)) :
    movingEndCoord c a none z ≤ r := by
  simp only [movingEndCoord_none, fst_positiveEndCoord, endSign_inf, neg_one_mul]
  exact neg_re_endCoord_inf_le hr hz

/-- Near `0`, the longitudinal coordinate of the output end is at most `0`. -/
theorem eventually_movingEndCoord_none_nonpos {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z = 0) :
    ∀ᶠ y in 𝓝 z, movingEndCoord c a none y ≤ 0 := by
  have hnhds : {y : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm y‖ < 2} ∈ 𝓝 z :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hz])
  filter_upwards [hnhds] with y hy
  exact movingEndCoord_none_le le_rfl (by rw [mul_zero, Real.exp_zero, mul_one]; exact hy.le)

/-- A point beyond the height `0` of the output end is not `0`. -/
theorem equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none {z : ℝ × ℝ}
    (h : 0 < movingEndCoord c a none z) : Complex.equivRealProdCLM.symm z ≠ 0 := by
  rw [movingEndCoord_none] at h
  exact (mem_thricePuncturedSphereReal_iff.mp
    (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord h)).1

/-- Away from the center `c i`, the point read in the input end `i` is not the center of the end
at `0` of the pair of pants. -/
private theorem sub_div_ne_endCenter_zero {i : ι} (hai : a i ≠ 0) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c i) :
    (Complex.equivRealProdCLM.symm z - c i) / a i ≠ zero.endCenter := by
  rw [endCenter_zero]
  exact div_ne_zero (sub_ne_zero.2 hz) hai

/-- Away from its center, the longitudinal coordinate of the input end `i` is at most `r` exactly
off the open disc `‖w - c i‖ < ‖a i‖ exp (-2πr) / 2`. -/
theorem movingEndCoord_some_le_iff {i : ι} (hai : a i ≠ 0) {r : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c i) :
    movingEndCoord c a (some i) z ≤ r ↔
      ‖a i‖ * Real.exp (-(2 * π * r)) / 2 ≤ ‖Complex.equivRealProdCLM.symm z - c i‖ := by
  have hapos := norm_pos_iff.2 hai
  simp only [movingEndCoord_some]
  rw [re_endCoord_le_iff (by decide) (sub_div_ne_endCenter_zero hai hz), endCenter_zero, sub_zero,
    norm_div, le_div_iff₀ hapos]
  constructor <;> intro h <;> linarith

/-- The longitudinal coordinate of an input end vanishes at its center or when its scale is `0`. -/
theorem movingEndCoord_some_eq_zero {i : ι} {z : ℝ × ℝ}
    (h : a i = 0 ∨ Complex.equivRealProdCLM.symm z = c i) :
    movingEndCoord c a (some i) z = 0 := by
  have h0 : (zero.endCoord 0).re = 0 := by rw [← endCenter_zero, re_endCoord_endCenter]
  rcases h with hai | hzi
  · simp [movingEndCoord_some, hai, h0]
  · simp [movingEndCoord_some, hzi, h0]

/-- Beyond height `0` on the input end `i`, its scale is nonzero and the point avoids `c i`. -/
private theorem ne_zero_and_ne_of_pos_movingEndCoord_some {i : ι} {z : ℝ × ℝ}
    (h : 0 < movingEndCoord c a (some i) z) :
    a i ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ c i :=
  ⟨fun h0 ↦ by rw [movingEndCoord_some_eq_zero (.inl h0)] at h; linarith,
    fun h0 ↦ by rw [movingEndCoord_some_eq_zero (.inr h0)] at h; linarith⟩

/-- The longitudinal coordinate of an end is smooth away from the center of the end. -/
theorem contDiffAt_movingEndCoord {e : Option ι} {z : ℝ × ℝ}
    (hz : ∀ i, e = some i → a i ≠ 0 → Complex.equivRealProdCLM.symm z ≠ c i)
    (h₀ : e = none → Complex.equivRealProdCLM.symm z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (movingEndCoord c a e) z := by
  cases e with
  | none => exact contDiffAt_fst_positiveEndCoord inf (by rw [endCenter_inf]; exact h₀ rfl)
  | some i =>
    by_cases hai : a i = 0
    · have hconst : movingEndCoord c a (some i) = fun _ ↦ 0 :=
        funext fun _ ↦ movingEndCoord_some_eq_zero (.inl hai)
      rw [hconst]
      exact contDiffAt_const
    · have haff :
          ContDiffAt ℝ n (fun w : ℝ × ℝ ↦ (Complex.equivRealProdCLM.symm w - c i) / a i) z :=
        ((Complex.equivRealProdCLM.symm.contDiff.contDiffAt).sub contDiffAt_const).div_const _
      exact (contDiffAt_re_endCoord zero
        (sub_div_ne_endCenter_zero hai (hz i rfl hai))).comp z haff

/-- **The ends are disjoint beyond the height `1`.** A point beyond the height `1` of one end has
longitudinal coordinate at most `1` on every other end. -/
theorem movingEndCoord_le_one_of_ne
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) {z : ℝ × ℝ} {e e' : Option ι}
    (hee' : e ≠ e') (h : 1 < movingEndCoord c a e z) : movingEndCoord c a e' z ≤ 1 := by
  set w := Complex.equivRealProdCLM.symm z
  have hexp : Real.exp (-(2 * π * 1)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  -- An input coordinate is at most `1` off the disc of radius `‖a j‖ / 2` about the center.
  have hin (j : ι) (hj : ‖a j‖ / 2 ≤ ‖w - c j‖) : movingEndCoord c a (some j) z ≤ 1 := by
    by_cases haj : a j = 0
    · rw [movingEndCoord_some_eq_zero (.inl haj)]; exact zero_le_one
    by_cases hwj : w = c j
    · rw [movingEndCoord_some_eq_zero (.inr hwj)]; exact zero_le_one
    refine (movingEndCoord_some_le_iff haj hwj).2 (le_trans ?_ hj)
    have := norm_nonneg (a j)
    nlinarith
  cases e with
  | none =>
    -- Beyond the height `1` of the output end, `‖w‖ > 2 exp (2π)`.
    have hw0 : w ≠ 0 := equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none (by linarith)
    have hw := (lt_fst_positiveEndCoord_inf_iff hw0).1 h
    rw [mul_one] at hw
    obtain _ | j := e'
    · exact absurd rfl hee'
    refine hin j ?_
    linarith [hout j, norm_sub_norm_le w (c j)]
  | some i =>
    -- Beyond height `1` of input end `i`, `a i ≠ 0`, `w ≠ c i`, and `‖w - c i‖ < ‖a i‖ / 2`.
    obtain ⟨hai, hwi⟩ := ne_zero_and_ne_of_pos_movingEndCoord_some (zero_lt_one.trans h)
    have hapos := norm_pos_iff.2 hai
    have hi : ‖w - c i‖ < ‖a i‖ / 2 := by
      have h' := (not_congr (movingEndCoord_some_le_iff (r := 1) hai hwi)).1 h.not_ge
      push Not at h'
      nlinarith
    obtain _ | j := e'
    · refine movingEndCoord_none_le zero_le_one ?_
      rw [mul_one]
      linarith [hout i, norm_le_norm_add_norm_sub' w (c i), norm_sub_rev w (c i)]
    · have hij : i ≠ j := fun h' ↦ hee' (by rw [h'])
      refine hin j ?_
      have := hsep hij
      linarith [norm_sub_le_norm_sub_add_norm_sub (c i) w (c j), norm_sub_rev (c i) w]

/-- **The ends are disjoint beyond the height `1`, in the end charts.** Beyond the height `1` of
the end `e`, read in its chart `movingEndChart c a e`, of nonzero scale for an input end,
a point lies below the height `T ≥ 1` of every other end. -/
theorem movingEndCoord_movingEndChart_le_of_ne {e e' : Option ι} (ha : ∀ i, e = some i → a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (hee' : e ≠ e')
    {T : ℝ} (hT : 1 ≤ T) {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
    movingEndCoord c a e' (movingEndChart c a e ζ) ≤ T :=
  (movingEndCoord_le_one_of_ne hsep hout hee'
    (by rwa [movingEndCoord_movingEndChart ha])).trans hT

/-- A point of the truncation `Σ_T`, `T ≥ 0`, lies in the sphere and has longitudinal coordinate
at most `T` on every end, and conversely. -/
theorem mem_preimage_puncturedSphereTruncation_iff (ha : ∀ i, a i ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ × ℝ} :
    z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T ↔
      (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) ∧ ∀ e, movingEndCoord c a e z ≤ T := by
  constructor
  · intro hz
    have hU : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i := fun i ↦
      ne_of_mem_puncturedSphereTruncation (ha i) hz
    have hz' := mem_puncturedSphereTruncation.1 hz
    refine ⟨hU, fun e ↦ ?_⟩
    cases e with
    | none => exact movingEndCoord_none_le hT hz'.2
    | some i => exact (movingEndCoord_some_le_iff (ha i) (hU i)).2 (hz'.1 i)
  · rintro ⟨hU, he⟩
    refine mem_puncturedSphereTruncation.2
      ⟨fun i ↦ (movingEndCoord_some_le_iff (ha i) (hU i)).1 (he (some i)), ?_⟩
    rcases eq_or_ne (Complex.equivRealProdCLM.symm z) 0 with h0 | h0
    · rw [h0, norm_zero]
      positivity
    · exact not_lt.1 fun h ↦ (he none).not_gt ((lt_fst_positiveEndCoord_inf_iff h0).2 h)

/-- A point at height `σ > 0` on the end `e` is the image of a point of first coordinate `σ` under
the chart of the end. -/
theorem exists_movingEndChart_eq {e : Option ι} {z : ℝ × ℝ}
    (h : 0 < movingEndCoord c a e z) :
    ∃ ζ : ℝ × ℝ, ζ.1 = movingEndCoord c a e z ∧ movingEndChart c a e ζ = z := by
  cases e with
  | none =>
    have h0 : Complex.equivRealProdCLM.symm z ≠ inf.endCenter := by
      rw [endCenter_inf]
      exact equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none h
    exact ⟨endBandCoord inf z, by simp [movingEndCoord_none, endBandCoord_apply],
      positiveEndChart_endBandCoord inf h0⟩
  | some i =>
    obtain ⟨hai, hzi⟩ := ne_zero_and_ne_of_pos_movingEndCoord_some h
    exact ⟨_, by simp [movingEndCoord_some], realChart_add_mul_cylindricalEndLift_endCoord hai hzi⟩

/-- The end charts of a sphere with moving input ends are smooth. -/
theorem contDiff_movingEndChart (c a : ι → ℂ) (e : Option ι) {n : WithTop ℕ∞} :
    ContDiff ℝ n (movingEndChart c a e) := by
  cases e with
  | none => rw [movingEndChart_none]; exact contDiff_positiveEndChart inf n
  | some i =>
    rw [movingEndChart_some]
    exact contDiff_realChart (by fun_prop)

/-- The end charts of a sphere with moving input ends are holomorphic. -/
theorem isComplexLinearMap_fderiv_movingEndChart (c a : ι → ℂ) (e : Option ι)
    (ζ : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (movingEndChart c a e) ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  cases e with
  | none => rw [movingEndChart_none]; exact isComplexLinearMap_fderiv_positiveEndChart inf ζ
  | some i =>
    rw [movingEndChart_some]
    exact isComplexLinearMap_fderiv_realChart (hasDerivAt_add_mul_cylindricalEndLift _ _ _)

/-- The end charts of a sphere with moving input ends preserve the orientation. -/
theorem det_fderiv_movingEndChart_nonneg (c a : ι → ℂ) (e : Option ι) (ζ : ℝ × ℝ) :
    0 ≤ (fderiv ℝ (movingEndChart c a e) ζ).det := by
  cases e with
  | none => rw [movingEndChart_none]; exact (det_fderiv_positiveEndChart_pos inf ζ).le
  | some i =>
    rw [movingEndChart_some]
    exact TauCeti.Complex.det_fderiv_realChart_nonneg (hasDerivAt_add_mul_cylindricalEndLift _ _ _)

/-- An end chart of a sphere with moving input ends, of nonzero scale for an input end, is a local
diffeomorphism which preserves the orientation. -/
theorem det_fderiv_movingEndChart_pos {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0)
    (ζ : ℝ × ℝ) : 0 < (fderiv ℝ (movingEndChart c a e) ζ).det := by
  cases e with
  | none => rw [movingEndChart_none]; exact det_fderiv_positiveEndChart_pos inf ζ
  | some i =>
    have := norm_pos_iff.2 (ha i rfl)
    rw [movingEndChart_some, det_fderiv_realChart_add_mul_cylindricalEndLift,
      norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub]
    positivity

/-- An end chart of a sphere with moving input ends, of nonzero scale for an input end, is injective
on every band `P × [0, 1)`. -/
theorem injOn_movingEndChart {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0) (P : Set ℝ) :
    InjOn (movingEndChart c a e) (P ×ˢ Ico 0 1) := by
  cases e with
  | none =>
    rw [movingEndChart_none]
    exact (injOn_positiveEndChart inf 0).mono (prod_mono (subset_univ _) (by norm_num))
  | some i =>
    rw [movingEndChart_some]
    have h := injOn_realChart_add_mul_cylindricalEndLift (c := c i) (ha i rfl) (S := P) (t₀ := 0)
    rwa [zero_add] at h

/-- The end charts of a sphere with moving input ends have period one in the angular
coordinate. -/
theorem movingEndChart_add_one (c a : ι → ℂ) (e : Option ι) (s t : ℝ) :
    movingEndChart c a e (s, t + 1) = movingEndChart c a e (s, t) := by
  cases e with
  | none => exact positiveEndChart_add_one inf s t
  | some i => exact realChart_add_mul_cylindricalEndLift_add_one (c i) (a i) s t

/-- A point at height `σ > 0` on the end `e` is the image under the chart of the end of a point
`(σ, t)` with `t ∈ [0, 1)`. -/
theorem exists_mem_Ico_movingEndChart_eq {e : Option ι} {z : ℝ × ℝ}
    (h : 0 < movingEndCoord c a e z) :
    ∃ ζ : ℝ × ℝ, ζ.1 = movingEndCoord c a e z ∧ ζ.2 ∈ Ico (0 : ℝ) 1 ∧
      movingEndChart c a e ζ = z := by
  obtain ⟨ζ, hζ₁, hζ⟩ := exists_movingEndChart_eq h
  -- Move the angular coordinate into `[0, 1)` by an integer shift.
  have hper : Periodic (fun t ↦ movingEndChart c a e (ζ.1, t)) 1 :=
    movingEndChart_add_one c a e ζ.1
  have h' := hper.sub_int_mul_eq (x := ζ.2) ⌊ζ.2⌋
  rw [mul_one, ← Int.fract] at h'
  exact ⟨(ζ.1, Int.fract ζ.2), hζ₁, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, h'.trans hζ⟩

/-! ### Cutoffs along a neck of an end -/

/-- The cutoff `ψ((s_e - s₀) / (s₁ - s₀))` of the end `e` of a sphere with moving input ends along
the neck `[s₀, s₁]`, for the smooth transition function `ψ` and the longitudinal coordinate `s_e`
of the end: it is `0` where `s_e ≤ s₀` and `1` where `s_e ≥ s₁`. -/
noncomputable def movingEndCutoff (c a : ι → ℂ) (e : Option ι) (s₀ s₁ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((movingEndCoord c a e z - s₀) / (s₁ - s₀))

/-- The cutoff of an end is `ψ((s_e - s₀) / (s₁ - s₀))` everywhere. -/
theorem movingEndCutoff_apply (c a : ι → ℂ) (e : Option ι) (s₀ s₁ : ℝ) (z : ℝ × ℝ) :
    movingEndCutoff c a e s₀ s₁ z =
      Real.smoothTransition ((movingEndCoord c a e z - s₀) / (s₁ - s₀)) :=
  (rfl)

/-- The cutoff of an end takes values in `[0, 1]`. -/
theorem movingEndCutoff_mem_Icc (c a : ι → ℂ) (e : Option ι) (s₀ s₁ : ℝ) (z : ℝ × ℝ) :
    movingEndCutoff c a e s₀ s₁ z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Below the neck the cutoff of an end vanishes. -/
theorem movingEndCutoff_eq_zero {e : Option ι} {s₀ s₁ : ℝ} (hs : s₀ < s₁) {z : ℝ × ℝ}
    (h : movingEndCoord c a e z ≤ s₀) : movingEndCutoff c a e s₀ s₁ z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- Beyond the neck the cutoff of an end is `1`. -/
theorem movingEndCutoff_eq_one {e : Option ι} {s₀ s₁ : ℝ} (hs : s₀ < s₁) {z : ℝ × ℝ}
    (h : s₁ ≤ movingEndCoord c a e z) : movingEndCutoff c a e s₀ s₁ z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- For `s₀ > 0`, the cutoff of an end vanishes near a point, or the point is not `0` if the end is
the output end: near `0`, where the coordinate of the output end is not continuous, the cutoff of
the output end vanishes. -/
theorem movingEndCutoff_eventuallyEq_zero_or_ne_zero {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁)
    (e : Option ι) (z : ℝ × ℝ) :
    movingEndCutoff c a e s₀ s₁ =ᶠ[𝓝 z] 0 ∨ (e = none → Complex.equivRealProdCLM.symm z ≠ 0) := by
  by_cases h₀ : e = none ∧ Complex.equivRealProdCLM.symm z = 0
  · obtain ⟨rfl, h₀⟩ := h₀
    refine .inl ?_
    filter_upwards [eventually_movingEndCoord_none_nonpos (c := c) (a := a) h₀] with y hy
    exact movingEndCutoff_eq_zero hs (hy.trans hs₀.le)
  · exact .inr fun he h0 ↦ h₀ ⟨he, h0⟩

/-- Near a point of the plane minus the centers below the height `s₀ > 0` of the end, the cutoff
vanishes. -/
theorem movingEndCutoff_eventuallyEq_zero {e : Option ι} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (h : movingEndCoord c a e z < s₀) : movingEndCutoff c a e s₀ s₁ =ᶠ[𝓝 z] 0 := by
  obtain h₀ | h₀ := movingEndCutoff_eventuallyEq_zero_or_ne_zero (c := c) (a := a) hs₀ hs e z
  · exact h₀
  have hc := (contDiffAt_movingEndCoord (a := a) (fun i _ _ ↦ hz i) h₀ (n := 0)).continuousAt
  filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
  exact movingEndCutoff_eq_zero hs hy.le

/-- Near a point of the plane minus the centers beyond the height `s₁ ≥ 0` of the end, the cutoff
is `1`. -/
theorem movingEndCutoff_eventuallyEq_one {e : Option ι} {s₀ s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs : s₀ < s₁) {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (h : s₁ < movingEndCoord c a e z) : movingEndCutoff c a e s₀ s₁ =ᶠ[𝓝 z] 1 := by
  have h₀ : e = none → Complex.equivRealProdCLM.symm z ≠ 0 := by
    rintro rfl
    exact equivRealProdCLM_symm_ne_zero_of_pos_movingEndCoord_none (hs₁.trans_lt h)
  have hc := (contDiffAt_movingEndCoord (a := a) (fun i _ _ ↦ hz i) h₀ (n := 0)).continuousAt
  filter_upwards [continuousAt_const.eventually_lt hc h] with y hy
  exact movingEndCutoff_eq_one hs hy.le

/-- The cutoff of an end is smooth on the plane minus the centers, for `s₀ > 0`: near `0` on the
output end it vanishes. -/
theorem contDiffAt_movingEndCutoff {e : Option ι} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁)
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) {n : ℕ∞} :
    ContDiffAt ℝ n (movingEndCutoff c a e s₀ s₁) z := by
  rcases movingEndCutoff_eventuallyEq_zero_or_ne_zero hs₀ hs e z with h₀ | h₀
  · exact contDiffAt_const.congr_of_eventuallyEq h₀
  · exact Real.smoothTransition.contDiff.contDiffAt.comp z
      (((contDiffAt_movingEndCoord (fun i _ _ ↦ hz i) h₀).sub contDiffAt_const).div_const _)

/-- Read in the chart of its end, of nonzero scale for an input end, the cutoff is a function of
`s` alone. -/
theorem movingEndCutoff_comp_movingEndChart {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0)
    (s₀ s₁ : ℝ) :
    movingEndCutoff c a e s₀ s₁ ∘ movingEndChart c a e =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - s₀) / (s₁ - s₀)) := by
  funext ζ
  simp only [comp_apply, movingEndCutoff_apply, movingEndCoord_movingEndChart ha]

/-- Where the longitudinal coordinate of a point of the plane minus the centers is not strictly
inside the neck `[s₀, s₁]`, `s₀ > 0`, the cutoff of the end has derivative zero. -/
theorem fderiv_movingEndCutoff_eq_zero_of_notMem_Ioo {e : Option ι} {s₀ s₁ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (hneck : movingEndCoord c a e z ∉ Ioo s₀ s₁) :
    fderiv ℝ (movingEndCutoff c a e s₀ s₁) z = 0 := by
  rcases movingEndCutoff_eventuallyEq_zero_or_ne_zero hs₀ hs e z with h₀ | h₀
  · rw [h₀.fderiv_eq]
    simp
  · have hsd : HasFDerivAt (movingEndCoord c a e) (fderiv ℝ (movingEndCoord c a e) z) z :=
      ((contDiffAt_movingEndCoord (fun i _ _ ↦ hz i) h₀ (n := 1)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hf : HasFDerivAt (movingEndCutoff c a e s₀ s₁)
        (deriv Real.smoothTransition ((movingEndCoord c a e z - s₀) / (s₁ - s₀)) •
          (s₁ - s₀)⁻¹ • fderiv ℝ (movingEndCoord c a e) z) z := by
      convert ((hsd.sub_const s₀).mul_const (s₁ - s₀)⁻¹).smoothTransition using 1
      · funext y
        simp only [movingEndCutoff_apply, div_eq_mul_inv]
      · simp only [div_eq_mul_inv]
    rw [hf.fderiv]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hneck
    rcases hneck with h | h
    · rw [Real.smoothTransition.deriv_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
    · rw [Real.smoothTransition.deriv_of_one_le
        ((one_le_div (sub_pos.2 hs)).2 (sub_le_sub_right h s₀)), zero_smul]

/-- Off the image of the neck `[s₀, s₁] × [0, 1)` under the chart of its end, the cutoff has
derivative zero on the plane minus the centers, for `s₀ > 0`. -/
theorem fderiv_movingEndCutoff_eq_zero_of_notMem_image {e : Option ι} {s₀ s₁ : ℝ}
    (hs₀ : 0 < s₀) (hs : s₀ < s₁) {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (hz' : z ∉ movingEndChart c a e '' (Icc s₀ s₁ ×ˢ Ico 0 1)) :
    fderiv ℝ (movingEndCutoff c a e s₀ s₁) z = 0 := by
  refine fderiv_movingEndCutoff_eq_zero_of_notMem_Ioo hs₀ hs hz fun h ↦ ?_
  obtain ⟨ζ, hζ₁, hζ₂, hζ⟩ := exists_mem_Ico_movingEndChart_eq (hs₀.trans h.1)
  exact hz' ⟨ζ, ⟨⟨by rw [hζ₁]; exact h.1.le, by rw [hζ₁]; exact h.2.le⟩, hζ₂⟩, hζ⟩

/-! ### Energy densities in the end charts -/

/-- Read in an end chart, the energy density of a `C¹` covector field with compact support in the
plane minus the centers is integrable on every half-cylinder. -/
theorem integrableOn_sobolevDensity_covectorPullback_movingEndChart
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ℝ × ℝ → V → V →L[ℝ] V}
    {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ContDiffAt ℝ 1 w z)
    (e : Option ι) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) (b : ℝ) :
    IntegrableOn (sobolevDensity (covectorPullback (movingEndChart c a e) J w θ))
      (Ioi b ×ˢ Icc (0 : ℝ) 1) := by
  cases e with
  | none =>
    rw [movingEndChart_none]
    exact integrableOn_sobolevDensity_covectorPullback_positiveEndChart_inf
      (fun z hz ↦ hJ z (hθS hz)) (fun z hz ↦ hw z (hθS hz)) hθ hθc b
  | some i =>
    rw [movingEndChart_some]
    exact integrableOn_sobolevDensity_covectorPullback_realChart_add_mul_cylindricalEndLift
      (fun z hz ↦ hJ z (hθS hz)) (fun z hz ↦ hw z (hθS hz)) hθ (a i)
      (equivRealProdCLM_notMem_of_subset hθS i) b

/-! ### Coverage by the core and the end charts -/

/-- Every point of the sphere with moving input ends, in real coordinates, lies in the truncation
`Σ_T`, or in the image of the band `(T, ∞) × [0, 1)` under the chart
`realChart (z ↦ c i + a i φ₀(z))` of an input end `i`, or under the positive end chart `φ'_∞` of
the output end. -/
theorem subset_preimage_puncturedSphereTruncation_union (ha : ∀ i, a i ≠ 0) (T : ℝ) :
    {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ⊆
      Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T ∪
        ((⋃ i, realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) '' (Ioi T ×ˢ Ico 0 1)) ∪
          positiveEndChart inf '' (Ioi T ×ˢ Ico 0 1)) := by
  intro z hz
  set w := Complex.equivRealProdCLM.symm z
  by_cases hzT : w ∈ puncturedSphereTruncation c a T
  · exact Or.inl hzT
  refine Or.inr ?_
  simp only [mem_puncturedSphereTruncation, not_and_or, not_forall, not_le] at hzT
  rcases hzT with ⟨i, hi⟩ | hout
  · refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
    set ζ := Complex.equivRealProdCLM (zero.endCoord ((w - c i) / a i))
    -- The longitudinal coordinate of `ζ` exceeds `T`, since `w` lies in the disc about `c i`.
    have hgt : T < ζ.1 := by
      refine lt_of_not_ge fun hle ↦ hi.not_ge ?_
      have hv : (w - c i) / a i ≠ zero.endCenter := by
        rw [endCenter_zero]
        exact div_ne_zero (sub_ne_zero.2 (hz i)) (ha i)
      have h := (re_endCoord_le_iff (by decide) hv).1 hle
      rw [endCenter_zero, sub_zero, norm_div, le_div_iff₀ (norm_pos_iff.2 (ha i))] at h
      linarith
    -- Move the angular coordinate into `[0, 1)` by an integer shift.
    have hper : Periodic (fun t ↦ realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z)
        (ζ.1, t)) 1 := realChart_add_mul_cylindricalEndLift_add_one (c i) (a i) ζ.1
    have h := hper.sub_int_mul_eq (x := ζ.2) ⌊ζ.2⌋
    rw [mul_one, ← Int.fract] at h
    exact ⟨(ζ.1, Int.fract ζ.2), ⟨hgt, Int.fract_nonneg _, Int.fract_lt_one _⟩,
      h.trans (realChart_add_mul_cylindricalEndLift_endCoord (ha i) (hz i))⟩
  · refine Or.inr ⟨endBandCoord inf z, ⟨?_, (endBandCoord_mem inf z).2⟩,
      positiveEndChart_endBandCoord inf ?_⟩
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hout)
      rw [endBandCoord_apply, mem_Ioi]
      exact (lt_fst_positiveEndCoord_inf_iff hw0).2 hout
    · rw [endCenter_inf]
      exact norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hout)

/-- Two functions on the plane that agree beyond the height `T` in the chart
`realChart (z ↦ c i + a i φ₀(z))` of every input end and in the positive end chart of the output
end agree at every point of the plane minus the centers off the truncation `Σ_T`. -/
theorem eq_of_notMem_preimage_puncturedSphereTruncation {X : Type*} (ha : ∀ i, a i ≠ 0)
    {T : ℝ} {f f' : ℝ × ℝ → X}
    (hf : ∀ i (ζ : ℝ × ℝ), T < ζ.1 →
      f (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) =
        f' (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ))
    (hfout : ∀ ζ : ℝ × ℝ, T < ζ.1 → f (positiveEndChart inf ζ) = f' (positiveEndChart inf ζ))
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i)
    (hzK : z ∉ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T) :
    f z = f' z := by
  rcases subset_preimage_puncturedSphereTruncation_union ha T hz with hK | (hin | hout)
  · exact absurd hK hzK
  · obtain ⟨i, ζ, hζ, rfl⟩ := mem_iUnion.1 hin
    exact hf i ζ hζ.1
  · obtain ⟨ζ, hζ, rfl⟩ := hout
    exact hfout ζ hζ.1

/-! ### Ends read through affine maps far out -/

/-- **Far out, an end read through an affine map avoids a finite set.** For `a ≠ 0` and a finite
set `P` of points, there is a height `b` such that the part `s > b` of the end of `q`, read through
`A(w) = c + a w`, avoids `P`. -/
theorem exists_forall_realChart_add_mul_positiveEndChart_notMem (q : Puncture) {c a : ℂ}
    (ha : a ≠ 0) {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    ∃ b : ℝ, ∀ ζ : ℝ × ℝ, b < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∉ P := by
  -- A point `A(φ'_q(ζ))` of `P` has longitudinal coordinate `ζ.1` equal to the positive
  -- longitudinal coordinate of `A⁻¹` of that point, so a bound on these coordinates works.
  obtain ⟨b, hb⟩ :=
    (hP.image fun p ↦ (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) p)).1).bddAbove
  refine ⟨b, fun ζ hζ hζP ↦ ?_⟩
  have h := hb (mem_image_of_mem _ hζP)
  rw [realChart_sub_div_realChart_add_mul ha, fst_positiveEndCoord_positiveEndChart] at h
  linarith

/-- **An end read through an affine map eventually lies in the plane minus the centres and a finite
set.** For the end of `q` read through `A(w) = c' + a' w` with `a' ≠ 0`, finitely many centres
`c i` and a finite set `Z`, there is a height `b` such that the point `A(φ'_q(ζ))` lies in the
plane minus the centres and `Z` whenever `ζ.1 > b`. -/
theorem exists_forall_realChart_add_mul_positiveEndChart_mem_sdiff [Finite ι] (q : Puncture)
    {c' a' : ℂ} (ha' : a' ≠ 0) (c : ι → ℂ) (Z : Finset (ℝ × ℝ)) :
    ∃ b : ℝ, ∀ ζ : ℝ × ℝ, b < ζ.1 → realChart (fun w ↦ c' + a' * w) (positiveEndChart q ζ) ∈
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} \ ↑Z := by
  obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_notMem q ha'
    (Z.finite_toSet.union (finite_range fun i ↦ Complex.equivRealProdCLM (c i)))
  refine ⟨b, fun ζ hζ ↦ ?_⟩
  have h := hb ζ hζ
  simp only [mem_union, mem_range, not_or, not_exists] at h
  exact ⟨fun i hi ↦ h.2 i (by rw [← hi, ContinuousLinearEquiv.apply_symm_apply]), h.1⟩

end TauCeti.Floer
