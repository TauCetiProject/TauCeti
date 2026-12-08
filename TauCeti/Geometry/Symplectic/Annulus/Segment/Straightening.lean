/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Instances.Real.Strip

/-!
# Straightening a map of the strip near the segments `ℤ × [0, 1]`

Let `h` be a `C¹` map of the plane commuting with the deck translation `(x, y) ↦ (x + 1, y)`,
mapping the strip `S = ℝ × [0, 1]` injectively into itself, which fixes the segment
`{0} × [0, 1]` pointwise and is tangent to the identity along it: `h (0, y) = (0, y)` and
`Dh (0, y) = id` for `y ∈ [0, 1]`. By the deck symmetry it then fixes every segment
`{k} × [0, 1]`, `k ∈ ℤ`, together with its first-order jet. Such a map arises as the lift of a
diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` fixing both boundary circles and an arc
joining them. This file deforms `h`, through the maps

`H_t (p) = p + (1 - t χ((x - round x) / ε)) (h p - p)`, `p = (x, y)`, `t ∈ [0, 1]`

(`TauCeti.stripSegmentStraightening h χ ε t`), into a map that is the identity on a neighbourhood
of the segments. Here `χ` is a `C¹` cut-off profile with compact support and values in `[0, 1]`,
`ε > 0` is a width and `x - round x` is the signed distance from `x` to the nearest integer, so the
weight `t χ((x - round x) / ε)` is `1`-periodic in `x` and, for `ε` small, smooth. The map `H_t` is
the convex combination `(1 - λ) h + λ id` with this weight `λ`, so `H_0 = h`, `H_t = h` wherever
the weight vanishes, `H_1 = id` wherever it is `1`, and `H_t` fixes every point that `h` fixes, in
particular the segments, the boundary lines and any collar on which `h` is already the identity.

Unlike the boundary lines `y = 0` and `y = 1` of the strip, treated by
`TauCeti.exists_pos_forall_injOn_stripCollarStraightening`, the segments lie inside the strip, so
the deformation has to be controlled on both sides of each segment at once. The argument is the
same. On a band `|x| < η` the derivative of `h` is close to the identity, by compactness of the
segment, and the mean value theorem along horizontal segments bounds the displacement `h p - p` by
`|x| sup ‖Dh - id‖`. This compensates the factor `1 / ε` in the derivative of the weight, so
`H_t - id` has small derivative on the band and `H_t` is injective there. Off the bands around the
segments `H_t = h`, and `h` keeps the points of the strip far from the segments a positive distance
from them, by injectivity and compactness modulo the deck translations; this separates the values
of `H_t` on the two regions.

The main result (`TauCeti.exists_pos_forall_injOn_stripSegmentStraightening`) is that for every
small width `ε` all the maps `H_t`, `t ∈ [0, 1]`, are injective on the strip, with invertible
differential wherever `h` has one. With a bump profile equal to `1` near `0` this gives an isotopy
of the strip, through diffeomorphisms commuting with the deck translations and fixing what `h`
fixes, from `h` to a map equal to the identity near the segments
(`TauCeti.exists_isotopy_eq_self_near_strip_segments`).

In the proof that a diffeomorphism of the closed annulus preserving orientation and each boundary
component is isotopic to the identity, this is the step after
`TauCeti.exists_isotopy_eq_self_on_strip_collars` has made the map the identity near the boundary
circles: once a lift also fixes an arc joining them, together with its first-order jet, it is
deformed into a map whose restriction to the square `[0, 1] × [0, 1]` is the identity near the
boundary of the square, to which Smale's theorem applies.

## Main definitions

* `TauCeti.stripSegmentStraightening h χ ε t`: the map
  `p ↦ p + (1 - t χ((x - round x) / ε)) (h p - p)`.

## Main results

* `TauCeti.contDiff_stripSegmentStraightening`: the family is jointly `C^n` in the time and the
  point, also when the map and the time depend `C^n` on a parameter, once the width is small
  compared with the support of the profile; `TauCeti.contDiff_stripSegmentStraightening_apply` is
  its fixed-time form.
* `TauCeti.stripSegmentStraightening_add_int`: it commutes with the deck translations.
* `TauCeti.mapsTo_stripSegmentStraightening`: it maps the strip into itself when `h` does.
* `TauCeti.exists_pos_forall_injOn_stripSegmentStraightening`: for every small width the maps
  `H_t`, `t ∈ [0, 1]`, are injective on the strip, with invertible differential wherever `h` has
  one.
* `TauCeti.exists_isotopy_eq_self_near_strip_segments`: the isotopy from `h` to a map equal to the
  identity near the segments.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626
  (diffeomorphisms of the square that are the identity near the boundary).
* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology

namespace TauCeti

/-- The **segment straightening** `H_t (p) = p + (1 - t χ((x - round x) / ε)) (h p - p)` of a map
`h` of the plane near the segments `ℤ × [0, 1]`, with cut-off profile `χ`, width `ε` and time `t`;
here `p = (x, y)` and `x - round x` is the signed distance from `x` to the nearest integer. It is
the convex combination `(1 - λ) h + λ id` with the `1`-periodic weight
`λ = t χ((x - round x) / ε)`: it is `h` at `t = 0` and wherever `χ((x - round x) / ε) = 0`, and the
identity at `t = 1` wherever `χ((x - round x) / ε) = 1`. -/
def stripSegmentStraightening (h : ℝ × ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  p + (1 - t * χ ((p.1 - round p.1) / ε)) • (h p - p)

variable {h : ℝ × ℝ → ℝ × ℝ} {χ : ℝ → ℝ} {ε t : ℝ}

/-- The defining formula of the segment straightening. -/
theorem stripSegmentStraightening_apply (h : ℝ × ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (ε t : ℝ)
    (p : ℝ × ℝ) :
    stripSegmentStraightening h χ ε t p = p + (1 - t * χ ((p.1 - round p.1) / ε)) • (h p - p) :=
  (rfl)

/-- At time `0` the segment straightening is the map itself. -/
@[simp]
theorem stripSegmentStraightening_zero (h : ℝ × ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (ε : ℝ) :
    stripSegmentStraightening h χ ε 0 = h := by
  ext1 p
  simp [stripSegmentStraightening_apply]

/-- Where the profile vanishes, the segment straightening is the map itself. -/
theorem stripSegmentStraightening_of_eq_zero {p : ℝ × ℝ} (hp : χ ((p.1 - round p.1) / ε) = 0) :
    stripSegmentStraightening h χ ε t p = h p := by
  simp [stripSegmentStraightening_apply, hp]

/-- At time `1`, where the profile is `1`, the segment straightening is the identity. -/
theorem stripSegmentStraightening_one_of_eq_one {p : ℝ × ℝ}
    (hp : χ ((p.1 - round p.1) / ε) = 1) : stripSegmentStraightening h χ ε 1 p = p := by
  simp [stripSegmentStraightening_apply, hp]

/-- The segment straightening fixes every point that the map fixes: the segments, the boundary
lines of the strip and every collar on which the map is the identity. -/
theorem stripSegmentStraightening_of_apply_eq {p : ℝ × ℝ} (hp : h p = p) :
    stripSegmentStraightening h χ ε t p = p := by
  simp [stripSegmentStraightening_apply, hp]

/-- The segment straightening of a map commuting with the deck translations commutes with them. -/
theorem stripSegmentStraightening_add_int
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0)) (p : ℝ × ℝ)
    (k : ℤ) :
    stripSegmentStraightening h χ ε t (p + ((k : ℝ), 0)) =
      stripSegmentStraightening h χ ε t p + ((k : ℝ), 0) := by
  simp only [stripSegmentStraightening_apply, hper, Prod.fst_add, round_add_intCast, Int.cast_add,
    add_sub_add_right_eq_sub]
  abel

/-! ### Smoothness of the weight -/

/-- Rounding is locally constant at a point which is not halfway between two integers. -/
private theorem eventually_round_eq {x : ℝ} (hx : |x - round x| < 1 / 2) :
    ∀ᶠ x' in 𝓝 x, round x' = round x := by
  have hmem : x ∈ Ioo ((round x : ℝ) - 1 / 2) (round x + 1 / 2) := by
    rw [abs_lt] at hx
    constructor <;> linarith
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with x' hx'
  exact round_eq_iff.2 ⟨hx'.1.le, hx'.2⟩

/-- If `χ` vanishes outside `(-R, R)` and every integer lies at distance at least `a > R ε` from
`x`, the weight `χ((x' - round x') / ε)` vanishes for `x'` near `x`. -/
private theorem eventually_weight_eq_zero {R a x : ℝ} (hχR : ∀ u, R ≤ |u| → χ u = 0)
    (hε : 0 < ε) (hRa : R * ε < a) (hx : ∀ j : ℤ, a ≤ |x - j|) :
    ∀ᶠ x' in 𝓝 x, χ ((x' - round x') / ε) = 0 := by
  filter_upwards [Metric.ball_mem_nhds x (sub_pos.2 hRa)] with x' hx'
  rw [Metric.mem_ball, Real.dist_eq] at hx'
  refine hχR _ ?_
  rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
  have h₁ := hx (round x')
  have h₂ : |x - round x'| ≤ |x - x'| + |x' - round x'| := abs_sub_le _ _ _
  rw [abs_sub_comm x x'] at h₂
  linarith

/-- The `1`-periodic weight `x ↦ χ((x - round x) / ε)` is as smooth as `χ` once `χ` vanishes
outside `(-R, R)` with `R ε < 1 / 2`: near a half-integer it vanishes, elsewhere rounding is
locally constant. -/
private theorem contDiff_weight {n : WithTop ℕ∞} {R : ℝ} (hχ : ContDiff ℝ n χ)
    (hχR : ∀ u, R ≤ |u| → χ u = 0) (hε : 0 < ε) (hRε : R * ε < 1 / 2) :
    ContDiff ℝ n fun x : ℝ ↦ χ ((x - round x) / ε) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases lt_or_ge |x - round x| (1 / 2) with hx | hx
  · have heq : (fun x' : ℝ ↦ χ ((x' - round x') / ε)) =ᶠ[𝓝 x]
        fun x' ↦ χ ((x' - round x) / ε) := by
      filter_upwards [eventually_round_eq hx] with x' hx'
      rw [hx']
    exact (hχ.comp ((contDiff_id.sub contDiff_const).div_const ε)).contDiffAt.congr_of_eventuallyEq
      heq
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_weight_eq_zero hχR hε hRε fun j ↦ hx.trans (round_le x j))

/-- The segment straightening of a jointly `C^n` family of maps `F s`, at times given by a `C^n`
function `σ`, is `C^n` jointly in the parameter and the point when the profile is, provided the
profile vanishes outside `(-R, R)` and the width satisfies `0 < ε` and `R ε < 1 / 2`. For `F`
constant and `σ = id`, it is `C^n` jointly in the time and the point. -/
theorem contDiff_stripSegmentStraightening {n : WithTop ℕ∞} {F : ℝ → ℝ × ℝ → ℝ × ℝ}
    {σ : ℝ → ℝ} {R : ℝ} (hF : ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) (hχ : ContDiff ℝ n χ)
    (hσ : ContDiff ℝ n σ) (hχR : ∀ u, R ≤ |u| → χ u = 0) (hε : 0 < ε) (hRε : R * ε < 1 / 2) :
    ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ stripSegmentStraightening (F q.1) χ ε (σ q.1) q.2 := by
  simp only [stripSegmentStraightening_apply]
  exact contDiff_snd.add ((contDiff_const.sub ((hσ.comp contDiff_fst).mul
    ((contDiff_weight hχ hχR hε hRε).comp contDiff_snd.fst))).smul (hF.sub contDiff_snd))

/-- At a fixed width and time, the segment straightening of a `C^n` map with a `C^n` profile
vanishing outside `(-R, R)` is `C^n` when `0 < ε` and `R ε < 1 / 2`. -/
theorem contDiff_stripSegmentStraightening_apply {n : WithTop ℕ∞} {R : ℝ} (hh : ContDiff ℝ n h)
    (hχ : ContDiff ℝ n χ) (hχR : ∀ u, R ≤ |u| → χ u = 0) (hε : 0 < ε) (hRε : R * ε < 1 / 2)
    (t : ℝ) : ContDiff ℝ n (stripSegmentStraightening h χ ε t) :=
  (contDiff_stripSegmentStraightening (F := fun _ ↦ h) (σ := id) (hh.comp contDiff_snd) hχ
    contDiff_id hχR hε hRε).comp (contDiff_const.prodMk contDiff_id)

/-- For `t ∈ [0, 1]` and a profile with values in `[0, 1]`, the segment straightening of a map of
the strip `ℝ × [0, 1]` into itself maps the strip into itself: its values are convex combinations
of a point and its image. -/
theorem mapsTo_stripSegmentStraightening (hh : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hχ : ∀ u, χ u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    MapsTo (stripSegmentStraightening h χ ε t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
  fun _ hp ↦ (convex_univ.prod (convex_Icc 0 1)).add_smul_sub_mem hp (hh hp)
    (Icc.one_sub_mem (unitInterval.mul_mem ht (hχ _)))

/-! ### Estimates near the segment `{0} × [0, 1]` -/

/-- If a `C¹` map has derivative the identity along the segment `{0} × [0, 1]`, its derivative is
uniformly close to the identity on a band `(-η, η) × [0, 1]`. -/
private theorem exists_pos_forall_norm_fderiv_sub_id_lt (hh : ContDiff ℝ 1 h)
    (hedge : ∀ y ∈ Icc (0 : ℝ) 1, fderiv ℝ h (0, y) = ContinuousLinearMap.id ℝ (ℝ × ℝ))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ η > 0, ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < κ := by
  set U := {p : ℝ × ℝ | ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < κ}
  have hU : IsOpen U := isOpen_lt
    ((hh.continuous_fderiv one_ne_zero).sub continuous_const).norm continuous_const
  obtain ⟨η, hη, hsub⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_thickening_subset_open hU fun p hp ↦ by
      obtain ⟨x, y⟩ := p
      obtain rfl : x = 0 := hp.1
      simpa [U, hedge y hp.2] using hκ
  refine ⟨η, hη, fun p hp hp₂ ↦ hsub (Metric.mem_thickening_iff.2 ⟨(0, p.2), ⟨rfl, hp₂⟩, ?_⟩)⟩
  rwa [Prod.dist_eq, dist_self, Real.dist_0_eq_abs, max_eq_left (abs_nonneg _)]

/-- A map fixing the segment `{0} × [0, 1]` pointwise, whose derivative is within `κ` of the
identity on a band `(-η, η) × [0, 1]`, moves each point `p` of the band by at most `κ |p.1|`. -/
private theorem norm_sub_le_mul_abs_fst (hh : ContDiff ℝ 1 h)
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) {η κ : ℝ}
    (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    {p : ℝ × ℝ} (hp : |p.1| < η) (hp₂ : p.2 ∈ Icc (0 : ℝ) 1) : ‖h p - p‖ ≤ κ * |p.1| := by
  have hband : Convex ℝ (Ioo (-η) η ×ˢ Icc (0 : ℝ) 1) := (convex_Ioo _ _).prod (convex_Icc _ _)
  have hmem : ∀ q : ℝ × ℝ, q ∈ Ioo (-η) η ×ˢ Icc (0 : ℝ) 1 ↔ |q.1| < η ∧ q.2 ∈ Icc (0 : ℝ) 1 :=
    fun q ↦ by simp [abs_lt]
  have hd : ∀ q, HasFDerivAt (fun q ↦ h q - q)
      (fderiv ℝ h q - ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    fun q ↦ (hh.differentiable one_ne_zero q).hasFDerivAt.sub (hasFDerivAt_id q)
  have hη : 0 < η := (abs_nonneg _).trans_lt hp
  have h₀ : ((0, p.2) : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Icc (0 : ℝ) 1 :=
    (hmem _).2 ⟨by simpa using hη, hp₂⟩
  have := hband.norm_image_sub_le_of_norm_fderiv_le (fun q _ ↦ (hd q).differentiableAt)
    (fun q hq ↦ by rw [(hd q).fderiv]; exact hκ q ((hmem q).1 hq).1 ((hmem q).1 hq).2) h₀
    ((hmem p).2 ⟨hp, hp₂⟩)
  have hp' : p - (0, p.2) = (p.1, 0) := by ext <;> simp
  simpa [hseg p.2 hp₂, hp', Prod.norm_def] using this

/-- Near a point with `|x| < 1 / 2`, the nearest integer is `0`, so the segment straightening is
given by the weight `χ(x / ε)`. -/
private theorem stripSegmentStraightening_eventuallyEq {p : ℝ × ℝ} (hp : |p.1| < 1 / 2) :
    stripSegmentStraightening h χ ε t =ᶠ[𝓝 p] fun q ↦ q + (1 - t * χ (q.1 / ε)) • (h q - q) := by
  have hr : round p.1 = 0 :=
    round_eq_zero_iff.2 ⟨by linarith [(abs_lt.1 hp).1], (abs_lt.1 hp).2⟩
  have hp' : |p.1 - round p.1| < 1 / 2 := by simpa [hr] using hp
  filter_upwards [(continuous_fst.tendsto p).eventually (eventually_round_eq hp')] with q hq
  simp [stripSegmentStraightening_apply, hq, hr]

/-- The derivative of `H_t - id` near the segment `{0} × [0, 1]`, bounded by the two terms of the
product rule. -/
private theorem exists_hasFDerivAt_sub_id (hh : ContDiff ℝ 1 h) (hχ : ContDiff ℝ 1 χ)
    {p : ℝ × ℝ} (hp : |p.1| < 1 / 2) :
    ∃ D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun q ↦ stripSegmentStraightening h χ ε t q - q) D p ∧
      ‖D‖ ≤ |1 - t * χ (p.1 / ε)| * ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ +
        |t| * |deriv χ (p.1 / ε)| * |ε|⁻¹ * ‖h p - p‖ := by
  set fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 / ε) (ε⁻¹ • fst) p :=
    (hasFDerivAt_fst.mul_const ε⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)
  have h₂ := (((hχ.differentiable one_ne_zero (p.1 / ε)).hasDerivAt.comp_hasFDerivAt p
    h₁).const_mul t).const_sub 1
  have h₃ := (hh.differentiable one_ne_zero p).hasFDerivAt.sub (hasFDerivAt_id p)
  refine ⟨_, (h₂.smul h₃).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [stripSegmentStraightening_eventuallyEq (h := h) (χ := χ) (ε := ε) (t := t)
      hp] with q hq
    simp [hq, comp_apply]
  · have hs : ‖fst‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simp [norm_smul]
    · simp only [ContinuousLinearMap.norm_smulRight_apply, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_inv, mul_assoc, Pi.sub_apply, id_eq]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hs

/-- Translating a point by minus its nearest integer conjugates the segment straightening of a map
commuting with the deck translations. -/
private theorem stripSegmentStraightening_eq_add_round
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0)) (p : ℝ × ℝ) :
    stripSegmentStraightening h χ ε t p =
      stripSegmentStraightening h χ ε t (p + (((-round p.1 : ℤ) : ℝ), 0)) +
        ((round p.1 : ℝ), 0) := by
  rw [← stripSegmentStraightening_add_int hper]
  congr 1
  ext <;> simp

/-- A point of the strip within `η` of its nearest integer `k` translates by `-k` into the band
`(-η, η) × [0, 1]` around the segment `{0} × [0, 1]`. -/
private theorem add_neg_round_mem_band {η : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ))) (hpη : |p.1 - round p.1| < η) :
    p + (((-round p.1 : ℤ) : ℝ), 0) ∈ Ioo (-η) η ×ˢ Icc (0 : ℝ) 1 :=
  ⟨by rw [mem_Ioo, ← abs_lt]; simpa [sub_eq_add_neg] using hpη, by simpa using hp.2⟩

section Band

variable {B η κ : ℝ}

/-- On a band `(-η, η) × [0, 1]`, `η ≤ 1 / 2`, on which the derivative of `h` is within `κ` of the
identity, the derivative of `H_t - id` is at most `κ (1 + B)`, where `B` bounds `|u| |χ'(u)|`. The
factor `1 / ε` of the derivative of `χ(x / ε)` is compensated by the bound `κ |x|` on the
displacement `h p - p`. -/
private theorem exists_hasFDerivAt_sub_id_norm_le (hh : ContDiff ℝ 1 h) (hχ : ContDiff ℝ 1 χ)
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hB : ∀ u, |u| * |deriv χ u| ≤ B) (hη : η ≤ 1 / 2)
    (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.1| < η) (hp₂ : p.2 ∈ Icc (0 : ℝ) 1) :
    ∃ D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ,
      HasFDerivAt (fun q ↦ stripSegmentStraightening h χ ε t q - q) D p ∧ ‖D‖ ≤ κ * (1 + B) := by
  obtain ⟨D, hD, hDle⟩ := exists_hasFDerivAt_sub_id (ε := ε) (t := t) hh hχ (hp.trans_le hη)
  refine ⟨D, hD, hDle.trans ?_⟩
  have hdisp := norm_sub_le_mul_abs_fst hh hseg hκ hp hp₂
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ p hp hp₂)
  have hu : |deriv χ (p.1 / ε)| * |ε|⁻¹ * |p.1| ≤ B := by
    calc |deriv χ (p.1 / ε)| * |ε|⁻¹ * |p.1| = |p.1 / ε| * |deriv χ (p.1 / ε)| := by
          rw [abs_div]; ring
      _ ≤ B := hB _
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  calc |1 - t * χ (p.1 / ε)| * ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ +
        |t| * |deriv χ (p.1 / ε)| * |ε|⁻¹ * ‖h p - p‖
      ≤ 1 * κ + 1 * |deriv χ (p.1 / ε)| * |ε|⁻¹ * (κ * |p.1|) := by
        gcongr
        · have hw := Icc.one_sub_mem (unitInterval.mul_mem ht (hχ01 (p.1 / ε)))
          exact (abs_of_nonneg hw.1).trans_le hw.2
        · exact hκ p hp hp₂
    _ = κ + κ * (|deriv χ (p.1 / ε)| * |ε|⁻¹ * |p.1|) := by ring
    _ ≤ κ * (1 + B) := by nlinarith

/-- Let the derivative of `h` be within `κ` of the identity on the band `(-η, η) × [0, 1]`,
`η ≤ 1 / 2`, with `κ (1 + B) ≤ 1 / 2` where `B` bounds `|u| |χ'(u)|`. Then `H_t` is injective on
the band, since `H_t - id` is `1 / 2`-Lipschitz there. -/
private theorem injOn_stripSegmentStraightening_band (hh : ContDiff ℝ 1 h) (hχ : ContDiff ℝ 1 χ)
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hB : ∀ u, |u| * |deriv χ u| ≤ B) (hη : η ≤ 1 / 2)
    (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (stripSegmentStraightening h χ ε t) (Ioo (-η) η ×ˢ Icc 0 1) := by
  have hmem : ∀ r : ℝ × ℝ, r ∈ Ioo (-η) η ×ˢ Icc (0 : ℝ) 1 → |r.1| < η ∧ r.2 ∈ Icc (0 : ℝ) 1 :=
    fun r hr ↦ ⟨abs_lt.2 (mem_Ioo.1 hr.1), hr.2⟩
  choose! D hDf hDle using fun (r : ℝ × ℝ) (hr : |r.1| < η ∧ r.2 ∈ Icc (0 : ℝ) 1) ↦
    exists_hasFDerivAt_sub_id_norm_le (ε := ε) hh hχ hseg hχ01 hB hη hκ ht hr.1 hr.2
  have hlip : LipschitzOnWith (1 / 2) (fun q ↦ stripSegmentStraightening h χ ε t q - q)
      (Ioo (-η) η ×ˢ Icc (0 : ℝ) 1) :=
    ((convex_Ioo (-η) η).prod (convex_Icc (0 : ℝ) 1)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun r hr ↦ (hDf r (hmem r hr)).hasFDerivWithinAt) fun r hr ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        simpa using (hDle r (hmem r hr)).trans hκB
  have happ : ApproximatesLinearOn (stripSegmentStraightening h χ ε t)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
      (Ioo (-η) η ×ˢ Icc 0 1) (1 / 2) := fun p hp q hq ↦ by
    simpa [sub_sub_sub_comm] using hlip.norm_sub_le hp hq
  exact happ.injOn (Or.inr (by norm_num))

/-- Under the hypotheses of `injOn_stripSegmentStraightening_band`, the differential of `H_t` is
invertible on the band `(-η, η) × [0, 1]`, being within `1 / 2` of the identity. -/
private theorem isInvertible_fderiv_stripSegmentStraightening_band (hh : ContDiff ℝ 1 h)
    (hχ : ContDiff ℝ 1 χ) (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y))
    (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1) (hB : ∀ u, |u| * |deriv χ u| ≤ B) (hη : η ≤ 1 / 2)
    (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.1| < η)
    (hp₂ : p.2 ∈ Icc (0 : ℝ) 1) :
    (fderiv ℝ (stripSegmentStraightening h χ ε t) p).IsInvertible := by
  obtain ⟨D, hDp, hDle⟩ :=
    exists_hasFDerivAt_sub_id_norm_le (ε := ε) hh hχ hseg hχ01 hB hη hκ ht hp hp₂
  have hH : HasFDerivAt (stripSegmentStraightening h χ ε t)
      (D + ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hDp.add (hasFDerivAt_id p)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp)
  rw [hH.fderiv]
  refine ContinuousLinearMap.isInvertible_of_norm_sub_lt (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) ?_
  rw [← NNReal.coe_lt_coe]
  simpa [ContinuousLinearMap.norm_id] using
    (hDle.trans hκB).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)

/-- Under the hypotheses of `injOn_stripSegmentStraightening_band`, `H_t` at most doubles the
distance of a point of the band `(-η, η) × [0, 1]` to the line `x = 0`. -/
private theorem abs_fst_stripSegmentStraightening_le (hh : ContDiff ℝ 1 h)
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hB0 : 0 ≤ B) (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : |p.1| < η)
    (hp₂ : p.2 ∈ Icc (0 : ℝ) 1) :
    |(stripSegmentStraightening h χ ε t p).1| ≤ 2 * |p.1| := by
  have hdisp := norm_sub_le_mul_abs_fst hh hseg hκ hp hp₂
  have hκ1 : κ ≤ 1 := by nlinarith [(norm_nonneg _).trans (hκ p hp hp₂)]
  have hfst : |((1 - t * χ ((p.1 - round p.1) / ε)) • (h p - p)).1| ≤ |p.1| := by
    rw [Prod.smul_fst, smul_eq_mul, abs_mul]
    calc |1 - t * χ ((p.1 - round p.1) / ε)| * |(h p - p).1| ≤ 1 * (κ * |p.1|) := by
          gcongr
          · have hw := Icc.one_sub_mem (unitInterval.mul_mem ht (hχ01 ((p.1 - round p.1) / ε)))
            exact (abs_of_nonneg hw.1).trans_le hw.2
          · exact (norm_fst_le (h p - p)).trans hdisp
      _ ≤ 1 * (1 * |p.1|) := by gcongr
      _ = |p.1| := by ring
  calc |(stripSegmentStraightening h χ ε t p).1|
      ≤ |p.1| + |((1 - t * χ ((p.1 - round p.1) / ε)) • (h p - p)).1| := by
        rw [stripSegmentStraightening_apply, Prod.fst_add]
        exact abs_add_le _ _
    _ ≤ 2 * |p.1| := by linarith

/-- Under the hypotheses of `abs_fst_stripSegmentStraightening_le`, with `η ≤ 1 / 2`, `H_t` at
most doubles the distance of a point of the strip within `η` of its nearest integer `k` to the
line `x = k`. -/
private theorem abs_fst_stripSegmentStraightening_sub_round_le (hh : ContDiff ℝ 1 h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hB0 : 0 ≤ B) (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ))) (hpη : |p.1 - round p.1| < η) :
    |(stripSegmentStraightening h χ ε t p).1 - round p.1| ≤ 2 * |p.1 - round p.1| := by
  have hb := add_neg_round_mem_band hp hpη
  have := abs_fst_stripSegmentStraightening_le (ε := ε) hh hseg hχ01 hB0 hκ hκB ht
    (abs_lt.2 hb.1) hb.2
  rw [stripSegmentStraightening_eq_add_round hper p, Prod.fst_add]
  simpa [sub_eq_add_neg] using this

/-- Under the hypotheses of `injOn_stripSegmentStraightening_band`, with `η ≤ 1 / 4`, two points of
the strip within `η` of their nearest integers and with the same image under `H_t` are equal: they
are near the same segment, and their translates into the band around `x = 0` have the same image.
-/
private theorem eq_of_stripSegmentStraightening_eq_of_near (hh : ContDiff ℝ 1 h)
    (hχ : ContDiff ℝ 1 χ) (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hB : ∀ u, |u| * |deriv χ u| ≤ B) (hη : η ≤ 1 / 4)
    (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℝ}
    (hp : p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ))) (hq : q ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)))
    (hpη : |p.1 - round p.1| < η) (hqη : |q.1 - round q.1| < η)
    (hpq : stripSegmentStraightening h χ ε t p = stripSegmentStraightening h χ ε t q) : p = q := by
  have hB0 : 0 ≤ B := by simpa using hB 0
  have hkj : round p.1 = round q.1 := by
    have h₁ := abs_fst_stripSegmentStraightening_sub_round_le (ε := ε) hh hper hseg hχ01 hB0 hκ hκB
      ht hp hpη
    have h₂ := abs_fst_stripSegmentStraightening_sub_round_le (ε := ε) hh hper hseg hχ01 hB0 hκ hκB
      ht hq hqη
    rw [hpq] at h₁
    have hlt : |((round p.1 - round q.1 : ℤ) : ℝ)| < 1 := by
      push_cast
      calc |(round p.1 : ℝ) - round q.1|
          ≤ |(round p.1 : ℝ) - (stripSegmentStraightening h χ ε t q).1| +
              |(stripSegmentStraightening h χ ε t q).1 - round q.1| := abs_sub_le _ _ _
        _ = |(stripSegmentStraightening h χ ε t q).1 - round p.1| +
              |(stripSegmentStraightening h χ ε t q).1 - round q.1| := by
            rw [abs_sub_comm (round p.1 : ℝ)]
        _ < 1 := by linarith
    have := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    omega
  have hpq' : stripSegmentStraightening h χ ε t (p + (((-round p.1 : ℤ) : ℝ), 0)) +
      ((round p.1 : ℝ), 0) =
      stripSegmentStraightening h χ ε t (q + (((-round q.1 : ℤ) : ℝ), 0)) +
      ((round p.1 : ℝ), 0) := by
    rw [← stripSegmentStraightening_eq_add_round hper p, hpq,
      stripSegmentStraightening_eq_add_round hper q, hkj]
  have := injOn_stripSegmentStraightening_band hh hχ hseg hχ01 hB (hη.trans (by norm_num)) hκ hκB
    ht (add_neg_round_mem_band hp hpη) (add_neg_round_mem_band hq hqη) (add_right_cancel hpq')
  rw [hkj] at this
  exact add_right_cancel this

/-- Under the hypotheses of `injOn_stripSegmentStraightening_band`, the differential of `H_t` is
invertible at the points of the strip within `η` of their nearest integer: there it is the
differential at the translate into the band around `x = 0`. -/
private theorem isInvertible_fderiv_stripSegmentStraightening_near (hh : ContDiff ℝ 1 h)
    (hχ : ContDiff ℝ 1 χ) (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hB : ∀ u, |u| * |deriv χ u| ≤ B) (hη : η ≤ 1 / 2)
    (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ))) (hpη : |p.1 - round p.1| < η) :
    (fderiv ℝ (stripSegmentStraightening h χ ε t) p).IsInvertible := by
  have hb := add_neg_round_mem_band hp hpη
  have hper' := fderiv_add_fst_of_apply_add_eq_add (𝕜 := ℝ)
    (fun q ↦ stripSegmentStraightening_add_int (χ := χ) (ε := ε) (t := t) hper q (round p.1))
    (p.1 - round p.1) p.2
  rw [sub_add_cancel] at hper'
  rw [hper', show ((p.1 - round p.1, p.2) : ℝ × ℝ) = p + (((-round p.1 : ℤ) : ℝ), 0) by
    ext <;> simp [sub_eq_add_neg]]
  exact isInvertible_fderiv_stripSegmentStraightening_band hh hχ hseg hχ01 hB hη hκ hκB ht
    (abs_lt.2 hb.1) hb.2

end Band

/-! ### Away from the segments -/

/-- Where the weight is nonzero, the point lies within `R ε` of its nearest integer, for a profile
vanishing outside `(-R, R)`. -/
private theorem abs_sub_round_lt_of_ne_zero {R x : ℝ} (hχR : ∀ u, R ≤ |u| → χ u = 0)
    (hε : 0 < ε) (hx : χ ((x - round x) / ε) ≠ 0) : |x - round x| < R * ε := by
  by_contra hle
  refine hx (hχR _ ?_)
  rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
  exact not_lt.1 hle

/-- At the points at distance at least `η ≥ R ε` from the nearest integer, the segment
straightening is the map itself, for a profile vanishing outside `(-R, R)`. -/
private theorem stripSegmentStraightening_of_le_abs_sub_round {R η : ℝ}
    (hχR : ∀ u, R ≤ |u| → χ u = 0) (hε : 0 < ε) (hRη : R * ε ≤ η) {p : ℝ × ℝ}
    (hp : η ≤ |p.1 - round p.1|) : stripSegmentStraightening h χ ε t p = h p :=
  stripSegmentStraightening_of_eq_zero (by_contra fun hne ↦ by
    linarith [abs_sub_round_lt_of_ne_zero hχR hε hne])

/-- At a point at distance at least `η > R ε` from the nearest integer, the segment straightening
agrees with the map near the point, so its differential is invertible where that of the map is. -/
private theorem isInvertible_fderiv_stripSegmentStraightening_far {R η : ℝ}
    (hχR : ∀ u, R ≤ |u| → χ u = 0) (hε : 0 < ε) (hRη : R * ε < η) {p : ℝ × ℝ}
    (hpη : η ≤ |p.1 - round p.1|) (hinv : (fderiv ℝ h p).IsInvertible) :
    (fderiv ℝ (stripSegmentStraightening h χ ε t) p).IsInvertible := by
  have heq : stripSegmentStraightening h χ ε t =ᶠ[𝓝 p] h := by
    filter_upwards [(continuous_fst.tendsto p).eventually (eventually_weight_eq_zero hχR hε hRη
      fun j ↦ hpη.trans (round_le p.1 j))] with q hq
    exact stripSegmentStraightening_of_eq_zero hq
  rwa [heq.fderiv_eq]

/-! ### Separation from the segments -/

/-- A continuous map commuting with the deck translations, mapping the strip injectively into
itself and fixing the segment `{0} × [0, 1]`, keeps the points `q` of the strip with
`|q.1 - round q.1| ≥ η` at distance at least `m > 0` from the lines `x = k`, `k ∈ ℤ`. -/
private theorem exists_pos_le_abs_fst_sub (hh : Continuous h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y))
    (hmaps : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn h (univ ×ˢ Icc 0 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ m > 0, ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)), η ≤ |q.1 - round q.1| → ∀ k : ℤ,
      m ≤ |(h q).1 - k| := by
  rcases lt_or_ge (1 / 2) η with hη2 | hη2
  · exact ⟨1, one_pos, fun q _ hq ↦ absurd ((abs_sub_round q.1).trans_lt hη2) hq.not_gt⟩
  set Z := range ((↑) : ℤ → ℝ)
  have hZ : IsClosed Z := Int.isClosedEmbedding_coe_real.isClosed_range
  set K := Icc η (1 - η) ×ˢ Icc (0 : ℝ) 1
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_isMinOn
    ⟨(η, 0), ⟨left_mem_Icc.2 (by linarith), left_mem_Icc.2 zero_le_one⟩⟩
    ((Metric.continuous_infDist_pt Z).comp (continuous_fst.comp hh)).continuousOn
  refine ⟨Metric.infDist (h q₀).1 Z, (hZ.notMem_iff_infDist_pos (range_nonempty _)).1 ?_,
    fun q hq hqη k ↦ ?_⟩
  · -- A point of the image on a line `x = j` is the image of a point of the segment
    -- `{j} × [0, 1]`, which lies strictly between the lines `x = 0` and `x = 1` for no `j`.
    rintro ⟨j, hj⟩
    have hy := (hmaps ⟨mem_univ _, hq₀.2⟩).2
    have hfix : h ((j : ℝ), (h q₀).2) = ((j : ℝ), (h q₀).2) := by
      have := hper (0, (h q₀).2) j
      rw [hseg _ hy] at this
      simpa using this
    have hj' := congrArg Prod.fst (@hinj ((j : ℝ), (h q₀).2) ⟨mem_univ _, hy⟩ q₀
      ⟨mem_univ _, hq₀.2⟩ (by rw [hfix, hj]))
    have hj0 : (0 : ℤ) < j := by
      have : (0 : ℝ) < j := by linarith [hq₀.1.1]
      exact_mod_cast this
    have hj1 : j < 1 := by
      have : (j : ℝ) < 1 := by linarith [hq₀.1.2]
      exact_mod_cast this
    omega
  · -- Translate `q` by an integer into `K`.
    rw [abs_sub_round_eq_min] at hqη
    have hfr := le_min_iff.1 hqη
    have hqK : q + (((-⌊q.1⌋ : ℤ) : ℝ), 0) ∈ K := by
      refine ⟨⟨?_, ?_⟩, by simpa using hq.2⟩ <;>
        simp only [Prod.fst_add, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] <;>
        linarith [hfr.1, hfr.2]
    have hle := isMinOn_iff.1 hmin _ hqK
    simp only [comp_apply, hper, Prod.fst_add] at hle
    refine hle.trans ((Metric.infDist_le_dist_of_mem (mem_range_self (k - ⌊q.1⌋))).trans_eq ?_)
    rw [Real.dist_eq]
    push_cast
    congr 1
    ring

/-- A point within `η` of its nearest integer and a point at distance at least `η ≥ R ε` have
different images under `H_t`, for a profile vanishing outside `(-R, R)`, when `h` is injective on
the strip, `H_t` at most doubles the distance of the first kind of points to their segment, and `h`
keeps the second kind at distance at least `m ≥ 2 R ε` from the lines `x = k`. If the weight
vanishes at the first point, both images are images under `h`; otherwise the first image lies
within `2 R ε` of a line `x = k`, and the second does not. -/
private theorem eq_of_stripSegmentStraightening_eq_of_far {R η m : ℝ}
    (hinj : InjOn h (univ ×ˢ Icc 0 1)) (hχR : ∀ u, R ≤ |u| → χ u = 0) (hε : 0 < ε)
    (hRη : R * ε ≤ η) (hRεm : 2 * (R * ε) ≤ m)
    (hdisp : ∀ p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)), |p.1 - round p.1| < η →
      |(stripSegmentStraightening h χ ε t p).1 - round p.1| ≤ 2 * |p.1 - round p.1|)
    (hmh : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)), η ≤ |q.1 - round q.1| → ∀ k : ℤ,
      m ≤ |(h q).1 - k|)
    {p q : ℝ × ℝ} (hp : p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)))
    (hq : q ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ))) (hpη : |p.1 - round p.1| < η)
    (hqη : η ≤ |q.1 - round q.1|)
    (hpq : stripSegmentStraightening h χ ε t p = stripSegmentStraightening h χ ε t q) : p = q := by
  rw [stripSegmentStraightening_of_le_abs_sub_round hχR hε hRη hqη] at hpq
  by_cases hw : χ ((p.1 - round p.1) / ε) = 0
  · rw [stripSegmentStraightening_of_eq_zero hw] at hpq
    exact hinj hp hq hpq
  · have h₁ := hdisp p hp hpη
    have h₂ := abs_sub_round_lt_of_ne_zero hχR hε hw
    have h₃ := hmh q hq hqη (round p.1)
    rw [← hpq] at h₃
    linarith

/-! ### Injectivity -/

/-- The segment straightening at a fixed width `ε` and time `t ∈ [0, 1]`, given the constants of
the argument: `|u χ'(u)| ≤ B`, `χ` vanishes outside `(-R, R)`, the derivative of `h` is within
`κ` of the identity on the band `(-η, η) × [0, 1]` with `κ (1 + B) ≤ 1 / 2` and `η ≤ 1 / 4`, and
`h` keeps the points of the strip with `|x - round x| ≥ η` at distance at least `m` from the lines
`x = k`. If `2 R ε ≤ η` and `2 R ε ≤ m`, then `H_t` is injective near each segment, equal to `h`
away from them, and the two regions are separated; so it is injective on the strip, with
invertible differential wherever `h` has one. -/
private theorem injOn_stripSegmentStraightening_of_le {B R η κ m : ℝ} (hh : ContDiff ℝ 1 h)
    (hχ : ContDiff ℝ 1 χ) (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) (hinj : InjOn h (univ ×ˢ Icc 0 1))
    (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1) (hB : ∀ u, |u| * |deriv χ u| ≤ B)
    (hχR : ∀ u, R ≤ |u| → χ u = 0) (hη : η ≤ 1 / 4)
    (hκ : ∀ p : ℝ × ℝ, |p.1| < η → p.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ)
    (hκB : κ * (1 + B) ≤ 1 / 2)
    (hmh : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)), η ≤ |q.1 - round q.1| → ∀ k : ℤ,
      m ≤ |(h q).1 - k|)
    (hε : 0 < ε) (hRη : 2 * (R * ε) ≤ η) (hRεm : 2 * (R * ε) ≤ m) (hR : 0 < R)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (stripSegmentStraightening h χ ε t) (univ ×ˢ Icc 0 1) ∧
      ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible →
        (fderiv ℝ (stripSegmentStraightening h χ ε t) p).IsInvertible := by
  have hRpos : 0 < R * ε := mul_pos hR hε
  have hB0 : 0 ≤ B := by simpa using hB 0
  have hsep := fun p hp q hq hpη hqη hpq ↦ eq_of_stripSegmentStraightening_eq_of_far (t := t)
    hinj hχR hε (by linarith) hRεm (fun p hp hpη ↦
      abs_fst_stripSegmentStraightening_sub_round_le hh hper hseg hχ01 hB0 hκ hκB ht hp hpη)
    hmh (p := p) (q := q) hp hq hpη hqη hpq
  refine ⟨fun p hp q hq hpq ↦ ?_, fun p hp hinv ↦ ?_⟩
  · rcases lt_or_ge |p.1 - round p.1| η with hpη | hpη <;>
      rcases lt_or_ge |q.1 - round q.1| η with hqη | hqη
    · exact eq_of_stripSegmentStraightening_eq_of_near hh hχ hper hseg hχ01 hB hη hκ hκB ht hp hq
        hpη hqη hpq
    · exact hsep p hp q hq hpη hqη hpq
    · exact (hsep q hq p hp hqη hpη hpq.symm).symm
    · rw [stripSegmentStraightening_of_le_abs_sub_round hχR hε (by linarith) hpη,
        stripSegmentStraightening_of_le_abs_sub_round hχR hε (by linarith) hqη] at hpq
      exact hinj hp hq hpq
  · rcases lt_or_ge |p.1 - round p.1| η with hpη | hpη
    · exact isInvertible_fderiv_stripSegmentStraightening_near hh hχ hper hseg hχ01 hB
        (hη.trans (by norm_num)) hκ hκB ht hp hpη
    · exact isInvertible_fderiv_stripSegmentStraightening_far hχR hε (by linarith) hpη hinv

/-- **Straightening a map of the strip near the segments `ℤ × [0, 1]`.** Let `h` be a `C¹` map of
the plane commuting with the deck translations `(x, y) ↦ (x + k, y)`, mapping the strip
`ℝ × [0, 1]` injectively into itself, which fixes the segment `{0} × [0, 1]` pointwise and has
derivative the identity along it. Let `χ` be a `C¹` profile with compact support and values in
`[0, 1]`. Then for every small width `ε > 0` and every `t ∈ [0, 1]`, the segment straightening
`H_t (p) = p + (1 - t χ((x - round x) / ε)) (h p - p)` is injective on the strip, and its
differential at a point of the strip is invertible wherever that of `h` is. -/
theorem exists_pos_forall_injOn_stripSegmentStraightening (hh : ContDiff ℝ 1 h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y))
    (hedge : ∀ y ∈ Icc (0 : ℝ) 1, fderiv ℝ h (0, y) = ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hmaps : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn h (univ ×ˢ Icc 0 1))
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Icc (0 : ℝ) 1,
      InjOn (stripSegmentStraightening h χ ε t) (univ ×ˢ Icc 0 1) ∧
      ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible →
        (fderiv ℝ (stripSegmentStraightening h χ ε t) p).IsInvertible := by
  -- The constants of `injOn_stripSegmentStraightening_of_le`: `B` and `R` from the compact
  -- support of `χ`, then `κ`, the band width `η` and the separation `m`.
  obtain ⟨B, hB⟩ :=
    (continuous_id.mul (hχ.continuous_deriv le_rfl)).bounded_above_of_compact_support
      hχc.deriv.mul_left
  have hBu : ∀ u, |u| * |deriv χ u| ≤ B := fun u ↦ by simpa [abs_mul] using hB u
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨R₀, hR₀⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R, hR, hχR⟩ : ∃ R > 0, ∀ u, R ≤ |u| → χ u = 0 :=
    ⟨max R₀ 0 + 1, by positivity, fun u hu ↦ image_eq_zero_of_notMem_tsupport fun hu' ↦ by
      have := hR₀ hu'
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith [le_max_left R₀ 0]⟩
  obtain ⟨κ, hκ, hκB⟩ : ∃ κ > 0, κ * (1 + B) = 1 / 2 :=
    ⟨(2 * (1 + B))⁻¹, by positivity, by field_simp⟩
  obtain ⟨η₁, hη₁, hDh⟩ := exists_pos_forall_norm_fderiv_sub_id_lt hh hedge hκ
  obtain ⟨η, hη, hη4, hDh'⟩ : ∃ η > 0, η ≤ 1 / 4 ∧ ∀ p : ℝ × ℝ, |p.1| < η →
      p.2 ∈ Icc (0 : ℝ) 1 → ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ κ :=
    ⟨min η₁ (1 / 4), lt_min hη₁ (by norm_num), min_le_right _ _,
      fun p hp hp₂ ↦ (hDh p (hp.trans_le (min_le_left _ _)) hp₂).le⟩
  obtain ⟨m, hm, hmh⟩ := exists_pos_le_abs_fst_sub hh.continuous hper hseg hmaps hinj hη
  refine ⟨min (η / (2 * R)) (m / (2 * R)), lt_min (by positivity) (by positivity),
    fun ε hε t ht ↦ injOn_stripSegmentStraightening_of_le hh hχ hper hseg hinj hχ01 hBu hχR hη4
      hDh' hκB.le hmh hε.1 ?_ ?_ hR ht⟩
  · have := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * R)).1 (hε.2.trans (min_le_left _ _))
    linarith
  · have := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * R)).1 (hε.2.trans (min_le_right _ _))
    linarith

/-- **The isotopy straightening a map of the strip near the segments `ℤ × [0, 1]`.** Let `h` be a
`C^n` map of the plane, `n ≥ 1`, commuting with the deck translations `(x, y) ↦ (x + k, y)`,
mapping the strip `ℝ × [0, 1]` injectively into itself with invertible differential there, fixing
both boundary lines pointwise, and fixing the segment `{0} × [0, 1]` pointwise with derivative the
identity along it. Then for every `η > 0` there is a family `H_t` of
maps of the plane, `C^n` jointly in the time and the point, with `H_0 = h`, such that for
`t ∈ [0, 1]` each `H_t` commutes with the deck translations, fixes every point that `h` fixes,
restricts to a bijection of the strip with invertible differential there, and agrees with `h` at
the points `(x, y)` with `|x - round x| ≥ η`; and `H_1` is the identity on the strip near the
segments `ℤ × [0, 1]`, at the points with `|x - round x| ≤ δ` for some `δ > 0`. -/
theorem exists_isotopy_eq_self_near_strip_segments {n : ℕ∞} (hn : 1 ≤ n) (hh : ContDiff ℝ n h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (h₀ : ∀ x : ℝ, h (x, 0) = (x, 0)) (h₁ : ∀ x : ℝ, h (x, 1) = (x, 1))
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y))
    (hedge : ∀ y ∈ Icc (0 : ℝ) 1, fderiv ℝ h (0, y) = ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (hmaps : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1)) (hinj : InjOn h (univ ×ˢ Icc 0 1))
    (hinv : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).IsInvertible) {η : ℝ} (hη : 0 < η) :
    ∃ (H : ℝ → ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧ (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2) ∧
      H 0 = h ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∀ (p : ℝ × ℝ) (k : ℤ), H t (p + ((k : ℝ), 0)) = H t p + ((k : ℝ), 0)) ∧
        (∀ p : ℝ × ℝ, h p = p → H t p = p) ∧
        BijOn (H t) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧
        (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (H t) p).IsInvertible) ∧
        ∀ p : ℝ × ℝ, η ≤ |p.1 - round p.1| → H t p = h p) ∧
      ∀ p ∈ (univ ×ˢ Icc 0 1 : Set (ℝ × ℝ)), |p.1 - round p.1| ≤ δ → H 1 p = p := by
  -- The profile is a bump equal to `1` on `[-1, 1]` and vanishing outside `(-2, 2)`, and the
  -- width is small enough for injectivity, for smoothness, and to stay within `η` of the segments.
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb01 : ∀ u, b u ∈ Icc (0 : ℝ) 1 := fun u ↦ ⟨b.nonneg, b.le_one⟩
  have hb2 : ∀ u, 2 ≤ |u| → b u = 0 := fun u hu ↦ by
    rw [← Function.notMem_support, b.support_eq, Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs]
    exact hu.not_gt
  have hb1 : ∀ u, |u| ≤ 1 → b u = 1 := fun u hu ↦
    b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
  obtain ⟨ε₀, hε₀, hinjH⟩ := exists_pos_forall_injOn_stripSegmentStraightening
    (hh.of_le (by exact_mod_cast hn)) hper hseg hedge hmaps hinj b.contDiff b.hasCompactSupport hb01
  have hε1 : min (min ε₀ (η / 2)) (1 / 8) ≤ min ε₀ (η / 2) := min_le_left _ _
  have hε2 : min (min ε₀ (η / 2)) (1 / 8) ≤ 1 / 8 := min_le_right _ _
  have hεε₀ : min (min ε₀ (η / 2)) (1 / 8) ∈ Ioc 0 ε₀ :=
    ⟨lt_min (lt_min hε₀ (by positivity)) (by norm_num), hε1.trans (min_le_left _ _)⟩
  have hεη : 2 * min (min ε₀ (η / 2)) (1 / 8) ≤ η := by
    linarith [hε1.trans (min_le_right ε₀ (η / 2))]
  have hε8 : 2 * min (min ε₀ (η / 2)) (1 / 8) < 1 / 2 := by linarith
  generalize min (min ε₀ (η / 2)) (1 / 8) = ε at hεε₀ hεη hε8
  have hε := hεε₀.1
  refine ⟨fun t ↦ stripSegmentStraightening h b ε t, ε, hε,
    contDiff_stripSegmentStraightening (F := fun _ ↦ h) (σ := id) (hh.comp contDiff_snd)
      b.contDiff contDiff_id hb2 hε hε8,
    stripSegmentStraightening_zero _ _ _, fun t ht ↦ ?_, fun p _ hpδ ↦ ?_⟩
  · obtain ⟨hinjt, hinvt⟩ := hinjH ε hεε₀ t ht
    refine ⟨fun p k ↦ stripSegmentStraightening_add_int hper p k,
      fun p hp ↦ stripSegmentStraightening_of_apply_eq hp,
      bijOn_univ_prod_Icc_of_add_int_of_injOn
        (contDiff_stripSegmentStraightening_apply hh b.contDiff hb2 hε hε8 t).continuous
        (fun p k ↦ stripSegmentStraightening_add_int hper p k)
        (fun x ↦ stripSegmentStraightening_of_apply_eq (h₀ x))
        (fun x ↦ stripSegmentStraightening_of_apply_eq (h₁ x))
        (mapsTo_stripSegmentStraightening hmaps hb01 ht) hinjt,
      fun p hp ↦ hinvt p hp (hinv p hp), fun p hp ↦ stripSegmentStraightening_of_eq_zero
        (hb2 _ ?_)⟩
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
    linarith
  · exact stripSegmentStraightening_one_of_eq_one
      (hb1 _ (by rwa [abs_div, abs_of_pos hε, div_le_one hε]))

end TauCeti
