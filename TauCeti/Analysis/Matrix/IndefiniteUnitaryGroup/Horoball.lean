/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Complex.SiegelDomain
public import TauCeti.Analysis.InnerProductSpace.Euclidean.BallDist
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Isometry

/-!
# Horoballs of the unit ball

For a point `b` of the unit sphere of an inner product space over `ℝ` or `ℂ` (any `RCLike` field
`𝕜`), the **horospherical height** at `b` of a point `w` of the open unit ball is

`(1 - ‖w‖²) / ‖1 - ⟪b, w⟫‖²`,

and the **horoball** at `b` of level `c > 0` is the set of points of the open ball of height
greater than `c`. In the Siegel model of the complex ball, whose Cayley transform sends the pole
`b₀ = (0, 1)` to infinity, the height at `b₀` is the function `ρ(u, v) = Im v - ‖u‖²`, so the
horoballs at `b₀` are the sets `{ρ > c}`
(`TauCeti.siegelHeight_siegelCayley_eq_horosphericalHeight`). The definition here makes no choice
of an element sending `b` to `b₀`.

An element `g` of `U(1, q)` multiplies heights by a constant: the height of `g · w` at `g · b` is
`‖ballMapDenom g b‖²` times the height of `w` at `b`. So `g` maps the horoballs at `b` onto the
horoballs at `g · b`, and the stabilizer of `b` permutes the horoballs at `b`. This is also the
sense in which transporting the sets `{ρ > c}` to `b` by an element of `U(1, q)` is independent of
that element: the level changes by a positive factor.

## Main definitions

* `TauCeti.horosphericalHeight`: the height at a boundary point.
* `TauCeti.horoball`: the horoball at a boundary point of a given level.

## Main results

* `TauCeti.siegelHeight_siegelCayley_eq_horosphericalHeight`,
  `TauCeti.siegelCayley_image_horoball`: the comparison with the Siegel model.
* `TauCeti.horoball_subset_horoball_iff`: horoballs at a point are strictly nested.
* `TauCeti.iUnion_horoball` and `TauCeti.iInter_horoball`: they exhaust the ball as the level goes
  to `0`, and have empty intersection.
* `TauCeti.Matrix.indefiniteUnitaryGroup.horosphericalHeight_ballMap`: the transformation rule of
  the height.
* `TauCeti.abs_log_horosphericalHeight_sub_le`: the logarithm of the height is Lipschitz for the
  distance `TauCeti.ballDist`.
* `TauCeti.isLeast_ballDist_horosphericalHeight_eq`: the distance between the horospheres of
  heights `c` and `c'` is `|log (c' / c)| / √2`.
* `TauCeti.Matrix.indefiniteUnitaryGroup.image_ballMap_horoball`: `U(1, q)` maps horoballs to
  horoballs.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.exists_image_ballMap_horoball_eq`: the
  stabilizer of a boundary point permutes the horoballs at that point.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), Section 2.
* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.1.
-/

public section

open Matrix Metric Set
open scoped InnerProductSpace

namespace TauCeti

section Definition

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

variable (𝕜) in
/-- The **horospherical height** `(1 - ‖w‖²) / ‖1 - ⟪b, w⟫‖²` at a point `b` of the unit sphere of
a point `w` of the unit ball. -/
noncomputable def horosphericalHeight (b w : V) : ℝ :=
  (1 - ‖w‖ ^ 2) / ‖1 - ⟪b, w⟫_𝕜‖ ^ 2

theorem horosphericalHeight_def (b w : V) :
    horosphericalHeight 𝕜 b w = (1 - ‖w‖ ^ 2) / ‖1 - ⟪b, w⟫_𝕜‖ ^ 2 :=
  (rfl)

variable (𝕜) in
/-- The **horoball** at a point `b` of the unit sphere of level `c`: the points of the open unit
ball whose horospherical height at `b` is greater than `c`. -/
def horoball (b : V) (c : ℝ) : Set V :=
  {w | w ∈ ball 0 1 ∧ c < horosphericalHeight 𝕜 b w}

@[simp]
theorem mem_horoball {b w : V} {c : ℝ} :
    w ∈ horoball 𝕜 b c ↔ ‖w‖ < 1 ∧ c < horosphericalHeight 𝕜 b w := by
  rw [← mem_ball_zero_iff]
  rfl

theorem horoball_subset_ball (b : V) (c : ℝ) : horoball 𝕜 b c ⊆ ball 0 1 := fun _ hw ↦ hw.1

/-- The height is positive on the open ball. -/
theorem horosphericalHeight_pos {b w : V} (hb : ‖b‖ ≤ 1) (hw : ‖w‖ < 1) :
    0 < horosphericalHeight 𝕜 b w := by
  have h := one_sub_inner_ne_zero 𝕜 hb hw
  have hw' : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [horosphericalHeight_def]
  positivity

/-- The height along the radius from the origin to `b` is `(1 + r) / (1 - r)`. -/
theorem horosphericalHeight_smul_self {b : V} (hb : ‖b‖ = 1) {r : ℝ} (hr : r < 1) :
    horosphericalHeight 𝕜 b ((r : 𝕜) • b) = (1 + r) / (1 - r) := by
  have h : (1 : 𝕜) - ⟪b, (r : 𝕜) • b⟫_𝕜 = ((1 - r : ℝ) : 𝕜) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hb]
    simp
  have hr' : 1 - r ≠ 0 := by linarith
  rw [horosphericalHeight_def, h, norm_smul, hb, RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs,
    mul_one, sq_abs]
  field_simp
  ring

/-- The height along the unit speed geodesic line `s ↦ tanh (s / √2) • b` ending at `b` is
`exp (√2 * s)`. -/
theorem horosphericalHeight_tanh_smul_self {b : V} (hb : ‖b‖ = 1) (s : ℝ) :
    horosphericalHeight 𝕜 b ((Real.tanh (s / √2) : 𝕜) • b) = Real.exp (√2 * s) := by
  have hs : √2 * s = s / √2 - -(s / √2) := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  have hc := Real.cosh_pos (s / √2)
  rw [horosphericalHeight_smul_self hb (Real.tanh_lt_one _), hs, Real.exp_sub,
    ← Real.cosh_add_sinh, ← Real.cosh_sub_sinh, Real.tanh_eq_sinh_div_cosh, one_add_div hc.ne',
    one_sub_div hc.ne', div_div_div_cancel_right₀ hc.ne']

/-- Every positive number is the height of a point of the open ball. -/
theorem exists_horosphericalHeight_eq {b : V} (hb : ‖b‖ = 1) {c : ℝ} (hc : 0 < c) :
    ∃ w : V, ‖w‖ < 1 ∧ horosphericalHeight 𝕜 b w = c := by
  have h1 : (c - 1) / (c + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h2 : -1 < (c - 1) / (c + 1) := by rw [lt_div_iff₀ (by positivity)]; linarith
  refine ⟨(((c - 1) / (c + 1) : ℝ) : 𝕜) • b, ?_, ?_⟩
  · rw [norm_smul, hb, mul_one, RCLike.norm_ofReal]
    exact abs_lt.2 ⟨h2, h1⟩
  · rw [horosphericalHeight_smul_self hb h1]
    field_simp
    ring

variable (𝕜) in
/-- The height at `b` is continuous on the open ball. -/
theorem continuousOn_horosphericalHeight {b : V} (hb : ‖b‖ ≤ 1) :
    ContinuousOn (horosphericalHeight 𝕜 b) (ball 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦ ?_
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (one_sub_inner_ne_zero 𝕜 hb (mem_ball_zero_iff.1 hw)))

/-- Horoballs are open. -/
theorem isOpen_horoball {b : V} (hb : ‖b‖ ≤ 1) (c : ℝ) : IsOpen (horoball 𝕜 b c) :=
  (continuousOn_horosphericalHeight 𝕜 hb).isOpen_inter_preimage isOpen_ball isOpen_Ioi

/-- **Horoballs at a point are nested**: a higher level gives a smaller horoball. -/
theorem horoball_subset_horoball (b : V) {c c' : ℝ} (h : c' ≤ c) :
    horoball 𝕜 b c ⊆ horoball 𝕜 b c' :=
  fun _ hw ↦ ⟨hw.1, h.trans_lt hw.2⟩

/-- Horoballs of positive levels at a point of the unit sphere are nested according to their
levels, and in particular distinct levels give distinct horoballs. -/
theorem horoball_subset_horoball_iff {b : V} (hb : ‖b‖ = 1) {c c' : ℝ} (hc' : 0 < c') :
    horoball 𝕜 b c ⊆ horoball 𝕜 b c' ↔ c' ≤ c := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, horoball_subset_horoball b⟩
  obtain ⟨w, hw, hwc⟩ := exists_horosphericalHeight_eq (𝕜 := 𝕜) hb hc'
  exact lt_irrefl c' (hwc ▸ (mem_horoball.1 (h (mem_horoball.2 ⟨hw, hwc ▸ hlt⟩))).2)

/-- Horoballs are nonempty. -/
theorem horoball_nonempty {b : V} (hb : ‖b‖ = 1) (c : ℝ) : (horoball 𝕜 b c).Nonempty := by
  obtain ⟨w, hw, hwc⟩ := exists_horosphericalHeight_eq (𝕜 := 𝕜) hb
    (by positivity : 0 < |c| + 1)
  exact ⟨w, mem_horoball.2 ⟨hw, hwc ▸ (le_abs_self c).trans_lt (lt_add_one _)⟩⟩

/-- The horoballs of positive levels at a boundary point exhaust the open ball. -/
theorem iUnion_horoball {b : V} (hb : ‖b‖ ≤ 1) : ⋃ c > 0, horoball 𝕜 b c = ball 0 1 := by
  refine subset_antisymm (iUnion₂_subset fun c _ ↦ horoball_subset_ball b c) fun w hw ↦ ?_
  have h := horosphericalHeight_pos (𝕜 := 𝕜) hb (mem_ball_zero_iff.1 hw)
  exact mem_iUnion₂.2 ⟨_, half_pos h, hw, half_lt_self h⟩

/-- No point of the ball lies in all horoballs at a boundary point. -/
theorem iInter_horoball (b : V) : ⋂ c > 0, horoball 𝕜 b c = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  have h := (mem_iInter₂.1 hw (|horosphericalHeight 𝕜 b w| + 1) (by positivity)).2
  linarith [le_abs_self (horosphericalHeight 𝕜 b w)]

end Definition

/-! ### The Siegel model -/

section Siegel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The height at the pole is the height function of the Siegel domain**: for the pole
`b₀ = (0, 1)`, which the Cayley transform sends to infinity,
`ρ(C(w)) = (1 - ‖w‖²) / ‖1 - ⟪b₀, w⟫‖²`. -/
theorem siegelHeight_siegelCayley_eq_horosphericalHeight (w : WithLp 2 (E × ℂ)) :
    siegelHeight (siegelCayley w) = horosphericalHeight ℂ (WithLp.toLp 2 ((0 : E), (1 : ℂ))) w := by
  rw [siegelHeight_siegelCayley, horosphericalHeight_def]
  simp [WithLp.prod_inner_apply]

/-- **The Cayley transform maps the horoballs at the pole** onto the sets `{ρ > c}`. -/
theorem siegelCayley_image_horoball {c : ℝ} (hc : 0 ≤ c) :
    siegelCayley '' horoball ℂ (WithLp.toLp 2 ((0 : E), (1 : ℂ))) c = {p | c < siegelHeight p} := by
  refine subset_antisymm (image_subset_iff.2 fun w hw ↦ ?_) fun p hp ↦ ?_
  · rw [mem_preimage, mem_ofPred_eq, siegelHeight_siegelCayley_eq_horosphericalHeight]
    exact hw.2
  · rw [mem_ofPred_eq] at hp
    obtain ⟨w, hw, rfl⟩ := siegelCayley_image_ball.ge (mem_siegelDomain.2 (hc.trans_lt hp))
    exact ⟨w, ⟨hw, by rwa [← siegelHeight_siegelCayley_eq_horosphericalHeight]⟩, rfl⟩

end Siegel

namespace Matrix.indefiniteUnitaryGroup

open Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {g : GL (Fin 1 ⊕ q) 𝕜} {b w : EuclideanSpace 𝕜 q}

/-- **The transformation rule of the height**: for an element `g` of `U(1, q)`, the height at
`g · b` of `g · w` is `‖ballMapDenom g b‖²` times the height at `b` of `w`. -/
theorem horosphericalHeight_ballMap (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hb : ‖b‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) :
    horosphericalHeight 𝕜 (ballMap g b) (ballMap g w) =
      ‖ballMapDenom g b‖ ^ 2 * horosphericalHeight 𝕜 b w := by
  have hdb := ballMapDenom_ne_zero hg hb
  have hdw := ballMapDenom_ne_zero hg hw
  have h1 := norm_ne_zero_iff.2 hdb
  have h2 := norm_ne_zero_iff.2 hdw
  rw [horosphericalHeight_def, horosphericalHeight_def, one_sub_inner_ballMap hg hdb hdw,
    one_sub_norm_ballMap_sq hg hdw, norm_div, norm_mul, RCLike.norm_conj]
  field_simp

/-- **`U(1, q)` maps horoballs to horoballs**: the image under `g` of the horoball at `b` of level
`c` is the horoball at `g · b` of level `‖ballMapDenom g b‖² c`. -/
theorem image_ballMap_horoball (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hb : ‖b‖ ≤ 1)
    (c : ℝ) :
    ballMap g '' horoball 𝕜 b c = horoball 𝕜 (ballMap g b) (‖ballMapDenom g b‖ ^ 2 * c) := by
  have hd : 0 < ‖ballMapDenom g b‖ ^ 2 := by
    have := norm_pos_iff.2 (ballMapDenom_ne_zero hg hb)
    positivity
  refine subset_antisymm (image_subset_iff.2 fun w hw ↦ ⟨mapsTo_ballMap_ball hg hw.1, ?_⟩)
    fun w hw ↦ ?_
  · rw [horosphericalHeight_ballMap hg hb (mem_ball_zero_iff.1 hw.1).le]
    exact mul_lt_mul_of_pos_left hw.2 hd
  · have hw1 := (mem_ball_zero_iff.1 hw.1).le
    have hgw := ballMap_ballMap_inv_of_mem hg hw1
    have hball := mapsTo_ballMap_ball (inv_mem hg) hw.1
    refine ⟨ballMap g⁻¹ w, ⟨hball, ?_⟩, hgw⟩
    have h := hw.2
    rw [← hgw, horosphericalHeight_ballMap hg hb (mem_ball_zero_iff.1 hball).le] at h
    exact lt_of_mul_lt_mul_left h hd.le

end Matrix.indefiniteUnitaryGroup

section Lipschitz

open Matrix.GeneralLinearGroup Matrix.indefiniteUnitaryGroup

/-- At a point `b` of the unit sphere, the height of `w` is at most `exp (√2 * d(0, w))`. -/
private theorem log_horosphericalHeight_le {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]
    {b w : EuclideanSpace 𝕜 q} (hb : ‖b‖ = 1) (hw : ‖w‖ < 1) :
    Real.log (horosphericalHeight 𝕜 b w) ≤ √2 * ballDist 0 w := by
  have h0 := norm_nonneg w
  have h1 : 1 - ‖w‖ ≤ ‖1 - ⟪b, w⟫_𝕜‖ := by
    have h := norm_sub_norm_le (1 : 𝕜) ⟪b, w⟫_𝕜
    have h' := norm_inner_le_norm (𝕜 := 𝕜) b w
    rw [norm_one] at h
    rw [hb, one_mul] at h'
    linarith
  have h2 : √2 * ballDist 0 w = Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
    rw [ballDist_zero_left, ← mul_assoc, Real.mul_self_sqrt zero_le_two,
      Real.artanh_eq_half_log ⟨by linarith, hw.le⟩]
    ring
  rw [h2, horosphericalHeight_def]
  refine Real.log_le_log (by rw [← horosphericalHeight_def]; exact horosphericalHeight_pos hb.le hw)
    ?_
  calc (1 - ‖w‖ ^ 2) / ‖1 - ⟪b, w⟫_𝕜‖ ^ 2 ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 := by
        have : 0 < 1 - ‖w‖ := by linarith
        gcongr
        nlinarith
    _ = (1 + ‖w‖) / (1 - ‖w‖) := by
        have : 1 - ‖w‖ ≠ 0 := by linarith
        field_simp
        ring

/-- **The logarithm of the height is Lipschitz for the distance on the ball**: at a point `b` of the
unit sphere, `|log h(w') - log h(w)| ≤ √2 * d(w, w')`. So the horospheres of heights `c` and `c'`
have distance at least `|log (c' / c)| / √2`. -/
theorem abs_log_horosphericalHeight_sub_le {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]
    {b w w' : EuclideanSpace 𝕜 q} (hb : ‖b‖ = 1) (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    |Real.log (horosphericalHeight 𝕜 b w') - Real.log (horosphericalHeight 𝕜 b w)| ≤
      √2 * ballDist w w' := by
  classical
  -- By symmetry one inequality is enough; move the first point to the origin.
  have key {w w' : EuclideanSpace 𝕜 q} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
      Real.log (horosphericalHeight 𝕜 b w') - Real.log (horosphericalHeight 𝕜 b w) ≤
        √2 * ballDist w w' := by
    obtain ⟨g, rfl⟩ := exists_ballMap_zero_eq hw
    obtain ⟨x, hx, rfl⟩ := surjOn_ballMap_ball g.property (mem_ball_zero_iff.2 hw')
    obtain ⟨a, ha, rfl⟩ : ∃ a, ‖a‖ = 1 ∧ ballMap (g : GL (Fin 1 ⊕ q) 𝕜) a = b := by
      refine ⟨ballMap (g : GL (Fin 1 ⊕ q) 𝕜)⁻¹ b, ?_, ballMap_ballMap_inv_of_mem g.property hb.le⟩
      exact mem_sphere_zero_iff_norm.1
        (mapsTo_ballMap_sphere (inv_mem g.property) (mem_sphere_zero_iff_norm.2 hb))
    rw [mem_ball_zero_iff] at hx
    have h0 : ‖(0 : EuclideanSpace 𝕜 q)‖ < 1 := by simp
    have hd := norm_ne_zero_iff.2 (ballMapDenom_ne_zero g.property ha.le)
    rw [horosphericalHeight_ballMap g.property ha.le hx.le,
      horosphericalHeight_ballMap g.property ha.le h0.le,
      ballDist_ballMap g.property (ballMapDenom_ne_zero g.property h0.le)
        (ballMapDenom_ne_zero g.property hx.le),
      Real.log_mul (pow_ne_zero 2 hd) (horosphericalHeight_pos ha.le hx).ne',
      Real.log_mul (pow_ne_zero 2 hd) (horosphericalHeight_pos ha.le h0).ne',
      horosphericalHeight_def a 0]
    simpa using log_horosphericalHeight_le ha hx
  refine abs_sub_le_iff.2 ⟨key hw hw', ?_⟩
  rw [ballDist_comm]
  exact key hw' hw

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] {b w : EuclideanSpace 𝕜 q} {c c' : ℝ}

/-- From every point `w` of the ball, some point of prescribed height `c'` at `b` has distance
`|log (c' / c)| / √2`, where `c` is the height of `w`. No point of height `c'` is closer to `w`, by
`TauCeti.abs_log_horosphericalHeight_sub_le`. -/
theorem exists_horosphericalHeight_eq_and_ballDist_eq (hb : ‖b‖ = 1) (hw : ‖w‖ < 1)
    (hc' : 0 < c') :
    ∃ w' : EuclideanSpace 𝕜 q, ‖w'‖ < 1 ∧ horosphericalHeight 𝕜 b w' = c' ∧
      ballDist w w' = |Real.log (c' / horosphericalHeight 𝕜 b w)| / √2 := by
  classical
  -- Move `w` to the origin, and follow the radius ending at the image `a` of `b`.
  obtain ⟨g, rfl⟩ := exists_ballMap_zero_eq hw
  obtain ⟨a, ha, rfl⟩ : ∃ a, ‖a‖ = 1 ∧ ballMap (g : GL (Fin 1 ⊕ q) 𝕜) a = b :=
    ⟨ballMap (g : GL (Fin 1 ⊕ q) 𝕜)⁻¹ b, mem_sphere_zero_iff_norm.1
      (mapsTo_ballMap_sphere (inv_mem g.property) (mem_sphere_zero_iff_norm.2 hb)),
      ballMap_ballMap_inv_of_mem g.property hb.le⟩
  have h0 : ‖(0 : EuclideanSpace 𝕜 q)‖ < 1 := by simp
  have hk : 0 < ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) a‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (ballMapDenom_ne_zero g.property ha.le)) 2
  have hh0 : horosphericalHeight 𝕜 a 0 = 1 := by simp [horosphericalHeight_def]
  rw [horosphericalHeight_ballMap g.property ha.le h0.le, hh0, mul_one]
  set k := ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) a‖ ^ 2
  set s := Real.log (c' / k) / √2 with hs
  have hx : ‖(Real.tanh (s / √2) : 𝕜) • a‖ < 1 := by
    rw [norm_smul, ha, mul_one, RCLike.norm_ofReal]
    exact Real.abs_tanh_lt_one _
  refine ⟨ballMap (g : GL (Fin 1 ⊕ q) 𝕜) ((Real.tanh (s / √2) : 𝕜) • a),
    mem_ball_zero_iff.1 (mapsTo_ballMap_ball g.property (mem_ball_zero_iff.2 hx)), ?_, ?_⟩
  · rw [horosphericalHeight_ballMap g.property ha.le hx.le, horosphericalHeight_tanh_smul_self ha,
      hs, mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity),
      mul_div_cancel₀ _ hk.ne']
  · have h := ballDist_tanh_smul (𝕜 := 𝕜) ha 0 s
    rw [zero_div, Real.tanh_zero, RCLike.ofReal_zero, zero_smul, zero_sub, abs_neg] at h
    rw [ballDist_ballMap g.property (ballMapDenom_ne_zero g.property h0.le)
      (ballMapDenom_ne_zero g.property hx.le), h, hs, abs_div, abs_of_pos (by positivity : 0 < √2)]

/-- **The distance between two horospheres** at a point `b` of the unit sphere: the least distance
of a point of height `c` and a point of height `c'` is `|log (c' / c)| / √2`. -/
theorem isLeast_ballDist_horosphericalHeight_eq (hb : ‖b‖ = 1) (hc : 0 < c) (hc' : 0 < c') :
    IsLeast {d | ∃ w w' : EuclideanSpace 𝕜 q, (‖w‖ < 1 ∧ horosphericalHeight 𝕜 b w = c) ∧
      (‖w'‖ < 1 ∧ horosphericalHeight 𝕜 b w' = c') ∧ ballDist w w' = d}
      (|Real.log (c' / c)| / √2) := by
  constructor
  · obtain ⟨w, hw, rfl⟩ := exists_horosphericalHeight_eq (𝕜 := 𝕜) hb hc
    obtain ⟨w', hw', hwc', hd⟩ := exists_horosphericalHeight_eq_and_ballDist_eq hb hw hc'
    exact ⟨w, w', ⟨hw, rfl⟩, ⟨hw', hwc'⟩, hd⟩
  · rintro _ ⟨w, w', ⟨hw, rfl⟩, ⟨hw', rfl⟩, rfl⟩
    rw [div_le_iff₀' (by positivity), Real.log_div hc'.ne' hc.ne']
    exact abs_log_horosphericalHeight_sub_le hb hw hw'

end Lipschitz

namespace Matrix.ProjectiveIndefiniteUnitaryGroup

open Matrix.GeneralLinearGroup Matrix.indefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]

/-- **The stabilizer of a boundary point permutes the horoballs at that point**: an element maps
the horoball of level `c` onto the horoball of level `k * c`, for a factor `k > 0` independent
of `c`. -/
theorem exists_image_ballMap_horoball_eq {b : sphere (0 : EuclideanSpace 𝕜 q) 1}
    {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈
      MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) b) :
    ∃ k : ℝ, 0 < k ∧ ∀ c, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) '' horoball 𝕜 (b : EuclideanSpace 𝕜 q) c =
      horoball 𝕜 (b : EuclideanSpace 𝕜 q) (k * c) := by
  have hb : ‖(b : EuclideanSpace 𝕜 q)‖ ≤ 1 := by simp
  have := norm_pos_iff.2 (ballMapDenom_ne_zero g.property hb)
  exact ⟨‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖ ^ 2, by positivity, fun c ↦ by
    rw [image_ballMap_horoball g.property hb, mk_mem_stabilizer_sphere_iff.1 hg]⟩

end Matrix.ProjectiveIndefiniteUnitaryGroup

end TauCeti
