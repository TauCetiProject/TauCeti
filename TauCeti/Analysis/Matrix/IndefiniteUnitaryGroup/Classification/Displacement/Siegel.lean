/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Siegel
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Siegel.Distance
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Displacement.Ray
import TauCeti.Analysis.SpecialFunctions.Arsinh

/-!
# Displacement estimates in the Siegel domain

Let `e` be a unitary splitting of the coordinates of the complex unit ball, with pole `b`, and let
the parabolic group `P = N ⋊ (M × A)` of the Siegel domain act on the ball through
`TauCeti.SiegelParabolic.toProjective`. In the coordinates of the Siegel domain the invariant
distance is, by `TauCeti.cosh_dist_div_sq_eq_siegelKernel`,

`cosh (d(x, y) / √2) ^ 2 = ‖K(x, y)‖ ^ 2 / (ρ(x) * ρ(y))`,

where `ρ` is the height and `K` is the kernel `TauCeti.siegelKernel`. So the displacement
`d(p • x, x)` of an element of `P` is an elementary function of the coordinates of `x`.

The displacement of the vertical translation by `t` is `√2 * arsinh (|t| / (2 * ρ))`, which depends
only on the height. Along a vertical ray `y ↦ (u, v + i y)`, the displacement of an element with
dilation factor `s` tends to `√2 * |log s|`, so to `0` for a parabolic element.

For a parabolic element `γ` with fixed point `b`, the points of small displacement lie deep in the
horoballs at `b`: for every `c` there is `ε > 0` such that `d(γ • x, x) < ε` implies `ρ(x) > c`.
The displacement of a Heisenberg translation which is not vertical is not bounded on a horosphere,
so there is no such inclusion in the other direction.

## Main results

All declarations are in the namespace `TauCeti`.

* `SiegelHeisenberg.cosh_dist_toProjective_of_smul_div_sq`: the displacement of a Heisenberg
  translation.
* `SiegelHeisenberg.dist_toProjective_of_zero_smul`: the displacement of a vertical
  translation.
* `SiegelHeisenberg.dist_toProjective_of_smul_of_four_mul_im_inner_eq`: the displacement of a
  Heisenberg translation at the points of a horosphere where it is smallest.
* `SiegelHeisenberg.eventually_forall_dist_toProjective_smul_lt`: a Heisenberg translation has small
  displacement at the points of large height and bounded horizontal coordinate.
* `SiegelParabolic.tendsto_dist_toProjective_smul`: the displacement along a vertical ray.
* `Matrix.ProjectiveIndefiniteUnitaryGroup.exists_forall_dist_smul_lt_mem_horoball`: the points of
  small displacement of an element without fixed point in the ball lie in a given horoball.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open Complex Filter Metric Topology WithLp
open scoped InnerProductSpace
open TauCeti.Matrix TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

namespace TauCeti

attribute [local instance] trivialMulDistribMulAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {q : Type*} [Fintype q] [DecidableEq q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-! ### Heisenberg translations -/

namespace SiegelHeisenberg

/-- **The displacement of a Heisenberg translation** by `(a, t)` at a point with horizontal
coordinate `u` and height `ρ`:
`cosh (d / √2) ^ 2 = ((ρ + ‖a‖ ^ 2 / 2) ^ 2 + (2 * Im ⟪a, u⟫ - t / 2) ^ 2) / ρ ^ 2`. -/
theorem cosh_dist_toProjective_of_smul_div_sq (a : E) (t : ℝ) (x : HyperbolicBall ℂ q) :
    Real.cosh (dist (toProjective e (.of a t) • x) x / √2) ^ 2 =
      ((siegelHeight (siegelCayley (e x.toBall)) + ‖a‖ ^ 2 / 2) ^ 2 +
        (2 * (⟪a, (siegelCayley (e x.toBall)).1⟫_ℂ).im - t / 2) ^ 2) /
          siegelHeight (siegelCayley (e x.toBall)) ^ 2 := by
  rw [dist_comm, cosh_dist_div_sq_eq_siegelKernel e, HyperbolicBall.toBall_smul,
    siegelCayley_toProjective_smul, siegelHeight_smul, ← sq]
  generalize siegelCayley (e x.toBall) = z
  have hre : (siegelKernel z (of a t • z)).re = siegelHeight z + ‖a‖ ^ 2 / 2 := by
    rw [re_siegelKernel, siegelHeight_smul, of_smul, sub_add_cancel_left, norm_neg]
    ring
  have him : (siegelKernel z (of a t • z)).im = 2 * (⟪a, z.1⟫_ℂ).im - t / 2 := by
    have h1 : (⟪z.1, z.1⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) z.1
    have h2 : (⟪z.1, a⟫_ℂ).im = -(⟪a, z.1⟫_ℂ).im := by
      rw [← inner_conj_symm z.1 a, conj_im]
    have h3 : (z.2 + 2 * I * ⟪a, z.1⟫_ℂ + I * ‖a‖ ^ 2 + t).re =
        z.2.re - 2 * (⟪a, z.1⟫_ℂ).im + t := by
      simp [← ofReal_pow]
      ring
    rw [im_siegelKernel, of_smul, h3, inner_add_right, add_im, h1, h2]
    ring
  rw [← hre, ← him, ← normSq_eq_norm_sq, normSq_apply]
  ring

/-- **The displacement of a vertical translation** by `t` depends only on the height `ρ`: it is
`√2 * arsinh (|t| / (2 * ρ))`. -/
theorem dist_toProjective_of_zero_smul (t : ℝ) (x : HyperbolicBall ℂ q) :
    dist (toProjective e (.of 0 t) • x) x =
      √2 * Real.arsinh (|t| / (2 * siegelHeight (siegelCayley (e x.toBall)))) := by
  have hρ := mem_siegelDomain.1
    (indefiniteUnitaryGroup.siegelCayley_apply_mem_siegelDomain e x.toBall.property)
  have h := cosh_dist_toProjective_of_smul_div_sq e 0 t x
  set ρ := siegelHeight (siegelCayley (e x.toBall))
  set d := dist (toProjective e (.of 0 t) • x) x with hd
  have hsinh : Real.sinh (d / √2) = |t| / (2 * ρ) := by
    refine (pow_left_inj₀ (Real.sinh_nonneg_iff.2 (by positivity)) (by positivity)
      two_ne_zero).1 ?_
    rw [Real.cosh_sq, ← eq_sub_iff_add_eq] at h
    rw [h, div_pow, sq_abs]
    simp
    field_simp
    ring
  rw [← hsinh, Real.arsinh_sinh, mul_div_cancel₀ _ (by positivity)]

/-- **The displacement of a Heisenberg translation where it is smallest on a horosphere**: at a
point with horizontal coordinate `u` and height `ρ` the translation by `(a, 4 * Im ⟪a, u⟫)` has
displacement `2 * √2 * arsinh (‖a‖ / (2 * √ρ))`. For the translation by `(a, 0)` this applies to the
points `(0, v)`. -/
theorem dist_toProjective_of_smul_of_four_mul_im_inner_eq {a : E} {t : ℝ} {x : HyperbolicBall ℂ q}
    (h : 4 * (⟪a, (siegelCayley (e x.toBall)).1⟫_ℂ).im = t) :
    dist (toProjective e (.of a t) • x) x =
      2 * √2 * Real.arsinh (‖a‖ / (2 * √(siegelHeight (siegelCayley (e x.toBall))))) := by
  have hρ := mem_siegelDomain.1
    (indefiniteUnitaryGroup.siegelCayley_apply_mem_siegelDomain e x.toBall.property)
  have hcosh := cosh_dist_toProjective_of_smul_div_sq e a t x
  have h0 : 2 * (⟪a, (siegelCayley (e x.toBall)).1⟫_ℂ).im - t / 2 = 0 := by linarith
  rw [h0, zero_pow two_ne_zero, add_zero, ← div_pow] at hcosh
  set ρ := siegelHeight (siegelCayley (e x.toBall))
  set d := dist (toProjective e (.of a t) • x) x
  have hd : d / √2 = 2 * Real.arsinh (‖a‖ / (2 * √ρ)) := by
    refine Real.cosh_injOn (Set.mem_Ici.2 (by positivity))
      (Set.mem_Ici.2 (mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.2 (by positivity)))) ?_
    rw [(pow_left_inj₀ (Real.cosh_pos _).le (by positivity) two_ne_zero).1 hcosh,
      Real.cosh_two_mul_arsinh, div_pow, mul_pow, Real.sq_sqrt hρ.le]
    field_simp
  rw [mul_right_comm, ← hd, div_mul_cancel₀ _ (by positivity)]

/-- **A Heisenberg translation has small displacement high up**, uniformly over the points whose
horizontal coordinate is bounded. The bound is needed, since the displacement of a translation which
is not vertical is not bounded on a horosphere. -/
theorem eventually_forall_dist_toProjective_smul_lt (n : SiegelHeisenberg E) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ C in atTop, ∀ x : HyperbolicBall ℂ q, ‖(siegelCayley (e x.toBall)).1‖ ≤ R →
      C ≤ siegelHeight (siegelCayley (e x.toBall)) → dist (toProjective e n • x) x < ε := by
  let A := ‖n.right.toAdd‖ ^ 2 / 2
  let B := 2 * (‖n.right.toAdd‖ * R) + |n.left.toAdd| / 2
  -- Above the height `C` the formula for the displacement is at most `(1 + A / C)² + (B / C)²`.
  have hlim : Tendsto (fun C : ℝ ↦ (1 + A / C) ^ 2 + (B / C) ^ 2) atTop (𝓝 1) := by
    have h (D : ℝ) : Tendsto (fun C : ℝ ↦ D / C) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      tendsto_id
    simpa using (((h A).const_add 1).pow 2).add ((h B).pow 2)
  have h1 : 1 < Real.cosh (ε / √2) ^ 2 :=
    one_lt_pow₀ (Real.one_lt_cosh.2 (by positivity)) two_ne_zero
  filter_upwards [hlim.eventually_lt_const h1, eventually_gt_atTop 0] with C hC hC0 x hxR hxC
  have hcosh := cosh_dist_toProjective_of_smul_div_sq e n.right.toAdd n.left.toAdd x
  rw [of_right_left] at hcosh
  generalize siegelCayley (e x.toBall) = z at hcosh hxR hxC
  have hρ : 0 < siegelHeight z := hC0.trans_le hxC
  have hB : |2 * (⟪n.right.toAdd, z.1⟫_ℂ).im - n.left.toAdd / 2| ≤ B := by
    refine (abs_sub _ _).trans (add_le_add ?_ (by rw [abs_div, abs_two]))
    rw [abs_mul, abs_two]
    gcongr
    exact (abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr))
  have hle : Real.cosh (dist (toProjective e n • x) x / √2) ^ 2 ≤
      (1 + A / C) ^ 2 + (B / C) ^ 2 := by
    rw [hcosh, add_div, ← div_pow, ← div_pow, add_div, div_self hρ.ne',
      ← sq_abs ((2 * _ - _) / _), abs_div, abs_of_pos hρ]
    have : 0 ≤ A := by positivity
    have hB0 := (abs_nonneg _).trans hB
    gcongr
  have h2 := Real.cosh_lt_cosh.1 (lt_of_pow_lt_pow_left₀ 2 (Real.cosh_pos _).le (hle.trans_lt hC))
  rwa [abs_of_nonneg (by positivity), abs_of_pos (by positivity),
    div_lt_div_iff_of_pos_right (by positivity)] at h2

end SiegelHeisenberg

namespace SiegelParabolic

/-! ### The displacement along vertical rays -/

/-- **The displacement along a vertical ray**: if `x y` has the coordinates `(u, v + i y)`, the
displacement at `x y` of an element of the parabolic group with dilation factor `s` tends to
`√2 * |log s|` as `y → ∞`. For the elements of `M ⬝ N`, and so for all parabolic ones, the limit is
`0`. -/
theorem tendsto_dist_toProjective_smul (p : SiegelParabolic E) {u : E} {v : ℂ}
    {x : ℝ → HyperbolicBall ℂ q}
    (hx : ∀ᶠ y in atTop, siegelCayley (e (x y).toBall) = (u, v + y * I)) :
    Tendsto (fun y ↦ dist (toProjective e p • x y) (x y)) atTop (𝓝 (√2 * |Real.log p.scale|)) := by
  -- The vertical ray is the translate by `n` of the radial line ending at the pole.
  let n : SiegelParabolic E := .inl (.of u v.re)
  let s (y : ℝ) := Real.log (siegelHeight (u, v) + y) / √2
  have hs : Tendsto s atTop atTop := (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ _ tendsto_id)).atTop_div_const (by positivity)
  have hray : ∀ᶠ y in atTop,
      x y = toProjective e n • HyperbolicBall.radialLine (siegelPole e) (s y) := by
    filter_upwards [hx, eventually_gt_atTop (-siegelHeight (u, v))] with y hy hy0
    refine siegelCayley_toBall_injective e ?_
    dsimp only
    rw [hy, HyperbolicBall.toBall_smul, siegelCayley_toProjective_smul,
      siegelCayley_toBall_radialLine_siegelPole, inl_smul, SiegelHeisenberg.of_smul,
      mul_div_cancel₀ _ (by positivity), Real.exp_log (by linarith)]
    refine Prod.ext (by simp) (Complex.ext (by simp [← ofReal_pow]) ?_)
    simp [← ofReal_pow]
    ring
  have hconj := (tendsto_dist_smul_radialLine
    (toProjective_smul_siegelPole e (n⁻¹ * p * n))).comp hs
  have hscale : (n⁻¹ * p * n).scale = p.scale := by simp [n]
  rw [translationLength_toProjective, hscale] at hconj
  refine hconj.congr' ?_
  filter_upwards [hray] with y hy
  rw [hy, Function.comp_apply]
  simpa using dist_conj_smul (toProjective e n)⁻¹ (toProjective e p)
    (HyperbolicBall.radialLine (siegelPole e) (s y))

/-! ### Points of small displacement -/

/-- If an element of `M ⬝ N` moves the horizontal coordinate of every point by at least `δ`, or
makes the imaginary part of the kernel at least `δ` in absolute value, its points of small
displacement have large height. -/
private theorem exists_forall_dist_lt_lt_siegelHeight
    {p : SiegelParabolic E} (hs : p.scale = 1) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z : E × ℂ, δ ≤ ‖(p • z).1 - z.1‖ ∨ δ ≤ |(siegelKernel z (p • z)).im|) {c : ℝ}
    (hc : 0 < c) : ∃ ε > 0, ∀ x : HyperbolicBall ℂ q, dist (toProjective e p • x) x < ε →
      c < siegelHeight (siegelCayley (e x.toBall)) := by
  refine ⟨√2 * Real.arsinh (min (δ / √c) (δ / c)),
    mul_pos (by positivity) (Real.arsinh_pos_iff.2 (by positivity)), fun x hx ↦ ?_⟩
  by_contra! hρc
  have hρ := mem_siegelDomain.1
    (indefiniteUnitaryGroup.siegelCayley_apply_mem_siegelDomain e x.toBall.property)
  have hsq := sinh_dist_div_sq_eq_siegelKernel e x (toProjective e p • x)
  rw [HyperbolicBall.toBall_smul, siegelCayley_toProjective_smul, siegelHeight_smul, hs, one_pow,
    one_mul, dist_comm] at hsq
  have hlt : Real.sinh (dist (toProjective e p • x) x / √2) < min (δ / √c) (δ / c) := by
    rw [← Real.sinh_arsinh (min (δ / √c) (δ / c)), Real.sinh_lt_sinh, div_lt_iff₀' (by positivity)]
    exact hx
  have hsinh0 : 0 ≤ Real.sinh (dist (toProjective e p • x) x / √2) :=
    Real.sinh_nonneg_iff.2 (by positivity)
  have h1 := pow_lt_pow_left₀ (hlt.trans_le (min_le_left _ _)) hsinh0 two_ne_zero
  have h2 := pow_lt_pow_left₀ (hlt.trans_le (min_le_right _ _)) hsinh0 two_ne_zero
  rw [div_pow, Real.sq_sqrt hc.le, lt_div_iff₀ hc] at h1
  rw [div_pow, lt_div_iff₀ (by positivity)] at h2
  have hre := re_siegelKernel (siegelCayley (e x.toBall)) (p • siegelCayley (e x.toBall))
  rw [siegelHeight_smul, hs, one_pow, one_mul, norm_sub_rev] at hre
  have hz := h (siegelCayley (e x.toBall))
  set ρ := siegelHeight (siegelCayley (e x.toBall))
  set K := siegelKernel (siegelCayley (e x.toBall)) (p • siegelCayley (e x.toBall))
  set r := ‖(p • siegelCayley (e x.toBall)).1 - (siegelCayley (e x.toBall)).1‖
  set S := Real.sinh (dist (toProjective e p • x) x / √2) ^ 2
  have hS0 : 0 ≤ S := sq_nonneg _
  have hK : S * ρ ^ 2 = ρ * r ^ 2 + r ^ 4 / 4 + K.im ^ 2 := by
    have : ‖K‖ ^ 2 = K.re ^ 2 + K.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [hsq, this, hre]
    field_simp
    ring
  rcases hz with hr | hi
  · have hr2 : δ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hδ.le hr 2
    have h3 : ρ * δ ^ 2 ≤ ρ * (S * ρ) := by
      nlinarith [mul_le_mul_of_nonneg_left hr2 hρ.le, sq_nonneg K.im, sq_nonneg (r ^ 2)]
    nlinarith [le_of_mul_le_mul_left h3 hρ, mul_le_mul_of_nonneg_left hρc hS0]
  · have hi2 : δ ^ 2 ≤ K.im ^ 2 := by
      rw [← sq_abs K.im]
      exact pow_le_pow_left₀ hδ.le hi 2
    have h3 : S * ρ ^ 2 ≤ S * c ^ 2 := by gcongr
    nlinarith [mul_nonneg hρ.le (sq_nonneg r), sq_nonneg (r ^ 2)]

end SiegelParabolic

/-- **The points of small displacement lie in horoballs**: if `γ` has no fixed point in the ball
and fixes the boundary point `b`, for every level `c` there is `ε > 0` such that every point moved
by `γ` a distance less than `ε` lies in the horoball at `b` of level `c`. This applies to parabolic
elements. The displacement of a loxodromic element is bounded below, so for small `ε` there are no
such points. -/
theorem Matrix.ProjectiveIndefiniteUnitaryGroup.exists_forall_dist_smul_lt_mem_horoball
    {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ} {b : sphere (0 : EuclideanSpace ℂ q) 1}
    (hγ : MulAction.fixedBy (ball (0 : EuclideanSpace ℂ q) 1) γ = ∅) (h : γ • b = b) (c : ℝ) :
    ∃ ε > 0, ∀ x : HyperbolicBall ℂ q, dist (γ • x) x < ε →
      (x.toBall : EuclideanSpace ℂ q) ∈ horoball ℂ (b : EuclideanSpace ℂ q) c := by
  rcases isParabolic_or_isLoxodromic_of_fixedBy_ball_eq_empty hγ with hpar | hlox
  · obtain ⟨e, he⟩ := exists_siegelPole_eq b
    rw [← he] at h
    obtain ⟨p, rfl⟩ := (SiegelParabolic.range_toProjective e).ge h
    obtain ⟨hs, hfix⟩ := (SiegelParabolic.isParabolic_toProjective_iff e).1 hpar
    obtain ⟨δ, hδ, hmove⟩ :=
      SiegelParabolic.exists_le_norm_sub_or_le_abs_im_siegelKernel hs hfix
    obtain ⟨ε, hε, hx⟩ := SiegelParabolic.exists_forall_dist_lt_lt_siegelHeight e hs hδ hmove
      (lt_max_of_lt_right one_pos : 0 < max c 1)
    refine ⟨ε, hε, fun x hxε ↦ mem_horoball.2 ⟨x.norm_toBall_lt_one, ?_⟩⟩
    rw [← he, ← siegelHeight_siegelCayley_eq_horosphericalHeight_siegelPole]
    exact (le_max_left c 1).trans_lt (hx x hxε)
  · exact ⟨_, hlox.translationLength_pos, fun x hx ↦
      absurd hx (translationLength_le_dist_smul _ γ x).not_gt⟩

end TauCeti
