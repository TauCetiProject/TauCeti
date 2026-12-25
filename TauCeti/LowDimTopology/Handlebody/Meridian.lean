/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.LowDimTopology.Handlebody.FirstHomology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Singular.Circle
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# The meridians of a handlebody

The boundary surface `∂H` of the standard handlebody `H = TauCeti.handlebody g` of genus `g`, its
frontier in `ℂ × ℝ`, is a closed surface of genus `g`. A meridian of `H` is the boundary of a
meridian disc, a properly embedded disc cutting a handle. The meridian disc of the `k`-th hole is
here the rectangle `{c + y i : 1 / 2 ≤ y ≤ Y} × [-1, 1]` in the vertical half-plane above the centre
`c` of the hole, from the wall of the hole to the outer wall, and its boundary is the meridian
`TauCeti.handlebodyMeridian g k`. The kernel of the map `H₁(∂H; ℤ) → H₁(H; ℤ)` induced by the
inclusion is spanned by the classes of the `g` meridians
(`TauCeti.ker_singularHomologyMap_subtypeVal_frontier_handlebody`), and these classes are linearly
independent (`TauCeti.linearIndependent_handlebodyMeridian`), so they are a basis of it.

The same holds for a handlebody `A` inside a space, given by a homeomorphism
`e : A ≃ₜ TauCeti.handlebody g`: the images of the meridians under the parametrization
`TauCeti.handlebodyFrontierHomeomorph` of the boundary surface of `A` span the kernel on first
homology (`TauCeti.ker_singularHomologyMap_inclusion_handlebody`). For the two handlebodies of a
Heegaard splitting they are the attaching curves of a Heegaard diagram.

**Meridional angles.** Seen in the half-plane through the vertical axis of the `k`-th hole, a point
`(z, s)` of `∂H` sits at distance `‖z - c‖` from the axis and at height `s`. Its meridional angle
about the `k`-th hole (`TauCeti.handlebodyMeridianAngle`) is the argument of
`(‖z - c‖ - 1) + s i`, the angle at which it is seen from the core circle `‖z - c‖ = 1`, `s = 0` of
the handle, which misses `∂H`. The meridian of the `k`-th hole is parametrized so that its
meridional angle about that hole is the parameter
(`TauCeti.handlebodyMeridianAngle_handlebodyMeridian`), and the meridional angle about another hole
stays in `(-π / 2, π / 2)` along it. So the meridional angles send the meridians to the dual basis
of the first homology of the circles
(`TauCeti.singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian`,
`TauCeti.singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian_eq_zero_of_ne`), while the
meridians vanish in `H` since they bound the meridian discs, which are convex
(`TauCeti.singularHomologyMap_subtypeVal_handlebodyMeridian_eq_zero`).

**The Mayer–Vietoris argument.** Cut `∂H` into its upper half `s > -1 / 2` and its lower half
`s < 1 / 2`. Each half deforms vertically onto its face, a copy of the closed disc with `g` holes,
whose first homology is spanned by the loops around the holes; on `∂H` the loops around a hole on
the two faces are homologous, down the wall of the hole, to its longitude
(`TauCeti.handlebodyLongitude`). So every class coming from the halves is a combination of
longitudes, and the longitudes go to a basis of `H₁(H)`. The two halves meet in the walls: the
annuli around the holes and around the outer boundary circle. Given a class of `∂H` vanishing in
`H`, subtract each meridian as many times as the meridional angle about its hole winds along the
class. The Mayer–Vietoris boundary of the difference in the zeroth homology of the walls vanishes:
on the wall of the `k`-th hole it is read off by the meridional angle about that hole, through the
naturality of the boundary map for the cover of the circle by the complements of `±π / 2`, and its
augmentation vanishes. So the difference comes from the two halves; it is a combination of
longitudes vanishing in `H`, hence zero.

## Main definitions

* `TauCeti.handlebodyMeridianAngle g k`: the meridional angle about the `k`-th hole, a map from the
  boundary surface to the circle `ℝ / 2πℤ`.
* `TauCeti.handlebodyMeridian g k`: the meridian of the `k`-th hole, a map from the circle
  `ℝ / 2πℤ` to the boundary surface.

## Main results

* `TauCeti.handlebodyMeridianAngle_handlebodyMeridian`: the meridional angle about a hole along its
  meridian is the parameter.
* `TauCeti.singularHomologyMap_subtypeVal_handlebodyMeridian_eq_zero`: the meridians vanish in the
  first homology of the handlebody.
* `TauCeti.singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian` and
  `TauCeti.singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian_eq_zero_of_ne`: the
  meridional angle about a hole winds once along its meridian and not at all along the others.
* `TauCeti.handlebodyMeridian_injective`, `TauCeti.pairwise_disjoint_range_handlebodyMeridian`: the
  meridians are simple closed curves, and those of distinct holes are disjoint.
* `TauCeti.linearIndependent_handlebodyMeridian`: the classes of the meridians are linearly
  independent, and so are those of their images under a homeomorphism of the boundary surface
  (`TauCeti.linearIndependent_homeomorph_comp_handlebodyMeridian`).
* `TauCeti.ker_singularHomologyMap_subtypeVal_frontier_handlebody`: the meridians span the kernel
  of `H₁(∂H; ℤ) → H₁(H; ℤ)`.
* `TauCeti.ker_singularHomologyMap_inclusion_handlebody`: the same for a handlebody in a space.

## References

* J. Hempel, *3-Manifolds*, Annals of Mathematics Studies 86, Princeton University Press (1976),
  Chapter 2 (handlebodies and their meridian discs).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.2 (the
  Mayer–Vietoris sequence).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (the first homology of the
  manifold presented by a Heegaard diagram).
-/

public section

noncomputable section

open CategoryTheory Limits Complex Set Topology TauCeti.HurewiczOne
open ContinuousMap (singularHomologyMap circleClass circleClass_eq_of_apply_eq
  singularHomologyMap_circleClass circleClass_eq_of_homotopic)
open scoped Real

namespace TauCeti

variable {g : ℕ}

open planarSurface

variable (g) in
/-- The boundary surface of the handlebody, as a subset of it. -/
private abbrev Bd : Set (handlebody g) := {y | (y : ℂ × ℝ) ∈ frontier (handlebody g)}

/-! ### The meridional angle about a hole -/

/-- The point `(‖z - c‖ - 1) + s i` of the profile plane of the `k`-th hole, `c` its centre: it
vanishes only on the core circle `‖z - c‖ = 1` at height `0`, which misses the boundary surface. -/
private def meridianWeight (k : Fin g) (p : ℂ × ℝ) : ℂ :=
  ((‖p.1 - holeCenter g k‖ - 1 : ℝ) : ℂ) + (p.2 : ℂ) * I

private theorem meridianWeight_re (k : Fin g) (p : ℂ × ℝ) :
    (meridianWeight k p).re = ‖p.1 - holeCenter g k‖ - 1 := by
  simp [meridianWeight]

private theorem meridianWeight_im (k : Fin g) (p : ℂ × ℝ) : (meridianWeight k p).im = p.2 := by
  simp [meridianWeight]

@[fun_prop]
private theorem continuous_meridianWeight (k : Fin g) : Continuous (meridianWeight (g := g) k) := by
  unfold meridianWeight
  fun_prop

private theorem meridianWeight_ne_zero (k : Fin g) {p : ℂ × ℝ} (hp : p ∈ frontier (handlebody g)) :
    meridianWeight k p ≠ 0 := fun h ↦ by
  have hre := meridianWeight_re k p
  have him := meridianWeight_im k p
  rw [h, zero_re] at hre
  rw [h, zero_im] at him
  rcases norm_sub_holeCenter_eq_or_ge_of_mem_frontier hp (by rw [← him]; norm_num) k with
    h' | h' <;> linarith

variable (g) in
/-- **The meridional angle about the `k`-th hole** of the handlebody of genus `g`, on its boundary
surface. A point `(z, s)` of the boundary surface is seen in the half-plane through the vertical
axis of the `k`-th hole, at distance `‖z - c‖` from that axis, `c` the centre of the hole, and at
height `s`; its meridional angle is the argument of `(‖z - c‖ - 1) + s i`, the angle at which it is
seen from the core circle `‖z - c‖ = 1`, `s = 0` of the handle around the hole. The core circle
misses the boundary surface, so the angle is continuous there. It turns once along the meridian of
the `k`-th hole (`TauCeti.handlebodyMeridianAngle_handlebodyMeridian`). -/
def handlebodyMeridianAngle (k : Fin g) :
    C({y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)}, AddCircle (2 * π)) where
  toFun x := (arg (meridianWeight k (x : ℂ × ℝ)) : Real.Angle)
  continuous_toFun := continuous_iff_continuousAt.2 fun x ↦
    (continuousAt_arg_coe_angle (meridianWeight_ne_zero k x.property)).comp
      (f := fun x : Bd g ↦ meridianWeight k (x : ℂ × ℝ)) (by fun_prop)

theorem handlebodyMeridianAngle_apply (k : Fin g)
    (x : {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)}) :
    handlebodyMeridianAngle g k x =
      (arg (((‖(x : ℂ × ℝ).1 - holeCenter g k‖ - 1 : ℝ) : ℂ) + ((x : ℂ × ℝ).2 : ℂ) * I) :
        Real.Angle) :=
  (rfl)

/-- The meridional angle about the `k`-th hole is the argument of the meridional weight. -/
private theorem handlebodyMeridianAngle_eq_arg (k : Fin g) (x : Bd g) :
    handlebodyMeridianAngle g k x = (arg (meridianWeight k (x : ℂ × ℝ)) : Real.Angle) :=
  (rfl)

/-! ### The meridians -/

/-- The height `√((g + 1)² - c²)` above the centre `c` of the `k`-th hole at which the vertical
line through `c` meets the outer boundary circle. -/
private def meridianTop (k : Fin g) : ℝ := √((g + 1) ^ 2 - holeCenter g k ^ 2)

/-- The radicand of `TauCeti.meridianTop` is at least `4`: `|c| ≤ g - 1` and `g ≥ 1`. -/
private theorem four_le_meridianTop_radicand (k : Fin g) :
    4 ≤ (g + 1) ^ 2 - holeCenter g k ^ 2 := by
  have hg : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos k).ne'
  have hc := norm_holeCenter_le k
  rw [Complex.norm_real, Real.norm_eq_abs] at hc
  have hc2 : holeCenter g k ^ 2 ≤ (g - 1) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  nlinarith

private theorem two_le_meridianTop (k : Fin g) : 2 ≤ meridianTop k := by
  rw [meridianTop, show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (four_le_meridianTop_radicand k)

private theorem meridianTop_sq (k : Fin g) :
    meridianTop k ^ 2 = (g + 1) ^ 2 - holeCenter g k ^ 2 :=
  Real.sq_sqrt (by linarith [four_le_meridianTop_radicand k])

/-- The gauge, in the direction of angle `θ`, of the rectangle `[1 / 2, Y] × [-1, 1]` about its
point `(1, 0)`, `Y` the height `TauCeti.meridianTop k`: the ray from `(1, 0)` in that direction
leaves the rectangle at distance the inverse of the gauge. -/
private def meridianGauge (k : Fin g) (θ : Real.Angle) : ℝ :=
  max (max (θ.cos / (meridianTop k - 1)) (-2 * θ.cos)) |θ.sin|

private theorem meridianGauge_pos (k : Fin g) (θ : Real.Angle) : 0 < meridianGauge k θ := by
  have hY : 1 ≤ meridianTop k - 1 := by linarith [two_le_meridianTop k]
  rcases lt_trichotomy θ.cos 0 with h | h | h
  · exact lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  · have h1 : |θ.sin| ^ 2 = 1 := by
      have h2 := Real.Angle.cos_sq_add_sin_sq θ
      rw [h, zero_pow two_ne_zero, zero_add] at h2
      rw [sq_abs, h2]
    refine lt_of_lt_of_le (lt_of_le_of_ne (abs_nonneg _) fun h0 ↦ ?_) (le_max_right _ _)
    rw [← h0] at h1
    norm_num at h1
  · exact lt_of_lt_of_le (div_pos h (by linarith)) ((le_max_left _ _).trans (le_max_left _ _))

@[fun_prop]
private theorem continuous_meridianGauge (k : Fin g) : Continuous (meridianGauge (g := g) k) := by
  unfold meridianGauge
  have := Real.Angle.continuous_cos
  have := Real.Angle.continuous_sin
  fun_prop

/-- The point `(1, 0) + (cos θ, sin θ) / gauge` of the profile plane of the `k`-th hole where the
ray of angle `θ` leaves the rectangle `[1 / 2, Y] × [-1, 1]`: its first coordinate is the distance
to the vertical axis of the hole, its second the height. -/
private def meridianProfile (k : Fin g) (θ : Real.Angle) : ℝ × ℝ :=
  (1 + (meridianGauge k θ)⁻¹ * θ.cos, (meridianGauge k θ)⁻¹ * θ.sin)

@[fun_prop]
private theorem continuous_meridianProfile (k : Fin g) :
    Continuous (meridianProfile (g := g) k) := by
  unfold meridianProfile
  have := Real.Angle.continuous_cos
  have := Real.Angle.continuous_sin
  have : Continuous fun θ ↦ (meridianGauge (g := g) k θ)⁻¹ :=
    (continuous_meridianGauge k).inv₀ fun θ ↦ (meridianGauge_pos k θ).ne'
  fun_prop

/-- The profile point lies in the rectangle `[1 / 2, Y] × [-1, 1]`, on its boundary. -/
private theorem meridianProfile_spec (k : Fin g) (θ : Real.Angle) :
    2⁻¹ ≤ (meridianProfile k θ).1 ∧ (meridianProfile k θ).1 ≤ meridianTop k ∧
      |(meridianProfile k θ).2| ≤ 1 ∧
        ((meridianProfile k θ).1 = 2⁻¹ ∨ (meridianProfile k θ).1 = meridianTop k ∨
          |(meridianProfile k θ).2| = 1) := by
  have hG := meridianGauge_pos k θ
  have hY : 0 < meridianTop k - 1 := by linarith [two_le_meridianTop k]
  set r := (meridianGauge k θ)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hG
  -- `r` times the gauge is `1`, and the three terms of the gauge scale by `r`.
  have h1 : max (max (r * θ.cos / (meridianTop k - 1)) (-2 * (r * θ.cos))) |r * θ.sin| = 1 := by
    rw [abs_mul, abs_of_pos hr0, mul_div_assoc, mul_left_comm, ← mul_max_of_nonneg _ _ hr0.le,
      ← mul_max_of_nonneg _ _ hr0.le, hr, ← meridianGauge, inv_mul_cancel₀ hG.ne']
  have ha : r * θ.cos / (meridianTop k - 1) ≤ 1 :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_eq h1
  have hb : -2 * (r * θ.cos) ≤ 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans_eq h1
  have hc : |r * θ.sin| ≤ 1 := (le_max_right _ _).trans_eq h1
  rw [div_le_one hY] at ha
  simp only [meridianProfile, ← hr]
  refine ⟨by linarith, by linarith, hc, ?_⟩
  rcases max_choice (max (r * θ.cos / (meridianTop k - 1)) (-2 * (r * θ.cos))) |r * θ.sin| with
    h | h <;> rw [h] at h1
  · rcases max_choice (r * θ.cos / (meridianTop k - 1)) (-2 * (r * θ.cos)) with h' | h' <;>
      rw [h'] at h1
    · rw [div_eq_one_iff_eq hY.ne'] at h1
      exact .inr (.inl (by linarith))
    · exact .inl (by linarith)
  · exact .inr (.inr h1)

/-- The squared norm of `c + y i`, for `c` the centre of the `k`-th hole, is `c ^ 2 + y ^ 2`. -/
private theorem norm_holeCenter_add_mul_I_sq (k : Fin g) (y : ℝ) :
    ‖(holeCenter g k : ℂ) + y * I‖ ^ 2 = holeCenter g k ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The point `c + y i`, for `c` the centre of the `k`-th hole and `y ≥ 0`, is at distance `y` from
`c`. -/
private theorem norm_holeCenter_add_mul_I_sub_holeCenter (k : Fin g) {y : ℝ} (hy : 0 ≤ y) :
    ‖(holeCenter g k : ℂ) + y * I - holeCenter g k‖ = y := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hy]

/-- The point `c + y i` above the centre `c` of the `j`-th hole is at distance at least `2` from the
centre of any other hole: the real parts already differ by at least `2`. -/
private theorem two_le_norm_holeCenter_add_mul_I_sub {j k : Fin g} (hjk : j ≠ k) (y : ℝ) :
    2 ≤ ‖(holeCenter g j : ℂ) + y * I - holeCenter g k‖ := by
  have h2 := two_le_abs_holeCenter_sub hjk
  have := Complex.abs_re_le_norm ((holeCenter g j : ℂ) + y * I - holeCenter g k)
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero] at this
  linarith

/-- The point `c + y i` above the centre `c` of the `k`-th hole, for `y ∈ [1 / 2, Y]`, lies in the
closed disc with `g` holes. -/
private theorem holeCenter_add_mul_I_mem_planarSurface (k : Fin g) {y : ℝ} (hy₁ : 2⁻¹ ≤ y)
    (hy₂ : y ≤ meridianTop k) : (holeCenter g k : ℂ) + y * I ∈ planarSurface g := by
  refine mem_planarSurface.2 ⟨?_, fun j ↦ ?_⟩
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_holeCenter_add_mul_I_sq]
    nlinarith [meridianTop_sq k]
  · rcases eq_or_ne j k with rfl | hjk
    · rw [norm_holeCenter_add_mul_I_sub_holeCenter j (by linarith)]
      exact hy₁
    · linarith [two_le_norm_holeCenter_add_mul_I_sub hjk.symm y]

/-- The point of the meridian of the `k`-th hole at angle `θ`, as a point of `ℂ × ℝ`. -/
private def meridianPoint (k : Fin g) (θ : Real.Angle) : ℂ × ℝ :=
  ((holeCenter g k : ℂ) + (meridianProfile k θ).1 * I, (meridianProfile k θ).2)

private theorem meridianPoint_mem_frontier (k : Fin g) (θ : Real.Angle) :
    meridianPoint k θ ∈ frontier (handlebody g) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := meridianProfile_spec k θ
  have hz := holeCenter_add_mul_I_mem_planarSurface k h₁ h₂
  rcases h₄ with h | h | h
  · refine mem_frontier_handlebody_of_wall (.inr ⟨k, ?_⟩) (abs_le.1 h₃)
    rw [norm_holeCenter_add_mul_I_sub_holeCenter k (by linarith), h]
  · refine mem_frontier_handlebody_of_wall (.inl ?_) (abs_le.1 h₃)
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_holeCenter_add_mul_I_sq, h, meridianTop_sq]
    ring
  · exact mem_frontier_handlebody_of_abs_eq_one hz h

variable (g) in
/-- **The meridian of the `k`-th hole** of the handlebody of genus `g`: the boundary of the
meridian disc `{c + y i : 1 / 2 ≤ y ≤ Y} × [-1, 1]` of the handlebody, which lies in the vertical
half-plane above the centre `c` of the `k`-th hole and cuts the handle around that hole, `Y` the
height at which this half-plane meets the outer boundary circle. It is parametrized by the circle
`ℝ / 2πℤ` so that its meridional angle about the `k`-th hole is the parameter
(`TauCeti.handlebodyMeridianAngle_handlebodyMeridian`): the point of angle `θ` is where the ray of
angle `θ` from `(1, 0)` leaves the rectangle `[1 / 2, Y] × [-1, 1]` of the profile plane of
distance to the axis and height. -/
def handlebodyMeridian (k : Fin g) :
    C(AddCircle (2 * π), {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)}) where
  toFun θ := ⟨⟨meridianPoint k θ,
    (isClosed_handlebody g).frontier_subset (meridianPoint_mem_frontier k θ)⟩,
    meridianPoint_mem_frontier k θ⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold meridianPoint
    fun_prop

/-- The meridian of the `k`-th hole lies in the vertical half-plane above the centre of the hole:
its first coordinate has real part the centre of the hole. -/
theorem re_handlebodyMeridian_apply (k : Fin g) (θ : AddCircle (2 * π)) :
    ((handlebodyMeridian g k θ : ℂ × ℝ).1).re = holeCenter g k := by
  simp [handlebodyMeridian, meridianPoint]

/-- The meridian of the `k`-th hole lies in the vertical half-plane above the centre of the hole:
its first coordinate has imaginary part at least `1 / 2`. -/
theorem two_inv_le_im_handlebodyMeridian_apply (k : Fin g) (θ : AddCircle (2 * π)) :
    2⁻¹ ≤ ((handlebodyMeridian g k θ : ℂ × ℝ).1).im := by
  simpa [handlebodyMeridian, meridianPoint] using (meridianProfile_spec k θ).1

/-- The meridional weight of the point of angle `θ` of the meridian is `r (cos θ + i sin θ)`, with
`r > 0` the inverse of the gauge, so its argument is `θ`. -/
private theorem coe_arg_meridianWeight_meridianPoint (k : Fin g) (θ : Real.Angle) :
    (arg (meridianWeight k (meridianPoint k θ)) : Real.Angle) = θ := by
  have hG := meridianGauge_pos k θ
  have hy := (meridianProfile_spec k θ).1
  have hn : ‖(meridianPoint k θ).1 - holeCenter g k‖ = (meridianProfile k θ).1 := by
    rw [meridianPoint, norm_holeCenter_add_mul_I_sub_holeCenter k (by linarith)]
  have hw : meridianWeight k (meridianPoint k θ) =
      ((meridianGauge k θ)⁻¹ : ℝ) * (Real.cos θ.toReal + Real.sin θ.toReal * I) := by
    rw [Real.Angle.cos_toReal, Real.Angle.sin_toReal]
    apply Complex.ext
    · rw [meridianWeight_re, hn]
      simp [meridianProfile]
    · rw [meridianWeight_im]
      simp [meridianPoint, meridianProfile]
  rw [hw, arg_ofReal_mul (inv_pos.2 hG), ofReal_cos, ofReal_sin,
    arg_cos_add_sin_mul_I θ.toReal_mem_Ioc, Real.Angle.coe_toReal]

/-- **The meridian of the `k`-th hole has meridional angle its parameter.** -/
@[simp]
theorem handlebodyMeridianAngle_handlebodyMeridian (k : Fin g) (θ : AddCircle (2 * π)) :
    handlebodyMeridianAngle g k (handlebodyMeridian g k θ) = θ :=
  coe_arg_meridianWeight_meridianPoint k θ

/-- The meridian of a hole is a simple closed curve. -/
theorem handlebodyMeridian_injective (k : Fin g) : Function.Injective (handlebodyMeridian g k) :=
  Function.LeftInverse.injective (handlebodyMeridianAngle_handlebodyMeridian k)

/-- The meridians of distinct holes are disjoint: they lie in distinct vertical half-planes. -/
theorem pairwise_disjoint_range_handlebodyMeridian :
    Pairwise fun j k : Fin g ↦
      Disjoint (range (handlebodyMeridian g j)) (range (handlebodyMeridian g k)) := by
  refine fun j k hjk ↦ disjoint_left.2 ?_
  rintro _ ⟨θ, rfl⟩ ⟨θ', h⟩
  refine hjk (injective_holeCenter (congrArg Complex.ofReal ?_))
  rw [← re_handlebodyMeridian_apply j θ, ← re_handlebodyMeridian_apply k θ', h]

/-! ### The classes of the meridians -/

/-- The meridian disc `{c + y i : 1 / 2 ≤ y ≤ Y} × [-1, 1]` of the `k`-th hole, a rectangle in a
vertical plane of `ℂ × ℝ`. -/
private def meridianDisc (k : Fin g) : Set (ℂ × ℝ) :=
  {p | p.1.re = holeCenter g k ∧ p.1.im ∈ Icc 2⁻¹ (meridianTop k) ∧ p.2 ∈ Icc (-1) 1}

private theorem convex_meridianDisc (k : Fin g) : Convex ℝ (meridianDisc k) := by
  rintro p ⟨hp₁, hp₂, hp₃⟩ q ⟨hq₁, hq₂, hq₃⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, add_re, smul_re, hp₁, hq₁, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  · simpa using (convex_Icc _ _) hp₂ hq₂ ha hb hab
  · simpa using (convex_Icc _ _) hp₃ hq₃ ha hb hab

private theorem meridianDisc_subset_handlebody (k : Fin g) : meridianDisc k ⊆ handlebody g := by
  rintro ⟨z, s⟩ ⟨h₁, h₂, h₃⟩
  refine mem_handlebody.2 ⟨?_, h₃⟩
  rw [← Complex.re_add_im z, h₁]
  exact holeCenter_add_mul_I_mem_planarSurface k h₂.1 h₂.2

private theorem meridianPoint_mem_meridianDisc (k : Fin g) (θ : Real.Angle) :
    meridianPoint k θ ∈ meridianDisc k := by
  obtain ⟨h₁, h₂, h₃, -⟩ := meridianProfile_spec k θ
  exact ⟨by simp [meridianPoint], by simpa [meridianPoint] using ⟨h₁, h₂⟩, abs_le.1 h₃⟩

/-- **The meridians vanish in the handlebody.** The meridian of the `k`-th hole bounds the meridian
disc of the handlebody, so its class in the first homology of the boundary surface goes to zero in
the first homology of the handlebody. -/
theorem singularHomologyMap_subtypeVal_handlebodyMeridian_eq_zero (k : Fin g) :
    singularHomologyMap ℤ 1
        (ContinuousMap.subtypeVal {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)})
        (singularHomologyMap ℤ 1 (handlebodyMeridian g k) (AddCircle.fundamentalClass (2 * π))) =
      0 := by
  -- The meridian factors through the meridian disc, which is convex.
  let a : C(AddCircle (2 * π), meridianDisc k) :=
    ⟨fun θ ↦ ⟨meridianPoint k θ, meridianPoint_mem_meridianDisc k θ⟩,
      ((handlebodyMeridian g k).continuous.subtypeVal.subtypeVal).subtype_mk _⟩
  -- Definitional: both sides send `θ` to `meridianPoint k θ`, by the definitions of
  -- `handlebodyMeridian` and `a`.
  have hfac : (ContinuousMap.subtypeVal (Bd g)).comp (handlebodyMeridian g k) =
      (ContinuousMap.inclusion (meridianDisc_subset_handlebody k)).comp a := (rfl)
  have := (convex_meridianDisc k).contractibleSpace ⟨_, meridianPoint_mem_meridianDisc k 0⟩
  have : Subsingleton (((singularChains ℤ).obj (TopCat.of (meridianDisc k))).homology 1) :=
    ModuleCat.subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (TopCat.of (meridianDisc k)) 0
  rw [← ContinuousMap.singularHomologyMap_comp, hfac, ContinuousMap.singularHomologyMap_comp,
    Subsingleton.elim (singularHomologyMap ℤ 1 a _) 0, map_zero]

/-- **The meridional angle about a hole winds once along its meridian.** The meridional angle about
the `k`-th hole sends the class of the meridian of that hole to the class of the circle
`ℝ / 2πℤ`. -/
theorem singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian (k : Fin g) :
    singularHomologyMap ℤ 1 (handlebodyMeridianAngle g k)
        (singularHomologyMap ℤ 1 (handlebodyMeridian g k) (AddCircle.fundamentalClass (2 * π))) =
      AddCircle.fundamentalClass (2 * π) := by
  rw [← ContinuousMap.singularHomologyMap_comp,
    show (handlebodyMeridianAngle g k).comp (handlebodyMeridian g k) = .id _ from
      ContinuousMap.ext (handlebodyMeridianAngle_handlebodyMeridian k),
    ContinuousMap.singularHomologyMap_id]

/-- **The meridional angle about a hole does not wind along the other meridians.** Seen from the
core circle of the `k`-th hole, the meridian of another hole stays at distance at least `2` from
the vertical axis of the `k`-th hole, so its meridional weight has positive real part and its
meridional angle stays in `(-π / 2, π / 2)`. -/
theorem singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian_eq_zero_of_ne {j k : Fin g}
    (hjk : j ≠ k) :
    singularHomologyMap ℤ 1 (handlebodyMeridianAngle g k)
        (singularHomologyMap ℤ 1 (handlebodyMeridian g j) (AddCircle.fundamentalClass (2 * π))) =
      0 := by
  -- The meridional weight about the `k`-th hole along the meridian of the `j`-th has positive real
  -- part, so the meridional angle factors through the right half-plane.
  have hre (θ : Real.Angle) : 0 < (meridianWeight k (meridianPoint j θ)).re := by
    rw [meridianWeight_re, meridianPoint]
    linarith [two_le_norm_holeCenter_add_mul_I_sub hjk (meridianProfile j θ).1]
  let a : C(AddCircle (2 * π), {w : ℂ | 0 < w.re}) :=
    ⟨fun θ ↦ ⟨meridianWeight k (meridianPoint j θ), hre θ⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_meridianWeight k).comp
        ((handlebodyMeridian g j).continuous.subtypeVal.subtypeVal)⟩
  let b : C({w : ℂ | 0 < w.re}, AddCircle (2 * π)) :=
    ⟨fun w ↦ (arg (w : ℂ) : Real.Angle), continuous_iff_continuousAt.2 fun w ↦
      (continuousAt_arg_coe_angle (fun h ↦ by simpa [h] using w.property)).comp
        continuous_subtypeVal.continuousAt⟩
  -- Definitional: both sides send `θ` to `arg (meridianWeight k (meridianPoint j θ))`, by the
  -- definitions of `handlebodyMeridianAngle`, `handlebodyMeridian`, `a` and `b`.
  have hfac : (handlebodyMeridianAngle g k).comp (handlebodyMeridian g j) = b.comp a := (rfl)
  have := (convex_halfSpace_re_gt (0 : ℝ)).contractibleSpace ⟨1, by simp⟩
  have : Subsingleton (((singularChains ℤ).obj (TopCat.of {w : ℂ | 0 < w.re})).homology 1) :=
    ModuleCat.subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (TopCat.of {w : ℂ | 0 < w.re}) 0
  rw [← ContinuousMap.singularHomologyMap_comp, hfac, ContinuousMap.singularHomologyMap_comp,
    Subsingleton.elim (singularHomologyMap ℤ 1 a _) 0, map_zero]

/-- **The classes of the meridians are linearly independent** in the first homology of the boundary
surface of the handlebody: the winding numbers of the meridional angles are dual to them. -/
theorem linearIndependent_handlebodyMeridian :
    LinearIndependent ℤ fun k : Fin g ↦
      singularHomologyMap ℤ 1 (handlebodyMeridian g k) (AddCircle.fundamentalClass (2 * π)) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  refine Fintype.linearIndependent_iff.2 fun n hn k ↦ ?_
  have h := congrArg (singularHomologyMap ℤ 1 (handlebodyMeridianAngle g k)) hn
  rw [map_sum, Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [LinearMap.map_smul,
        singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian_eq_zero_of_ne hjk]
      exact smul_zero _) (by simp),
    LinearMap.map_smul, singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian,
    map_zero] at h
  -- `h` multiplies by the `ℤ`-module structure of homology, which `int_smul_eq_zsmul` identifies
  -- with the `ℤ`-multiplication of its additive group.
  have h' := (int_smul_eq_zsmul _ (n k) _).symm.trans h
  rw [← AddCircle.firstHomologyAddEquiv_symm_apply] at h'
  exact (AddCircle.firstHomologyAddEquiv (2 * π)).symm.map_eq_zero_iff.1 h'

/-- The images of the meridians under a homeomorphism from the boundary surface of the handlebody
onto a space `T` have linearly independent classes in the first homology of `T`. -/
theorem linearIndependent_homeomorph_comp_handlebodyMeridian {T : Type} [TopologicalSpace T]
    (e : {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)} ≃ₜ T) :
    LinearIndependent ℤ fun k ↦ singularHomologyMap ℤ 1
      (e.toContinuousMap.comp (handlebodyMeridian g k)) (AddCircle.fundamentalClass (2 * π)) := by
  simp only [ContinuousMap.singularHomologyMap_comp]
  exact linearIndependent_handlebodyMeridian.map_injOn _
    (Function.LeftInverse.injective e.singularHomologyMap_symm_apply_apply).injOn

/-! ### The halves of the boundary surface carry only longitudes -/

/-- The circle of radius `1` about the centre of the `k`-th hole, in the closed disc with `g`
holes. -/
private def planarHoleCircle (k : Fin g) : C(Circle, planarSurface g) :=
  ⟨fun u ↦ ⟨(holeCenter g k : ℂ) + u, holeCenter_add_mem_planarSurface k (by simp) (by norm_num)⟩,
    by fun_prop⟩

/-- **The loops around the holes span the first homology of the closed disc with `g` holes**: its
inclusion at height `1` into the handlebody, the homotopy inverse of
`TauCeti.handlebodyHomotopyEquiv`, is injective on first homology, and sends them to the basis
`TauCeti.handlebodyFirstHomologyBasis`. -/
private theorem mem_span_planarHoleCircle (c : ((singularChains ℤ).obj
    (TopCat.of (planarSurface g))).homology 1) :
    c ∈ Submodule.span ℤ (range fun k ↦ circleClass ℤ (planarHoleCircle (g := g) k)) := by
  let ι : C(planarSurface g, handlebody g) := (handlebodyHomotopyEquiv g).symm.toFun
  have hinj : Function.Injective (singularHomologyMap ℤ 1 ι) :=
    (ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ 1
      (handlebodyHomotopyEquiv g).symm).injective
  have hb (k : Fin g) : handlebodyFirstHomologyBasis g k =
      singularHomologyMap ℤ 1 ι (circleClass ℤ (planarHoleCircle k)) := by
    rw [handlebodyFirstHomologyBasis_apply k ⟨1, by norm_num, le_rfl⟩,
      singularHomologyMap_circleClass]
    refine (circleClass_eq_of_apply_eq ℤ _ _ fun t ↦ Subtype.ext ?_).symm
    rw [coe_handlebodyHoleLoop_apply]
    simp [ι, coe_handlebodyHomotopyEquiv_symm_apply, planarHoleCircle, Circle.coe_exp]
  have hc : singularHomologyMap ℤ 1 ι c ∈ Submodule.map (singularHomologyMap ℤ 1 ι)
      (Submodule.span ℤ (range fun k ↦ circleClass ℤ (planarHoleCircle (g := g) k))) := by
    rw [← Submodule.span_image, ← range_comp]
    simp [Function.comp_def, ← hb]
  obtain ⟨d, hd, hdc⟩ := hc
  exact hinj hdc ▸ hd

/-- The half of the boundary surface on the side of the face of height `ε = ±1`: the points
`(z, s)` with `ε s > -1 / 2`. -/
private def half (ε : ℝ) : Set (Bd g) := {x | -2⁻¹ < ε * (x : ℂ × ℝ).2}

private theorem mem_half {ε : ℝ} {x : Bd g} : x ∈ half ε ↔ -2⁻¹ < ε * (x : ℂ × ℝ).2 :=
  Iff.rfl

private theorem isOpen_half (ε : ℝ) : IsOpen (half (g := g) ε) :=
  isOpen_lt continuous_const (by fun_prop)

/-- Moving a point `(z, s)` of the boundary surface vertically towards the face of height `ε`,
with `ε s > -1 / 2`, stays in the boundary surface and in that half: either `z` lies on a
boundary circle of the closed disc with `g` holes, or `s = ε`. -/
private theorem half_deform_mem {ε : ℝ} (hε : |ε| = 1) {p : ℂ × ℝ}
    (hp : p ∈ frontier (handlebody g)) (hpε : -2⁻¹ < ε * p.2) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    (p.1, (1 - t) * ε + t * p.2) ∈ frontier (handlebody g) ∧
      -2⁻¹ < ε * ((1 - t) * ε + t * p.2) := by
  have hpH := (isClosed_handlebody g).frontier_subset hp
  obtain ⟨hz, hs⟩ := mem_handlebody.1 hpH
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hs' : |p.2| ≤ 1 := abs_le.2 hs
  refine ⟨?_, ?_⟩
  · rcases (mem_frontier_handlebody_iff hpH).1 hp with h | h
    · refine (mem_frontier_handlebody_iff (p := (p.1, (1 - t) * ε + t * p.2))
        (mem_handlebody.2 ⟨hz, abs_le.1 ?_⟩)).2 (.inl h)
      calc |(1 - t) * ε + t * p.2| ≤ |(1 - t) * ε| + |t * p.2| := abs_add_le _ _
        _ ≤ (1 - t) * 1 + t * 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg ht₀, hε]
          nlinarith
        _ = 1 := by ring
    · -- On a face, `s = ε`.
      have habs : |ε * p.2| = 1 := by rw [abs_mul, hε, le_antisymm hs' h, one_mul]
      have hεs : ε * p.2 = 1 := by
        rcases (abs_eq zero_le_one).1 habs with h' | h' <;> linarith
      have hps : p.2 = ε := by
        calc p.2 = (ε * ε) * p.2 := by rw [hεε, one_mul]
          _ = ε := by rw [mul_assoc, hεs, mul_one]
      rw [hps, ← add_mul, sub_add_cancel, one_mul]
      exact mem_frontier_handlebody_of_abs_eq_one hz hε
  · have : ε * ((1 - t) * ε + t * p.2) = (1 - t) + t * (ε * p.2) := by
      linear_combination (1 - t) * hεε
    rw [this]
    rcases ht₁.lt_or_eq with h | rfl
    · nlinarith
    · linarith

/-- The face of height `ε = ±1` of the boundary surface, as a map into its half. -/
private def halfFace {ε : ℝ} (hε : |ε| = 1) : C(planarSurface g, half (g := g) ε) :=
  ⟨fun z ↦ ⟨⟨⟨(z, ε), mem_handlebody.2 ⟨z.property, abs_le.1 hε.le⟩⟩,
    mem_frontier_handlebody_of_abs_eq_one z.property hε⟩, by
      rw [mem_half, ← abs_mul_abs_self, hε]
      norm_num⟩, by fun_prop⟩

/-- The vertical projection of a half of the boundary surface to the closed disc with `g`
holes. -/
private def halfProj (ε : ℝ) : C(half (g := g) ε, planarSurface g) :=
  ⟨fun x ↦ ⟨(x : ℂ × ℝ).1, (mem_handlebody.1 x.val.val.property).1⟩, by fun_prop⟩

/-- A half of the boundary surface deforms vertically onto its face. -/
private def halfHomotopy {ε : ℝ} (hε : |ε| = 1) :
    ((halfFace (g := g) hε).comp (halfProj ε)).Homotopy (.id _) where
  toFun q := ⟨⟨⟨((q.2 : ℂ × ℝ).1, (1 - q.1) * ε + q.1 * (q.2 : ℂ × ℝ).2),
    (isClosed_handlebody g).frontier_subset
      (half_deform_mem hε q.2.val.property q.2.property q.1.property.1 q.1.property.2).1⟩,
    (half_deform_mem hε q.2.val.property q.2.property q.1.property.1 q.1.property.2).1⟩,
    (half_deform_mem hε q.2.val.property q.2.property q.1.property.1 q.1.property.2).2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by ext <;> simp [halfFace, halfProj]
  map_one_left x := by ext <;> simp

/-- The circle of radius `1` about the centre of the `k`-th hole on the face of height `ε`. -/
private def faceHoleCircle {ε : ℝ} (hε : |ε| = 1) (k : Fin g) : C(Circle, Bd g) :=
  (ContinuousMap.subtypeVal _).comp ((halfFace hε).comp (planarHoleCircle k))

/-- **The first homology of a half of the boundary surface is carried by the loops around the
holes on its face.** -/
private theorem singularHomologyMap_subtypeVal_half_mem_span {ε : ℝ} (hε : |ε| = 1)
    (a : ((singularChains ℤ).obj (TopCat.of (half (g := g) ε))).homology 1) :
    singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal _) a ∈
      Submodule.span ℤ (range fun k ↦ circleClass ℤ (faceHoleCircle (g := g) hε k)) := by
  have ha : a = singularHomologyMap ℤ 1 ((halfFace hε).comp (halfProj ε)) a := by
    rw [ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 ⟨halfHomotopy hε⟩,
      ContinuousMap.singularHomologyMap_id]
  rw [ha, ← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.comp_assoc,
    ContinuousMap.singularHomologyMap_comp]
  have key : (fun k ↦ circleClass ℤ (faceHoleCircle (g := g) hε k)) =
      singularHomologyMap ℤ 1 ((ContinuousMap.subtypeVal _).comp (halfFace hε)) ∘
        fun k ↦ circleClass ℤ (planarHoleCircle k) :=
    funext fun k ↦ by
      rw [Function.comp_apply, singularHomologyMap_circleClass, faceHoleCircle,
        ContinuousMap.comp_assoc]
  rw [key, range_comp, ← Submodule.map_span]
  exact Submodule.mem_map_of_mem (mem_span_planarHoleCircle _)

/-- The radius of the circle about the centre of a hole along the path in the profile plane from
the bottom face down the wall of the hole to the top face: `1` at `0`, decreasing to `1 / 2` on
`[0, 1 / 4]`, constant `1 / 2` on `[1 / 4, 3 / 4]`, then increasing back to `1` on `[3 / 4, 1]`. -/
private def wallRadius (t : ℝ) : ℝ := 2⁻¹ + 2 * max 0 (max (4⁻¹ - t) (t - 3 / 4))

/-- The height along the same path: `-1` up to `1 / 4`, then increasing to `1` at `3 / 4`. -/
private def wallHeight (t : ℝ) : ℝ := max (-1) (min 1 (4 * t - 2))

/-- The circles about the centre of the `k`-th hole along the path from the bottom face down the
wall of the hole to the top face lie on the boundary surface. -/
private theorem wallPoint_mem_frontier (k : Fin g) (u : Circle) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    ((holeCenter g k : ℂ) + wallRadius t * u, wallHeight t) ∈ frontier (handlebody g) := by
  have hm₀ := le_max_left 0 (max (4⁻¹ - t) (t - 3 / 4))
  have hm₁ : max 0 (max (4⁻¹ - t) (t - 3 / 4)) ≤ 4⁻¹ :=
    max_le (by norm_num) (max_le (by linarith) (by linarith))
  have hnorm : ‖(wallRadius t : ℂ) * u‖ = wallRadius t := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by unfold wallRadius; linarith)]
  have hz := holeCenter_add_mem_planarSurface k (u := (wallRadius t : ℂ) * u)
    (by rw [hnorm]; unfold wallRadius; linarith) (by rw [hnorm]; unfold wallRadius; linarith)
  have hh : wallHeight t ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  by_cases h₁ : t ≤ 4⁻¹
  · refine mem_frontier_handlebody_of_abs_eq_one hz ?_
    rw [wallHeight, max_eq_left (min_le_of_right_le (by linarith))]
    norm_num
  by_cases h₂ : 3 / 4 ≤ t
  · refine mem_frontier_handlebody_of_abs_eq_one hz ?_
    rw [wallHeight, min_eq_left (by linarith), max_eq_right (by norm_num)]
    norm_num
  · refine mem_frontier_handlebody_of_wall (.inr ⟨k, ?_⟩) hh
    rw [add_sub_cancel_left, hnorm, wallRadius, max_eq_left (max_le (by linarith) (by linarith))]
    norm_num

/-- The loop around a hole on the bottom face is homotopic on the boundary surface, down the wall
of the hole, to the circle `TauCeti.handlebodyLongitudeCircle` of its longitude on the top face. -/
private def wallHomotopy (k : Fin g) :
    (faceHoleCircle (g := g) (ε := -1) (by norm_num) k).Homotopy
      (handlebodyLongitudeCircle k) where
  toFun q := ⟨⟨((holeCenter g k : ℂ) + wallRadius q.1 * q.2, wallHeight q.1),
    (isClosed_handlebody g).frontier_subset
      (wallPoint_mem_frontier k q.2 q.1.property.1 q.1.property.2)⟩,
    wallPoint_mem_frontier k q.2 q.1.property.1 q.1.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold wallRadius wallHeight
    fun_prop
  map_zero_left u := by
    ext <;> norm_num [faceHoleCircle, halfFace, planarHoleCircle, wallRadius, wallHeight]
  map_one_left u := by
    ext <;> norm_num [wallRadius, wallHeight]

/-- The loop around the `k`-th hole on either face is homologous to the `k`-th longitude. -/
private theorem circleClass_faceHoleCircle {ε : ℝ} (hε : |ε| = 1) (k : Fin g) :
    circleClass ℤ (faceHoleCircle (g := g) hε k) = circleClass ℤ (handlebodyLongitudeCircle k) := by
  rcases (abs_eq zero_le_one).1 hε with rfl | rfl
  · exact congrArg _ (ContinuousMap.ext fun u ↦ Subtype.ext (Subtype.ext (by
      simp [faceHoleCircle, halfFace, planarHoleCircle])))
  · exact circleClass_eq_of_homotopic ⟨wallHomotopy k⟩

/-! ### The Mayer–Vietoris sequence of the two halves -/

private theorem half_union_half : half (g := g) 1 ∪ half (-1) = univ :=
  eq_univ_of_forall fun x ↦ by
    by_cases h : -2⁻¹ < (x : ℂ × ℝ).2
    · exact .inl (mem_half.2 (by rwa [one_mul]))
    · exact .inr (mem_half.2 (by linarith))

/-- On the boundary surface, off the two faces, the meridional weight about the `k`-th hole has
nonzero real part: the point is on a boundary circle, at distance `1 / 2` or at least `3 / 2` from
the centre of the `k`-th hole. -/
private theorem meridianWeight_re_ne_zero (k : Fin g) {p : ℂ × ℝ}
    (hp : p ∈ frontier (handlebody g)) (hs : |p.2| < 1) : (meridianWeight k p).re ≠ 0 := by
  rw [meridianWeight_re]
  rcases norm_sub_holeCenter_eq_or_ge_of_mem_frontier hp hs k with h | h
  · rw [h]
    norm_num
  · linarith

/-- The circle `ℝ / 2πℤ` without the angle `-π / 2`. -/
private def angleLower : Set (AddCircle (2 * π)) := {θ | -1 < Real.Angle.sin θ}

/-- The circle `ℝ / 2πℤ` without the angle `π / 2`. -/
private def angleUpper : Set (AddCircle (2 * π)) := {θ | Real.Angle.sin θ < 1}

private theorem mem_angleLower {θ : AddCircle (2 * π)} :
    θ ∈ angleLower ↔ -1 < Real.Angle.sin θ :=
  Iff.rfl

private theorem mem_angleUpper {θ : AddCircle (2 * π)} :
    θ ∈ angleUpper ↔ Real.Angle.sin θ < 1 :=
  Iff.rfl

private theorem isOpen_angleLower : IsOpen angleLower :=
  isOpen_lt continuous_const Real.Angle.continuous_sin

private theorem isOpen_angleUpper : IsOpen angleUpper :=
  isOpen_lt Real.Angle.continuous_sin continuous_const

private theorem angleLower_union_angleUpper : angleLower ∪ angleUpper = univ :=
  eq_univ_of_forall fun θ ↦ by
    by_cases h : -1 < Real.Angle.sin θ
    · exact .inl h
    · exact .inr (show Real.Angle.sin θ < 1 by linarith)

/-- On the half of the boundary surface on the side of the face of height `ε = ±1`, the sine of the
meridional angle about a hole, times `ε`, is greater than `-1`: either `ε s ≥ 0`, `s` the height,
and the sine has the sign of `s`, or the point is on a wall, where the meridional weight has nonzero
real part, so the sine has absolute value less than `1`. -/
private theorem neg_one_lt_mul_sin_arg_meridianWeight (k : Fin g) {ε : ℝ} (hε : |ε| = 1)
    {x : Bd g} (hx : x ∈ half ε) : -1 < ε * Real.sin (arg (meridianWeight k (x : ℂ × ℝ))) := by
  rw [mem_half] at hx
  by_cases h : 0 ≤ ε * (x : ℂ × ℝ).2
  · rw [sin_arg, meridianWeight_im, ← mul_div_assoc]
    linarith [div_nonneg h (norm_nonneg (meridianWeight k (x : ℂ × ℝ)))]
  · have hs : |(x : ℂ × ℝ).2| < 1 := by
      have : |ε * (x : ℂ × ℝ).2| < 2⁻¹ := abs_lt.2 ⟨hx, by linarith⟩
      rw [abs_mul, hε, one_mul] at this
      linarith
    have hre := meridianWeight_re_ne_zero k x.property hs
    have hw0 : meridianWeight k (x : ℂ × ℝ) ≠ 0 := fun h0 ↦ hre (by rw [h0, zero_re])
    have hsin : |ε * Real.sin (arg (meridianWeight k (x : ℂ × ℝ)))| < 1 := by
      rw [abs_mul, hε, one_mul, sin_arg, abs_div, abs_norm, div_lt_one (norm_pos_iff.2 hw0)]
      exact Complex.abs_im_lt_norm.2 hre
    linarith [neg_abs_le (ε * Real.sin (arg (meridianWeight k (x : ℂ × ℝ))))]

/-- The meridional angle about a hole sends the half of the boundary surface on the side of the
top face away from the angle `-π / 2`. -/
private theorem mapsTo_half_one (k : Fin g) :
    MapsTo (handlebodyMeridianAngle g k) (half 1) angleLower := fun x hx ↦ by
  rw [mem_angleLower, handlebodyMeridianAngle_eq_arg, Real.Angle.sin_coe]
  linarith [neg_one_lt_mul_sin_arg_meridianWeight k (by norm_num) hx]

/-- The meridional angle about a hole sends the half of the boundary surface on the side of the
bottom face away from the angle `π / 2`. -/
private theorem mapsTo_half_neg_one (k : Fin g) :
    MapsTo (handlebodyMeridianAngle g k) (half (-1)) angleUpper := fun x hx ↦ by
  rw [mem_angleUpper, handlebodyMeridianAngle_eq_arg, Real.Angle.sin_coe]
  linarith [neg_one_lt_mul_sin_arg_meridianWeight k (by norm_num) hx]

/-! ### Zeroth homology of the walls -/

variable (g) in
/-- The common part of the two halves: the points of the walls at height in `(-1/2, 1/2)`. -/
private abbrev Wall := ↥(half (g := g) 1 ∩ half (-1))

private theorem abs_lt_of_wall (x : Wall g) : |((x : Bd g) : ℂ × ℝ).2| < 2⁻¹ := by
  have h₁ := mem_half.1 x.property.1
  have h₂ := mem_half.1 x.property.2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A point of the walls, given by a point of `ℂ × ℝ` on the boundary surface at height in
`(-1/2, 1/2)`. -/
private def wallPoint (q : ℂ × ℝ) (hq : q ∈ frontier (handlebody g)) (hs : |q.2| < 2⁻¹) :
    Wall g :=
  ⟨⟨⟨q, (isClosed_handlebody g).frontier_subset hq⟩, hq⟩,
    mem_half.2 (by rw [one_mul]; exact (abs_lt.1 hs).1),
    mem_half.2 (by linarith [(abs_lt.1 hs).2])⟩

/-- Two points of the walls joined by a path in a set of points of the walls are joined in the
walls. -/
private theorem joined_wallPoint {S : Set (ℂ × ℝ)} (hS : IsPathConnected S)
    (hSf : ∀ q ∈ S, q ∈ frontier (handlebody g) ∧ |q.2| < 2⁻¹) {x : Wall g}
    (hx : ((x : Bd g) : ℂ × ℝ) ∈ S) {q : ℂ × ℝ} (hq : q ∈ S) :
    Joined x (wallPoint q (hSf q hq).1 (hSf q hq).2) := by
  obtain ⟨γ, hγ⟩ := hS.joinedIn _ hx _ hq
  exact ⟨{ toFun t := wallPoint (γ t) (hSf _ (hγ t)).1 (hSf _ (hγ t)).2
           continuous_toFun := ((γ.continuous.subtype_mk _).subtype_mk _).subtype_mk _
           source' := Subtype.ext (Subtype.ext (Subtype.ext γ.source))
           target' := Subtype.ext (Subtype.ext (Subtype.ext γ.target)) }⟩

/-- The part of the wall of the `k`-th hole in the walls. -/
private def holeWall (k : Fin g) : Set (ℂ × ℝ) :=
  Metric.sphere (holeCenter g k : ℂ) 2⁻¹ ×ˢ Ioo (-2⁻¹) 2⁻¹

variable (g) in
/-- The part of the outer wall in the walls. -/
private def outerWall : Set (ℂ × ℝ) := Metric.sphere (0 : ℂ) (g + 1) ×ˢ Ioo (-2⁻¹) 2⁻¹

private theorem isPathConnected_sphere_prod_Ioo (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsPathConnected (Metric.sphere c r ×ˢ Ioo (-2⁻¹ : ℝ) 2⁻¹) :=
  (isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) c hr).prod
    ((convex_Ioo _ _).isPathConnected ⟨0, by norm_num, by norm_num⟩)

private theorem holeWall_spec (k : Fin g) :
    ∀ q ∈ holeWall k, q ∈ frontier (handlebody g) ∧ |q.2| < 2⁻¹ := by
  rintro ⟨z, s⟩ ⟨hz, hs⟩
  rw [mem_sphere_iff_norm] at hz
  exact ⟨mem_frontier_handlebody_of_wall (.inr ⟨k, hz⟩) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    abs_lt.2 hs⟩

private theorem outerWall_spec :
    ∀ q ∈ outerWall g, q ∈ frontier (handlebody g) ∧ |q.2| < 2⁻¹ := by
  rintro ⟨z, s⟩ ⟨hz, hs⟩
  rw [mem_sphere_zero_iff_norm] at hz
  exact ⟨mem_frontier_handlebody_of_wall (.inl hz) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    abs_lt.2 hs⟩

/-- A base point on the wall of the `k`-th hole. -/
private def holeWallBase (k : Fin g) : Wall g :=
  wallPoint ((holeCenter g k : ℂ) + 2⁻¹, 0)
    (holeWall_spec k _ ⟨by simp, by norm_num, by norm_num⟩).1
    (holeWall_spec k _ ⟨by simp, by norm_num, by norm_num⟩).2

private theorem norm_natCast_add_one : ‖(((g + 1 : ℝ)) : ℂ)‖ = g + 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

variable (g) in
/-- A base point on the outer wall. -/
private def outerWallBase : Wall g :=
  wallPoint (((g + 1 : ℝ) : ℂ), 0)
    (outerWall_spec _ ⟨mem_sphere_zero_iff_norm.2 norm_natCast_add_one, by norm_num,
      by norm_num⟩).1
    (outerWall_spec _ ⟨mem_sphere_zero_iff_norm.2 norm_natCast_add_one, by norm_num,
      by norm_num⟩).2

/-- Every point of the walls is on the wall of a hole or on the outer wall. -/
private theorem mem_holeWall_or_mem_outerWall (x : Wall g) :
    (∃ k : Fin g, ((x : Bd g) : ℂ × ℝ) ∈ holeWall k) ∨ ((x : Bd g) : ℂ × ℝ) ∈ outerWall g := by
  have hs := abs_lt_of_wall x
  rcases norm_eq_or_exists_norm_sub_holeCenter_eq_of_mem_frontier (x : Bd g).property
    (by linarith) with h | ⟨k, h⟩
  · exact .inr ⟨mem_sphere_zero_iff_norm.2 h, abs_lt.1 hs⟩
  · exact .inl ⟨k, mem_sphere_iff_norm.2 h, abs_lt.1 hs⟩

/-- The intersection of the two half-circles: the angles of nonzero cosine. -/
private abbrev AngleWall := ↥(angleLower ∩ angleUpper)

private theorem cos_ne_zero_of_angleWall (θ : AngleWall) :
    Real.Angle.cos (θ : AddCircle (2 * π)) ≠ 0 := fun h ↦ by
  have h₁ := mem_angleLower.1 θ.property.1
  have h₂ := mem_angleUpper.1 θ.property.2
  have := Real.Angle.cos_sq_add_sin_sq (θ : AddCircle (2 * π))
  rw [h] at this
  nlinarith

/-- The morphism `ℤ → ℤ` which is the identity at the angles of negative cosine and zero at the
others. -/
private def negCos (θ : AngleWall) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  if Real.Angle.cos (θ : AddCircle (2 * π)) < 0 then 𝟙 _ else 0

/-- The cosine has no zero on the intersection of the two half-circles, so by the intermediate
value theorem its sign is constant along paths there. -/
private theorem negCos_eq_of_path {θ θ' : AngleWall} (γ : Path θ θ') : negCos θ = negCos θ' := by
  have hc : Continuous fun t ↦ Real.Angle.cos ((γ t : AngleWall) : AddCircle (2 * π)) :=
    Real.Angle.continuous_cos.comp γ.continuous.subtypeVal
  have key : Real.Angle.cos (θ : AddCircle (2 * π)) < 0 ↔
      Real.Angle.cos (θ' : AddCircle (2 * π)) < 0 := by
    constructor <;> intro h <;> by_contra h' <;> push Not at h'
    · obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc ⟨by simpa using h.le, by simpa using h'⟩
      exact cos_ne_zero_of_angleWall (γ t) ht
    · obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc ⟨by simpa using h.le, by simpa using h'⟩
      exact cos_ne_zero_of_angleWall (γ t) ht
  simp only [negCos, key]

/-- The morphism out of the zeroth homology of the intersection of the two half-circles counting
the points of negative cosine. -/
private def negCosDesc :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of AngleWall) ⟶ ModuleCat.of ℤ ℤ :=
  singularHomology₀Desc (ModuleCat.of ℤ ℤ) (X := TopCat.of AngleWall) negCos
    fun _ _ γ ↦ negCos_eq_of_path γ

/-- The meridional angle about the `k`-th hole on the walls. -/
private def wallAngle (k : Fin g) : C(Wall g, AngleWall) :=
  ⟨((mapsTo_half_one k).inter_inter (mapsTo_half_neg_one k)).restrict,
    (handlebodyMeridianAngle g k).continuous.restrict _⟩

/-- The meridional angle about the `k`-th hole on the walls is the meridional angle of the point
of the boundary surface. -/
private theorem coe_wallAngle_apply (k : Fin g) (x : Wall g) :
    ((wallAngle k x : AngleWall) : AddCircle (2 * π)) = handlebodyMeridianAngle g k x := by
  rw [wallAngle, ContinuousMap.coe_mk, MapsTo.val_restrict_apply]

/-- On the boundary surface, the cosine of the meridional angle has the sign of the real part of
the meridional weight. -/
private theorem cos_handlebodyMeridianAngle (k : Fin g) (x : Bd g) :
    Real.Angle.cos (handlebodyMeridianAngle g k x) =
      (meridianWeight k (x : ℂ × ℝ)).re / ‖meridianWeight k (x : ℂ × ℝ)‖ := by
  rw [handlebodyMeridianAngle_eq_arg, Real.Angle.cos_coe,
    cos_arg (meridianWeight_ne_zero k x.property)]

open scoped Classical in
/-- On the walls, the meridional angle about the `k`-th hole has negative cosine exactly on the wall
of the `k`-th hole. -/
private theorem negCos_wallAngle (k : Fin g) (x : Wall g) :
    negCos (wallAngle k x) =
      if ((x : Bd g) : ℂ × ℝ) ∈ holeWall k then 𝟙 (ModuleCat.of ℤ ℤ) else 0 := by
  have hpos : 0 < ‖meridianWeight k ((x : Bd g) : ℂ × ℝ)‖ :=
    norm_pos_iff.2 (meridianWeight_ne_zero k (x : Bd g).property)
  have hcos : Real.Angle.cos ((wallAngle k x : AngleWall) : AddCircle (2 * π)) =
      (meridianWeight k ((x : Bd g) : ℂ × ℝ)).re / ‖meridianWeight k ((x : Bd g) : ℂ × ℝ)‖ := by
    rw [coe_wallAngle_apply, cos_handlebodyMeridianAngle]
  have hdist : ‖((x : Bd g) : ℂ × ℝ).1 - holeCenter g k‖ = 2⁻¹ ↔
      ((x : Bd g) : ℂ × ℝ) ∈ holeWall k := by
    simp [holeWall, mem_sphere_iff_norm, abs_lt.1 (abs_lt_of_wall x)]
  simp only [negCos, hcos, div_neg_iff, hpos, and_true, not_lt.2 hpos.le, and_false, false_or,
    meridianWeight_re, sub_neg, ← hdist]
  rcases norm_sub_holeCenter_eq_or_ge_of_mem_frontier (x : Bd g).property
    (by linarith [abs_lt_of_wall x]) k with h | h
  · simp only [h, ↓reduceIte]
    norm_num
  · have h1 : ¬‖((x : Bd g) : ℂ × ℝ).1 - holeCenter g k‖ < 1 := not_lt.2 (by linarith)
    have h2 : ‖((x : Bd g) : ℂ × ℝ).1 - holeCenter g k‖ ≠ 2⁻¹ := fun e ↦ by linarith
    simp [h1, h2]

/-- The zeroth homology of the walls, with integer coefficients. -/
private abbrev WallH₀ (g : ℕ) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (Wall g))

/-- The number of points of a class of zeroth homology of the walls on the wall of the `k`-th hole,
read through the meridional angle about that hole. -/
private def wallCount (k : Fin g) : WallH₀ g →ₗ[ℤ] ℤ :=
  negCosDesc.hom ∘ₗ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (wallAngle k))).hom

open scoped Classical in
private theorem wallCount_singularHomology₀Section (k : Fin g) (x : Wall g) :
    wallCount k ((singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of (Wall g)) x).hom 1) =
      if ((x : Bd g) : ℂ × ℝ) ∈ holeWall k then 1 else 0 := by
  have h : singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of (Wall g)) x ≫
      ((AlgebraicTopology.singularHomologyFunctor _ 0).obj _).map (TopCat.ofHom (wallAngle k)) ≫
        negCosDesc = negCos (wallAngle k x) := by
    simp only [singularHomology₀Section_naturality_assoc, negCosDesc,
      singularHomology₀Section_singularHomology₀Desc, TopCat.hom_ofHom]
  have h1 := ConcreteCategory.congr_hom h 1
  rw [negCos_wallAngle, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  rw [wallCount, LinearMap.comp_apply, h1]
  split_ifs <;> simp

/-- The class of the base point of the outer wall, plus the differences of the classes of the base
points of the walls of the holes and of the outer wall, weighted by the counts on those walls. -/
private def wallSum : WallH₀ g →ₗ[ℤ] WallH₀ g :=
  ∑ k : Fin g, ((singularHomology₀Section (ModuleCat.of ℤ ℤ) (holeWallBase k)).hom -
      (singularHomology₀Section (ModuleCat.of ℤ ℤ) (outerWallBase g)).hom) ∘ₗ wallCount k +
    (singularHomology₀Section (ModuleCat.of ℤ ℤ) (outerWallBase g)).hom ∘ₗ
      ((TopCat.of (Wall g)).singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom

/-- **The zeroth homology of the walls.** The walls are the wall of each hole and the outer wall,
each path connected, so a class of zeroth homology is determined by its counts on the walls of the
holes and its augmentation. -/
private theorem wallSum_eq_id : wallSum (g := g) = LinearMap.id := by
  have h : ModuleCat.ofHom (wallSum (g := g)) = 𝟙 _ := by
    refine singularHomology₀_hom_ext _ fun x ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have hε : ((TopCat.of (Wall g)).singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom
        ((singularHomology₀Section (ModuleCat.of ℤ ℤ) (X := TopCat.of (Wall g)) x).hom 1) = 1 :=
      singularHomology₀Section_singularHomology₀ε_apply ℤ _ _ x 1
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, Category.comp_id,
      wallSum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply, hε,
      wallCount_singularHomology₀Section _ x]
    rcases mem_holeWall_or_mem_outerWall x with ⟨j, hj⟩ | ho
    · have hk (k : Fin g) : ((x : Bd g) : ℂ × ℝ) ∈ holeWall k ↔ k = j := by
        refine ⟨fun hk ↦ by_contra fun hkj ↦ ?_, fun h ↦ h ▸ hj⟩
        have h₁ := mem_sphere_iff_norm.1 hk.1
        have h₂ := mem_sphere_iff_norm.1 hj.1
        linarith [three_halves_le_norm_sub_holeCenter_of_ne hkj h₁.le]
      simp only [hk]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
      simp only [↓reduceIte, sub_add_cancel]
      exact congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ _ ↦ f.hom 1)
        (singularHomology₀Section_eq_of_joined _ (joined_wallPoint
          (q := ((holeCenter g j : ℂ) + 2⁻¹, 0))
          (isPathConnected_sphere_prod_Ioo _ (by norm_num)) (holeWall_spec j) hj
          ⟨by simp, by norm_num, by norm_num⟩).symm)
    · have hk (k : Fin g) : ((x : Bd g) : ℂ × ℝ) ∉ holeWall k := fun hk ↦ by
        have h₁ := mem_sphere_iff_norm.1 hk.1
        have h₂ := mem_sphere_zero_iff_norm.1 ho.1
        linarith [two_le_norm_sub_holeCenter_of_le_norm h₂.ge k]
      simp only [hk, ↓reduceIte, map_zero, sub_self, Finset.sum_const_zero, zero_add]
      exact congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ _ ↦ f.hom 1)
        (singularHomology₀Section_eq_of_joined _ (joined_wallPoint
          (q := (((g + 1 : ℝ) : ℂ), 0))
          (isPathConnected_sphere_prod_Ioo _ (by positivity)) outerWall_spec ho
          ⟨mem_sphere_zero_iff_norm.2 norm_natCast_add_one, by norm_num, by norm_num⟩).symm)
  exact congrArg ModuleCat.Hom.hom h

/-- A class of zeroth homology of the walls with no points on the walls of the holes and
augmentation zero vanishes. -/
private theorem eq_zero_of_wallCount_eq_zero {ξ : WallH₀ g} (hψ : ∀ k, wallCount k ξ = 0)
    (hε : ((TopCat.of (Wall g)).singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom ξ = 0) : ξ = 0 := by
  have := LinearMap.congr_fun (wallSum_eq_id (g := g)) ξ
  simp only [wallSum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, hψ, hε,
    map_zero, Finset.sum_const_zero, zero_add, LinearMap.id_apply] at this
  exact this.symm

/-! ### The kernel of the inclusion of the boundary surface -/

/-- A combination of longitudes vanishing in the handlebody is zero: the longitudes go to a basis of
its first homology. -/
private theorem eq_zero_of_mem_span_handlebodyLongitudeCircle
    {y : ((singularChains ℤ).obj (TopCat.of (Bd g))).homology 1}
    (hy : y ∈ Submodule.span ℤ
      (range fun k ↦ circleClass ℤ (handlebodyLongitudeCircle (g := g) k)))
    (h0 : singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal (Bd g)) y = 0) : y = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
  have hb (k : Fin g) : singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal (Bd g))
      (circleClass ℤ (handlebodyLongitudeCircle k)) = handlebodyFirstHomologyBasis g k := by
    rw [circleClass_eq_of_apply_eq ℤ _ (handlebodyLongitude k) fun t ↦
      Subtype.ext (Subtype.ext (by simp [Circle.coe_exp]))]
    exact singularHomologyMap_handlebodyLongitude k
  simp only [map_sum, LinearMap.map_smul, hb] at h0
  have hc := Fintype.linearIndependent_iff.1 (handlebodyFirstHomologyBasis g).linearIndependent c h0
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [hc k]; exact Module.zero_smul _

/-- The classes of the two halves of the boundary surface are combinations of longitudes. -/
private theorem singularHomologyMap_subtypeVal_half_mem_span_handlebodyLongitudeCircle
    {ε : ℝ} (hε : |ε| = 1)
    (a : ((singularChains ℤ).obj (TopCat.of (half (g := g) ε))).homology 1) :
    singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal (half (g := g) ε)) a ∈
      Submodule.span ℤ (range fun k ↦ circleClass ℤ (handlebodyLongitudeCircle (g := g) k)) := by
  have := singularHomologyMap_subtypeVal_half_mem_span hε a
  rwa [funext (circleClass_faceHoleCircle hε)] at this

/-- **The Mayer–Vietoris boundary of a class along which no meridional angle winds vanishes.** The
boundary in the zeroth homology of the walls is counted, on the wall of each hole, by the winding
of the meridional angle about that hole, through the naturality of the boundary map for the
meridional angle and the cover of the circle by the complements of `±π / 2`; its augmentation
vanishes since it vanishes in the zeroth homology of a half. -/
private theorem mayerVietorisδ_eq_zero
    {y : ((singularChains ℤ).obj (TopCat.of (Bd g))).homology 1}
    (hμ : ∀ k, singularHomologyMap ℤ 1 (handlebodyMeridianAngle g k) y = 0) :
    (TopCat.mayerVietorisδ (X := TopCat.of (Bd g)) (ModuleCat.of ℤ ℤ) (isOpen_half 1)
      (isOpen_half (-1)) half_union_half 1 0).hom y = 0 := by
  let R := ModuleCat.of ℤ ℤ
  have hU := isOpen_half (g := g) 1
  have hV := isOpen_half (g := g) (-1)
  have hUV := half_union_half (g := g)
  let δ := TopCat.mayerVietorisδ (X := TopCat.of (Bd g)) R hU hV hUV 1 0
  have hψ (k : Fin g) : negCosDesc.hom ((((AlgebraicTopology.singularHomologyFunctor _ 0).obj
      R).map (TopCat.ofHom (wallAngle k))).hom (δ.hom y)) = 0 := by
    have h₁ : δ ≫ ((AlgebraicTopology.singularHomologyFunctor _ 0).obj R).map
          (TopCat.ofHom (wallAngle k)) =
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (handlebodyMeridianAngle g k))) R 1 ≫
          TopCat.mayerVietorisδ R isOpen_angleLower isOpen_angleUpper
            angleLower_union_angleUpper 1 0 :=
      TopCat.mayerVietorisδ_naturality (X := TopCat.of (Bd g)) R hU hV hUV isOpen_angleLower
        isOpen_angleUpper angleLower_union_angleUpper
        (TopCat.ofHom (handlebodyMeridianAngle g k)) (mapsTo_half_one k) (mapsTo_half_neg_one k)
        1 0
    -- The map induced by the meridional angle on first homology kills `y`.
    have h₂ : (((AlgebraicTopology.singularHomologyFunctor _ 0).obj R).map
          (TopCat.ofHom (wallAngle k))).hom (δ.hom y) =
        (TopCat.mayerVietorisδ R isOpen_angleLower isOpen_angleUpper
          angleLower_union_angleUpper 1 0).hom
          (singularHomologyMap ℤ 1 (handlebodyMeridianAngle g k) y) :=
      ConcreteCategory.congr_hom h₁ y
    rw [h₂, hμ k]
    exact (congrArg negCosDesc.hom (map_zero _)).trans (map_zero _)
  have hε : ((TopCat.of (Wall g)).singularHomology₀ε R).hom (δ.hom y) = 0 := by
    -- The first component of the boundary of `y`, in the zeroth homology of the top half, is zero.
    have hzero : (SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (inter_subset_left (s := half (g := g) 1) (t := half (-1))))))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
          (inter_subset_right (s := half (g := g) 1) (t := half (-1)))))) 0).hom (δ.hom y) =
        0 :=
      ConcreteCategory.congr_hom
        (TopCat.mayerVietorisδ_toBiprod (X := TopCat.of (Bd g)) R hU hV hUV 1 0) y
    rw [TauCeti.mayerVietorisToBiprod_eq_lift] at hzero
    have h₂ := ((ModuleCat.biprod_lift_apply_eq_zero_iff _ _ _).1 hzero).1
    rw [← singularHomologyMap_singularHomology₀ε R (TopCat.ofHom (ContinuousMap.inclusion
      (inter_subset_left (s := half (g := g) 1) (t := half (-1)))))]
    exact (congrArg ((TopCat.of (half (g := g) 1)).singularHomology₀ε R).hom h₂).trans
      (map_zero _)
  exact eq_zero_of_wallCount_eq_zero hψ hε

/-- **The Mayer–Vietoris argument.** A class of the boundary surface which vanishes in the
handlebody and along which no meridional angle winds is zero: its Mayer–Vietoris boundary in the
zeroth homology of the walls vanishes, so it comes from the two halves, and is a combination of
longitudes. -/
private theorem eq_zero_of_forall_singularHomologyMap_handlebodyMeridianAngle_eq_zero
    {y : ((singularChains ℤ).obj (TopCat.of (Bd g))).homology 1}
    (h0 : singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal (Bd g)) y = 0)
    (hμ : ∀ k, singularHomologyMap ℤ 1 (handlebodyMeridianAngle g k) y = 0) : y = 0 := by
  let R := ModuleCat.of ℤ ℤ
  obtain ⟨b, hb⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (TopCat.mayerVietoris_exact₃ (X := TopCat.of (Bd g)) R (isOpen_half 1) (isOpen_half (-1))
      half_union_half 1 0) y).1 (mayerVietorisδ_eq_zero hμ)
  refine eq_zero_of_mem_span_handlebodyLongitudeCircle ?_ h0
  let f₁ := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (half (g := g) 1)))
  let f₂ := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (half (g := g) (-1))))
  let M₁ := (TopCat.toSSet.obj (TopCat.of (half (g := g) 1))).homology R 1
  let M₂ := (TopCat.toSSet.obj (TopCat.of (half (g := g) (-1)))).homology R 1
  -- The class `y` is the sum of the images of the two components of `b`.
  have hy : y = singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal (half (g := g) 1))
      ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) b) +
      singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal (half (g := g) (-1)))
        ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) b) := by
    have e₁ := ConcreteCategory.congr_hom (SSet.inl_mayerVietorisFromBiprod R f₁ f₂ 1)
      ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) b)
    have e₂ := ConcreteCategory.congr_hom (SSet.inr_mayerVietorisFromBiprod R f₁ f₂ 1)
      ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) b)
    rw [ConcreteCategory.comp_apply] at e₁ e₂
    rw [← hb]
    conv_lhs => rw [← ModuleCat.biprod_inl_fst_add_inr_snd_apply b]
    rw [map_add, e₁, e₂, ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map,
      ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map]
    -- The sides agree up to the `let`-bound names `f₁`, `f₂` and `R`, and the application of
    -- morphisms of `ModuleCat` through `ConcreteCategory.hom` rather than `ModuleCat.Hom.hom`.
    rfl
  rw [hy]
  exact add_mem
    (singularHomologyMap_subtypeVal_half_mem_span_handlebodyLongitudeCircle (by norm_num) _)
    (singularHomologyMap_subtypeVal_half_mem_span_handlebodyLongitudeCircle (by norm_num) _)

/-- **The meridians generate the kernel of the inclusion of the boundary surface of a
handlebody.** For the standard handlebody of genus `g`, the kernel of the map
`H₁(∂H; ℤ) → H₁(H; ℤ)` induced by the inclusion of its boundary surface is spanned by the classes
of the `g` meridians `TauCeti.handlebodyMeridian g k`, the boundaries of the meridian discs. -/
theorem ker_singularHomologyMap_subtypeVal_frontier_handlebody :
    LinearMap.ker (singularHomologyMap ℤ 1
        (ContinuousMap.subtypeVal {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)})) =
      Submodule.span ℤ (range fun k ↦
        singularHomologyMap ℤ 1 (handlebodyMeridian g k) (AddCircle.fundamentalClass (2 * π))) := by
  set M : Fin g → ((singularChains ℤ).obj (TopCat.of (Bd g))).homology 1 := fun k ↦
    singularHomologyMap ℤ 1 (handlebodyMeridian g k) (AddCircle.fundamentalClass (2 * π)) with hM
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
  · -- Subtract from `x` the meridians, each as many times as its meridional angle winds along `x`.
    set n : Fin g → ℤ := fun k ↦ AddCircle.firstHomologyAddEquiv (2 * π)
      (singularHomologyMap ℤ 1 (handlebodyMeridianAngle g k) x)
    have hx' : x - ∑ k, n k • M k = 0 := by
      refine eq_zero_of_forall_singularHomologyMap_handlebodyMeridianAngle_eq_zero ?_ fun j ↦ ?_
      · rw [map_sub, map_sum, LinearMap.mem_ker.1 hx, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_zsmul, hM, singularHomologyMap_subtypeVal_handlebodyMeridian_eq_zero, zsmul_zero]
      · rw [map_sub, map_sum, Finset.sum_eq_single j (fun k _ hkj ↦ by
            rw [map_zsmul, hM,
              singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian_eq_zero_of_ne hkj,
              zsmul_zero]) (by simp),
          map_zsmul, hM, singularHomologyMap_handlebodyMeridianAngle_handlebodyMeridian,
          sub_eq_zero]
        exact AddCircle.eq_firstHomologyAddEquiv_zsmul_fundamentalClass _ _
    rw [sub_eq_zero.1 hx']
    exact Submodule.sum_mem _ fun k _ ↦ zsmul_mem (Submodule.subset_span (mem_range_self k)) _
  · rintro _ ⟨k, rfl⟩
    exact singularHomologyMap_subtypeVal_handlebodyMeridian_eq_zero k

/-- **The meridians generate the kernel on first homology for a handlebody in a space.** Let
`e : A ≃ₜ TauCeti.handlebody g` be a homeomorphism from a subset `A` of a space `X`, and let
`T ⊆ A` correspond to the boundary surface of the standard handlebody. Then the kernel of the map
`H₁(T; ℤ) → H₁(A; ℤ)` induced by the inclusion is spanned by the classes of the images
`θ ↦ e⁻¹ (m k θ)` of the `g` meridians `m k = TauCeti.handlebodyMeridian g k` of the standard
handlebody. -/
theorem ker_singularHomologyMap_inclusion_handlebody {X : Type} [TopologicalSpace X] {A T : Set X}
    (hTA : T ⊆ A) (e : A ≃ₜ handlebody g)
    (hmem : ∀ p : A, (p : X) ∈ T ↔ (e p : ℂ × ℝ) ∈ frontier (handlebody g)) :
    LinearMap.ker (singularHomologyMap ℤ 1 (ContinuousMap.inclusion hTA)) =
      Submodule.span ℤ (range fun k ↦
        singularHomologyMap ℤ 1
          ((handlebodyFrontierHomeomorph hTA e hmem).toContinuousMap.comp (handlebodyMeridian g k))
          (AddCircle.fundamentalClass (2 * π))) := by
  set ι := handlebodyFrontierHomeomorph hTA e hmem
  have hsurj : Function.Surjective (singularHomologyMap ℤ 1 ι.toContinuousMap) :=
    Function.RightInverse.surjective ι.singularHomologyMap_apply_symm_apply
  have hinj : Function.Injective (singularHomologyMap ℤ 1 e.symm.toContinuousMap) :=
    Function.LeftInverse.injective e.symm.singularHomologyMap_symm_apply_apply
  -- On the standard boundary surface, the inclusion of `T` into `A` is `e⁻¹`.
  have hcomp : (ContinuousMap.inclusion hTA).comp ι.toContinuousMap =
      e.symm.toContinuousMap.comp
        (ContinuousMap.subtypeVal {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)}) :=
    ContinuousMap.ext fun y ↦ Subtype.ext (coe_handlebodyFrontierHomeomorph_apply hTA e hmem y)
  have hker : (LinearMap.ker (singularHomologyMap ℤ 1 (ContinuousMap.inclusion hTA))).comap
      (singularHomologyMap ℤ 1 ι.toContinuousMap) =
        LinearMap.ker (singularHomologyMap ℤ 1 (ContinuousMap.subtypeVal
          {y : handlebody g | (y : ℂ × ℝ) ∈ frontier (handlebody g)})) := by
    ext y
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker,
      ← ContinuousMap.singularHomologyMap_comp, hcomp, ContinuousMap.singularHomologyMap_comp,
      hinj.eq_iff' (map_zero _)]
  rw [← Submodule.map_comap_eq_of_surjective hsurj (LinearMap.ker _), hker,
    ker_singularHomologyMap_subtypeVal_frontier_handlebody, Submodule.map_span, ← range_comp]
  simp only [Function.comp_def, ContinuousMap.singularHomologyMap_comp]

end TauCeti
