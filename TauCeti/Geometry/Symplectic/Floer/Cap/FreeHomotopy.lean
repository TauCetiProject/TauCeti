/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Disc
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The area of a cap lifted along a smooth free homotopy of loops

A Floer cylinder, the end of a pair of pants or the core of a pair of pants is a homotopy of
loops whose base point moves: a free homotopy of loops `F` from a loop `γ₀` at `x` to a loop `γ₁`
at `y`. Caps of `γ₀` lift along it to caps of `γ₁`
(`TauCeti.Floer.RawCap.transportAlong`, `TauCeti.Floer.SphericalCapClass.transportAlong`): the cap
is transported along the seam `s ↦ F (s, 0)` and then glued to the conjugated based homotopy. The
energy identity of a Floer solution has the area `∫ F^* ω` of the cylinder as its topological term,
and capped Floer theory needs this term as a difference of areas of caps of the two ends. This
file computes the area of a lifted cap when `F` is smooth.

Let `F` be given on `[0, 1] × [0, 1]` by a smooth map `f : ℝ × ℝ → M` of period one in the second
coordinate, into a compact manifold `M`, and let `φ` be a closed `C¹` two-form. Then for every raw
cap `D` of `γ₀`, when both loops have smooth based caps,

`area (transportAlong F D) = area D - ∫_{[0, 1]²} f^* φ`

(`TauCeti.Floer.RawCap.area_transportAlong_of_forall_apply_eq`), and the same holds for cap
classes (`TauCeti.Floer.SphericalCapClass.area_transportAlong_of_forall_apply_eq`). The area is
measured with the cap oriented from its loop to its centre, as in `TauCeti.Floer.RawCap.area`; the
lifted cap runs backwards through the cylinder from `γ₁` to `γ₀` and then through `D`, which
accounts for the sign. When the seam of `F` stays at the base point this is the gluing law
`TauCeti.Floer.RawCap.area_homotopyClass_comp`; the point here is that the seam may move.

The proof reduces to the disc swept out by the image of a smooth map of the plane, whose area is
computed in `TauCeti.Geometry.Symplectic.Floer.Cap.Disc`.

* Both sides change by the same integral over a sphere when `D` changes
  (`TauCeti.Floer.RawCap.transportAlong_vadd`, `TauCeti.Floer.RawCap.area_vadd`, and the
  invariance of the integral over spheres under change of base point,
  `TauCeti.sphereIntegral_homotopyGroupTransport`), so it suffices to take for `D` the raw cap of a
  smooth based cap `u` of `γ₀`, reparametrized to rest near the ends of its parameter interval.
* That raw cap is the trivial cap of the constant loop lifted along the free homotopy swept out by
  `u` run backwards, and lifting along the concatenation of that homotopy with `F` is lifting along
  each in turn (`TauCeti.Floer.RawCap.transportAlong_trans`). After a reparametrization of the time
  of `F`, which does not change the lift
  (`TauCeti.Floer.RawCap.transportAlong_eq_of_forall_apply_eq_apply`), this concatenation is the
  image of the radial homotopy `(s, t) ↦ s e^{2π i t}` of the plane under the smooth map `v` that
  sends `ρ e^{2π i t}` to the disc `u` for `ρ ≤ 1/2` and to the cylinder `f` for `ρ ≥ 1/2`, read in
  polar coordinates. It is smooth across the circle `ρ = 1/2` because both pieces rest there, and
  at the origin because `u` rests at its centre.
* The area of the resulting cap is the integral of `φ` over the cone
  `(s, t) ↦ v((1 - s) e^{2π i t})`
  (`TauCeti.Floer.RawCap.area_transportAlong_id_of_forall_apply_eq`), which splits into the
  integral over `u` minus the integral over `f`.

## Main results

* `TauCeti.Floer.RawCap.area_transportAlong_of_forall_apply_eq`: the area of a raw cap lifted
  along a smooth free homotopy of loops.
* `TauCeti.Floer.SphericalCapClass.area_transportAlong_of_forall_apply_eq`: the same for cap
  classes.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.1, on the action of paths on higher homotopy groups
  and the loop-space description of `π₂`.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the energy of cylinders.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap AlgebraicTopology HomotopyGroup Set Real
  TauCeti.ThricePuncturedSphere
open scoped Topology Topology.Homotopy

namespace TauCeti.Floer

section Area

open scoped _root_.Manifold ContDiff

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Collars -/

/-- The reparametrization `s ↦ β (3 s - 1)` of the parameter interval, which rests at `0` for
`s ≤ 1/3` and at `1` for `s ≥ 2/3`. -/
private def collar (s : ℝ) : ℝ := smoothTransition (3 * s - 1)

private theorem collar_of_le {s : ℝ} (hs : s ≤ 1 / 3) : collar s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

private theorem collar_of_ge {s : ℝ} (hs : 2 / 3 ≤ s) : collar s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

private theorem contDiff_collar : ContDiff ℝ ∞ collar :=
  smoothTransition.contDiff.comp (by fun_prop)

private theorem collar_zero : collar 0 = 0 :=
  collar_of_le (by norm_num)

private theorem collar_one : collar 1 = 1 :=
  collar_of_ge (by norm_num)

private theorem collar_mem (s : ℝ) : collar s ∈ unitInterval :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The collar as a self-map of the unit interval. -/
private def collarI (s : unitInterval) : unitInterval := ⟨collar s, collar_mem s⟩

private theorem continuous_collarI : Continuous collarI :=
  (contDiff_collar.continuous.comp continuous_subtypeVal).subtype_mk _

private theorem collarI_zero : collarI 0 = 0 :=
  Subtype.ext collar_zero

private theorem collarI_one : collarI 1 = 1 :=
  Subtype.ext collar_one

variable {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y} {u : ℝ × ℝ → M}

/-- A smooth based cap reparametrized by the collar is a smooth based cap. -/
private theorem isSmoothBasedCap_comp_collar (hu : IsSmoothBasedCap I γ₀ u) :
    IsSmoothBasedCap I γ₀ (u ∘ Prod.map collar id) where
  contMDiff := hu.contMDiff.comp (contDiff_collar.prodMap contDiff_id).contMDiff
  apply_add_one z := hu.apply_add_one (collar z.1, z.2)
  apply_zero t := by
    simpa [collar_zero] using hu.apply_zero t
  apply_one t := by
    simpa [collar_one] using hu.apply_one t
  apply_seam s := hu.apply_seam (collarI s)

/-- The free homotopy of loops from the constant loop at the centre to `γ₀` swept out by a smooth
based cap run backwards. -/
private def capHomotopy (hu : IsSmoothBasedCap I γ₀ u) :
    HomotopyWith (Path.refl x).toContinuousMap γ₀.toContinuousMap fun g => g 0 = g 1 where
  toFun q := u (1 - q.1, q.2)
  continuous_toFun := hu.contMDiff.continuous.comp (by fun_prop)
  map_zero_left t := by
    simpa using hu.apply_one t
  map_one_left t := by
    simpa using hu.apply_zero t
  prop' s := by
    simpa using (hu.apply_add_one (1 - s, 0)).symm

private theorem capHomotopy_apply (hu : IsSmoothBasedCap I γ₀ u) (q : unitInterval × unitInterval) :
    capHomotopy hu q = u (1 - q.1, q.2) :=
  rfl

/-- The raw cap of a smooth based cap is the trivial cap lifted along the free homotopy swept out
by the cap run backwards. -/
private theorem transportAlong_capHomotopy (hu : IsSmoothBasedCap I γ₀ u) :
    RawCap.transportAlong (capHomotopy hu) (𝟙 _) = hu.homotopyClass := by
  have hseam (s : unitInterval) : capHomotopy hu (s, 0) = x := by
    simpa [capHomotopy_apply] using hu.apply_seam (unitInterval.symm s)
  have hpath : (capHomotopy hu).loopPath hseam = hu.comp_prodMap_one_sub.toPath :=
    Path.ext <| funext fun s ↦ Path.ext <| funext fun t ↦ by
      simp [capHomotopy_apply, IsSmoothBasedHomotopy.toPath_apply]
  rw [RawCap.transportAlong_of_forall_eq _ hseam, hpath, Category.comp_id,
    ← IsSmoothBasedHomotopy.homotopyClass_def,
    IsSmoothBasedHomotopy.homotopyClass_comp_prodMap_one_sub, IsIso.inv_inv]

/-! ### The disc glued from a cap and a cylinder -/

variable {f : ℝ × ℝ → M}

/-- The map `(ρ, t) ↦ u (β (2 - 6ρ), t)` for `ρ ≤ 1/2` and `f (β (6ρ - 4), t)` for `ρ > 1/2`,
read in polar coordinates `ρ e^{2π i t}` of the plane: the cap `u` on the disc of radius `1/2`,
with its centre at the origin, and the cylinder `f` on the annulus `1/2 ≤ ρ ≤ 1`. -/
private def discMap (u f : ℝ × ℝ → M) (z : ℝ × ℝ) : M :=
  if z.1 ≤ 1 / 2 then u (collar (1 - 2 * z.1), z.2) else f (collar (2 * z.1 - 1), z.2)

variable (hu : IsSmoothBasedCap I γ₀ u) (hfp : ∀ z : ℝ × ℝ, f (z.1, z.2 + 1) = f z)
  (hγ₀ : ∀ t : unitInterval, f (0, t) = γ₀ t)
include hu hfp hγ₀

/-- The cap and the cylinder start at the same loop on the whole line `s = 0`. -/
private theorem apply_zero_eq (t : ℝ) : u (0, t) = f (0, t) :=
  congrFun (Function.Periodic.eq_of_eqOn_Ico (f := fun t ↦ u (0, t)) (g := fun t ↦ f (0, t))
    (fun t ↦ hu.apply_add_one (0, t)) (fun t ↦ hfp (0, t)) one_pos 0 <| by
      rw [zero_add]
      exact fun t ht ↦
        (hu.apply_zero ⟨t, ht.1, ht.2.le⟩).trans (hγ₀ ⟨t, ht.1, ht.2.le⟩).symm) t

/-- Below `ρ = 2/3` the glued map is the reparametrized cap. -/
private theorem discMap_of_lt {z : ℝ × ℝ} (hz : z.1 < 2 / 3) :
    discMap u f z = u (collar (1 - 2 * z.1), z.2) := by
  rw [discMap]
  split_ifs with h
  · rfl
  · rw [collar_of_le (by linarith), collar_of_le (by linarith),
      apply_zero_eq hu hfp hγ₀]

/-- Above `ρ = 1/3` the glued map is the reparametrized cylinder. -/
private theorem discMap_of_gt {z : ℝ × ℝ} (hz : 1 / 3 < z.1) :
    discMap u f z = f (collar (2 * z.1 - 1), z.2) := by
  rw [discMap]
  split_ifs with h
  · rw [collar_of_le (by linarith), collar_of_le (by linarith),
      apply_zero_eq hu hfp hγ₀]
  · rfl

/-- Near the origin the glued map rests at the centre of the cap. -/
private theorem discMap_of_le {z : ℝ × ℝ} (hz : z.1 ≤ 1 / 6) : discMap u f z = x := by
  rw [discMap_of_lt hu hfp hγ₀ (by linarith), collar_of_ge (by linarith),
    hu.apply_one_eq_apply_zero (isSmoothBasedCap_refl (I := I) x)]

omit hγ₀ in
/-- The glued map has period one in the angular coordinate. -/
private theorem discMap_apply_add_one (z : ℝ × ℝ) :
    discMap u f (z.1, z.2 + 1) = discMap u f z := by
  simp only [discMap]
  split_ifs
  · exact hu.apply_add_one (_, z.2)
  · exact hfp (_, z.2)

/-- The glued map is smooth. -/
private theorem contMDiff_discMap (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (discMap u f) := by
  intro z
  rcases lt_or_ge z.1 (2 / 3) with hz | hz
  · have hev : discMap u f =ᶠ[𝓝 z] u ∘ Prod.map (fun s ↦ collar (1 - 2 * s)) id :=
      (isOpen_lt continuous_fst continuous_const).eventually_mem hz |>.mono
        fun w hw ↦ discMap_of_lt hu hfp hγ₀ hw
    exact (hu.contMDiff.comp ((contDiff_collar.comp (by fun_prop)).prodMap
      contDiff_id).contMDiff z).congr_of_eventuallyEq hev
  · have hev : discMap u f =ᶠ[𝓝 z] f ∘ Prod.map (fun s ↦ collar (2 * s - 1)) id :=
      (isOpen_lt continuous_const continuous_fst).eventually_mem
        (by linarith : (1 / 3 : ℝ) < z.1) |>.mono fun w hw ↦ discMap_of_gt hu hfp hγ₀ hw
    exact (hf.comp ((contDiff_collar.comp (by fun_prop)).prodMap
      contDiff_id).contMDiff z).congr_of_eventuallyEq hev

omit hγ₀ hu hfp

/-- The glued map read in polar coordinates of the plane: the point `w` goes to the value at its
modulus `‖w‖` and its angle `arg w / (2π)`, written through the angular coordinate of the end at
`0` of the thrice-punctured sphere, which is `-arg w / (2π)`. -/
private def planeMap (u f : ℝ × ℝ → M) (w : ℂ) : M :=
  discMap u f (‖w‖, -(Puncture.zero.endCoord w).im)

/-- The unit circle `t ↦ e^{2π i t}`. -/
private def unitCircle (t : ℝ) : ℂ := circleMap 0 1 (2 * π * t)

private theorem contDiff_unitCircle : ContDiff ℝ ∞ unitCircle :=
  (contDiff_circleMap 0 1).comp (by fun_prop)

private theorem unitCircle_periodic : Function.Periodic unitCircle 1 := fun t ↦ by
  simp only [unitCircle, mul_add, mul_one]
  exact periodic_circleMap 0 1 _

include hu hfp hγ₀

/-- The glued map is smooth on the plane: in polar coordinates away from the origin, where the
jump of the angle is removed by periodicity, and constant near the origin. -/
private theorem contMDiff_planeMap (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) :
    ContMDiff 𝓘(ℝ, ℂ) I ∞ (planeMap u f) := by
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · -- Near the origin the map rests at the centre of the cap.
    have hev : planeMap u f =ᶠ[𝓝 0] fun _ ↦ x := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 6)] with w hw
      exact discMap_of_le hu hfp hγ₀ (mem_ball_zero_iff.1 hw).le
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  · -- Away from the origin, compose the polar coordinates with the glued map.
    set g : ℝ → ℝ → M := fun τ ρ ↦ discMap u f (ρ, -τ)
    have hg : Function.Periodic g 1 := fun τ ↦ by
      funext ρ
      simp only [g]
      rw [← discMap_apply_add_one hu hfp (ρ, -(τ + 1))]
      exact congrArg (fun t ↦ discMap u f (ρ, t)) (by ring)
    have hgs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (Function.uncurry g) :=
      (contMDiff_discMap hu hfp hγ₀ hf).comp (contMDiff_snd.prodMk_space contMDiff_fst.neg)
    have h := Puncture.zero.contMDiffAt_comp_im_endCoord hg hgs (by simpa using hw) ‖w‖
    have hpolar : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ (fun w : ℂ ↦ (w, ‖w‖)) w :=
      contMDiffAt_id.prodMk (contDiffAt_norm ℝ hw).contMDiffAt
    exact ContMDiffAt.comp (g := fun p : ℂ × ℝ ↦ g (Puncture.zero.endCoord p.1).im p.2) w h
      hpolar

/-- On the ray through `e^{2π i t}`, the glued map in polar coordinates is the glued map at the
modulus and the angle `t`. -/
private theorem planeMap_smul_unitCircle {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    planeMap u f (s • unitCircle t) = discMap u f (s, t) := by
  have hnorm : ‖s • unitCircle t‖ = s := by
    simp [unitCircle, abs_of_nonneg hs]
  rcases hs.eq_or_lt with rfl | hs
  · rw [planeMap, hnorm, discMap_of_le hu hfp hγ₀ (by norm_num),
      discMap_of_le hu hfp hγ₀ (by norm_num)]
  -- The angle of `s e^{2π i t}` is `t` up to an integer.
  set n := toIocDiv (mul_pos two_pos Real.pi_pos) (-π) (2 * π * t)
  have harg : -(Puncture.zero.endCoord (s • unitCircle t)).im = t - n * 1 := by
    have h2 : (s • unitCircle t - Puncture.zero.endCenter) / Puncture.zero.endScale =
        ((2 * s : ℝ) : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
      simp only [unitCircle, circleMap_zero, Puncture.endCenter_zero, Puncture.endScale_zero,
        sub_zero, Complex.real_smul, Complex.ofReal_one, one_mul]
      push_cast
      ring
    have hmod := self_sub_toIocDiv_zsmul (mul_pos two_pos Real.pi_pos) (-π) (2 * π * t)
    rw [Puncture.im_endCoord, h2, Complex.arg_ofReal_mul (by positivity) _,
      Complex.arg_exp_mul_I, ← hmod, zsmul_eq_mul]
    field_simp
    ring
  rw [planeMap, hnorm, harg]
  exact Function.Periodic.sub_int_mul_eq (f := fun t ↦ discMap u f (s, t))
    (fun t ↦ discMap_apply_add_one hu hfp (s, t)) n

omit hu hfp hγ₀

/-- The unit circle as a loop of the plane. -/
private def unitCircleLoop : Ω ℂ (unitCircle 0) where
  toFun t := unitCircle t
  continuous_toFun := contDiff_unitCircle.continuous.comp continuous_subtypeVal
  source' := rfl
  target' := by simpa using unitCircle_periodic 0

/-- The radial homotopy `(s, t) ↦ s e^{2π i t}` of the plane, from the constant loop at the origin
to the unit circle. -/
private def radialHomotopy :
    HomotopyWith (Path.refl (0 : ℂ)).toContinuousMap unitCircleLoop.toContinuousMap
      fun g => g 0 = g 1 where
  toFun q := (q.1 : ℝ) • unitCircle q.2
  continuous_toFun := by
    have := contDiff_unitCircle.continuous
    fun_prop
  map_zero_left t := by simp
  map_one_left t := by simp [unitCircleLoop]
  prop' s := by
    simpa using congrArg ((s : ℝ) • ·) (unitCircle_periodic 0).symm

private theorem radialHomotopy_apply (q : unitInterval × unitInterval) :
    radialHomotopy q = (q.1 : ℝ) • unitCircle q.2 :=
  rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {φ : RoughForm I M W 2}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
include hu hfp hγ₀ in
/-- The integral over the cone `(s, t) ↦ v((1 - s) e^{2π i t})` of the glued map in polar
coordinates is the integral over the collared cap minus the integral over the cylinder. -/
private theorem rectangleIntegral_planeMap_cone (hφ₀ : IsSmoothForm I 0 φ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) :
    rectangleIntegral φ (fun z ↦ planeMap u f ((1 - z.1) • unitCircle z.2 + z.1 • (0 : ℂ)))
        (0, 0) (1, 1) =
      rectangleIntegral φ (u ∘ Prod.map collar id) (0, 0) (1, 1) -
        rectangleIntegral φ f (0, 0) (1, 1) := by
  have hK1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (discMap u f) :=
    (contMDiff_discMap hu hfp hγ₀ hf).of_le (by simp)
  have huc₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ Prod.map collar id) :=
    (isSmoothBasedCap_comp_collar hu).contMDiff.of_le (by simp)
  have hf1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 f := hf.of_le (by simp)
  -- The cone is the glued map at `(1 - s, t)`, and the glued map is the cap on `[0, 1/2]` and the
  -- cylinder on `[1/2, 1]`, each reparametrized affinely and by the collar.
  rw [rectangleIntegral_congr (a := (0, 0)) (b := (1, 1))
      (v := discMap u f ∘ Prod.map (fun s ↦ 1 - s) id) fun z hz ↦ by
        simp only [uIcc_of_le zero_le_one, mem_prod, mem_Icc] at hz
        simp only [smul_zero, add_zero, Function.comp_apply]
        exact planeMap_smul_unitCircle hu hfp hγ₀ (s := 1 - z.1) (by linarith [hz.1.2]) z.2,
    rectangleIntegral_comp_prodMap_one_sub hφ₀ hK1,
    ← rectangleIntegral_add_adjacent_fst hφ₀ hK1 (0, 0) (1, 1) (1 / 2),
    rectangleIntegral_congr (a := (0, 0)) (b := (1 / 2, 1))
      (v := (u ∘ Prod.map collar id) ∘ Prod.map (fun s ↦ 1 - 2 * s) id) fun z hz ↦ by
        simp only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_prod, mem_Icc] at hz
        exact discMap_of_lt hu hfp hγ₀ (by linarith [hz.1.2]),
    rectangleIntegral_congr (a := (1 / 2, 0)) (b := (1, 1))
      (v := (f ∘ Prod.map collar id) ∘ Prod.map (fun s ↦ 2 * s - 1) id) fun z hz ↦ by
        simp only [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), mem_prod, mem_Icc] at hz
        exact discMap_of_gt hu hfp hγ₀ (by linarith [hz.1.1]),
    rectangleIntegral_comp_prodMap_of_contDiff hφ₀ huc₁ (by fun_prop),
    rectangleIntegral_comp_prodMap_of_contDiff hφ₀
      (hf1.comp ((contDiff_collar.prodMap contDiff_id).contMDiff.of_le (by simp))) (by fun_prop),
    rectangleIntegral_comp_prodMap_of_contDiff hφ₀ hf1 (contDiff_collar.of_le (by simp))]
  norm_num [collar_zero, collar_one]
  rw [rectangleIntegral_symm_fst φ (u ∘ Prod.map collar id) 0 0 1 1]
  abel

include hu hfp in
/-- **The area of the lift of the collared cap.** Lifting the raw cap of the collared cap `u`
along `F` gives a cap of area `∫ u - ∫ f`. -/
private theorem area_transportAlong_homotopyClass_comp_collar (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0)
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hF : ∀ s t : unitInterval, F (s, t) = f (s, t))
    (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u) :
    RawCap.area φ h₁ (RawCap.transportAlong F (isSmoothBasedCap_comp_collar hu).homotopyClass) =
      rectangleIntegral φ (u ∘ Prod.map collar id) (0, 0) (1, 1) -
        rectangleIntegral φ f (0, 0) (1, 1) := by
  have hγ₀ (t : unitInterval) : f (0, t) = γ₀ t := by
    simpa using (hF 0 t).symm
  -- The time of `F` reparametrized by the collar.
  let F' : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1 :=
    { toFun := fun q ↦ F (collarI q.1, q.2)
      continuous_toFun := F.continuous.comp
        ((continuous_collarI.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun t ↦ by simp [collarI_zero]
      map_one_left := fun t ↦ by simp [collarI_one]
      prop' := fun s ↦ F.prop (collarI s) }
  have hF' (q : unitInterval × unitInterval) : F' q = f (collar q.1, q.2) := hF _ _
  -- The collared cap run backwards, followed by `F'`, is the image of the radial homotopy.
  have hcat (q : unitInterval × unitInterval) :
      ((capHomotopy (isSmoothBasedCap_comp_collar hu)).trans F') q =
        planeMap u f (radialHomotopy q) := by
    rw [radialHomotopy_apply, planeMap_smul_unitCircle hu hfp hγ₀ (unitInterval.nonneg q.1),
      HomotopyWith.trans_apply]
    split_ifs with h
    · simp only [capHomotopy_apply, discMap, h, ↓reduceIte, Function.comp_apply,
        Prod.map_apply, id_eq]
    · simp only [hF', discMap, h, ↓reduceIte]
  rw [← RawCap.transportAlong_eq_of_forall_apply_eq_apply F F' continuous_collarI collarI_zero
    collarI_one (fun _ _ ↦ rfl), ← transportAlong_capHomotopy (isSmoothBasedCap_comp_collar hu),
    ← RawCap.transportAlong_trans,
    RawCap.area_transportAlong_id_of_forall_apply_eq hφ hdφ
      (contMDiff_planeMap hu hfp hγ₀ hf) contDiff_unitCircle unitCircle_periodic
      (fun _ ↦ rfl) radialHomotopy _ hcat h₁ 0,
    rectangleIntegral_planeMap_cone hu hfp hγ₀ (hφ.of_le (by simp)) hf]

/-- **The area of a raw cap lifted along a smooth free homotopy of loops.** Let `F` be a free
homotopy of loops from a loop `γ₀` at `x` to a loop `γ₁` at `y` in a compact manifold, given on
`[0, 1] × [0, 1]` by a smooth map `f` of the plane of period one in its second coordinate, and let
`φ` be a closed `C¹` two-form. If both loops have smooth based caps, lifting a raw cap `D` of `γ₀`
along `F` subtracts the integral of `φ` over `f` from its area. The seam `s ↦ F (s, 0)` may
move. -/
theorem RawCap.area_transportAlong_of_forall_apply_eq (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0)
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hfp : ∀ z : ℝ × ℝ, f (z.1, z.2 + 1) = f z)
    (hF : ∀ s t : unitInterval, F (s, t) = f (s, t)) (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u)
    (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (D : RawCap γ₀) :
    RawCap.area φ h₁ (RawCap.transportAlong F D) =
      RawCap.area φ h₀ D - rectangleIntegral φ f (0, 0) (1, 1) := by
  obtain ⟨u, hu⟩ := id h₀
  have huc := isSmoothBasedCap_comp_collar hu
  -- Changing `D` changes both sides by the integral over the same sphere, so it suffices to
  -- take for `D` the raw cap of the collared cap `u`.
  have : Nonempty (RawCap γ₀) := ⟨D⟩
  rw [← vsub_vadd D huc.homotopyClass, RawCap.transportAlong_vadd, RawCap.area_vadd hφ hdφ h₁,
    RawCap.area_vadd hφ hdφ h₀,
    area_transportAlong_homotopyClass_comp_collar hu hfp hφ hdφ F hf hF h₁,
    RawCap.area_homotopyClass hφ hdφ huc, sphereIntegralHom_apply, sphereIntegralHom_apply,
    toMul_ofMul, sphereIntegral_homotopyGroupTransport hφ hdφ]
  exact (add_sub_assoc _ _ _).symm

end Area

namespace SphericalCapClass

open scoped _root_.Manifold

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **The area of a cap class lifted along a smooth free homotopy of loops.** Under the hypotheses
of `TauCeti.Floer.RawCap.area_transportAlong_of_forall_apply_eq`, lifting a cap class of `γ₀`
along `F` subtracts the integral of `σ` over `f` from its area. -/
theorem area_transportAlong_of_forall_apply_eq {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfp : ∀ z : ℝ × ℝ, f (z.1, z.2 + 1) = f z) (hF : ∀ s t : unitInterval, F (s, t) = f (s, t))
    (hω₀ : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (q : SphericalCapClass ω c γ₀) :
    area hσ hdσ hω₁ h₁ (transportAlong F q) =
      area hσ hdσ hω₀ h₀ q - rectangleIntegral σ f (0, 0) (1, 1) := by
  induction q using induction_on with
  | h D => rw [transportAlong_mk, area_mk, area_mk,
      RawCap.area_transportAlong_of_forall_apply_eq hσ hdσ F hf hfp hF h₀ h₁]

end SphericalCapClass

end TauCeti.Floer

end
