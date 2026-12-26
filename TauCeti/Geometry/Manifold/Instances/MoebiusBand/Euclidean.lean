/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MoebiusBand
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Lift
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Artanh
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSinCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Topology.Order.IntermediateValue

/-!
# The open Möbius band in Euclidean three-space

The classical strip
`f(θ, s) = ((2 + s cos (θ/2)) cos θ, (2 + s cos (θ/2)) sin θ, s sin (θ/2))`, written here with
the parameter `θ = 2πt`, satisfies `f(t + 1, s) = f(t, -s)`
(`TauCeti.MoebiusBand.stripMap_add_one`). One turn reverses the width coordinate, so
the first coordinate has period two for fixed width. Composed with `tanh`, which identifies
the fibre `ℝ` of
`TauCeti.MoebiusBand` with `(-1, 1)` and commutes with `s ↦ -s`, it descends to a smooth injective
map `TauCeti.MoebiusBand.toEuclidean` of the open Möbius band into `ℝ³`.

Along the core `s = 0` the strip has the unit normal
`N(t) = (cos 2πt sin πt, sin 2πt sin πt, -cos πt)`, orthogonal to the velocity of the core and to
the width direction `∂f/∂s`. It satisfies `N(t + 1) = -N(t)` although `f(t + 1, 0) = f(t, 0)`, so
no continuous periodic vector field along the core spans this prescribed normal line at every
point (`TauCeti.MoebiusBand.not_exists_periodic_continuous_ne_zero_smul_coreNormal`). In
particular no continuous field on the whole band restricts to such a field along the core.
The image is not closed: the edge point `(3, 0, 0) = f(0, 1)` is a limit of points of the
band but is not in it (`TauCeti.MoebiusBand.not_isClosed_range_toEuclidean`).

## Main definitions

* `TauCeti.MoebiusBand.stripMap`: the strip `f(t, s)` on the covering plane.
* `TauCeti.MoebiusBand.coreNormal`: the unit normal `N(t)` along the core.
* `TauCeti.MoebiusBand.toEuclidean`: the induced map `[t, s] ↦ f(t, tanh s)` of the open Möbius
  band into `ℝ³`.

## Main results

* `TauCeti.MoebiusBand.contDiff_stripMap`, `TauCeti.MoebiusBand.contDiff_coreNormal`: the strip on
  the covering plane and the unit normal along its core are smooth, as are the core circle, its
  tangent and the width direction.
* `TauCeti.MoebiusBand.contMDiff_toEuclidean`, `TauCeti.MoebiusBand.injective_toEuclidean`: the
  map is smooth and injective.
* `TauCeti.MoebiusBand.mem_range_toEuclidean_iff`: its image is the strip `f(t, s)` over
  `-1 < s < 1`.
* `TauCeti.MoebiusBand.coreNormal_add_one`: the normal along the core reverses after one turn.
* `TauCeti.MoebiusBand.not_exists_continuous_ne_zero_smul_coreNormal`: no continuous field on the
  band is a nonzero multiple of `N` along the whole core.
* `TauCeti.MoebiusBand.not_isClosed_range_toEuclidean`: the image is not closed.
-/

public noncomputable section

open Function Filter Set
open scoped Real Manifold ContDiff Topology InnerProductSpace

namespace TauCeti.MoebiusBand

/-- The core circle `(2 cos 2πt, 2 sin 2πt, 0)` of the strip. -/
def coreCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * Real.cos (2 * π * t), 2 * Real.sin (2 * π * t), 0]

/-- The unit width direction `(cos πt cos 2πt, cos πt sin 2πt, sin πt)` of the strip. -/
def coreWidth (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (π * t) * Real.cos (2 * π * t), Real.cos (π * t) * Real.sin (2 * π * t),
    Real.sin (π * t)]

/-- The standard strip `f(t, s) = ((2 + s cos πt) cos 2πt, (2 + s cos πt) sin 2πt, s sin πt)` in
`ℝ³`, the core circle moved by `s` along the width direction. -/
def stripMap (t s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  coreCircle t + s • coreWidth t

/-- The unit normal `N(t) = (cos 2πt sin πt, sin 2πt sin πt, -cos πt)` of the strip along its
core. -/
def coreNormal (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * π * t) * Real.sin (π * t), Real.sin (2 * π * t) * Real.sin (π * t),
    -Real.cos (π * t)]

/-- The unit tangent `(-sin 2πt, cos 2πt, 0)` of the core circle. -/
def coreTangent (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin (2 * π * t), Real.cos (2 * π * t), 0]

/-- The coordinates of the core circle. -/
theorem coreCircle_def (t : ℝ) :
    coreCircle t = !₂[2 * Real.cos (2 * π * t), 2 * Real.sin (2 * π * t), 0] := (rfl)

/-- The coordinates of the unit width direction. -/
theorem coreWidth_def (t : ℝ) :
    coreWidth t = !₂[Real.cos (π * t) * Real.cos (2 * π * t),
      Real.cos (π * t) * Real.sin (2 * π * t), Real.sin (π * t)] := (rfl)

/-- The coordinates of the normal along the core. -/
theorem coreNormal_def (t : ℝ) :
    coreNormal t = !₂[Real.cos (2 * π * t) * Real.sin (π * t),
      Real.sin (2 * π * t) * Real.sin (π * t), -Real.cos (π * t)] := (rfl)

/-- The coordinates of the tangent along the core. -/
theorem coreTangent_def (t : ℝ) :
    coreTangent t = !₂[-Real.sin (2 * π * t), Real.cos (2 * π * t), 0] := (rfl)

/-- The strip is the core circle moved by `s` along the width direction. -/
theorem stripMap_def (t s : ℝ) : stripMap t s = coreCircle t + s • coreWidth t := (rfl)

/-- The core `s = 0` of the strip is the core circle. -/
@[simp]
theorem stripMap_zero_right (t : ℝ) : stripMap t 0 = coreCircle t := by
  rw [stripMap_def, zero_smul, add_zero]

/-- The first coordinate of the core circle. -/
@[simp]
theorem coreCircle_apply_zero (t : ℝ) : coreCircle t 0 = 2 * Real.cos (2 * π * t) := (rfl)

/-- The second coordinate of the core circle. -/
@[simp]
theorem coreCircle_apply_one (t : ℝ) : coreCircle t 1 = 2 * Real.sin (2 * π * t) := (rfl)

/-- The core circle lies in the horizontal plane. -/
@[simp]
theorem coreCircle_apply_two (t : ℝ) : coreCircle t 2 = 0 := (rfl)

/-- The first coordinate of the unit width direction. -/
@[simp]
theorem coreWidth_apply_zero (t : ℝ) :
    coreWidth t 0 = Real.cos (π * t) * Real.cos (2 * π * t) := (rfl)

/-- The second coordinate of the unit width direction. -/
@[simp]
theorem coreWidth_apply_one (t : ℝ) :
    coreWidth t 1 = Real.cos (π * t) * Real.sin (2 * π * t) := (rfl)

/-- The third coordinate of the unit width direction. -/
@[simp]
theorem coreWidth_apply_two (t : ℝ) : coreWidth t 2 = Real.sin (π * t) := (rfl)

/-- The first coordinate of the normal along the core. -/
@[simp]
theorem coreNormal_apply_zero (t : ℝ) :
    coreNormal t 0 = Real.cos (2 * π * t) * Real.sin (π * t) := (rfl)

/-- The second coordinate of the normal along the core. -/
@[simp]
theorem coreNormal_apply_one (t : ℝ) :
    coreNormal t 1 = Real.sin (2 * π * t) * Real.sin (π * t) := (rfl)

/-- The third coordinate of the normal along the core. -/
@[simp]
theorem coreNormal_apply_two (t : ℝ) : coreNormal t 2 = -Real.cos (π * t) := (rfl)

/-- The first coordinate of the tangent along the core. -/
@[simp]
theorem coreTangent_apply_zero (t : ℝ) : coreTangent t 0 = -Real.sin (2 * π * t) := (rfl)

/-- The second coordinate of the tangent along the core. -/
@[simp]
theorem coreTangent_apply_one (t : ℝ) : coreTangent t 1 = Real.cos (2 * π * t) := (rfl)

/-- The tangent along the core is horizontal. -/
@[simp]
theorem coreTangent_apply_two (t : ℝ) : coreTangent t 2 = 0 := (rfl)

/-- The first coordinate of the strip. -/
@[simp]
theorem stripMap_apply_zero (t s : ℝ) :
    stripMap t s 0 = (2 + s * Real.cos (π * t)) * Real.cos (2 * π * t) := by
  simp [stripMap, coreCircle, coreWidth]
  ring

/-- The second coordinate of the strip. -/
@[simp]
theorem stripMap_apply_one (t s : ℝ) :
    stripMap t s 1 = (2 + s * Real.cos (π * t)) * Real.sin (2 * π * t) := by
  simp [stripMap, coreCircle, coreWidth]
  ring

/-- The third coordinate of the strip. -/
@[simp]
theorem stripMap_apply_two (t s : ℝ) : stripMap t s 2 = s * Real.sin (π * t) := by
  simp [stripMap, coreCircle, coreWidth]

/-- The core circle is `C^n` for every `n`, including the analytic case `n = ω`. -/
@[fun_prop]
theorem contDiff_coreCircle {n : ℕ∞ω} : ContDiff ℝ n coreCircle := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coreCircle_apply_zero,
    coreCircle_apply_one, coreCircle_apply_two] <;> fun_prop

/-- The unit width direction is `C^n` for every `n`, including the analytic case `n = ω`. -/
@[fun_prop]
theorem contDiff_coreWidth {n : ℕ∞ω} : ContDiff ℝ n coreWidth := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coreWidth_apply_zero,
    coreWidth_apply_one, coreWidth_apply_two] <;> fun_prop

/-- The unit normal along the core is `C^n` for every `n`, including the analytic case `n = ω`. -/
@[fun_prop]
theorem contDiff_coreNormal {n : ℕ∞ω} : ContDiff ℝ n coreNormal := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coreNormal_apply_zero,
    coreNormal_apply_one, coreNormal_apply_two] <;> fun_prop

/-- The unit tangent of the core circle is `C^n` for every `n`, including the analytic case
`n = ω`. -/
@[fun_prop]
theorem contDiff_coreTangent {n : ℕ∞ω} : ContDiff ℝ n coreTangent := by
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coreTangent_apply_zero,
    coreTangent_apply_one, coreTangent_apply_two] <;> fun_prop

/-- The strip on the covering plane is `C^n` for every `n`, including the analytic case `n = ω`. -/
theorem contDiff_stripMap {n : ℕ∞ω} : ContDiff ℝ n (fun p : ℝ × ℝ ↦ stripMap p.1 p.2) := by
  simp only [stripMap_def]
  fun_prop

@[simp] theorem norm_coreWidth (t : ℝ) : ‖coreWidth t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [coreWidth, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq (π * t), Real.sin_sq_add_cos_sq (2 * π * t)]

/-- `N(t)` is a unit vector. -/
@[simp] theorem norm_coreNormal (t : ℝ) : ‖coreNormal t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [coreNormal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq (π * t), Real.sin_sq_add_cos_sq (2 * π * t)]

/-- The tangent of the core circle is a unit vector. -/
@[simp] theorem norm_coreTangent (t : ℝ) : ‖coreTangent t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [coreTangent]

/-- The derivative of `s ↦ f(t, s)` is the width direction. -/
theorem hasDerivAt_stripMap_right (t s : ℝ) :
    HasDerivAt (stripMap t) (coreWidth t) s := by
  have h := ((hasDerivAt_id s).smul_const (coreWidth t)).const_add (coreCircle t)
  rw [one_smul] at h
  exact h

/-- The velocity of the core `t ↦ f(t, 0)` is `4π` times the unit tangent of the core circle. -/
theorem hasDerivAt_stripMap_zero (t : ℝ) :
    HasDerivAt (fun t ↦ stripMap t 0) ((4 * π) • coreTangent t) t := by
  have hθ : HasDerivAt (fun t ↦ 2 * π * t) (2 * π * 1) t := (hasDerivAt_id' t).const_mul _
  have hfun : (fun t ↦ stripMap t 0) = fun t ↦
      (2 * Real.cos (2 * π * t)) • EuclideanSpace.single 0 1 +
        (2 * Real.sin (2 * π * t)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext t
    rw [stripMap_zero_right]
    ext i
    fin_cases i <;> simp
  have hder : (4 * π) • coreTangent t =
      (2 * (-Real.sin (2 * π * t) * (2 * π * 1))) • EuclideanSpace.single 0 1 +
        (2 * (Real.cos (2 * π * t) * (2 * π * 1))) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [coreTangent] <;> ring
  rw [hfun, hder]
  exact ((hθ.cos.const_mul 2).smul_const _).add ((hθ.sin.const_mul 2).smul_const _)

/-- `N(t)` is orthogonal to the width direction. -/
@[simp] theorem inner_coreNormal_coreWidth (t : ℝ) : ⟪coreNormal t, coreWidth t⟫_ℝ = 0 := by
  simp [coreNormal, coreWidth, Fin.sum_univ_three, PiLp.inner_apply]
  linear_combination Real.cos (π * t) * Real.sin (π * t) * Real.sin_sq_add_cos_sq (2 * π * t)

/-- `N(t)` is orthogonal to the tangent of the core circle. -/
@[simp] theorem inner_coreNormal_coreTangent (t : ℝ) : ⟪coreNormal t, coreTangent t⟫_ℝ = 0 := by
  simp [coreNormal, coreTangent, Fin.sum_univ_three, PiLp.inner_apply]
  ring

/-- The tangent of the core circle is orthogonal to the width direction. -/
@[simp] theorem inner_coreTangent_coreWidth (t : ℝ) : ⟪coreTangent t, coreWidth t⟫_ℝ = 0 := by
  simp [coreTangent, coreWidth, Fin.sum_univ_three, PiLp.inner_apply]
  ring

/-- The core circle closes up after one turn. -/
@[simp]
theorem coreCircle_add_one (t : ℝ) : coreCircle (t + 1) = coreCircle t := by
  simp [coreCircle, mul_add_one]

/-- The width direction reverses after one turn. -/
@[simp]
theorem coreWidth_add_one (t : ℝ) : coreWidth (t + 1) = -coreWidth t := by
  simp only [coreWidth, mul_add_one, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_add_two_pi, Real.sin_add_two_pi]
  ext i
  fin_cases i <;> simp

/-- The tangent of the core circle closes up after one turn. -/
@[simp]
theorem coreTangent_add_one (t : ℝ) : coreTangent (t + 1) = coreTangent t := by
  simp [coreTangent, mul_add_one]

/-- A turn around the core reverses the transverse coordinate: `f(t + 1, s) = f(t, -s)`. -/
@[simp]
theorem stripMap_add_one (t s : ℝ) : stripMap (t + 1) s = stripMap t (-s) := by
  simp [stripMap]

/-- The normal along the core reverses after one turn: `N(t + 1) = -N(t)`. -/
@[simp]
theorem coreNormal_add_one (t : ℝ) : coreNormal (t + 1) = -coreNormal t := by
  simp only [coreNormal, mul_add_one, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_add_two_pi, Real.sin_add_two_pi]
  ext i
  fin_cases i <;> simp

/-- For each `t`, the map `s ↦ f(t, s)` is injective. -/
theorem injective_stripMap (t : ℝ) : Injective (stripMap t) := by
  intro s v h
  have hw : coreWidth t ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_coreWidth]
    exact one_ne_zero
  simpa [stripMap, hw] using h

private theorem two_add_mul_cos_pos {t s : ℝ} (hs : |s| ≤ 1) : 0 < 2 + s * Real.cos (π * t) := by
  have h : |s * Real.cos (π * t)| ≤ 1 :=
    abs_mul_le_of_abs_le_one hs (Real.abs_cos_le_one _)
  linarith [neg_abs_le (s * Real.cos (π * t))]

private theorem radial_eq_of_stripMap_eq {t u s v : ℝ} (hs : |s| ≤ 1) (hv : |v| ≤ 1)
    (h : stripMap t s = stripMap u v) : 2 + s * Real.cos (π * t) = 2 + v * Real.cos (π * u) := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [stripMap_apply_zero, stripMap_apply_one] at h0 h1
  refine (pow_left_inj₀ (two_add_mul_cos_pos hs).le (two_add_mul_cos_pos hv).le two_ne_zero).1 ?_
  rw [← Real.mul_cos_sq_add_mul_sin_sq _ (2 * π * t),
    ← Real.mul_cos_sq_add_mul_sin_sq (2 + v * Real.cos (π * u)) (2 * π * u), h0, h1]

private theorem exists_intCast_of_stripMap_eq {t u s v : ℝ} (hs : |s| ≤ 1) (hv : |v| ≤ 1)
    (h : stripMap t s = stripMap u v) : ∃ k : ℤ, t = u + k := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [stripMap_apply_zero, stripMap_apply_one, radial_eq_of_stripMap_eq hs hv h] at h0 h1
  have hpos := (two_add_mul_cos_pos (t := u) hv).ne'
  exact Real.exists_int_eq_add_of_cos_sin_eq (mul_left_cancel₀ hpos h0) (mul_left_cancel₀ hpos h1)

/-- `s ↦ f(t, tanh s)` is compatible with the identification `(t + 1, s) ∼ (t, -s)`. -/
private theorem stripMap_tanh_add_one (t s : ℝ) :
    stripMap (t + 1) (Real.tanh s) =
      stripMap t (Real.tanh ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph s)) := by
  simp [Real.tanh_neg]

/-- The open Möbius band in `ℝ³`: the map `[t, s] ↦ f(t, tanh s)`, where `tanh` identifies the
fibre `ℝ` with `(-1, 1)`. -/
def toEuclidean : MoebiusBand → EuclideanSpace ℝ (Fin 3) :=
  SmoothMappingTorus.lift _ (fun t s ↦ stripMap t (Real.tanh s)) stripMap_tanh_add_one

/-- The map of the open Möbius band into `ℝ³` sends `[t, s]` to `f(t, tanh s)`. -/
@[simp]
theorem toEuclidean_mk (t s : ℝ) : toEuclidean (mk t s) = stripMap t (Real.tanh s) :=
  SmoothMappingTorus.lift_mk _ _ t s

/-- **The image of the open Möbius band in `ℝ³` is the strip `f(t, s)` over `-1 < s < 1`.** -/
theorem mem_range_toEuclidean_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ range toEuclidean ↔ ∃ t, ∃ s ∈ Ioo (-1 : ℝ) 1, stripMap t s = p := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨t, s⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective _ z
    exact ⟨t, Real.tanh s, abs_lt.1 (Real.abs_tanh_lt_one s), (toEuclidean_mk t s).symm⟩
  · rintro ⟨t, s, hs, rfl⟩
    exact ⟨mk t (Real.artanh s), by rw [toEuclidean_mk, Real.tanh_artanh hs]⟩

/-- The map of the open Möbius band into `ℝ³` is smooth. -/
theorem contMDiff_toEuclidean :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ toEuclidean := by
  refine (SmoothMappingTorus.contMDiff_lift_iff _ _ le_rfl).2 ?_
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ stripMap p.1 (Real.tanh p.2)) :=
    contDiff_stripMap.comp (contDiff_fst.prodMk (Real.contDiff_tanh.comp contDiff_snd))
  have h' := h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
  exact h'

/-- The map of the open Möbius band into `ℝ³` is injective. -/
theorem injective_toEuclidean : Injective toEuclidean := by
  intro z w h
  obtain ⟨⟨t, s⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective _ z
  obtain ⟨⟨u, v⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective _ w
  simp only [uncurry_apply_pair] at h ⊢
  have h₀ := h
  simp only [toEuclidean_mk] at h₀
  obtain ⟨k, rfl⟩ := exists_intCast_of_stripMap_eq (Real.abs_tanh_lt_one s).le
    (Real.abs_tanh_lt_one v).le h₀
  rw [SmoothMappingTorus.mk_add_intCast] at h ⊢
  simp only [toEuclidean_mk] at h
  rw [Real.tanh_injective (injective_stripMap u h)]

/-- A continuous periodic field along the core cannot be a nonzero multiple of the
prescribed core normal at every point. -/
theorem not_exists_periodic_continuous_ne_zero_smul_coreNormal :
    ¬ ∃ ν : ℝ → EuclideanSpace ℝ (Fin 3), Continuous ν ∧ Periodic ν 1 ∧
      ∀ t : ℝ, ∃ a : ℝ, a ≠ 0 ∧ ν t = a • coreNormal t := by
  rintro ⟨ν, hν, hper, hspan⟩
  have hN : Continuous coreNormal := (contDiff_coreNormal (n := 0)).continuous
  have hanti : Antiperiodic (fun t ↦ ⟪ν t, coreNormal t⟫_ℝ) 1 := by
    intro t
    simp only [coreNormal_add_one, inner_neg_right, hper t]
  obtain ⟨t, -, ht⟩ := hanti.exists_mem_uIcc_eq_zero 0 ((hν.inner (𝕜 := ℝ) hN).continuousOn)
  obtain ⟨a, ha, hνa⟩ := hspan t
  simp only [hνa, inner_smul_left, real_inner_self_eq_norm_sq, norm_coreNormal] at ht
  simp_all

/-- No continuous field on the whole band is a nonzero multiple of the prescribed normal
at every point of the core. -/
theorem not_exists_continuous_ne_zero_smul_coreNormal :
    ¬ ∃ ν : MoebiusBand → EuclideanSpace ℝ (Fin 3), Continuous ν ∧
      ∀ t : ℝ, ∃ a : ℝ, a ≠ 0 ∧ ν (mk t 0) = a • coreNormal t := by
  rintro ⟨ν, hν, hspan⟩
  have hcore : Continuous fun t : ℝ ↦ mk t 0 :=
    (SmoothMappingTorus.continuous_uncurry_mk _).comp (continuous_id.prodMk continuous_const)
  exact not_exists_periodic_continuous_ne_zero_smul_coreNormal
    ⟨fun t ↦ ν (mk t 0), hν.comp hcore, fun t ↦ by simp, hspan⟩

/-- Along each fibre the image tends to the edge of the strip as the fibre parameter
tends to positive infinity. -/
theorem tendsto_toEuclidean_mk_atTop (t : ℝ) :
    Tendsto (fun s ↦ toEuclidean (mk t s)) atTop (𝓝 (stripMap t 1)) := by
  have h : Continuous (stripMap t) :=
    (contDiff_stripMap (n := 0)).continuous.uncurry_left t
  exact ((h.tendsto 1).comp Real.tendsto_tanh_atTop).congr fun s ↦ (toEuclidean_mk t s).symm

private theorem stripMap_zero_one : stripMap 0 1 = !₂[3, 0, 0] := by
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stripMap_apply_zero,
    stripMap_apply_one, stripMap_apply_two] <;> norm_num

/-- The edge point `(3, 0, 0) = f(0, 1)` is a limit of points of the open Möbius band. -/
theorem tendsto_toEuclidean_mk_zero_atTop :
    Tendsto (fun s ↦ toEuclidean (mk 0 s)) atTop (𝓝 !₂[3, 0, 0]) := by
  simpa only [stripMap_zero_one] using tendsto_toEuclidean_mk_atTop 0

/-- Every point of the edge of the strip lies outside the image of the open Möbius band. -/
theorem stripMap_one_notMem_range_toEuclidean (t : ℝ) : stripMap t 1 ∉ range toEuclidean := by
  rw [mem_range_toEuclidean_iff]
  rintro ⟨u, v, hv, hz⟩
  have hv' : |v| < 1 := abs_lt.2 hv
  have hcos : v * Real.cos (π * u) = Real.cos (π * t) := by
    have hr := radial_eq_of_stripMap_eq hv'.le (by norm_num) hz
    linarith
  have hsin := congrArg (· (2 : Fin 3)) hz
  simp only [stripMap_apply_two, one_mul] at hsin
  have hsq : v ^ 2 = 1 := by
    rw [← Real.mul_cos_sq_add_mul_sin_sq _ (π * u), hcos, hsin, Real.cos_sq_add_sin_sq]
  exact ((sq_lt_one_iff_abs_lt_one v).2 hv').ne hsq

/-- The edge point `(3, 0, 0)` lies outside the image of the open Möbius band. -/
theorem edgePoint_notMem_range_toEuclidean : !₂[3, 0, 0] ∉ range toEuclidean := by
  simpa only [stripMap_zero_one] using stripMap_one_notMem_range_toEuclidean 0

/-- The image of the open Möbius band in `ℝ³` is not closed. -/
theorem not_isClosed_range_toEuclidean : ¬ IsClosed (range toEuclidean) := by
  intro hclosed
  exact edgePoint_notMem_range_toEuclidean (hclosed.mem_of_tendsto
    tendsto_toEuclidean_mk_zero_atTop (Eventually.of_forall fun s ↦ mem_range_self (mk 0 s)))

end TauCeti.MoebiusBand
