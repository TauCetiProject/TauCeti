/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.LinearAlgebra.Complex.Determinant
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Real coordinates of the complex plane

The real linear coordinate interchange is an involution with determinant `-1`, recording
the reversal of orientation. Any `v` has real coordinates in the real basis `u`, `r * u * I`,
`u ≠ 0`, `r ≠ 0`, of radial and angular directions at the point `r * u`
(`Complex.eq_re_mul_add_im_div_mul`). The real frame `(1, 0)`, `(i, 0)`, `(0, 1)` of `ℂ × ℝ` is
linearly independent. A point `c ± t * I` of a vertical line with `c ≠ 0` is nonzero
(`Complex.ofReal_add_mul_I_ne_zero`, `Complex.ofReal_sub_mul_I_ne_zero`), and the point
`c + t * I` is different from every `z` with `Re z ≠ c` (`Complex.ofReal_add_mul_I_sub_ne_zero`),
in particular from `1` if `c ≠ 1` (`Complex.ofReal_add_mul_I_sub_one_ne_zero`). Its
product with the mirror point `c - t * I` is `c ^ 2 + t ^ 2`
(`Complex.ofReal_add_mul_I_mul_sub_mul_I`). For arbitrary real `x` and `y`, the point `x + y * I`
is nonzero exactly when `x ^ 2 + y ^ 2` is positive
(`Complex.ofReal_add_ofReal_mul_I_ne_zero_iff`).

In the frame of a nonzero direction `v`, the point `v (s ± h i)` on either side of the line through
`v s` with direction `v` has imaginary coordinate `±h`
(`TauCeti.mul_add_mul_I_sub_mul_div_im`) and lies at distance `‖v‖ * |h|` from `v s`
(`Complex.dist_mul_add_mul_I`).

A rank-one map `L.smulRight w` built from a real functional `L` on `ℂ` splits along the real
basis `1, I` as `L 1 • re ⊗ w + L I • im ⊗ w`
(`ContinuousLinearMap.smulRight_eq_re_add_im`). A real-linear map `D` on `ℂ`
precomposed with multiplication by `c = a + b i`, tested in the Cauchy–Riemann combination with an
operator `A`, is `D (c * 1) + A D (c * I) = a (D 1 + A D i) + b (D i - A D 1)`
(`ContinuousLinearMap.apply_mul_one_add_apply_mul_I`). For a real functional `c` this is
`c (a·1) + i c (a·i) = conj a (c 1 + i c i)`
(`ContinuousLinearMap.ofReal_apply_mul_one_add_I_mul_ofReal_apply_mul_I`). The Euclidean pairing
`A 1 · conj (B 1) + A i · conj (B i)` of two such maps scales by `|c|²` when both are precomposed
with multiplication by `c` (`ContinuousLinearMap.apply_mul_conj_add_apply_mul_conj_comp_mul`).

If two complex numbers `ω₁`, `ω₂` span a parallelogram of nonzero oriented area
`Im (conj ω₁ ω₂)`, so that they are linearly independent over `ℝ`
(`TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero`), the real coordinates
`p ↦ p₀ ω₁ + p₁ ω₂` in the basis `ω₁`, `ω₂` are a real-linear equivalence
`TauCeti.periodCoordEquiv` of `Fin 2 → ℝ` with `ℂ`. The standard basis `1`, `i` satisfies this
hypothesis (`TauCeti.im_conj_one_mul_I_ne_zero`).
-/

public section

namespace Real

open Complex

/-- A natural translation of a vertical line shifts its real coordinate. -/
theorem ofReal_add_mul_I_add_natCast (c y : ℝ) (n : ℕ) :
    (c : ℂ) + y * I + n = ((c + n : ℝ) : ℂ) + y * I := by
  push_cast
  exact add_right_comm _ _ _

/-- Subtracting the imaginary component negates its real coefficient. -/
theorem ofReal_sub_mul_I_eq_add_neg (x h : ℝ) :
    (x : ℂ) - h * I = x + ((-h : ℝ) : ℂ) * I := by
  rw [ofReal_neg, neg_mul, sub_eq_add_neg]

end Real

namespace Complex

/-- Factor the linear denominator of the Cayley transform at its pole `-I`. -/
theorem one_sub_mul_I_eq_neg_I_mul_add_I (z : ℂ) : 1 - z * I = -I * (z + I) := by
  linear_combination I_sq

/-- The real continuous linear equivalence interchanging real and imaginary coordinates. -/
noncomputable def coordinateSwapCLE : ℂ ≃L[ℝ] ℂ :=
  (equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
    equivRealProdCLM.symm

/-- Coordinate swap sends `(x,y)` to `(y,x)`. -/
@[simp]
theorem coordinateSwapCLE_apply (z : ℂ) : coordinateSwapCLE z = ⟨z.im, z.re⟩ := (rfl)

/-- Coordinate interchange is its own inverse. -/
@[simp]
theorem coordinateSwapCLE_symm : coordinateSwapCLE.symm = coordinateSwapCLE := by
  ext z
  rfl

/-- Coordinate interchange sends `1` to `I`. -/
theorem coordinateSwapCLE_one : coordinateSwapCLE 1 = I :=
  Complex.ext (by simp) (by simp)

/-- Coordinate interchange sends `I` to `1`. -/
theorem coordinateSwapCLE_I : coordinateSwapCLE I = 1 :=
  Complex.ext (by simp) (by simp)

/-- Interchanging the coordinates twice returns the original point. -/
theorem coordinateSwapCLE_coordinateSwapCLE (z : ℂ) :
    coordinateSwapCLE (coordinateSwapCLE z) = z := (rfl)

/-- Interchanging the coordinates has real determinant `-1`. -/
@[simp]
theorem det_coordinateSwapCLE : coordinateSwapCLE.toLinearEquiv.toLinearMap.det = -1 := by
  rw [LinearMap.det_complex]
  simp

/-- The determinant unit of coordinate interchange is `-1`. -/
@[simp]
theorem linearEquiv_det_coordinateSwapCLE : coordinateSwapCLE.toLinearEquiv.det = -1 := by
  simp [← Units.val_inj]

/-- A vector `v` in polar coordinates at a point `r * u` with `u ≠ 0`, `r ≠ 0`: its components
along the radial direction `u` and the angular direction `r * u * I`. -/
theorem eq_re_mul_add_im_div_mul {u : ℂ} (hu : u ≠ 0) {r : ℝ} (hr : r ≠ 0) (v : ℂ) :
    v = ((v / u).re : ℂ) * u + (((v / u).im / r : ℝ) : ℂ) * (r * u * I) := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  conv_lhs => rw [← div_mul_cancel₀ v hu, ← re_add_im (v / u)]
  push_cast
  field_simp

/-- The real frame `(1, 0)`, `(i, 0)`, `(0, 1)` of `ℂ × ℝ` is linearly independent. -/
theorem linearIndependent_one_zero_I_zero_zero_one :
    LinearIndependent ℝ ![((1 : ℂ), (0 : ℝ)), (I, 0), (0, 1)] := by
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  rw [Fin.sum_univ_three] at hg
  fin_cases i
  · simpa using congrArg (fun x : ℂ × ℝ ↦ x.1.re) hg
  · simpa using congrArg (fun x : ℂ × ℝ ↦ x.1.im) hg
  · simpa using congrArg Prod.snd hg

/-- A point `c + t * I` of the vertical line `Re z = c` is nonzero as soon as `c` is.  Mathlib's
`Complex.ne_zero_of_re_pos` covers only the positive-real-part case. -/
theorem ofReal_add_mul_I_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ) : (c : ℂ) + t * I ≠ 0 :=
  fun h ↦ hc (by simpa using congrArg Complex.re h)

/-- The point `x + y * I` with real coordinates `x` and `y` is nonzero exactly when
`x ^ 2 + y ^ 2` is positive. -/
theorem ofReal_add_ofReal_mul_I_ne_zero_iff {x y : ℝ} :
    (x + y * I : ℂ) ≠ 0 ↔ 0 < x ^ 2 + y ^ 2 := by
  rw [← normSq_pos, normSq_add_mul_I]

/-- The mirror point `c - t * I` of the vertical line `Re z = c` is nonzero as soon as `c` is. -/
theorem ofReal_sub_mul_I_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ) : (c : ℂ) - t * I ≠ 0 :=
  fun h ↦ hc (by simpa using congrArg Complex.re h)

/-- A point `c + t * I` of the vertical line `Re w = c` is different from every point `z` off the
line, in the form `c + t * I - z ≠ 0`. -/
theorem ofReal_add_mul_I_sub_ne_zero {c : ℝ} {z : ℂ} (hz : z.re ≠ c) (t : ℝ) :
    (c : ℂ) + t * I - z ≠ 0 :=
  fun h ↦ hz (by simpa [sub_eq_zero, eq_comm] using congrArg re h)

/-- Subtracting `1` from a point `c + t * I` of a vertical line moves it to the line
`Re z = c - 1` at the same height. -/
theorem ofReal_add_mul_I_sub_one (c t : ℝ) : (c : ℂ) + t * I - 1 = ((c - 1 : ℝ) : ℂ) + t * I := by
  push_cast
  ring

/-- A point `c + t * I` of the vertical line `Re z = c` is different from `1` as soon as `c ≠ 1`,
in the form `c + t * I - 1 ≠ 0`. -/
theorem ofReal_add_mul_I_sub_one_ne_zero {c : ℝ} (hc : c ≠ 1) (t : ℝ) :
    (c : ℂ) + t * I - 1 ≠ 0 :=
  ofReal_add_mul_I_sub_ne_zero (by simpa using hc.symm) t

/-- A point `c + t * I` times its mirror image `c - t * I` in the real axis is `c ^ 2 + t ^ 2`, the
form of `Complex.mul_conj` in real coordinates. -/
theorem ofReal_add_mul_I_mul_sub_mul_I (c t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) - t * I) = ((c ^ 2 + t ^ 2 : ℝ) : ℂ) := by
  push_cast
  linear_combination (-(t : ℂ) ^ 2) * I_sq

/-- The point `h` units off the line `s ↦ v * s` in the direction `v * I` is at distance
`‖v‖ * |h|` from the line point. -/
theorem dist_mul_add_mul_I (v : ℂ) (s h : ℝ) : dist (v * (s + h * I)) (v * s) = ‖v‖ * |h| := by
  rw [dist_eq_norm]
  have : v * (s + h * I) - v * s = v * (h * I) := by ring
  rw [this, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The point `h` units off the line `s ↦ v * s` in the direction `-(v * I)` is at distance
`‖v‖ * |h|` from the line point. -/
theorem dist_mul_sub_mul_I (v : ℂ) (s h : ℝ) : dist (v * (s - h * I)) (v * s) = ‖v‖ * |h| := by
  have := dist_mul_add_mul_I v s (-h)
  rwa [ofReal_neg, neg_mul, ← sub_eq_add_neg, abs_neg] at this

open Metric NormedSpace in
/-- For two distinct lines through the origin, the distance to the nearer line is at most
a fixed fraction of the distance to the origin. The lines are `ℝ` and `u ℝ`. -/
theorem exists_min_abs_im_le_mul_norm {u : ℂ} (hu : u.im ≠ 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ z : ℂ, min |z.im| (‖u‖ * |(z / u).im|) ≤ q * ‖z‖ := by
  have hu₀ : u ≠ 0 := fun h => hu (by simp [h])
  let d (z : ℂ) := min |z.im| (‖u‖ * |(z / u).im|)
  have hc : Continuous d := by unfold d; fun_prop
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ hc.continuousOn
  rw [mem_sphere_zero_iff_norm] at hw
  refine ⟨d w, by unfold d; positivity, ?_, ?_⟩
  · rcases eq_or_ne w.re 0 with h | h
    · have hwu : (w / u).re ≠ 0 := by
        intro he
        have hi : (w / u).im = 0 := by
          have hr := congrArg re (div_mul_cancel₀ w hu₀)
          rw [mul_re, he, h, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hr
          exact hr.resolve_right hu
        have hz : w / u = 0 := Complex.ext he hi
        have hw₀ := (div_eq_zero_iff.mp hz).resolve_right hu₀
        simp [hw₀] at hw
      refine (min_le_right _ _).trans_lt ?_
      calc
        _ < ‖u‖ * ‖w / u‖ := mul_lt_mul_of_pos_left (abs_im_lt_norm.mpr hwu)
          (norm_pos_iff.mpr hu₀)
        _ = 1 := by rw [← norm_mul, mul_div_cancel₀ _ hu₀, hw]
    · exact (min_le_left _ _).trans_lt ((abs_im_lt_norm.mpr h).trans_eq hw)
  · intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have h := hmax (mem_sphere_zero_iff_norm.mpr (norm_normalize hz))
    have hs : d (‖z‖ • NormedSpace.normalize z) = d (NormedSpace.normalize z) * ‖z‖ := by
      simp only [d, real_smul, mul_div_assoc, im_ofReal_mul, abs_mul, abs_norm,
        min_mul_of_nonneg _ _ (norm_nonneg z)]
      ring_nf
    rw [norm_smul_normalize] at hs
    exact hs.le.trans (mul_le_mul_of_nonneg_right h (norm_nonneg z))

/-- The negative imaginary part of the inverse square in Cartesian coordinates. -/
theorem neg_im_one_div_sq (z : ℂ) :
    -((1 : ℂ) / z ^ 2).im = 2 * z.re * z.im / Complex.normSq z ^ 2 := by
  simp [pow_two, Complex.mul_im]
  ring

/-- The negative imaginary part of `I` divided by a square in Cartesian coordinates. -/
theorem neg_im_I_div_sq (z : ℂ) :
    -(Complex.I / z ^ 2).im = (z.im ^ 2 - z.re ^ 2) / Complex.normSq z ^ 2 := by
  simp [Complex.div_im, pow_two, Complex.normSq_mul, Complex.mul_re]
  ring

/-- The negative imaginary part of `-1` divided by a square in Cartesian coordinates. -/
theorem neg_im_neg_one_div_sq (z : ℂ) :
    -((-1 : ℂ) / z ^ 2).im = -(2 * z.re * z.im) / Complex.normSq z ^ 2 := by
  simpa only [neg_div, Complex.neg_im, neg_neg] using
    congrArg Neg.neg (neg_im_one_div_sq z)

end Complex

namespace TauCeti

section LineThrough

open Complex

variable {v : ℂ} {s : ℝ}

/-- The imaginary part of the coordinate, in the frame of `v`, of the point `v * (s + h * I)`
relative to the line point `v * s` is `h`. -/
@[simp]
theorem mul_add_mul_I_sub_mul_div_im (hv : v ≠ 0) (h : ℝ) :
    ((v * (s + h * I) - v * s) / v).im = h := by
  have : (v * (s + h * I) - v * s) / v = h * I := by
    field_simp
    ring
  rw [this]
  simp only [mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero]

/-- The imaginary part of the coordinate, in the frame of `v`, of the point `v * (s - h * I)`
relative to the line point `v * s` is `-h`. -/
@[simp]
theorem mul_sub_mul_I_sub_mul_div_im (hv : v ≠ 0) (h : ℝ) :
    ((v * (s - h * I) - v * s) / v).im = -h := by
  have := mul_add_mul_I_sub_mul_div_im (v := v) (s := s) hv (-h)
  rwa [ofReal_neg, neg_mul, ← sub_eq_add_neg] at this

end LineThrough

section PeriodCoordinates

open Complex ComplexConjugate

variable {ω₁ ω₂ : ℂ}

/-- The basis `1`, `i` of `ℂ` spans a parallelogram of nonzero oriented area `Im (conj 1 · i)`,
so it satisfies the hypothesis of `TauCeti.periodCoordEquiv`. -/
theorem im_conj_one_mul_I_ne_zero : (conj (1 : ℂ) * I).im ≠ 0 := by
  simp

/-- The real coordinates `p ↦ p₀ ω₁ + p₁ ω₂` in the basis `ω₁`, `ω₂` of `ℂ` over `ℝ`, a
real-linear equivalence when `ω₁` and `ω₂` are linearly independent. -/
noncomputable def periodCoordEquiv (hω : (conj ω₁ * ω₂).im ≠ 0) : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_pair_iff_im_conj_mul_ne_zero.2 hω)
    (by simp)).equivFun.symm.toContinuousLinearEquiv

/-- The coordinates in the basis `ω₁`, `ω₂` send `p` to `p₀ ω₁ + p₁ ω₂`. -/
@[simp]
theorem periodCoordEquiv_apply (hω : (conj ω₁ * ω₂).im ≠ 0) (p : Fin 2 → ℝ) :
    periodCoordEquiv hω p = p 0 * ω₁ + p 1 * ω₂ := by
  simp [periodCoordEquiv, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, real_smul]

/-- The coordinates of `ω₁` in the basis `ω₁`, `ω₂` are `(1, 0)`. -/
@[simp]
theorem periodCoordEquiv_symm_apply_ω₁ (hω : (conj ω₁ * ω₂).im ≠ 0) :
    (periodCoordEquiv hω).symm ω₁ = Pi.single 0 1 :=
  (periodCoordEquiv hω).symm_apply_eq.2 (by simp)

/-- The coordinates of `ω₂` in the basis `ω₁`, `ω₂` are `(0, 1)`. -/
@[simp]
theorem periodCoordEquiv_symm_apply_ω₂ (hω : (conj ω₁ * ω₂).im ≠ 0) :
    (periodCoordEquiv hω).symm ω₂ = Pi.single 1 1 :=
  (periodCoordEquiv hω).symm_apply_eq.2 (by simp)

end PeriodCoordinates

end TauCeti

namespace ContinuousLinearMap

/-- The rank-one map `L.smulRight w` determined by a real functional `L` on `ℂ` splits along the
real basis `1, I` of `ℂ`. -/
theorem smulRight_eq_re_add_im {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] (L : ℂ →L[ℝ] ℝ) (w : F) :
    L.smulRight w =
      L 1 • Complex.reCLM.smulRight w + L Complex.I • Complex.imCLM.smulRight w := by
  ext v
  have hv := (L : ℂ →ₗ[ℝ] ℝ).apply_eq_re_smul_one_add_im_smul_I v
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at hv
  simp [hv, add_smul, smul_smul, mul_comm]

/-- A real-linear map `D` on `ℂ`, precomposed with multiplication by `c = a + b i`, tested in the
Cauchy–Riemann combination: `D (c·1) + A D (c·i) = a (D 1 + A D i) + b (D i - A D 1)`. -/
theorem apply_mul_one_add_apply_mul_I {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (D : ℂ →L[ℝ] F) (A : F →L[ℝ] F) (c : ℂ) :
    D (c * 1) + A (D (c * Complex.I)) =
      c.re • (D 1 + A (D Complex.I)) + c.im • (D Complex.I - A (D 1)) := by
  have h1 : c * 1 = c.re • (1 : ℂ) + c.im • Complex.I := by apply Complex.ext <;> simp
  have h2 : c * Complex.I = c.re • Complex.I - c.im • (1 : ℂ) := by apply Complex.ext <;> simp
  rw [h1, h2]
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub]
  abel

open scoped ComplexConjugate in
/-- The Euclidean pairing `A 1 · conj (B 1) + A i · conj (B i)` of two `ℝ`-linear maps
`A, B : ℂ → ℂ` scales by `|c|²` when both are precomposed with multiplication by `c`. -/
theorem apply_mul_conj_add_apply_mul_conj_comp_mul (A B : ℂ →L[ℝ] ℂ) (c : ℂ) :
    A c * conj (B c) + A (Complex.I * c) * conj (B (Complex.I * c)) =
      (Complex.normSq c : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I)) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, c = a • (1 : ℂ) + b • Complex.I :=
    ⟨c.re, c.im, by apply Complex.ext <;> simp⟩
  have hIc : Complex.I * (a • (1 : ℂ) + b • Complex.I) = (-b) • (1 : ℂ) + a • Complex.I := by
    apply Complex.ext <;> simp
  have hn : (Complex.normSq (a • (1 : ℂ) + b • Complex.I) : ℂ) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    push_cast
    ring
  rw [hIc, hn]
  simp only [map_add, map_smul]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  push_cast
  ring

open ComplexConjugate in
/-- A real functional `c` on `ℂ`, precomposed with multiplication by `a`, in the complex
combination `c 1 + i c i`: `c (a·1) + i c (a·i) = conj a (c 1 + i c i)`. -/
theorem ofReal_apply_mul_one_add_I_mul_ofReal_apply_mul_I (c : ℂ →L[ℝ] ℝ) (a : ℂ) :
    (c (a * 1) : ℂ) + Complex.I * c (a * Complex.I) =
      conj a * (c 1 + Complex.I * c Complex.I) := by
  have h := (Complex.ofRealCLM.comp c).apply_mul_one_add_apply_mul_I
    (Complex.I • ContinuousLinearMap.id ℝ ℂ) a
  simp only [comp_apply, FunLike.coe_smul, Pi.smul_apply, id_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.real_smul] at h
  rw [h]
  apply Complex.ext <;> simp

end ContinuousLinearMap
