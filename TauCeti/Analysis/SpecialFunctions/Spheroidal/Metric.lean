/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Spheroidal.Coordinates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.SpecialFunctions.Complex.PolarCoord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Metrics in spheroidal coordinates

The pullbacks of the Euclidean inner product by `prolateMap` and `oblateMap` are diagonal
where the respective cylindrical radicand is positive.
`TauCeti.inner_fderiv_prolateMap` and `TauCeti.inner_fderiv_oblateMap` give all three squared
scale factors and orthogonality in one formula each. These are the metric coefficients
needed to express the Laplacian in the two coordinate systems.

We use the polar metric `TauCeti.inner_fderivComplexPolarCoordSymm` in the horizontal plane.
The remaining calculation in the meridian plane is common to both maps, with radial
factor `ξ² + a` for `a = -1` (prolate) and `a = 1` (oblate).

## References

* H. Volkmer, NIST Digital Library of Mathematical Functions,
  [30.13.3–5](https://dlmf.nist.gov/30.13) and [30.14.3–5](https://dlmf.nist.gov/30.14).
-/

public section

open Real
open scoped RealInnerProductSpace ContDiff

namespace TauCeti

private noncomputable def chart (a c : ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c * √((p.1 ^ 2 + a) * (1 - p.2.1 ^ 2)) * cos p.2.2,
    c * √((p.1 ^ 2 + a) * (1 - p.2.1 ^ 2)) * sin p.2.2, c * p.1 * p.2.1]

private theorem prolateMap_eq_chart (c : ℝ) : prolateMap c = chart (-1) c := by
  ext p i
  fin_cases i <;> simp [chart, sub_eq_add_neg]

private theorem oblateMap_eq_chart (c : ℝ) : oblateMap c = chart 1 c := by
  ext p i
  fin_cases i <;> simp [chart]

variable {a : ℝ} {p : ℝ × ℝ × ℝ} {n : WithTop ℕ∞}

private theorem contDiffAt_chart (c : ℝ) (h : (p.1 ^ 2 + a) * (1 - p.2.1 ^ 2) ≠ 0) :
    ContDiffAt ℝ n (chart a c) p := by
  have hr : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦
      c * √((q.1 ^ 2 + a) * (1 - q.2.1 ^ 2))) p :=
    contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) h)
  refine (contDiffAt_piLp 2).2 fun i ↦ ?_
  fin_cases i <;> simp only [chart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact hr.mul (by fun_prop)
  · exact hr.mul (by fun_prop)
  · fun_prop

/-- Prolate coordinates are smooth wherever the cylindrical radicand is nonzero. -/
theorem contDiffAt_prolateMap (c : ℝ) (h : (p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2) ≠ 0) :
    ContDiffAt ℝ n (prolateMap c) p := by
  rw [prolateMap_eq_chart]
  exact contDiffAt_chart c (by simpa only [sub_eq_add_neg] using h)

/-- Oblate coordinates are smooth away from the latitudes `η = ±1`. -/
theorem contDiffAt_oblateMap (c : ℝ) (h : 1 - p.2.1 ^ 2 ≠ 0) :
    ContDiffAt ℝ n (oblateMap c) p := by
  rw [oblateMap_eq_chart]
  exact contDiffAt_chart c (mul_ne_zero (by positivity) h)

private theorem fderiv_chart_apply (c : ℝ) (h : (p.1 ^ 2 + a) * (1 - p.2.1 ^ 2) ≠ 0)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (chart a c) p v =
      let r := √((p.1 ^ 2 + a) * (1 - p.2.1 ^ 2))
      let dr := (p.1 * (1 - p.2.1 ^ 2) * v.1 - p.2.1 * (p.1 ^ 2 + a) * v.2.1) / r
      let u := fderivComplexPolarCoordSymm (c * r, p.2.2) (c * dr, v.2.2)
      !₂[u.re, u.im, c * (p.2.1 * v.1 + p.1 * v.2.1)] := by
  have hd := (contDiffAt_chart (n := 1) c h).differentiableAt one_ne_zero
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have hr := ((((hi.fst.pow 2).add_const a).mul
    ((hi.snd.fst.pow 2).const_sub 1)).sqrt h).const_mul c
  have hp := hr.prodMk hi.snd.snd
  simp only [Pi.mul_def, id_eq] at hp
  have hxy := (hasFDerivAt_complexPolarCoord_symm _).comp p hp.differentiableAt.hasFDerivAt
  have hz := (hi.fst.const_mul c).mul hi.snd.fst
  have hpv : fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦
      (c * √((q.1 ^ 2 + a) * (1 - q.2.1 ^ 2)), q.2.2)) p v =
      (c * ((p.1 * (1 - p.2.1 ^ 2) * v.1 - p.2.1 * (p.1 ^ 2 + a) * v.2.1) /
        √((p.1 ^ 2 + a) * (1 - p.2.1 ^ 2))), v.2.2) := by
    rw [hp.fderiv]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_id, Nat.add_one_sub_one,
      pow_one, nsmul_eq_mul, Nat.cast_ofNat, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, neg_apply, ContinuousLinearMap.coe_fst']
    ring_nf
  have hx := DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp p hxy).fderiv v
  have hy := DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp p hxy).fderiv v
  simp only [ContinuousLinearMap.comp_apply, hpv] at hx hy
  ext i
  rw [← hd.fderiv_piLp_apply]
  fin_cases i <;> simp only [chart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  -- The real and imaginary projections of the inverse polar map reduce to the chart entries.
  · exact hx
  · exact hy
  · simp only [Pi.mul_def, id_eq] at hz
    simp only [hz.fderiv, ContinuousLinearMap.comp_id, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      ContinuousLinearMap.coe_fst']
    ring

private theorem inner_fderiv_chart (c : ℝ) (h : 0 < (p.1 ^ 2 + a) * (1 - p.2.1 ^ 2))
    (v w : ℝ × ℝ × ℝ) :
    ⟪fderiv ℝ (chart a c) p v, fderiv ℝ (chart a c) p w⟫ =
      c ^ 2 * (p.1 ^ 2 + a * p.2.1 ^ 2) / (p.1 ^ 2 + a) * v.1 * w.1 +
      c ^ 2 * (p.1 ^ 2 + a * p.2.1 ^ 2) / (1 - p.2.1 ^ 2) * v.2.1 * w.2.1 +
      c ^ 2 * (p.1 ^ 2 + a) * (1 - p.2.1 ^ 2) * v.2.2 * w.2.2 := by
  let r := √((p.1 ^ 2 + a) * (1 - p.2.1 ^ 2))
  let u := fun t : ℝ × ℝ × ℝ ↦
    (c * ((p.1 * (1 - p.2.1 ^ 2) * t.1 - p.2.1 * (p.1 ^ 2 + a) * t.2.1) / r), t.2.2)
  have hxy := inner_fderivComplexPolarCoordSymm (c * r, p.2.2) (u w) (u v)
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add] at hxy
  rw [fderiv_chart_apply c h.ne', fderiv_chart_apply c h.ne']
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [hxy]
  have hA := left_ne_zero_of_mul h.ne'
  have hB := right_ne_zero_of_mul h.ne'
  dsimp only [u, r]
  rw [mul_pow, Real.sq_sqrt h.le, mul_mul_mul_comm c _ c, div_mul_div_comm,
    ← sq (√_), Real.sq_sqrt h.le]
  field_simp
  ring

/-- The prolate metric (DLMF 30.13.3–5), valid for either sign of the scale and any angle. -/
theorem inner_fderiv_prolateMap (c : ℝ) (h : 0 < (p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2))
    (v w : ℝ × ℝ × ℝ) :
    ⟪fderiv ℝ (prolateMap c) p v, fderiv ℝ (prolateMap c) p w⟫ =
      c ^ 2 * (p.1 ^ 2 - p.2.1 ^ 2) / (p.1 ^ 2 - 1) * v.1 * w.1 +
      c ^ 2 * (p.1 ^ 2 - p.2.1 ^ 2) / (1 - p.2.1 ^ 2) * v.2.1 * w.2.1 +
      c ^ 2 * (p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2) * v.2.2 * w.2.2 := by
  rw [prolateMap_eq_chart]
  simpa only [neg_one_mul, sub_eq_add_neg] using
    inner_fderiv_chart (a := -1) (p := p) c (by simpa only [sub_eq_add_neg] using h) v w

/-- The oblate metric (DLMF 30.14.3–5), including the smooth extension across `ξ = 0`. -/
theorem inner_fderiv_oblateMap (c : ℝ) (h : p.2.1 ^ 2 < 1) (v w : ℝ × ℝ × ℝ) :
    ⟪fderiv ℝ (oblateMap c) p v, fderiv ℝ (oblateMap c) p w⟫ =
      c ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) / (p.1 ^ 2 + 1) * v.1 * w.1 +
      c ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) / (1 - p.2.1 ^ 2) * v.2.1 * w.2.1 +
      c ^ 2 * (p.1 ^ 2 + 1) * (1 - p.2.1 ^ 2) * v.2.2 * w.2.2 := by
  rw [oblateMap_eq_chart]
  simpa only [one_mul] using
    inner_fderiv_chart (a := 1) (p := p) c (mul_pos (by positivity) (sub_pos.mpr h)) v w

end TauCeti
