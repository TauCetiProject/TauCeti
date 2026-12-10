/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.CanonicalCrossing
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.TwistSign
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Inner
import TauCeti.Analysis.Complex.Wirtinger.FlatTorus.Inverse
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel

/-!
# The determinant signs of hyperbolic and constant orbit tori

In Taubes's count of pseudoholomorphic curves in `S¹ × Y_φ`, an orbit torus with return map `P`
carries the label read from the determinant signs of its twisted normal operators. In the torus
model these signs vanish exactly where the signs `sgn det (1 ∓ P)` prescribed by the return map do
(`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`), and they are the prescribed
signs for every loop joined to a complex-linear loop by a segment along which the prescribed signs
never vanish (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_complexLinear`,
`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero`). That argument never produces
the untwisted sign `sgn det (1 - P) = -1` of a positive hyperbolic orbit torus, nor the sign
`sgn det (1 + P) = -1` along the orbit of a negative hyperbolic one: along a segment from a
complex-linear loop, where the sign is `+`, it would have to vanish.

This file computes these signs for two hyperbolic models and, from the first, for every constant
loop. On the orbit torus `ℂ ⧸ Λ` with periods `ℓ` and `d i`, let `0 < a < b` with `a d < π`, and
consider the normal operator `∂bar + a + b conj`, the orbit-torus operator of the constant loop
`S(t) w = 2 (a w + b conj w)`, whose return map is positive hyperbolic. Its untwisted
determinant sign is `-1` (`TauCeti.torusTwistSign_zero_const_eq_neg_one`), the sign
`sgn det (1 - P)` that its return map prescribes.

The canonical orientation is the complex orientation of `D₀ = ∂bar + a` transported along the
segment `D_τ = ∂bar + a + τ b conj`, `0 ≤ τ ≤ 1`.

* **Return maps of constant loops.** The loop `w ↦ 2 (a w + c conj w)` has a return map `P` with
  `det (1 - P) = 2 - 2 cos (2 √(a² - c²) d)` when `c² < a²`, positive below the first resonance
  `2 √(a² - c²) d < 2π`, and `det (1 - P) = 2 - 2 cosh (2 √(c² - a²) d) < 0` when `a² < c²`. So
  `D_τ` is invertible for every `τ ≠ a / b`.
* **The kernel at the crossing.** At `τ = a / b` the operator is `∂bar + a + a conj`, the
  orbit-torus operator of the loop `w ↦ 4 a Re w`, with propagator `x + y i ↦ x + (y + 4 a t x) i`.
  Kernel elements are smooth
  (`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero`) and given by this
  propagator (`TauCeti.apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero`), so the
  kernel is spanned by the constant section `i`.
* **The crossing is regular.** The crossing direction `D₁ - D₀` sends `i` to the constant form
  `-b i dzbar`. A Sobolev preimage under `D_(a/b)` would be a smooth `u` on the torus
  (`TauCeti.IsRealCauchyRiemannOperator.smoothZeroOneSectionsToSobolev_mem_range_sobolevL_iff`)
  with `∂bar u + a u + a conj u = -b i`, whose imaginary part is `Im ∂bar u = -b`. Over a period
  cell `∂bar u` integrates to `0`
  (`TauCeti.setIntegral_conjWirtingerDeriv_mul_conj_eq_neg_setIntegral_mul_conj_wirtingerDeriv`),
  so `b = 0`. Since the index is `0`, the crossing map is bijective
  (`ContinuousLinearMap.parameterToCoker_bijective_of_forall_eq_smul`).

So the sign changes once, by `(-1) ^ 1`, from the sign `+` of the invertible complex-linear
operator `D₀` (`TauCeti.IsComplexLinearMap.`
`detLineSign_canonicalDetLineOrientation_of_parameterToCoker_bijective`).

**The other twists.** Below the half resonance `2 a d < π`, every twisted sign of the model is the
sign that its return map prescribes, so its label is `(-, 0)`. The two characters nontrivial on
the circle have sign `+` for every orbit torus. For the character twisted along the orbit only,
the segment `D_τ` stays nondegenerate: the constant loop `w ↦ 2 (a w + c conj w)` has
`det (1 + P) = 2 + 2 cos (2 √(a² - c²) d) > 0` when `c² < a²`, since
`2 √(a² - c²) d ≤ 2 a d < π`, and `det (1 + P) ≥ 4` otherwise.

**Every constant loop.** For all real `a` and `c`, every twisted sign of `∂bar + a + c conj` is the
sign prescribed by the return map of the constant loop `S(t) = 2 (a + c conj)`
(`TauCeti.torusTwistSign_const_eq_orbitTorusTwistSign`). The return map of a constant loop only
depends on `a² - c²`: `det (1 - P) = 2 - 2 cos (2 √(a² - c²) d)` when `c² < a²`, so elliptic loops
of every rotation number occur, with resonances at which the twisted operators degenerate. Where
the prescribed sign vanishes, so does the twisted sign
(`TauCeti.torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero`). Otherwise:

* an elliptic loop, `c² < a²`, lies on the branch `a'² - c'² = a² - c²` of a hyperbola through the
  complex-linear loop `(± √(a² - c²), 0)`. The prescribed signs are constant on this branch, which
  is a connected set of nondegenerate loops, so the identification of the complex-linear loop
  propagates along it (`TauCeti.torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected`). A
  single segment to a complex-linear loop would in general cross a resonance;
* a hyperbolic or parabolic loop with `0 < c`, `|a| ≤ c`, is joined to the positive hyperbolic
  model `(a₀, 2 c)` with `a₀ = min c (π / (4 d))` by a segment of hyperbolic loops;
* for `c < 0` the constant `i` changes the trivialization from `∂bar + a - c conj` to
  `∂bar + a + c conj` (`TauCeti.torusTwistSign_eq_of_forall_eq_neg`), and the return maps of `c`
  and `-c` prescribe the same signs.

**A negative hyperbolic model.** Read in the frame rotating by `e^(π i t / d)`, the constant loop
becomes `S'(t) w = 2 ((a + π / (2 d)) w + b e^(2π i t / d) conj w)`, with normal operator
`∂bar + (a + π / (2 d)) + μ conj`, `μ(z) = b e^(2π i Im z / d)`. The propagator of `S'` is the
propagator of the constant loop followed by the rotation, which is `-1` at `t = d`, so the return
map of `S'` is `-P`, negative hyperbolic. The rotation is the phase frame of the sign character
twisted along the orbit only, so it exchanges the untwisted operator of `S'` with the operator of
the constant loop twisted along the orbit, and conversely (`TauCeti.torusTwistSign_eq_detLineSign`).
Hence the sign of `S'` twisted along the orbit is the untwisted sign `-1` of the positive model
(`TauCeti.torusTwistSign_const_mul_phase_eq_neg_one`, for `a d < π`), and for `2 a d < π` every
twisted sign of `S'` is the sign prescribed by its return map `-P`
(`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`): its label is `(+, 1)`, the
label of negative hyperbolic orbit tori.

## Main results

* `TauCeti.torusTwistSign_zero_const_eq_neg_one`: the untwisted determinant sign of
  `∂bar + a + b conj` on the orbit torus with periods `ℓ` and `d i` is `-1` for `0 < a < b`,
  `a d < π`.
* `TauCeti.torusTwistSign_const_eq_orbitTorusTwistSign`: for all real `a` and `c`, every twisted
  sign of `∂bar + a + c conj` is the sign prescribed by the return map of the constant loop
  `2 (a + c conj)`.
* `TauCeti.torusTwistSign_const_mul_phase_eq_neg_one`: the sign of the negative hyperbolic model
  `∂bar + (a + π / (2 d)) + b e^(2π i Im z / d) conj` twisted along the orbit is `-1`.
* `TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`: for `2 a d < π`, every twisted
  sign of the negative hyperbolic model is the sign prescribed by its return map; the label is
  `(+, 1)`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2 (the signs of `det (1 ∓ P)` of the orbit tori).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33, §4 (regular crossings).
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate Set Module MeasureTheory
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace TauCeti

/-! ### The return maps of constant loops -/

section ConstantLoop

/-- The constant loop `w ↦ 2 (a w + c conj w)` of symmetric real-linear maps of `ℂ`. -/
private def constLoop (a c : ℝ) : ℂ →L[ℝ] ℂ :=
  (2 * a) • ContinuousLinearMap.id ℝ ℂ + (2 * c) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem constLoop_apply (a c : ℝ) (w : ℂ) :
    constLoop a c w = 2 * ((a : ℂ) * w + (c : ℂ) * conj w) := by
  simp only [constLoop, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_id',
    ContinuousLinearEquiv.coe_coe, Pi.add_apply, Pi.smul_apply, id_eq, Complex.real_smul,
    Complex.conjCLE_apply]
  push_cast
  ring

/-- The segment between two constant loops is the constant loop of the segment between their
coefficients. -/
private theorem constLoop_add_smul_sub (a c a' c' τ : ℝ) :
    constLoop a c + τ • (constLoop a' c' - constLoop a c) =
      constLoop (a + τ * (a' - a)) (c + τ * (c' - c)) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, constLoop_apply, Complex.real_smul]
  push_cast
  ring

/-- The constant loop depends continuously on its coefficients. -/
private theorem continuous_constLoop : Continuous fun x : ℝ × ℝ ↦ constLoop x.1 x.2 := by
  unfold constLoop
  fun_prop

/-- **The propagator of a constant loop.** Let `C` and `Sn` solve `C' = -δ Sn`, `Sn' = C` with
`C 0 = 1`, `Sn 0 = 0`, where `δ = 4 (a² - c²)`. The propagator of `w' = i (2 (a w + c conj w))`
sends `1` to `C + i 2 (a + c) Sn` and `i` to `-2 (a - c) Sn + i C`. -/
private theorem dysonSeriesLeft_constLoop_apply {a c δ : ℝ} (hδ : δ = 4 * (a ^ 2 - c ^ 2))
    {C Sn : ℝ → ℝ} (hC : ∀ t, HasDerivAt C (-δ * Sn t) t) (hSn : ∀ t, HasDerivAt Sn (C t) t)
    (hC0 : C 0 = 1) (hSn0 : Sn 0 = 0) (t : ℝ) :
    dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) t 1 =
        (C t : ℂ) + I * (2 * (a + c) * Sn t : ℝ) ∧
      dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) t I =
        ((-(2 * (a - c) * Sn t) : ℝ) : ℂ) + I * C t := by
  have hG (w : ℂ) : ((I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) w =
      I * (2 * ((a : ℂ) * w + (c : ℂ) * conj w)) := by
    simp [constLoop_apply]
  constructor
  · have h := eq_dysonSeriesLeft_apply
      (M := fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) continuous_const
      (w := fun t ↦ (C t : ℂ) + I * (2 * (a + c) * Sn t : ℝ)) (fun s ↦ ?_) t
    · simpa [hC0, hSn0] using h.symm
    have hd := (hC s).ofReal_comp.add ((((hSn s).const_mul (2 * (a + c))).ofReal_comp).const_mul I)
    convert hd using 1
    rw [hG]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [hδ]
    push_cast
    linear_combination (2 * (a + c) * (2 * ((a : ℂ) - c)) * (Sn s : ℂ)) * Complex.I_sq
  · have h := eq_dysonSeriesLeft_apply
      (M := fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) continuous_const
      (w := fun t ↦ ((-(2 * (a - c) * Sn t) : ℝ) : ℂ) + I * C t) (fun s ↦ ?_) t
    · simpa [hC0, hSn0] using h.symm
    have hd := (((hSn s).const_mul (2 * (a - c))).neg).ofReal_comp.add
      ((hC s).ofReal_comp.const_mul I)
    convert hd using 1
    rw [hG]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [hδ]
    push_cast
    linear_combination (2 * ((a : ℂ) - c) * (C s : ℂ)) * Complex.I_sq

/-- **The return map of a constant loop.** Under the hypotheses of
`dysonSeriesLeft_constLoop_apply`, the matrix `P` of the propagator at time `d` in the basis
`(1, i)` has `det (1 + s P) = (1 + s C d)² + s² δ (Sn d)²`. For `s = -1` and `s = 1` this gives
`det (1 - P) = (1 - C d)² + δ (Sn d)²` and `det (1 + P) = (1 + C d)² + δ (Sn d)²`. -/
private theorem det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop {a c δ : ℝ}
    (hδ : δ = 4 * (a ^ 2 - c ^ 2)) {C Sn : ℝ → ℝ} (hC : ∀ t, HasDerivAt C (-δ * Sn t) t)
    (hSn : ∀ t, HasDerivAt Sn (C t) t) (hC0 : C 0 = 1) (hSn0 : Sn 0 = 0) (s d : ℝ) :
    (1 + s • LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det = (1 + s * C d) ^ 2 + s ^ 2 * δ * Sn d ^ 2 := by
  obtain ⟨h₁, h₂⟩ := dysonSeriesLeft_constLoop_apply hδ hC hSn hC0 hSn0 d
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, ne_eq,
    zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, LinearMap.toMatrix_apply,
    coe_basisOneI, coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.coe_coe, h₁, h₂]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im]
  rw [hδ]
  ring

/-- **The return map of an elliptic constant loop.** If `c² < a²`, put `r = 2 √(a² - c²)`. The
return map `P` of the constant loop at time `d` has `det (1 + s P) = (1 + s cos (r d))² +
s² sin² (r d)`. -/
private theorem det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cos {a c : ℝ}
    (hca : c ^ 2 < a ^ 2) (s d : ℝ) :
    (1 + s • LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det =
      (1 + s * Real.cos (2 * √(a ^ 2 - c ^ 2) * d)) ^ 2 +
        s ^ 2 * Real.sin (2 * √(a ^ 2 - c ^ 2) * d) ^ 2 := by
  set r := 2 * √(a ^ 2 - c ^ 2) with hrdef
  have hr0 : 0 < r := by
    have := Real.sqrt_pos.2 (sub_pos.2 hca)
    positivity
  have hrsq : r ^ 2 = 4 * (a ^ 2 - c ^ 2) := by
    rw [hrdef, mul_pow, Real.sq_sqrt (sub_nonneg.2 hca.le)]
    ring
  rw [det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop rfl (C := fun t ↦ Real.cos (r * t))
    (Sn := fun t ↦ Real.sin (r * t) / r) (fun t ↦ ?_) (fun t ↦ ?_) (by simp) (by simp) s d]
  · rw [← hrsq, div_pow]
    field_simp
  · convert ((hasDerivAt_id' t).const_mul r).cos using 1
    rw [← hrsq]
    field_simp
  · convert (((hasDerivAt_id' t).const_mul r).sin).div_const r using 1
    field_simp

/-- **The return map of a hyperbolic constant loop.** If `a² < c²`, put `q = 2 √(c² - a²)`. The
return map `P` of the constant loop at time `d` has `det (1 + s P) = (1 + s cosh (q d))² -
s² sinh² (q d)`. -/
private theorem det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cosh {a c : ℝ}
    (hca : a ^ 2 < c ^ 2) (s d : ℝ) :
    (1 + s • LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det =
      (1 + s * Real.cosh (2 * √(c ^ 2 - a ^ 2) * d)) ^ 2 -
        s ^ 2 * Real.sinh (2 * √(c ^ 2 - a ^ 2) * d) ^ 2 := by
  set q := 2 * √(c ^ 2 - a ^ 2) with hqdef
  have hq0 : 0 < q := by
    have := Real.sqrt_pos.2 (sub_pos.2 hca)
    positivity
  have hqsq : q ^ 2 = -(4 * (a ^ 2 - c ^ 2)) := by
    rw [hqdef, mul_pow, Real.sq_sqrt (sub_nonneg.2 hca.le)]
    ring
  rw [det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop rfl (C := fun t ↦ Real.cosh (q * t))
    (Sn := fun t ↦ Real.sinh (q * t) / q) (fun t ↦ ?_) (fun t ↦ ?_) (by simp) (by simp) s d]
  · rw [show 4 * (a ^ 2 - c ^ 2) = -q ^ 2 by rw [hqsq]; ring, div_pow]
    field_simp
    ring
  · convert ((hasDerivAt_id' t).const_mul q).cosh using 1
    rw [show -(4 * (a ^ 2 - c ^ 2)) = q ^ 2 from hqsq.symm]
    field_simp
  · convert (((hasDerivAt_id' t).const_mul q).sinh).div_const q using 1
    field_simp

/-- A real-linear map `w ↦ 2 (α w + β conj w)` with `α` real is symmetric. -/
private theorem inner_two_mul_ofReal_mul_add_mul_conj (α : ℝ) (β x y : ℂ) :
    ⟪2 * ((α : ℂ) * x + β * conj x), y⟫ = ⟪x, 2 * ((α : ℂ) * y + β * conj y)⟫ := by
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, map_mul, map_add,
    map_ofNat, Complex.conj_ofReal]
  norm_num
  ring

/-- The constant loop is symmetric for the real inner product of `ℂ`. -/
private theorem inner_constLoop (a c : ℝ) (x y : ℂ) :
    ⟪constLoop a c x, y⟫ = ⟪x, constLoop a c y⟫ := by
  rw [constLoop_apply, constLoop_apply]
  exact inner_two_mul_ofReal_mul_add_mul_conj a c x y

/-- **An elliptic constant loop is nondegenerate below the first resonance.** If `c² < a²` and
`2 √(a² - c²) d < 2π`, the return map `P` of the constant loop at time `d > 0` has
`det (1 - P) > 0`. -/
private theorem det_one_sub_toMatrix_dysonSeriesLeft_constLoop_pos {a c d : ℝ}
    (hca : c ^ 2 < a ^ 2) (hd : 0 < d) (hω : 2 * √(a ^ 2 - c ^ 2) * d < 2 * Real.pi) :
    0 < (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det := by
  have h := det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cos hca (-1) d
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [h]
  -- `(1 - cos x)² + sin² x = 2 - 2 cos x`, and `cos x < 1` for `0 < x < 2π`.
  have hr0 : 0 < 2 * √(a ^ 2 - c ^ 2) := by
    have := Real.sqrt_pos.2 (sub_pos.2 hca)
    positivity
  have hcos : Real.cos (2 * √(a ^ 2 - c ^ 2) * d) ≠ 1 := fun h ↦ by
    have hx := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos]) hω).1 h
    exact (mul_pos hr0 hd).ne' hx
  have hle := Real.cos_le_one (2 * √(a ^ 2 - c ^ 2) * d)
  nlinarith [Real.sin_sq_add_cos_sq (2 * √(a ^ 2 - c ^ 2) * d), lt_of_le_of_ne hle hcos]

/-- **A hyperbolic constant loop is degenerate with the sign `-1`.** If `a² < c²`, the return
map `P` of the constant loop at time `d > 0` has `det (1 - P) < 0`. -/
private theorem det_one_sub_toMatrix_dysonSeriesLeft_constLoop_neg {a c d : ℝ}
    (hca : a ^ 2 < c ^ 2) (hd : 0 < d) :
    (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det < 0 := by
  have h := det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cosh hca (-1) d
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [h]
  -- `(1 - cosh x)² - sinh² x = 2 - 2 cosh x < 0` for `x > 0`.
  have hq0 : 0 < 2 * √(c ^ 2 - a ^ 2) := by
    have := Real.sqrt_pos.2 (sub_pos.2 hca)
    positivity
  have hcosh := Real.one_lt_cosh.2 (mul_pos hq0 hd).ne'
  nlinarith [Real.cosh_sq (2 * √(c ^ 2 - a ^ 2) * d)]

/-- **The propagator of the parabolic constant loop** `w ↦ 2 a (w + conj w) = 4 a Re w`: it
sends `z` to `z + 4 a t (Re z) i`. -/
private theorem dysonSeriesLeft_constLoop_self_apply (a t : ℝ) (z : ℂ) :
    dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a a) t z =
      z + I * (4 * a * t * z.re : ℝ) := by
  obtain ⟨h₁, h₂⟩ := dysonSeriesLeft_constLoop_apply (a := a) (c := a) (δ := 0) (by ring)
    (C := fun _ ↦ 1) (Sn := fun t ↦ t) (fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ))
    (fun t ↦ hasDerivAt_id' t) rfl rfl t
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, h₁, h₂]
  apply Complex.ext <;> simp
  ring

/-- **An elliptic constant loop below the half resonance is nondegenerate along the orbit
twist.** If `c² < a²` and `2 √(a² - c²) d < π`, the return map `P` of the constant loop at time
`d > 0` has `det (1 + P) = 2 + 2 cos (2 √(a² - c²) d) > 0`. -/
private theorem det_one_add_toMatrix_dysonSeriesLeft_constLoop_pos_of_sq_lt {a c d : ℝ}
    (hca : c ^ 2 < a ^ 2) (hd : 0 < d) (hω : 2 * √(a ^ 2 - c ^ 2) * d < Real.pi) :
    0 < (1 + LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det := by
  have h := det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cos hca 1 d
  rw [one_smul] at h
  rw [h]
  -- `(1 + cos x)² + sin² x = 2 + 2 cos x`, and `cos x > -1` for `0 < x < π`.
  set x := 2 * √(a ^ 2 - c ^ 2) * d
  have hx0 : 0 < x := mul_pos (by have := Real.sqrt_pos.2 (sub_pos.2 hca); positivity) hd
  have hcos : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.pi_pos, hx0], by linarith only [hω]⟩
  have h2 := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h2
  nlinarith [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hcos]

/-- **A hyperbolic constant loop is nondegenerate along the orbit twist.** If `a² < c²`, the
return map `P` of the constant loop at time `d` has `det (1 + P) = 2 + 2 cosh (2 √(c² - a²) d) > 0`.
-/
private theorem det_one_add_toMatrix_dysonSeriesLeft_constLoop_pos_of_sq_lt_sq {a c : ℝ}
    (hca : a ^ 2 < c ^ 2) (d : ℝ) :
    0 < (1 + LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det := by
  -- `(1 + cosh x)² - sinh² x = 2 + 2 cosh x > 0`.
  have h := det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cosh hca 1 d
  rw [one_smul] at h
  rw [h]
  nlinarith [Real.cosh_sq (2 * √(c ^ 2 - a ^ 2) * d), Real.cosh_pos (2 * √(c ^ 2 - a ^ 2) * d)]

/-- **A constant loop below the half resonance is nondegenerate along the orbit twist.** If
`0 ≤ a` and `2 a d < π`, the return map `P` of the constant loop `w ↦ 2 (a w + c conj w)` at time
`d > 0` has `det (1 + P) > 0`, whatever `c`: it is `2 + 2 cos (2 √(a² - c²) d)` when `c² < a²`,
`4` when `c² = a²` and `2 + 2 cosh (2 √(c² - a²) d)` when `a² < c²`. -/
private theorem det_one_add_toMatrix_dysonSeriesLeft_constLoop_pos {a c d : ℝ} (ha : 0 ≤ a)
    (hd : 0 < d) (had : 2 * a * d < Real.pi) :
    0 < (1 + LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det := by
  rcases lt_trichotomy (c ^ 2) (a ^ 2) with hca | hca | hca
  · have hs : √(a ^ 2 - c ^ 2) ≤ a :=
      (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg c))).trans_eq (Real.sqrt_sq ha)
    have := mul_le_mul_of_nonneg_right hs hd.le
    exact det_one_add_toMatrix_dysonSeriesLeft_constLoop_pos_of_sq_lt hca hd
      (by linarith only [this, had])
  · have h := det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop (a := a) (c := c) (δ := 0)
      (by rw [hca]; ring) (C := fun _ ↦ 1) (Sn := fun t ↦ t)
      (fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ)) (fun t ↦ hasDerivAt_id' t) rfl rfl 1 d
    rw [one_smul] at h
    rw [h]
    norm_num
  · exact det_one_add_toMatrix_dysonSeriesLeft_constLoop_pos_of_sq_lt_sq hca d

/-- **The prescribed signs of a hyperbolic constant loop are nonzero.** If `a² < c²`, the return
map `P` of the constant loop at time `d > 0` has `det (1 - P) < 0` and `det (1 + P) > 0`, so every
sign it prescribes is nonzero. -/
private theorem orbitTorusTwistSign_constLoop_ne_zero {a c d : ℝ} (hca : a ^ 2 < c ^ 2)
    (hd : 0 < d) (χ : ℤ × ℤ →+ ZMod 2) :
    orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) χ ≠ 0 := by
  rw [orbitTorusTwistSign_def]
  split_ifs
  · exact sign_ne_zero.2 (det_one_sub_toMatrix_dysonSeriesLeft_constLoop_neg hca hd).ne
  · exact sign_ne_zero.2 (det_one_add_toMatrix_dysonSeriesLeft_constLoop_pos_of_sq_lt_sq hca d).ne'
  · exact one_ne_zero

/-- **The return map of a constant loop only sees `a² - c²`.** Two constant loops with the same
`a² - c²` have return maps with the same `det (1 + s P)`: it is
`(1 + s cos (r d))² + s² sin² (r d)` with `r = 2 √(a² - c²)` when `c² < a²`,
`(1 + s cosh (q d))² - s² sinh² (q d)` with `q = 2 √(c² - a²)` when `a² < c²`, and `(1 + s)²`
when `a² = c²`. -/
private theorem det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_of_sq_sub_sq_eq
    {a c a' c' : ℝ} (h : a' ^ 2 - c' ^ 2 = a ^ 2 - c ^ 2) (s d : ℝ) :
    (1 + s • LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a' c') d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det =
      (1 + s • LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det := by
  rcases lt_trichotomy (c ^ 2) (a ^ 2) with hca | hca | hca
  · rw [det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cos (by linarith),
      det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cos hca, h]
  · -- Both loops are parabolic, with propagator `C = 1`, `Sn t = t`.
    have hpar (a c : ℝ) (hca : c ^ 2 = a ^ 2) := det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop
      (a := a) (c := c) (δ := 0) (by rw [hca]; ring) (C := fun _ ↦ 1) (Sn := fun t ↦ t)
      (fun t ↦ by simpa using hasDerivAt_const t (1 : ℝ)) (fun t ↦ hasDerivAt_id' t) rfl rfl s d
    rw [hpar a' c' (by linarith), hpar a c hca]
  · rw [det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cosh (by linarith),
      det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_cosh hca,
      show c' ^ 2 - a' ^ 2 = c ^ 2 - a ^ 2 by linarith]

/-- Two constant loops with the same `a² - c²` prescribe the same signs. -/
private theorem orbitTorusTwistSign_constLoop_eq_of_sq_sub_sq_eq {a c a' c' : ℝ}
    (h : a' ^ 2 - c' ^ 2 = a ^ 2 - c ^ 2) (d : ℝ) :
    orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a' c') d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) := by
  have h₁ := det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_of_sq_sub_sq_eq h (-1) d
  have h₂ := det_one_add_smul_toMatrix_dysonSeriesLeft_constLoop_eq_of_sq_sub_sq_eq h 1 d
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h₁
  rw [one_smul, one_smul] at h₂
  exact orbitTorusTwistSign_eq_of_sign_det_eq (by rw [h₁]) (by rw [h₂])

/-- **The prescribed signs are open conditions on constant loops.** The constant loops
`w ↦ 2 (a w + c conj w)` whose return map at time `d` prescribes a nonzero sign for `χ` form an
open set of coefficients `(a, c)`. -/
private theorem isOpen_setOf_orbitTorusTwistSign_constLoop_ne_zero (d : ℝ)
    (χ : ℤ × ℤ →+ ZMod 2) :
    IsOpen {x : ℝ × ℝ | orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop x.1 x.2) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) χ ≠ 0} := by
  -- The return map depends continuously on the coefficients.
  have hmat : Continuous fun f : ℂ →L[ℝ] ℂ ↦
      LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ) :=
    ((LinearMap.toMatrix basisOneI basisOneI).toLinearMap ∘ₗ
      ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  have hp : Continuous (Function.uncurry fun (x : ℝ × ℝ) (_ : ℝ) ↦
      (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop x.1 x.2) :=
    continuous_const.clm_comp (continuous_constLoop.comp continuous_fst)
  have hM := hmat.comp ((continuous_parametric_dysonSeriesLeft hp).comp
    (continuous_id.prodMk (continuous_const (y := d))))
  simp only [orbitTorusTwistSign_def]
  split_ifs
  · simp only [ne_eq, sign_eq_zero_iff]
    exact isOpen_ne_fun (continuous_id.matrix_det.comp (continuous_const.sub hM)) continuous_const
  · simp only [ne_eq, sign_eq_zero_iff]
    exact isOpen_ne_fun (continuous_id.matrix_det.comp (continuous_const.add hM)) continuous_const
  · simp

end ConstantLoop

/-! ### The constant loop in a rotating frame -/

section RotatingLoop

/-- The loop `w ↦ 2 ((a + π / (2 d)) w + c e^(2π i t / d) conj w)`: the constant loop
`w ↦ 2 (a w + c conj w)` read in the frame rotating by `e^(π i t / d)`. -/
private def rotatingLoop (a c d t : ℝ) : ℂ →L[ℝ] ℂ :=
  (2 * a + Real.pi / d) • ContinuousLinearMap.id ℝ ℂ +
    (2 * c * cexp (2 * Real.pi * I * t / d)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem rotatingLoop_apply (a c d t : ℝ) (w : ℂ) :
    rotatingLoop a c d t w = 2 * (((a + Real.pi / (2 * d) : ℝ) : ℂ) * w +
      c * cexp (2 * Real.pi * I * t / d) * conj w) := by
  simp only [rotatingLoop, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_id',
    ContinuousLinearEquiv.coe_coe, Pi.add_apply, Pi.smul_apply, id_eq, Complex.real_smul,
    Complex.conjCLE_apply, smul_eq_mul]
  push_cast
  ring

private theorem contDiff_rotatingLoop (a c d : ℝ) : ContDiff ℝ ∞ (rotatingLoop a c d) := by
  have hf : ContDiff ℝ ∞ fun t : ℝ ↦ 2 * (c : ℂ) * cexp (2 * Real.pi * I * t / d) :=
    contDiff_const.mul (Complex.contDiff_exp.comp
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _))
  exact contDiff_const.add (hf.smul (contDiff_const (c := (Complex.conjCLE : ℂ →L[ℝ] ℂ))))

private theorem periodic_rotatingLoop (a c : ℝ) {d : ℝ} (hd : d ≠ 0) :
    Function.Periodic (rotatingLoop a c d) d := fun t ↦ by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [rotatingLoop_apply, rotatingLoop_apply]
  have h : 2 * (Real.pi : ℂ) * I * ((t + d : ℝ) : ℂ) / d =
      2 * Real.pi * I * t / d + 2 * Real.pi * I := by
    have : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem inner_rotatingLoop (a c d t : ℝ) (x y : ℂ) :
    ⟪rotatingLoop a c d t x, y⟫ = ⟪x, rotatingLoop a c d t y⟫ := by
  rw [rotatingLoop_apply, rotatingLoop_apply]
  exact inner_two_mul_ofReal_mul_add_mul_conj _ _ x y

/-- **The propagator in the rotating frame.** The propagator of `w' = i R(t) w`, for the rotating
loop `R`, is the propagator of the constant loop followed by the rotation `e^(π i t / d)`. -/
private theorem dysonSeriesLeft_rotatingLoop_apply (a c d t : ℝ) (z : ℂ) :
    dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L rotatingLoop a c d s) t z =
      cexp (Real.pi * I * t / d) *
        dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) t z := by
  have h := eq_dysonSeriesLeft_apply
    (M := fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L rotatingLoop a c d s)
    (continuous_const.clm_comp (contDiff_rotatingLoop a c d).continuous)
    (w := fun t ↦ cexp (Real.pi * I * t / d) *
      dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) t z)
    (fun s ↦ ?_) t
  · simpa [dysonSeriesLeft_zero] using h.symm
  have hΨ := hasDerivAt_dysonSeriesLeft_apply
    (M := fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) continuous_const z s
  have he : HasDerivAt (fun t : ℝ ↦ cexp (Real.pi * I * t / d))
      (cexp (Real.pi * I * s / d) * (Real.pi * I / d)) s := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ (Real.pi * I * t / d : ℂ)) (Real.pi * I / d) s := by
      simpa using (((hasDerivAt_id s).ofReal_comp).const_mul ((Real.pi : ℂ) * I)).div_const
        (d : ℂ)
    exact h₁.cexp
  convert he.mul hΨ using 1
  -- `e^(2π i s / d) conj e^(π i s / d) = e^(π i s / d)`.
  set E := cexp (Real.pi * I * s / d)
  set Ψ := dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) s z
  have hconj : cexp (2 * Real.pi * I * s / d) * conj E = E := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, rotatingLoop_apply, constLoop_apply, map_mul]
  push_cast
  linear_combination (2 * I * c * conj Ψ) * hconj

/-- **The return map in the rotating frame** is minus the return map of the constant loop: the
rotation `e^(π i t / d)` is `-1` at `t = d`. -/
private theorem toMatrix_dysonSeriesLeft_rotatingLoop (a c : ℝ) {d : ℝ} (hd : d ≠ 0) :
    LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun s ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L rotatingLoop a c d s) d :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      -LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  rw [← map_neg]
  congr 1
  refine LinearMap.ext fun z ↦ ?_
  have h : (Real.pi : ℂ) * I * d / d = Real.pi * I := by
    have : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    field_simp
  simp only [ContinuousLinearMap.coe_coe, LinearMap.neg_apply, dysonSeriesLeft_rotatingLoop_apply,
    h, Complex.exp_pi_mul_I, neg_one_mul]

end RotatingLoop

/-! ### Periodic solutions on the plane -/

section Plane

variable {Λ : AddSubgroup ℂ} {ℓ d : ℝ} {e : ℤ × ℤ ≃+ Λ}

/-- **The periodic solutions at the crossing are imaginary constants.** Let `a > 0` and let `u` be a
`C²`, `Λ`-periodic solution of `∂bar u + a u + a conj u = 0` on the plane, where `Λ` has the basis
`ℓ`, `d i`. In the coordinates `(s, t)` this is the orbit-torus operator of the loop `w ↦ 4 a Re w`
(`TauCeti.orbitTorusOperator_comp_equivRealProdCLM_symm_apply`), so `u` is given by its propagator
`Ψ(t) (x + y i) = x + (y + 4 a t x) i`, and the return condition `Ψ(d) (u 0) = u 0` forces
`Re u 0 = 0`: `u` is the constant `(Im u 0) i`. -/
private theorem eq_im_mul_I_of_conjWirtingerDeriv_add_eq_zero {a : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) {u : ℂ → ℂ}
    (hu : ContDiff ℝ 2 u) (hper : ∀ (g : Λ) (z : ℂ), u (z + g) = u z)
    (heq : ∀ z, conjWirtingerDeriv u z 1 + a * u z + a * conj (u z) = 0) (z : ℂ) :
    u z = (u 0).im * I := by
  set U : ℝ × ℝ → ℂ := u ∘ equivRealProdCLM.symm with hU_def
  have hU : ContDiff ℝ 2 U := hu.comp equivRealProdCLM.symm.contDiff
  have hD := (forall_orbitTorusOperator_comp_equivRealProdCLM_symm_eq_zero_iff
    (S := fun _ ↦ constLoop a a) (v := u) fun _ w ↦ constLoop_apply a a w).2 heq
  have hJ₀ (x y : ℂ) : ⟪(I • ContinuousLinearMap.id ℝ ℂ) x, y⟫ =
      -⟪x, (I • ContinuousLinearMap.id ℝ ℂ) y⟫ := by
    simpa using Complex.real_inner_I_mul_left x y
  have hJ₀sq (x : ℂ) :
      (I • ContinuousLinearMap.id ℝ ℂ) ((I • ContinuousLinearMap.id ℝ ℂ) x) = -x := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.I_mul_I_mul]
  -- Periodicity in the coordinates `(s, t)`.
  have htw (g : Λ) {x y : ℝ} (hg : ((g : ℂ).re, (g : ℂ).im) = (x, y)) (q : ℝ × ℝ) :
      U (q + (x, y)) = (1 : ℝ) • U q := by
    have h := (comp_equivRealProdCLM_symm_twist_iff (v := u) (a := g) (ε := 1)).2
      fun z ↦ by rw [one_smul]; exact hper g z
    rw [hg] at h
    exact h q
  have hs₁ (s t : ℝ) : U (s + ℓ, t) = U (s, t) := by
    have h := htw (e (1, 0)) (x := ℓ) (y := 0) (by simp [he₁]) (s, t)
    rwa [Prod.mk_add_mk, add_zero, one_smul] at h
  have hs₂' (s t : ℝ) : U (s, t + d) = (1 : ℝ) • U (s, t) := by
    have h := htw (e (0, 1)) (x := 0) (y := d) (by simp [he₂]) (s, t)
    rwa [Prod.mk_add_mk, add_zero] at h
  have hrep := apply_eq_dysonSeriesLeft_apply_of_orbitTorusOperator_eq_zero
    (S := fun _ ↦ constLoop a a) hℓ hd hJ₀ hJ₀sq (fun _ ↦ inner_constLoop a a) continuous_const hU
    (one_pow 2) hs₁ hs₂' hD
  have hret := dysonSeriesLeft_apply_eq_smul_of_orbitTorusOperator_eq_zero
    (S := fun _ ↦ constLoop a a) hℓ hd hJ₀ hJ₀sq (fun _ ↦ inner_constLoop a a) continuous_const hU
    (one_pow 2) hs₁ hs₂' hD
  rw [dysonSeriesLeft_constLoop_self_apply, one_smul, add_eq_left] at hret
  have hU0 : U 0 = u 0 := by simp [hU_def]
  have hx : (u 0).re = 0 := by
    have h0 := congrArg Complex.im hret
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add, Complex.zero_im, hU0] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · nlinarith [mul_pos ha hd]
    · exact h
  have h := hrep (equivRealProdCLM z)
  rw [hU0, dysonSeriesLeft_constLoop_self_apply, hx] at h
  simp only [hU_def, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h]
  conv_lhs => rw [← Complex.re_add_im (u 0), hx]
  simp

/-- **No periodic solution of the crossing equation with an imaginary constant forcing.** Let `u`
be a `C¹`, `Λ`-periodic map on the plane, where `Λ` has the basis `ℓ > 0`, `d i`, `d > 0`, with
`∂bar u + a u + a conj u = -b i`. The imaginary part of this equation reads `Im ∂bar u = -b`, while
`∂bar u` integrates to `0` over a period cell
(`TauCeti.setIntegral_conjWirtingerDeriv_mul_conj_eq_neg_setIntegral_mul_conj_wirtingerDeriv`); so
`b = 0`. -/
private theorem eq_zero_of_conjWirtingerDeriv_add_eq_neg_mul_I {a b : ℝ} (hℓ : 0 < ℓ)
    (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) {u : ℂ → ℂ}
    (hu : ContDiff ℝ 1 u) (hper : ∀ (g : Λ) (z : ℂ), u (z + g) = u z)
    (heq : ∀ z, conjWirtingerDeriv u z 1 + a * u z + a * conj (u z) = -(b * I)) : b = 0 := by
  -- `∂bar u` integrates to `0` over the period cell.
  have hw (z : ℂ) : wirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) z = 0 := by
    rw [(differentiableAt_const (𝕜 := ℂ) (x := z) (1 : ℂ)).wirtingerDeriv_eq_fderiv,
      fderiv_fun_const, Pi.zero_apply]
  have h := setIntegral_conjWirtingerDeriv_mul_conj_eq_neg_setIntegral_mul_conj_wirtingerDeriv
    (φ := fun _ ↦ 1) (ω₁ := ℓ) (ω₂ := d * I) (χ₁ := 1) (χ₂ := 1) hu contDiff_const
    (by simp [hℓ.ne', hd.ne']) (by simp) (by simp)
    (fun z ↦ by simpa [he₁] using hper (e (1, 0)) z)
    (fun z ↦ by simpa [he₂] using hper (e (0, 1)) z)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
  simp only [hw, map_one, mul_one, zero_apply, map_zero, mul_zero, integral_zero, neg_zero] at h
  -- Its imaginary part is `-b`.
  have him (z : ℂ) : (conjWirtingerDeriv u z 1).im = -b := by
    have h' := congrArg Complex.im (heq z)
    simp only [Complex.add_im, Complex.conj_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] at h'
    linarith only [h']
  have hint : Integrable (fun p : ℝ × ℝ ↦ conjWirtingerDeriv u (p.1 * ℓ + p.2 * (d * I)) 1)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    ((hu.continuous_conjWirtingerDeriv_apply 1).comp
      continuous_ofReal_fst_mul_add_ofReal_snd_mul).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  have him' := integral_im hint
  rw [h] at him'
  simp only [RCLike.im_to_complex, him, Complex.zero_im] at him'
  rw [setIntegral_const, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc] at him'
  simpa using him'

end Plane

/-! ### The canonical segment of the hyperbolic model -/

section Model

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ℓ d : ℝ} {e : ℤ × ℤ ≃+ Λ}

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The segment from `∂bar + a` to `∂bar + a + b conj` at `τ` is `∂bar + a + τ b conj`. -/
private theorem torusCauchyRiemannSobolevL_const_add_smul_sub (a b τ : ℝ) :
    torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ 0) contMDiff_const
        contMDiff_const p +
      τ • (torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (b : ℂ))
        contMDiff_const contMDiff_const p -
        torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ 0) contMDiff_const
          contMDiff_const p) =
      torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ ((τ * b : ℝ) : ℂ))
        contMDiff_const contMDiff_const p := by
  rw [← torusCauchyRiemannSobolevL_ofReal_mul A contMDiff_const contMDiff_const p τ]
  exact torusCauchyRiemannSobolevL_congr A _ _ p _ _ rfl (funext fun _ ↦ by push_cast; ring)

/-- **Nondegenerate constant loops give invertible operators.** On the orbit torus with periods
`ℓ` and `d i`, the realization of `∂bar + a + c conj` is bijective when the return map `P` of the
constant loop `w ↦ 2 (a w + c conj w)` has `det (1 - P) ≠ 0`. -/
private theorem bijective_torusCauchyRiemannSobolevL_const {a c : ℝ} (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I)
    (hdet : (1 - LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)).det ≠ 0) :
    Function.Bijective (torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ))
      (μ := fun _ ↦ (c : ℂ)) contMDiff_const contMDiff_const p) := by
  have h := torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero A contMDiff_const
    contMDiff_const hp hp_top (S := fun _ ↦ constLoop a c) hℓ hd (fun _ ↦ inner_constLoop a c)
    contDiff_const (fun _ ↦ rfl) (fun _ w ↦ constLoop_apply a c w) one_pos one_pos 0 e
    (by simpa using he₁) (by simpa using he₂) 0
  rw [torusTwistSign_zero, Module.Ray.detLineSign_eq_zero_iff, orbitTorusTwistSign_def] at h
  simp only [AddMonoidHom.zero_comp, AddMonoidHom.zero_apply, ite_true, pow_one,
    sign_eq_zero_iff] at h
  by_contra hb
  exact hdet (h.1 hb)

variable (p) in
/-- The Sobolev section of the constant section `i`. -/
private def sobolevConstI : SobolevSection A volume p 1 :=
  SobolevSection.ofContMDiffSection A volume p 1
    ⟨ContMDiffSection.trivialConst 𝓘(ℝ, ℂ) (ℂ ⧸ Λ) ∞ I,
      (ContMDiffSection.trivialConst 𝓘(ℝ, ℂ) (ℂ ⧸ Λ) ∞ I).contMDiff.of_le (by simp)⟩

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **The kernel at the crossing.** On the orbit torus with periods `ℓ` and `d i`, every element of
the kernel of the realization of `∂bar + a + a conj`, `a > 0`, is a real multiple of the constant
section `i`. Its smooth representative `u` is, in the coordinates `(s, t)`, given by the propagator
`Ψ(t) (x + y i) = x + (y + 4 a t x) i` of the loop `w ↦ 4 a Re w`, and its return condition
`Ψ(d) (u 0) = u 0` forces `Re u 0 = 0`. -/
private theorem exists_eq_smul_sobolevConstI_of_mem_ker {a : ℝ} (ha : 0 < a) (hp : 1 < p)
    (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {w : SobolevSection A volume p 1}
    (hw : w ∈ (torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (a : ℂ))
      contMDiff_const contMDiff_const p).ker) :
    ∃ y : ℝ, w = y • sobolevConstI A p := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, torusCauchyRiemannSobolevL_def] at hw
  obtain ⟨s, hs, rfl, hDs⟩ := IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero A
    (isRealCauchyRiemannOperator_torusCauchyRiemannOperator (fun _ ↦ (a : ℂ)) fun _ ↦ (a : ℂ))
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl contMDiff_const
      contMDiff_const) hp hw
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s := (Trivial.contMDiff_mk_iff.1 hs).2
  -- The lift of `s` to the plane is an imaginary constant.
  have hu : ContDiff ℝ ∞ (fun z : ℂ ↦ s z) := contMDiff_iff_contDiff.1
    ((Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) s).1 hs')
  have hker := comp_quotientMk_mem_cauchyRiemannKernel_iff.2 ⟨hs'.mdifferentiable (by simp), hDs⟩
  have hconst := eq_im_mul_I_of_conjWirtingerDeriv_add_eq_zero ha hℓ hd he₁ he₂
    (hu.of_le (by simp)) (fun g z ↦ congrArg s (QuotientAddGroup.mk_add_of_mem z g.property))
    (mem_cauchyRiemannKernel.1 hker).2
  refine ⟨(s (0 : ℂ)).im, ?_⟩
  rw [sobolevConstI, ← map_smul]
  congr 1
  refine ContMDiffSection.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [ContMDiffSection.coeFn_mk, ContMDiffSection.coe_smul, Pi.smul_apply,
    ContMDiffSection.trivialConst_apply, Complex.real_smul]
  exact hconst z

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The constant section `i` lies in the kernel of the realization of `∂bar + a + a conj`. -/
private theorem sobolevConstI_mem_ker (a : ℝ) (hp : 1 < p) :
    sobolevConstI A p ∈ (torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ))
      (μ := fun _ ↦ (a : ℂ)) contMDiff_const contMDiff_const p).ker := by
  rw [torusCauchyRiemannSobolevL_def, sobolevConstI]
  refine (IsRealCauchyRiemannOperator.ofContMDiffSection_mem_ker_sobolevL_iff A
    (isRealCauchyRiemannOperator_torusCauchyRiemannOperator (fun _ ↦ (a : ℂ)) fun _ ↦ (a : ℂ))
    (contMDiffCovariantDerivativeOn_torusCauchyRiemannOperator le_rfl contMDiff_const
      contMDiff_const) hp _).2 fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContMDiffSection.coeFn_mk, ContMDiffSection.coe_trivialConst, ← Function.const_def,
    zero_apply]
  exact (torusCauchyRiemannOperator_const _ _ _ x v).trans (by rw [Complex.conj_I]; ring)

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The Sobolev section of the constant `i` is not zero. -/
private theorem sobolevConstI_ne_zero : sobolevConstI A p ≠ 0 := fun h ↦ by
  rw [sobolevConstI, ← map_zero (SobolevSection.ofContMDiffSection A volume p 1)] at h
  have h0 := congrArg (fun σ : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯ ↦
    (σ (0 : ℂ ⧸ Λ) : ℂ)) (SobolevSection.ofContMDiffSection_injective A volume p 1 h)
  simp at h0

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **The kernel at the crossing is one-dimensional**, spanned by the constant section `i`. -/
private theorem finrank_ker_torusCauchyRiemannSobolevL_const_self {a : ℝ} (ha : 0 < a)
    (hp : 1 < p) (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) :
    finrank ℝ (LinearMap.ker (torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ))
      (μ := fun _ ↦ (a : ℂ)) contMDiff_const contMDiff_const p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0)) = 1 := by
  have hker : LinearMap.ker (torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ))
      (μ := fun _ ↦ (a : ℂ)) contMDiff_const contMDiff_const p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0) =
      ℝ ∙ sobolevConstI A p := by
    refine le_antisymm (fun w hw ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
      (sobolevConstI_mem_ker A a hp))
    obtain ⟨y, rfl⟩ := exists_eq_smul_sobolevConstI_of_mem_ker A ha hp hℓ hd he₁ he₂ hw
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [hker, finrank_span_singleton (sobolevConstI_ne_zero A)]

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **The crossing direction leaves the range.** On the orbit torus with periods `ℓ` and `d i`, the
difference of the realizations of `∂bar + a + b conj` and `∂bar + a`, `b ≠ 0`, applied to the
constant section `i`, is the constant form `-b i dzbar`, which is not in the range of the
realization of `∂bar + a + a conj`. By regularity of Sobolev preimages of smooth forms, a preimage
would be a smooth `u` on the torus with `∂bar u + a u + a conj u = -b i`. In the coordinates
`(s, t)` the imaginary part of this equation reads `∂s Im u + ∂t Re u = -2 b`, and integrating it
over a period rectangle gives `0` by the divergence theorem and periodicity, while the right side
integrates to `-2 b ℓ d ≠ 0`. -/
private theorem sub_apply_sobolevConstI_notMem_range {a b : ℝ} (hb : b ≠ 0) (hp : 1 < p)
    (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) :
    (torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (b : ℂ)) contMDiff_const
        contMDiff_const p -
      torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ 0) contMDiff_const
        contMDiff_const p) (sobolevConstI A p) ∉
      LinearMap.range (torusCauchyRiemannSobolevL A (ν := fun _ ↦ (a : ℂ))
        (μ := fun _ ↦ (a : ℂ)) contMDiff_const contMDiff_const p :
          SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0) := by
  intro hmem
  -- The realizations on the smooth section `i` are the Sobolev classes of smooth forms.
  simp only [torusCauchyRiemannSobolevL_def] at hmem
  rw [sub_apply, sobolevConstI, IsRealCauchyRiemannOperator.sobolevL_ofContMDiffSection,
    IsRealCauchyRiemannOperator.sobolevL_ofContMDiffSection, ← map_sub] at hmem
  obtain ⟨s', hη⟩ :=
    (IsRealCauchyRiemannOperator.smoothZeroOneSectionsToSobolev_mem_range_sobolevL_iff A _ _ hp
      _).1 hmem
  -- Pointwise, `∂bar u + a u + a conj u = -b i` for the lift `u` of `s'`.
  set u : ℂ → ℂ := fun z ↦ s' z with hu_def
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s' := (Trivial.contMDiff_mk_iff.1 s'.contMDiff).2
  have hu : ContDiff ℝ ∞ u := contMDiff_iff_contDiff.1
    ((Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ∞) (by simp) s').1 hs')
  have heq (z : ℂ) : conjWirtingerDeriv u z 1 + a * u z + a * conj (u z) = -(b * I) := by
    have h := congrArg (fun η ↦ η.val (z : ℂ ⧸ Λ) (1 : ℂ)) hη
    simp only [IsRealCauchyRiemannOperator.smoothL_apply, Submodule.coe_sub,
      ContMDiffSection.coe_sub, Pi.sub_apply, torusCauchyRiemannOperator_quotientMk_apply] at h
    rw [← hu_def, map_one (starRingEnd ℂ), mul_one] at h
    refine h.trans ?_
    rw [ContMDiffSection.coe_trivialConst, ← Function.const_def]
    -- The difference of the two forms, evaluated at `1`, on the constant section `i`; the fibre
    -- of the form bundle is `ℂ →L[ℝ] ℂ`, where subtraction is evaluated pointwise.
    calc _ = torusCauchyRiemannOperator Λ (fun _ ↦ (a : ℂ)) (fun _ ↦ (b : ℂ)) (fun _ ↦ I) z
            (1 : ℂ) -
          torusCauchyRiemannOperator Λ (fun _ ↦ (a : ℂ)) (fun _ ↦ 0) (fun _ ↦ I) z (1 : ℂ) := rfl
      _ = -(b * I) := by
        rw [torusCauchyRiemannOperator_const, torusCauchyRiemannOperator_const, Complex.conj_I,
          map_one (starRingEnd ℂ)]
        ring
  exact hb (eq_zero_of_conjWirtingerDeriv_add_eq_neg_mul_I hℓ hd he₁ he₂ (hu.of_le (by simp))
    (fun g z ↦ congrArg s' (QuotientAddGroup.mk_add_of_mem z g.property)) heq)

/-- **The untwisted determinant sign of a positive hyperbolic orbit torus is `-1`.** Let `ℂ ⧸ Λ`
be the orbit torus with periods `ℓ > 0` and `d i`, `d > 0`, given by a basis `e` of `Λ`, and let
`0 < a < b` with `a d < π`. The normal operator `∂bar + a + b conj` is the orbit-torus operator of
the constant loop `S(t) w = 2 (a w + b conj w)`, whose return map is positive hyperbolic. Its
determinant sign, the untwisted sign `σ` of Taubes's label, is `-1`. -/
theorem torusTwistSign_zero_const_eq_neg_one {a b : ℝ} (ha : 0 < a) (hab : a < b) (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (had : a * d < Real.pi)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) :
    torusTwistSign A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (b : ℂ)) contMDiff_const
      contMDiff_const hp hp_top 0 = -1 := by
  have hb : 0 < b := ha.trans hab
  have ht₀ : a / b ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ha hb, (div_lt_one hb).2 hab⟩
  -- The segment at `a / b` is the operator `∂bar + a + a conj`.
  have hseg := torusCauchyRiemannSobolevL_const_add_smul_sub A (p := p) a b (a / b)
  rw [div_mul_cancel₀ a hb.ne'] at hseg
  rw [torusTwistSign_zero, torusCanonicalDetLineOrientation_def,
    IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_parameterToCoker_bijective _ _ _
      ht₀ (fun τ hτ hτ₀ ↦ ?_) (by
        rw [hseg]
        exact ContinuousLinearMap.parameterToCoker_bijective_of_forall_eq_smul
          (isFredholm_torusCauchyRiemannSobolevL A _ _ p hp hp_top)
          (index_torusCauchyRiemannSobolevL_eq_zero A _ _ hp hp_top)
          (fun v hv ↦ exists_eq_smul_sobolevConstI_of_mem_ker A ha hp hℓ hd he₁ he₂ hv)
          (sub_apply_sobolevConstI_notMem_range A hb.ne' hp hℓ hd he₁ he₂)),
    hseg, finrank_ker_torusCauchyRiemannSobolevL_const_self A ha hp hℓ hd he₁ he₂, pow_one]
  -- Off the crossing the segment is invertible.
  rw [torusCauchyRiemannSobolevL_const_add_smul_sub]
  refine bijective_torusCauchyRiemannSobolevL_const A hp hp_top hℓ hd he₁ he₂ ?_
  rcases lt_or_gt_of_ne hτ₀ with h | h
  · have h₁ : τ * b < a := (lt_div_iff₀ hb).1 h
    have h₀ : 0 ≤ τ * b := mul_nonneg hτ.1 hb.le
    have hs : √(a ^ 2 - (τ * b) ^ 2) ≤ a :=
      (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg (τ * b)))).trans_eq (Real.sqrt_sq ha.le)
    have hsd := mul_le_mul_of_nonneg_right hs hd.le
    exact (det_one_sub_toMatrix_dysonSeriesLeft_constLoop_pos (a := a) (c := τ * b)
      (sq_lt_sq' (by linarith only [h₀, ha]) h₁) hd (by linarith only [hsd, had])).ne'
  · have h₁ : a < τ * b := (div_lt_iff₀ hb).1 h
    exact (det_one_sub_toMatrix_dysonSeriesLeft_constLoop_neg (a := a) (c := τ * b)
      (sq_lt_sq' (by linarith only [ha, h₁]) h₁) hd).ne

/-- The untwisted sign of the positive hyperbolic model is `sgn det (1 - P) = -1`, the sign
prescribed by its return map `P`. -/
private theorem torusTwistSign_zero_const_eq_orbitTorusTwistSign {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (had : a * d < Real.pi)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) {S : ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ t w, S t w = 2 * ((a : ℂ) * w + (b : ℂ) * conj w)) :
    torusTwistSign A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (b : ℂ)) contMDiff_const
        contMDiff_const hp hp_top 0 =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) ((0 : Λ →+ ZMod 2).comp e.toAddMonoidHom) := by
  have hSc : S = fun _ ↦ constLoop a b :=
    funext fun t ↦ ContinuousLinearMap.ext fun w ↦ (hS t w).trans (constLoop_apply a b w).symm
  rw [torusTwistSign_zero_const_eq_neg_one A ha hab hp hp_top hℓ hd had he₁ he₂, hSc,
    orbitTorusTwistSign_def]
  simp only [AddMonoidHom.zero_comp, AddMonoidHom.zero_apply, ite_true]
  rw [sign_neg (det_one_sub_toMatrix_dysonSeriesLeft_constLoop_neg
    (sq_lt_sq' (by linarith only [ha, hab]) hab) hd)]

/-! ### Every twisted sign of the hyperbolic models -/

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The orbit torus with periods `ℓ` and `d i` is its own cover, with `k = n = 1` and no skew. -/
private theorem coe_addEquiv_eq_cover (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) :
    (e (1, 0) : ℂ) = ((1 : ℕ) : ℂ) * ℓ ∧
      (e (0, 1) : ℂ) = ((0 : ℤ) : ℂ) * ℓ + ((1 : ℕ) : ℂ) * d * I :=
  ⟨by rw [he₁]; simp, by rw [he₂]; simp⟩

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **The lift of the twist along the orbit.** On the orbit torus with periods `e (1, 0) = ℓ` and
`e (0, 1) = d i`, the real linear form `z ↦ Im z / (2 d)` lifts the sign character trivial on
`e (1, 0)` and nontrivial on `e (0, 1)`. -/
private theorem cexp_inv_smul_imCLM (hd : d ≠ 0) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) {χ : Λ →+ ZMod 2} (hχ₁ : χ (e (1, 0)) = 0)
    (hχ₂ : χ (e (0, 1)) = 1) (g : Λ) :
    cexp (2 * Real.pi * I * ((2 * d)⁻¹ • Complex.imCLM : ℂ →L[ℝ] ℝ) (Λ.subtype g)) =
      (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ) := by
  obtain ⟨⟨m, n⟩, rfl⟩ := e.surjective g
  have hg : ((e (m, n) : Λ) : ℂ).im = n * d := by
    have h := Λ.subtype.apply_addEquiv_prod_int e m n
    rw [AddSubgroup.subtype_apply, AddSubgroup.subtype_apply, AddSubgroup.subtype_apply, he₁,
      he₂] at h
    simp [h]
  have hχ : χ (e (m, n)) = (n : ZMod 2) := by
    rw [χ.apply_addEquiv_prod_int, hχ₁, hχ₂]
    simp
  rw [hχ, uzpow_intCast_eq_negOnePow, Int.cast_negOnePow, ← Complex.exp_pi_mul_I,
    ← Complex.exp_intCast_mul]
  congr 1
  rw [AddSubgroup.subtype_apply, FunLike.coe_smul, Pi.smul_apply, Complex.imCLM_apply, hg,
    smul_eq_mul]
  have : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  push_cast
  field_simp

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule] in
/-- The real linear form `z ↦ -Im z / (2 d)` lifts the same sign character as
`z ↦ Im z / (2 d)`. -/
private theorem cexp_neg_inv_smul_imCLM (hd : d ≠ 0) (he₁ : (e (1, 0) : ℂ) = ℓ)
    (he₂ : (e (0, 1) : ℂ) = d * I) {χ : Λ →+ ZMod 2} (hχ₁ : χ (e (1, 0)) = 0)
    (hχ₂ : χ (e (0, 1)) = 1) (g : Λ) :
    cexp (2 * Real.pi * I * (-((2 * d)⁻¹ • Complex.imCLM) : ℂ →L[ℝ] ℝ) (Λ.subtype g)) =
      (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ) := by
  have h := cexp_inv_smul_imCLM hd he₁ he₂ hχ₁ hχ₂ g
  rw [FunLike.coe_neg, Pi.neg_apply, Complex.ofReal_neg, mul_neg, Complex.exp_neg, h]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ χ g) with hu | hu <;> simp [hu]

/-- **The coefficient `ν` in the frame of the orbit twist.** The phase frame of the linear form
`c = ε Im / (2 d)` shifts `ν` by `π i (c 1 + i c i) = -ε π / (2 d)`
(`TauCeti.torusTwistSign_eq_detLineSign`). -/
private theorem ofReal_pi_mul_I_mul_eq_of_eq_smul_imCLM {c : ℂ →L[ℝ] ℝ} {ε : ℝ}
    (hc : c = ε • ((2 * d)⁻¹ • Complex.imCLM)) :
    (Real.pi : ℂ) * I * (c 1 + I * c I) = -((ε * Real.pi / (2 * d) : ℝ) : ℂ) := by
  subst hc
  simp only [FunLike.coe_smul, Pi.smul_apply, Complex.imCLM_apply, Complex.one_im,
    Complex.I_im, smul_eq_mul]
  push_cast
  linear_combination (ε * Real.pi / (2 * d) : ℂ) * Complex.I_sq

/-- **The coefficient `μ` in the frame of the orbit twist.** The phase frame of the linear form
`c = ε Im / (2 d)` multiplies `μ` by `e^(-2π i ε Im z / d)`
(`TauCeti.torusTwistSign_eq_detLineSign`). -/
private theorem linearPhase_neg_two_smul_of_eq_smul_imCLM {c : ℂ →L[ℝ] ℝ} {ε : ℝ}
    (hc : c = ε • ((2 * d)⁻¹ • Complex.imCLM)) (z : ℂ) :
    linearPhase (-2 • c) z = cexp (-(2 * Real.pi * I * ε * z.im / d)) := by
  subst hc
  rw [linearPhase_apply]
  congr 1
  simp only [FunLike.coe_smul, Pi.smul_apply, Complex.imCLM_apply, smul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

/-- **Every twisted sign of the positive hyperbolic model is the sign of its return map.** For
`0 < a < b` with `2 a d < π`, every twisted sign of `∂bar + a + b conj` is the sign prescribed by
the return map `P` of the constant loop `S(t) = 2 (a + b conj)`: the label is `(-, 0)`. -/
private theorem torusTwistSign_const_eq_orbitTorusTwistSign_of_lt {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (had : 2 * a * d < Real.pi) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ∀ t w, S t w = 2 * ((a : ℂ) * w + (b : ℂ) * conj w))
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (b : ℂ)) contMDiff_const
        contMDiff_const hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have hSc : S = fun _ ↦ constLoop a b :=
    funext fun t ↦ ContinuousLinearMap.ext fun w ↦ (hS t w).trans (constLoop_apply a b w).symm
  obtain ⟨he₁', he₂'⟩ := coe_addEquiv_eq_cover he₁ he₂
  by_cases h₁ : χ (e (1, 0)) = 0
  · by_cases h₂ : χ (e (0, 1)) = 0
    · obtain rfl := AddMonoidHom.ext_of_addEquiv_prod_int e (φ := 0) (by simpa using h₁)
        (by simpa using h₂)
      exact torusTwistSign_zero_const_eq_orbitTorusTwistSign A ha hab hp hp_top hℓ hd
        (by nlinarith) he₁ he₂ hS
    · -- Along the segment from `∂bar + a`, the return maps have `det (1 + P) > 0`.
      have hseg (τ : ℝ) : constLoop a 0 + τ • (constLoop a b - constLoop a 0) =
          constLoop a (τ * b) := by
        rw [constLoop_add_smul_sub]
        congr 1 <;> ring
      rw [hSc]
      have hνμ₀ (w : ℂ) : constLoop a 0 w = 2 * ((a : ℂ) * w + 0 * conj w) := by
        rw [constLoop_apply]
        push_cast
        ring
      simpa using torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero A
        (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ 0) (ν' := fun _ ↦ (a : ℂ)) (μ' := fun _ ↦ (b : ℂ))
        (S := fun _ ↦ constLoop a 0) (S' := fun _ ↦ constLoop a b) contMDiff_const
        contMDiff_const contMDiff_const contMDiff_const hp hp_top hℓ hd
        (fun _ ↦ inner_constLoop a 0) contDiff_const (fun _ ↦ rfl) (fun _ ↦ hνμ₀)
        (fun _ ↦ inner_constLoop a b) contDiff_const (fun _ ↦ rfl)
        (fun _ w ↦ constLoop_apply a b w) one_pos one_pos 0 e he₁' he₂' χ
        (fun τ _ ↦ by
          simp only [hseg]
          rw [pow_one, orbitTorusTwistSign_def]
          simpa [h₁, h₂] using sign_ne_zero.2
            (det_one_add_toMatrix_dysonSeriesLeft_constLoop_pos ha.le hd had).ne')
        (torusTwistSign_eq_orbitTorusTwistSign_of_complexLinear A (ν := fun _ ↦ (a : ℂ))
          (μ := fun _ ↦ 0) contMDiff_const contMDiff_const (fun _ ↦ rfl) hp hp_top hℓ hd
          (fun _ ↦ inner_constLoop a 0) contDiff_const (fun _ ↦ rfl) (fun _ ↦ hνμ₀) one_pos
          one_pos 0 e he₁' he₂' χ)
  · simpa using torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero A
      (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (b : ℂ)) contMDiff_const contMDiff_const hp hp_top
      hℓ hd (fun t ↦ by rw [hSc]; exact inner_constLoop a b) (by rw [hSc]; exact contDiff_const)
      (by rw [hSc]; exact fun _ ↦ rfl) (fun _ w ↦ by rw [hS]) one_pos one_pos 0 e he₁' he₂' h₁

/-! ### Every constant loop -/

/-- **A branch of a hyperbola.** If `c² < a²`, the curve `y ↦ (sgn a √(a² - c² + y²), y)` is a
continuous branch of the hyperbola `a'² - c'² = a² - c²` through `(a, c)` that meets the axis
`c' = 0` at `y = 0`. -/
private theorem exists_continuous_sq_sub_sq_eq {a c : ℝ} (hca : c ^ 2 < a ^ 2) :
    ∃ f : ℝ → ℝ × ℝ, Continuous f ∧ (∀ y, (f y).1 ^ 2 - (f y).2 ^ 2 = a ^ 2 - c ^ 2) ∧
      (f 0).2 = 0 ∧ f c = (a, c) := by
  have ha : a ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg c]
  have hq : 0 < a ^ 2 - c ^ 2 := sub_pos.2 hca
  refine ⟨fun y ↦ (a / |a| * √(a ^ 2 - c ^ 2 + y ^ 2), y), ?_, fun y ↦ ?_, rfl, ?_⟩
  · exact (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add
      (continuous_pow 2)))).prodMk continuous_id
  · rw [mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 ha), one_mul,
      Real.sq_sqrt (add_nonneg hq.le (sq_nonneg y))]
    ring
  · simp only [sub_add_cancel, Real.sqrt_sq_eq_abs, div_mul_cancel₀ a (abs_ne_zero.2 ha)]

/-- **Elliptic constant loops.** If `c² < a²`, every nonzero sign prescribed by the return map of
the constant loop `S(t) = 2 (a + c conj)` is the twisted determinant sign of `∂bar + a + c conj`.
The constant loops with the same `a² - c²` form a branch of a hyperbola through `(a, c)` and the
complex-linear loop `(± √(a² - c²), 0)`, and their return maps prescribe the same signs. -/
private theorem torusTwistSign_const_eq_orbitTorusTwistSign_of_sq_lt {a c : ℝ}
    (hca : c ^ 2 < a ^ 2) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (χ : Λ →+ ZMod 2)
    (hne : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0) :
    torusTwistSign A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (c : ℂ)) contMDiff_const
        contMDiff_const hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  obtain ⟨he₁', he₂'⟩ := coe_addEquiv_eq_cover he₁ he₂
  obtain ⟨f, hfcont, hf₁, hf₀, hfc⟩ := exists_continuous_sq_sub_sq_eq hca
  -- Along the branch the prescribed sign is that of `(a, c)`.
  have hsU : Set.range f ⊆ {x : ℝ × ℝ | orbitTorusTwistSign (LinearMap.toMatrix basisOneI
      basisOneI ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L
        constLoop x.1 x.2) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0} :=
    Set.range_subset_iff.2 fun y ↦ by
      rw [Set.mem_ofPred_eq, orbitTorusTwistSign_constLoop_eq_of_sq_sub_sq_eq (hf₁ y) d]
      exact hne
  -- The family of constant loops is affine in the coefficients.
  have hSaff (x y : ℝ × ℝ) (τ : ℝ) : constLoop (x + τ • (y - x)).1 (x + τ • (y - x)).2 =
      constLoop x.1 x.2 + τ • (constLoop y.1 y.2 - constLoop x.1 x.2) := by
    rw [constLoop_add_smul_sub]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]
  -- At `y = 0` the loop is complex linear.
  have h₀ := torusTwistSign_eq_orbitTorusTwistSign_of_complexLinear A
    (ν := fun _ ↦ ((f 0).1 : ℂ)) (μ := fun _ ↦ ((f 0).2 : ℂ))
    (S := fun _ ↦ constLoop (f 0).1 (f 0).2) contMDiff_const contMDiff_const
    (fun _ ↦ by rw [hf₀, Complex.ofReal_zero]) hp hp_top hℓ hd
    (fun _ ↦ inner_constLoop _ _) contDiff_const (fun _ ↦ rfl)
    (fun _ w ↦ constLoop_apply _ _ w) one_pos one_pos 0 e he₁' he₂' χ
  have key := torusTwistSign_eq_orbitTorusTwistSign_of_isPreconnected A (E := ℝ × ℝ)
    (S := fun x _ ↦ constLoop x.1 x.2) (ν := fun x _ ↦ (x.1 : ℂ)) (μ := fun x _ ↦ (x.2 : ℂ))
    (fun _ ↦ contMDiff_const) (fun _ ↦ contMDiff_const) hp hp_top hℓ hd
    (fun x _ ↦ inner_constLoop x.1 x.2) (fun _ ↦ contDiff_const) (fun _ _ ↦ rfl)
    (fun x _ w ↦ constLoop_apply x.1 x.2 w) (fun x y τ _ ↦ hSaff x y τ) one_pos one_pos 0 e he₁'
    he₂' χ (isOpen_setOf_orbitTorusTwistSign_constLoop_ne_zero d (χ.comp e.toAddMonoidHom))
    (isPreconnected_range hfcont) hsU (fun x hx ↦ by rwa [pow_one]) (Set.mem_range_self 0)
    ⟨c, hfc⟩ h₀
  rw [pow_one] at key
  exact key

/-- **Hyperbolic and parabolic constant loops.** If `|a| ≤ c`, every nonzero sign prescribed by the
return map of the constant loop `S(t) = 2 (a + c conj)` is the twisted determinant sign of
`∂bar + a + c conj`. The segment from the positive hyperbolic model `(a₀, 2 c)`, with
`a₀ = min c (π / (4 d))`, to `(a, c)` consists of hyperbolic loops except at its end. -/
private theorem torusTwistSign_const_eq_orbitTorusTwistSign_of_abs_le {a c : ℝ} (hac : |a| ≤ c)
    (hc : 0 < c) (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) (χ : Λ →+ ZMod 2)
    (hne : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) ≠ 0) :
    torusTwistSign A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (c : ℂ)) contMDiff_const
        contMDiff_const hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  obtain ⟨he₁', he₂'⟩ := coe_addEquiv_eq_cover he₁ he₂
  set a₀ := min c (Real.pi / (4 * d))
  have ha₀0 : 0 < a₀ := lt_min hc (by positivity)
  have ha₀c : a₀ ≤ c := min_le_left _ _
  have ha₀d : 2 * a₀ * d < Real.pi := by
    have h := mul_le_mul_of_nonneg_right (min_le_right c (Real.pi / (4 * d))) hd.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hd.ne'] at h
    nlinarith [Real.pi_pos]
  have hmodel := torusTwistSign_const_eq_orbitTorusTwistSign_of_lt A ha₀0 (by linarith) hp hp_top hℓ
    hd ha₀d he₁ he₂ (S := fun _ ↦ constLoop a₀ (2 * c)) (fun _ w ↦ constLoop_apply a₀ (2 * c) w) χ
  -- Along the segment the prescribed signs do not vanish: before its end the segment is
  -- hyperbolic, `|a₀ + τ (a - a₀)| ≤ c < (2 - τ) c`.
  have hseg (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : orbitTorusTwistSign
      (LinearMap.toMatrix basisOneI basisOneI ((dysonSeriesLeft (fun _ ↦
        (I • ContinuousLinearMap.id ℝ ℂ) ∘L (constLoop a₀ (2 * c) + τ • (constLoop a c -
          constLoop a₀ (2 * c)))) d : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ^ 1)
      (χ.comp e.toAddMonoidHom) ≠ 0 := by
    rw [constLoop_add_smul_sub, pow_one]
    rcases hτ.2.eq_or_lt with rfl | hτ₁
    · simpa using hne
    obtain ⟨h₁, h₂⟩ := abs_le.1 hac
    refine orbitTorusTwistSign_constLoop_ne_zero (sq_lt_sq' ?_ ?_) hd _ <;> nlinarith [hτ.1]
  have key := torusTwistSign_eq_orbitTorusTwistSign_of_forall_ne_zero A
    (ν := fun _ ↦ (a₀ : ℂ)) (μ := fun _ ↦ ((2 * c : ℝ) : ℂ)) (ν' := fun _ ↦ (a : ℂ))
    (μ' := fun _ ↦ (c : ℂ)) (S := fun _ ↦ constLoop a₀ (2 * c)) (S' := fun _ ↦ constLoop a c)
    contMDiff_const contMDiff_const contMDiff_const contMDiff_const hp hp_top hℓ hd
    (fun _ ↦ inner_constLoop _ _) contDiff_const (fun _ ↦ rfl) (fun _ w ↦ constLoop_apply _ _ w)
    (fun _ ↦ inner_constLoop a c) contDiff_const (fun _ ↦ rfl) (fun _ w ↦ constLoop_apply a c w)
    one_pos one_pos 0 e he₁' he₂' χ hseg (by rwa [pow_one])
  rw [pow_one] at key
  exact key

/-- **Every twisted sign of an orbit torus with a constant loop is the sign of its return map.** Let
`ℂ ⧸ Λ` be the orbit torus with periods `ℓ > 0` and `d i`, `d > 0`, given by a basis `e` of `Λ`,
and let `a`, `c` be real. For every sign character `χ`, the determinant sign of
`∂bar + a + c conj` twisted by `χ` is the sign `TauCeti.orbitTorusTwistSign P (χ ∘ e)` prescribed
by the return map `P` of the constant loop `S(t) = 2 (a + c conj)`: both vanish at the degenerate
loops, and otherwise the label of the orbit torus, elliptic of any rotation number or positive
hyperbolic, is the label its return map prescribes. -/
theorem torusTwistSign_const_eq_orbitTorusTwistSign {a c : ℝ} (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hℓ : 0 < ℓ) (hd : 0 < d) (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I)
    {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ∀ t w, S t w = 2 * ((a : ℂ) * w + (c : ℂ) * conj w))
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A (ν := fun _ ↦ (a : ℂ)) (μ := fun _ ↦ (c : ℂ)) contMDiff_const
        contMDiff_const hp hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have hSc : S = fun _ ↦ constLoop a c :=
    funext fun t ↦ ContinuousLinearMap.ext fun w ↦ (hS t w).trans (constLoop_apply a c w).symm
  subst hSc
  beta_reduce
  obtain ⟨he₁', he₂'⟩ := coe_addEquiv_eq_cover he₁ he₂
  -- Where the prescribed sign vanishes, so does the twisted sign.
  by_cases h₀ : orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
      ((dysonSeriesLeft (fun _ ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L constLoop a c) d :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) = 0
  · rw [h₀]
    exact (torusTwistSign_eq_zero_iff_orbitTorusTwistSign_eq_zero A contMDiff_const
      contMDiff_const hp hp_top hℓ hd (fun _ ↦ inner_constLoop a c) contDiff_const (fun _ ↦ rfl)
      (fun _ w ↦ constLoop_apply a c w) one_pos one_pos 0 e he₁' he₂' χ).2
      (by simpa only [pow_one] using h₀)
  rcases lt_or_ge (c ^ 2) (a ^ 2) with hca | hca
  · exact torusTwistSign_const_eq_orbitTorusTwistSign_of_sq_lt A hca hp hp_top hℓ hd he₁ he₂ χ h₀
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · -- For `c < 0`, the constant `i` changes the trivialization from `-c` to `c`.
    have hsym := congrFun (orbitTorusTwistSign_constLoop_eq_of_sq_sub_sq_eq (a := a) (c := c)
      (a' := a) (c' := -c) (by ring) d) (χ.comp e.toAddMonoidHom)
    rw [torusTwistSign_eq_of_forall_eq_neg A (ν := fun _ ↦ (a : ℂ))
      (μ := fun _ ↦ ((-c : ℝ) : ℂ)) (μ' := fun _ ↦ (c : ℂ)) contMDiff_const contMDiff_const
      contMDiff_const (fun _ ↦ by push_cast; ring) hp hp_top, ← hsym]
    exact torusTwistSign_const_eq_orbitTorusTwistSign_of_abs_le A
      (abs_le_of_sq_le_sq (by rwa [neg_sq]) (by linarith)) (neg_pos.2 hc) hp hp_top hℓ hd he₁
      he₂ χ (by rwa [hsym])
  · -- For `c = 0` also `a = 0`, and the loop is complex linear.
    obtain rfl : a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using hca)
      (sq_nonneg a))
    simpa using torusTwistSign_eq_orbitTorusTwistSign_of_complexLinear A
      (ν := fun _ ↦ ((0 : ℝ) : ℂ)) (μ := fun _ ↦ ((0 : ℝ) : ℂ)) contMDiff_const contMDiff_const
      (fun _ ↦ Complex.ofReal_zero) hp hp_top hℓ hd (fun _ ↦ inner_constLoop 0 0) contDiff_const
      (fun _ ↦ rfl) (fun _ w ↦ constLoop_apply 0 0 w) one_pos one_pos 0 e he₁' he₂' χ
  · exact torusTwistSign_const_eq_orbitTorusTwistSign_of_abs_le A (abs_le_of_sq_le_sq hca hc.le) hc
      hp hp_top hℓ hd he₁ he₂ χ h₀

/-- **The determinant sign of a negative hyperbolic orbit torus twisted along the orbit is `-1`.**
Let `ℂ ⧸ Λ` be the orbit torus with periods `ℓ > 0` and `d i`, `d > 0`, given by a basis `e` of
`Λ`, and let `0 < a < b` with `a d < π`. The normal operator `∂bar + (a + π / (2 d)) + μ conj`
with `μ(z) = b e^(2π i Im z / d)` is the orbit-torus operator of the loop
`S(t) w = 2 ((a + π / (2 d)) w + b e^(2π i t / d) conj w)`, whose return map is negative
hyperbolic (`TauCeti.torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign`). Twisted by a sign
character `χ` trivial on the circle `e (1, 0)` and nontrivial on the orbit `e (0, 1)`, its
determinant sign is `-1`. -/
theorem torusTwistSign_const_mul_phase_eq_neg_one {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (had : a * d < Real.pi)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) {μ : ℂ ⧸ Λ → ℂ}
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hμb : ∀ z : ℂ, μ z = b * cexp (2 * Real.pi * I * z.im / d)) {χ : Λ →+ ZMod 2}
    (hχ₁ : χ (e (1, 0)) = 0) (hχ₂ : χ (e (0, 1)) ≠ 0) :
    torusTwistSign A (ν := fun _ ↦ ((a + Real.pi / (2 * d) : ℝ) : ℂ)) contMDiff_const hμ hp
      hp_top χ = -1 := by
  have hχ₂' : χ (e (0, 1)) = 1 := by
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact key _ hχ₂
  rw [torusTwistSign_eq_detLineSign A contMDiff_const hμ hp hp_top ((2 * d)⁻¹ • Complex.imCLM)
    (cexp_inv_smul_imCLM hd.ne' he₁ he₂ hχ₁ hχ₂') (ν' := fun _ ↦ (a : ℂ))
    (μ' := fun _ ↦ (b : ℂ)) contMDiff_const contMDiff_const (fun z ↦ ?_) (fun z ↦ ?_),
    ← torusTwistSign_zero, torusTwistSign_zero_const_eq_neg_one A ha hab hp hp_top hℓ hd had he₁
    he₂]
  · rw [ofReal_pi_mul_I_mul_eq_of_eq_smul_imCLM (one_smul ℝ _).symm]
    push_cast
    ring
  · rw [hμb, linearPhase_neg_two_smul_of_eq_smul_imCLM (one_smul ℝ _).symm, mul_assoc,
      ← Complex.exp_add]
    conv_lhs => rw [← mul_one (b : ℂ), ← Complex.exp_zero]
    congr 2
    push_cast
    ring

/-- **Every twisted sign of a negative hyperbolic model is the sign of its return map.** Let
`ℂ ⧸ Λ` be the orbit torus with periods `ℓ > 0` and `d i`, `d > 0`, given by a basis `e` of `Λ`,
and let `0 < a < b` with `2 a d < π`. Consider the loop

`S(t) w = 2 ((a + π / (2 d)) w + b e^(2π i t / d) conj w)`,

the constant loop `2 (a + b conj)` read in the frame rotating by `e^(π i t / d)`, and its normal
operator `∂bar + (a + π / (2 d)) + μ conj` with `μ(z) = b e^(2π i Im z / d)`. Its return map is
`-P`, for the positive hyperbolic return map `P` of the constant loop, so it is negative
hyperbolic. For every sign character `χ`, the determinant sign of the operator twisted by `χ` is
the sign `TauCeti.orbitTorusTwistSign (-P) (χ ∘ e)` prescribed by its return map. In particular
its untwisted sign is `+` and its sign twisted along the orbit only is `-`: the label of this
negative hyperbolic orbit torus is the label `(+, 1)` that its return map prescribes. -/
theorem torusTwistSign_const_mul_phase_eq_orbitTorusTwistSign {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hℓ : 0 < ℓ) (hd : 0 < d) (had : 2 * a * d < Real.pi)
    (he₁ : (e (1, 0) : ℂ) = ℓ) (he₂ : (e (0, 1) : ℂ) = d * I) {μ : ℂ ⧸ Λ → ℂ}
    (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hμb : ∀ z : ℂ, μ z = b * cexp (2 * Real.pi * I * z.im / d)) {S : ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ t w, S t w = 2 * (((a + Real.pi / (2 * d) : ℝ) : ℂ) * w +
      b * cexp (2 * Real.pi * I * t / d) * conj w))
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A (ν := fun _ ↦ ((a + Real.pi / (2 * d) : ℝ) : ℂ)) contMDiff_const hμ hp
        hp_top χ =
      orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI
        ((dysonSeriesLeft (fun t ↦ (I • ContinuousLinearMap.id ℝ ℂ) ∘L S t) d : ℂ →L[ℝ] ℂ) :
          ℂ →ₗ[ℝ] ℂ)) (χ.comp e.toAddMonoidHom) := by
  have hSc : S = rotatingLoop a b d :=
    funext fun t ↦ ContinuousLinearMap.ext fun w ↦
      (hS t w).trans (rotatingLoop_apply a b d t w).symm
  obtain ⟨he₁', he₂'⟩ := coe_addEquiv_eq_cover he₁ he₂
  by_cases h₁ : χ (e (1, 0)) = 0
  · -- The return map is `-P`, and the twists trivial along the circle are exchanged.
    have hconst := torusTwistSign_const_eq_orbitTorusTwistSign A hp hp_top hℓ hd he₁ he₂
      (S := fun _ ↦ constLoop a b) (fun _ w ↦ constLoop_apply a b w)
    rw [hSc, toMatrix_dysonSeriesLeft_rotatingLoop a b hd.ne']
    by_cases h₂ : χ (e (0, 1)) = 0
    · obtain rfl := AddMonoidHom.ext_of_addEquiv_prod_int e (φ := 0) (by simpa using h₁)
        (by simpa using h₂)
      -- The sign character twisted along the orbit only.
      set ι : Λ →+ ZMod 2 :=
        (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).comp e.symm.toAddMonoidHom with hι
      have hι₁ : ι (e (1, 0)) = 0 := by simp [hι, prodIntAddMonoidHomEquiv_apply]
      have hι₂ : ι (e (0, 1)) = 1 := by simp [hι, prodIntAddMonoidHomEquiv_apply]
      rw [torusTwistSign_zero, ← torusTwistSign_eq_detLineSign A contMDiff_const contMDiff_const
        hp hp_top (-((2 * d)⁻¹ • Complex.imCLM)) (cexp_neg_inv_smul_imCLM hd.ne' he₁ he₂ hι₁ hι₂)
        contMDiff_const hμ (fun z ↦ ?_) (fun z ↦ ?_), hconst ι]
      · simp [orbitTorusTwistSign_def, hι₁, hι₂]
      · rw [ofReal_pi_mul_I_mul_eq_of_eq_smul_imCLM (neg_one_smul ℝ _).symm]
        push_cast
        ring
      · rw [hμb, linearPhase_neg_two_smul_of_eq_smul_imCLM (neg_one_smul ℝ _).symm]
        congr 2
        push_cast
        ring
    · -- Its sign twisted along the orbit is `-1 = sgn det (1 + (-P)) = sgn det (1 - P)`.
      rw [torusTwistSign_const_mul_phase_eq_neg_one A ha hab hp hp_top hℓ hd (by nlinarith) he₁
        he₂ hμ hμb h₁ h₂]
      simpa [orbitTorusTwistSign_def, h₁, h₂, ← sub_eq_add_neg] using
        (sign_neg (det_one_sub_toMatrix_dysonSeriesLeft_constLoop_neg
          (sq_lt_sq' (by linarith) hab) hd)).symm
  · rw [hSc]
    simpa using torusTwistSign_eq_orbitTorusTwistSign_of_apply_ne_zero A
      (ν := fun _ ↦ ((a + Real.pi / (2 * d) : ℝ) : ℂ)) contMDiff_const hμ hp hp_top hℓ hd
      (inner_rotatingLoop a b d) ((contDiff_rotatingLoop a b d).of_le (by simp))
      (periodic_rotatingLoop a b hd.ne') (fun z w ↦ by rw [rotatingLoop_apply, hμb])
      one_pos one_pos 0 e he₁' he₂' h₁

end Model

end TauCeti
