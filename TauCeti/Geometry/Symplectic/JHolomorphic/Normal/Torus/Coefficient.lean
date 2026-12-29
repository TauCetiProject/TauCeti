/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.HolomorphicOneForm.Basic

/-!
# The coefficients of a real Cauchy–Riemann operator on the trivial line over a torus

Let `C = ℂ ⧸ Λ` be a torus, for a discrete subgroup `Λ` of `ℂ`. The twisted determinant signs of
Taubes's count of pseudoholomorphic curves (`TauCeti.torusTwistSign`) are defined for the model
operators `∂bar + ν + μ conj` on the trivial line over `C` (`TauCeti.torusCauchyRiemannOperator`).
The normal operator of an embedded square-zero torus, once its normal line is trivialized, is a
smooth real Cauchy–Riemann operator `D` on the trivial line over `C`, given only through the
axioms of McDuff–Salamon, Definition C.1.5. This file shows that every such `D` is one of the
model operators, so that its twisted signs are defined and its determinant sign is the untwisted
one.

**The coefficients.** Write `D c` for `D` applied to the constant function `c`. The values of
`D 1` and `D i` at `x` on the tangent vector `1` determine the coefficients
`ν x = (D 1 x 1 - i D i x 1) / 2` (`TauCeti.torusLinearCoeff`) and
`μ x = (D 1 x 1 + i D i x 1) / 2` (`TauCeti.torusConjCoeff`); these formulas are
`TauCeti.torusLinearCoeff_apply` and `TauCeti.torusConjCoeff_apply`. They are the values on the
constant `1` of the complex-linear part `D^ℂ` of `D` (`TauCeti.sectionComplexLinearPart`) and of its
antilinear part (`TauCeti.IsRealCauchyRiemannOperator.antilinearPart`), at the tangent vector `1`
(`TauCeti.torusLinearCoeff_eq_sectionComplexLinearPart`,
`TauCeti.IsRealCauchyRiemannOperator.torusConjCoeff_eq_antilinearPart`). Then:

* on functions differentiable at `x`, `D = ∂bar + ν + μ conj` at `x`
  (`TauCeti.IsRealCauchyRiemannOperator.apply_eq_torusCauchyRiemannOperator`): `D - ∂bar` is a
  zeroth-order term (`TauCeti.IsRealCauchyRiemannOperator.difference`), real linear in the value
  of the section, whose values are `(0,1)`-forms, so it is determined by its values on the
  constants `1` and `i` and on the tangent vector `1`. In particular `D = ∂bar + ν + μ conj` on
  every `C^1` section
  (`TauCeti.IsRealCauchyRiemannOperator.apply_contMDiffSection_eq_torusCauchyRiemannOperator`);
* the coefficients are unique: the model operator `∂bar + ν + μ conj` has coefficients `ν` and `μ`
  (`TauCeti.torusLinearCoeff_torusCauchyRiemannOperator`,
  `TauCeti.torusConjCoeff_torusCauchyRiemannOperator`), and so does every operator agreeing with
  it on constants (`TauCeti.torusLinearCoeff_eq_of_apply_const`,
  `TauCeti.torusConjCoeff_eq_of_apply_const`). Adding `a c + b conj c` to the values on the
  constants `c` adds `a` and `b` to the coefficients
  (`TauCeti.torusLinearCoeff_eq_add_of_apply_const`,
  `TauCeti.torusConjCoeff_eq_add_of_apply_const`);
* the coefficients of a `C^n` operator are `C^n`
  (`ContMDiffCovariantDerivativeOn.contMDiff_torusLinearCoeff`,
  `ContMDiffCovariantDerivativeOn.contMDiff_torusConjCoeff`);
* `D` is complex linear exactly when `μ = 0`
  (`TauCeti.IsRealCauchyRiemannOperator.isComplexLinearOperator_iff_torusConjCoeff_eq_zero`).

**Realizations and signs.** For smooth `D` and `1 ≤ p < ∞`, the realization `W^{1,p} → Lᵖ` of
`D` is that of the model operator with its coefficients
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL_eq_torusCauchyRiemannSobolevL`). For a full
lattice and `1 < p < ∞`, the determinant sign of `D`, read from its canonical orientation as a
real Cauchy–Riemann operator, is the untwisted sign `torusTwistSign … 0` of the model operator
(in the namespace `TauCeti.IsRealCauchyRiemannOperator`,
`detLineSign_canonicalDetLineOrientation_eq_torusTwistSign_zero`), since the canonical
orientation only sees `C^1` sections
(`TauCeti.IsRealCauchyRiemannOperator.detLineSign_canonicalDetLineOrientation_congr`). The twisted
signs of `D` are the signs `torusTwistSign` of its coefficients; a change of trivialization changes
the coefficients by the law of `TauCeti.torusCauchyRiemannOperator_mul` and leaves these signs
unchanged (`TauCeti.torusTwistSign_eq_of_frame`).

## Main definitions

* `TauCeti.torusLinearCoeff`, `TauCeti.torusConjCoeff`: the coefficients `ν` and `μ` of an
  operator on functions on `ℂ ⧸ Λ`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.apply_eq_torusCauchyRiemannOperator`: a real
  Cauchy–Riemann operator on the trivial line over a torus agrees with `∂bar + ν + μ conj` on
  functions differentiable at the point of evaluation.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevL_eq_torusCauchyRiemannSobolevL`: its realization is
  the realization of the model operator.
* in the namespace `TauCeti.IsRealCauchyRiemannOperator`,
  `detLineSign_canonicalDetLineOrientation_eq_torusTwistSign_zero`: its determinant sign is the
  untwisted sign of the model operator.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators and their zeroth-order terms).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-- The **complex-linear coefficient** `ν` of an operator `D` from functions on `ℂ ⧸ Λ` to
one-forms: `ν x = (D 1 x 1 - i D i x 1) / 2`, where `D c` is `D` applied to the constant function
`c` and `D c x 1` its value at `x` on the tangent vector `1`. For a real Cauchy–Riemann operator,
on functions differentiable at `x`, `D = ∂bar + ν + μ conj` at `x`
(`TauCeti.IsRealCauchyRiemannOperator.apply_eq_torusCauchyRiemannOperator`), and `ν` is the
coefficient of the complex-linear zeroth-order term. -/
def torusLinearCoeff (D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ)
    (x : ℂ ⧸ Λ) : ℂ :=
  (D (fun _ ↦ 1) x (1 : ℂ) - I * D (fun _ ↦ I) x (1 : ℂ)) / 2

/-- The **antilinear coefficient** `μ` of an operator `D` from functions on `ℂ ⧸ Λ` to one-forms:
`μ x = (D 1 x 1 + i D i x 1) / 2`. For a real Cauchy–Riemann operator, on functions
differentiable at `x`, `D = ∂bar + ν + μ conj` at `x`
(`TauCeti.IsRealCauchyRiemannOperator.apply_eq_torusCauchyRiemannOperator`), and `μ` is the
coefficient of the complex-antilinear zeroth-order term. -/
def torusConjCoeff (D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ)
    (x : ℂ ⧸ Λ) : ℂ :=
  (D (fun _ ↦ 1) x (1 : ℂ) + I * D (fun _ ↦ I) x (1 : ℂ)) / 2

/-- The formula for the complex-linear coefficient: `ν x = (D 1 x 1 - i D i x 1) / 2`. -/
theorem torusLinearCoeff_apply (D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ)
    (x : ℂ ⧸ Λ) :
    torusLinearCoeff D x = (D (fun _ ↦ 1) x (1 : ℂ) - I * D (fun _ ↦ I) x (1 : ℂ)) / 2 :=
  (rfl)

/-- The formula for the antilinear coefficient: `μ x = (D 1 x 1 + i D i x 1) / 2`. -/
theorem torusConjCoeff_apply (D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ)
    (x : ℂ ⧸ Λ) :
    torusConjCoeff D x = (D (fun _ ↦ 1) x (1 : ℂ) + I * D (fun _ ↦ I) x (1 : ℂ)) / 2 :=
  (rfl)

omit [DiscreteTopology Λ] in
/-- The constant function `i` is `i` times the constant function `1`. -/
private theorem I_smul_const_one : (I • fun _ : ℂ ⧸ Λ ↦ (1 : ℂ)) = fun _ ↦ I :=
  funext fun _ ↦ mul_one I

/-- The complex-linear coefficient `ν x` is the complex-linear part `D^ℂ` of `D`
(`TauCeti.sectionComplexLinearPart`) on the constant function `1`, at `x` and the tangent
vector `1`. -/
theorem torusLinearCoeff_eq_sectionComplexLinearPart
    (D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ) (x : ℂ ⧸ Λ) :
    torusLinearCoeff D x =
      sectionComplexLinearPart (V := Trivial (ℂ ⧸ Λ) ℂ) D (fun _ ↦ 1) x (1 : ℂ) := by
  rw [sectionComplexLinearPart_apply, I_smul_const_one]
  calc torusLinearCoeff D x
      = (2⁻¹ : ℝ) • (D (fun _ ↦ 1) x (1 : ℂ) - I • D (fun _ ↦ I) x (1 : ℂ)) := by
        rw [torusLinearCoeff_apply, Complex.real_smul, smul_eq_mul]
        push_cast
        ring
    -- Scalar multiples and differences of continuous linear maps are applied pointwise by
    -- definition. Rewriting with `smul_apply` and `sub_apply` fails here, because the vector
    -- `(1 : ℂ)` has type `TangentSpace 𝓘(ℝ, ℂ) x` only after unfolding.
    _ = _ := rfl

variable {ν μ : ℂ ⧸ Λ → ℂ}

/-- The complex-linear coefficient of `∂bar + ν + μ conj` is `ν`. -/
@[simp]
theorem torusLinearCoeff_torusCauchyRiemannOperator :
    torusLinearCoeff (torusCauchyRiemannOperator Λ ν μ) = ν := by
  funext x
  rw [torusLinearCoeff_apply, torusCauchyRiemannOperator_const_apply_one,
    torusCauchyRiemannOperator_const_apply_one, map_one, conj_I]
  linear_combination (μ x - ν x) / 2 * I_mul_I

/-- The antilinear coefficient of `∂bar + ν + μ conj` is `μ`. -/
@[simp]
theorem torusConjCoeff_torusCauchyRiemannOperator :
    torusConjCoeff (torusCauchyRiemannOperator Λ ν μ) = μ := by
  funext x
  rw [torusConjCoeff_apply, torusCauchyRiemannOperator_const_apply_one,
    torusCauchyRiemannOperator_const_apply_one, map_one, conj_I]
  linear_combination (ν x - μ x) / 2 * I_mul_I

/-- **Uniqueness of the coefficients.** If an operator `D` on functions on `ℂ ⧸ Λ` agrees with
`∂bar + ν + μ conj` on constant functions, then `ν` is its complex-linear coefficient. -/
theorem torusLinearCoeff_eq_of_apply_const
    {D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}
    (h : ∀ (c : ℂ) x, D (fun _ ↦ c) x = torusCauchyRiemannOperator Λ ν μ (fun _ ↦ c) x) :
    torusLinearCoeff D = ν := by
  conv_rhs => rw [← torusLinearCoeff_torusCauchyRiemannOperator (ν := ν) (μ := μ)]
  funext x
  rw [torusLinearCoeff_apply, torusLinearCoeff_apply, h, h]

/-- **Uniqueness of the coefficients.** If an operator `D` on functions on `ℂ ⧸ Λ` agrees with
`∂bar + ν + μ conj` on constant functions, then `μ` is its antilinear coefficient. -/
theorem torusConjCoeff_eq_of_apply_const
    {D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}
    (h : ∀ (c : ℂ) x, D (fun _ ↦ c) x = torusCauchyRiemannOperator Λ ν μ (fun _ ↦ c) x) :
    torusConjCoeff D = μ := by
  conv_rhs => rw [← torusConjCoeff_torusCauchyRiemannOperator (ν := ν) (μ := μ)]
  funext x
  rw [torusConjCoeff_apply, torusConjCoeff_apply, h, h]

/-- **Changing the coefficients.** If the values of two operators on the constant functions `c`, at
the tangent vector `1`, differ by `a c + b conj c`, then their complex-linear coefficients differ by
`a`. -/
theorem torusLinearCoeff_eq_add_of_apply_const
    {D D' : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ} {a b : ℂ ⧸ Λ → ℂ}
    (h : ∀ (c : ℂ) x, D' (fun _ ↦ c) x (1 : ℂ) = D (fun _ ↦ c) x (1 : ℂ) +
      (a x * c + b x * conj c)) :
    torusLinearCoeff D' = torusLinearCoeff D + a := by
  funext x
  rw [Pi.add_apply, torusLinearCoeff_apply, torusLinearCoeff_apply, h, h, map_one, conj_I]
  linear_combination (b x - a x) / 2 * I_mul_I

/-- **Changing the coefficients.** If the values of two operators on the constant functions `c`, at
the tangent vector `1`, differ by `a c + b conj c`, then their antilinear coefficients differ by
`b`. -/
theorem torusConjCoeff_eq_add_of_apply_const
    {D D' : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ} {a b : ℂ ⧸ Λ → ℂ}
    (h : ∀ (c : ℂ) x, D' (fun _ ↦ c) x (1 : ℂ) = D (fun _ ↦ c) x (1 : ℂ) +
      (a x * c + b x * conj c)) :
    torusConjCoeff D' = torusConjCoeff D + b := by
  funext x
  rw [Pi.add_apply, torusConjCoeff_apply, torusConjCoeff_apply, h, h, map_one, conj_I]
  linear_combination (a x - b x) / 2 * I_mul_I

section Smooth

variable {D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}

/-- The value at `x` on the tangent vector `1` of `D` applied to a constant function, as a
function of `x`, is `C^n` when `D` is. -/
private theorem contMDiff_apply_const_apply_one {n : ℕ∞ω}
    (hDs : ContMDiffCovariantDerivativeOn ℂ n (V := Trivial (ℂ ⧸ Λ) ℂ) D univ) (c : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n fun x ↦ D (fun _ ↦ c) x (1 : ℂ) := fun x ↦
  (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contMDiffAt
    (AddSubgroup.contMDiffAt_oneForm_quotient_iff.1
      (contMDiffOn_univ.1 (hDs.contMDiff (σ := fun _ ↦ c)
        (Trivial.contMDiff_mk_const c).contMDiffOn) x))

/-- The complex-linear coefficient of a `C^n` operator is `C^n`. -/
theorem _root_.ContMDiffCovariantDerivativeOn.contMDiff_torusLinearCoeff {n : ℕ∞ω}
    (hDs : ContMDiffCovariantDerivativeOn ℂ n (V := Trivial (ℂ ⧸ Λ) ℂ) D univ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (torusLinearCoeff D) :=
  (show ContDiff ℝ n fun p : ℂ × ℂ ↦ (p.1 - I * p.2) / 2 by fun_prop).comp_contMDiff
    ((contMDiff_apply_const_apply_one hDs 1).prodMk_space (contMDiff_apply_const_apply_one hDs I))

/-- The antilinear coefficient of a `C^n` operator is `C^n`. -/
theorem _root_.ContMDiffCovariantDerivativeOn.contMDiff_torusConjCoeff {n : ℕ∞ω}
    (hDs : ContMDiffCovariantDerivativeOn ℂ n (V := Trivial (ℂ ⧸ Λ) ℂ) D univ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n (torusConjCoeff D) :=
  (show ContDiff ℝ n fun p : ℂ × ℂ ↦ (p.1 + I * p.2) / 2 by fun_prop).comp_contMDiff
    ((contMDiff_apply_const_apply_one hDs 1).prodMk_space (contMDiff_apply_const_apply_one hDs I))

end Smooth

namespace IsRealCauchyRiemannOperator

variable {D : (ℂ ⧸ Λ → ℂ) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}
  (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) (V := Trivial (ℂ ⧸ Λ) ℂ) D)

include hD in
/-- **A real Cauchy–Riemann operator on the trivial line over a torus is `∂bar + ν + μ conj`.**
On functions differentiable at `x`, a real Cauchy–Riemann operator `D` on the trivial line over
`ℂ ⧸ Λ` is the operator `∂bar + ν + μ conj` with coefficients `ν = torusLinearCoeff D` and
`μ = torusConjCoeff D` read off from `D` on the constant functions `1` and `i`. -/
theorem apply_eq_torusCauchyRiemannOperator {σ : ℂ ⧸ Λ → ℂ} {x : ℂ ⧸ Λ}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ x) :
    D σ x = torusCauchyRiemannOperator Λ (torusLinearCoeff D) (torusConjCoeff D) σ x := by
  have hT := isRealCauchyRiemannOperator_torusCauchyRiemannOperator (Λ := Λ) (torusLinearCoeff D)
    (torusConjCoeff D)
  rw [hD.eq_add_difference hT (Trivial.mdifferentiableAt_section_iff.2 hσ)]
  suffices h : hD.difference hT x = 0 by rw [h, zero_apply, add_zero]
  -- The two operators differ by a zeroth-order term, real linear in the value `c`; its value at
  -- `c` is a `(0,1)`-form, determined by its value on the tangent vector `1`. These values vanish
  -- at `c = 1` and `c = i` by the choice of the coefficients.
  have hc (c : ℂ) : hD.difference hT x c (1 : ℂ) = D (fun _ ↦ c) x (1 : ℂ) -
      (torusLinearCoeff D x * c + torusConjCoeff D x * conj c) := by
    refine (DFunLike.congr_fun (hD.difference_apply hT (σ := fun _ ↦ c)
      (Trivial.mdifferentiableAt_mk_const c)) (1 : ℂ)).trans ((sub_apply _ _ _).trans ?_)
    exact congrArg (_ - ·) (torusCauchyRiemannOperator_const_apply_one c x)
  have h0 (c : ℂ) (h1 : hD.difference hT x c (1 : ℂ) = 0) : hD.difference hT x c = 0 :=
    ContinuousLinearMap.ext fun v ↦
      (RiemannSurface.apply_eq_conj_mul_apply_one (hD.isZeroOneForm_difference hT x c) v).trans
        (by rw [h1, mul_zero, zero_apply])
  have e1 : hD.difference hT x 1 = 0 := h0 1 <| by
    rw [hc, torusLinearCoeff_apply, torusConjCoeff_apply, map_one]
    ring
  have eI : hD.difference hT x I = 0 := h0 I <| by
    rw [hc, torusLinearCoeff_apply, torusConjCoeff_apply, conj_I]
    linear_combination D (fun _ ↦ I) x (1 : ℂ) * I_mul_I
  ext c : 1
  rw [ContinuousLinearMap.apply_eq_re_smul_one_add_im_smul_I (hD.difference hT x) c, e1, eI,
    smul_zero, smul_zero, add_zero, zero_apply]

include hD in
/-- The antilinear coefficient `μ x` is the antilinear part of `D`
(`TauCeti.IsRealCauchyRiemannOperator.antilinearPart`) at `x` on the value `1`, evaluated on the
tangent vector `1`. -/
theorem torusConjCoeff_eq_antilinearPart (x : ℂ ⧸ Λ) :
    torusConjCoeff D x = hD.antilinearPart x (1 : ℂ) (1 : ℂ) := by
  rw [hD.antilinearPart_apply (σ := fun _ ↦ (1 : ℂ)) (Trivial.mdifferentiableAt_mk_const 1),
    I_smul_const_one]
  calc torusConjCoeff D x
      = (2⁻¹ : ℝ) • (D (fun _ ↦ 1) x (1 : ℂ) + I • D (fun _ ↦ I) x (1 : ℂ)) := by
        rw [torusConjCoeff_apply, Complex.real_smul, smul_eq_mul]
        push_cast
        ring
    -- As in `torusLinearCoeff_eq_sectionComplexLinearPart`, evaluating at `1` is pointwise by
    -- definition (`smul_apply`, `add_apply`).
    _ = _ := rfl

include hD in
/-- **Complex-linear operators are those with no antilinear coefficient.** A real Cauchy–Riemann
operator on the trivial line over `ℂ ⧸ Λ` commutes with multiplication by `i` exactly when its
antilinear coefficient `μ` vanishes. -/
theorem isComplexLinearOperator_iff_torusConjCoeff_eq_zero :
    IsComplexLinearOperator ℂ (V := Trivial (ℂ ⧸ Λ) ℂ) D ↔ torusConjCoeff D = 0 := by
  constructor
  · intro hDc
    funext x
    -- A complex-linear `D` is its own complex-linear part, so its antilinear part vanishes.
    have h1 := Trivial.mdifferentiableAt_mk_const (I := 𝓘(ℝ, ℂ)) (B := ℂ ⧸ Λ) (1 : ℂ) (x := x)
    have h := hD.sectionComplexLinearPart_add_antilinearPart h1
    rw [hDc.sectionComplexLinearPart_eq h1, add_eq_left] at h
    rw [hD.torusConjCoeff_eq_antilinearPart, Pi.zero_apply]
    exact DFunLike.congr_fun h (1 : ℂ)
  · intro hμ
    have hT := isComplexLinearOperator_torusCauchyRiemannOperator (Λ := Λ) (torusLinearCoeff D)
    refine hD.isComplexLinearOperator fun σ x hσ ↦ ?_
    have hσ' := Trivial.mdifferentiableAt_section_iff.1 hσ
    have hIσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.I • σ) x :=
      Trivial.mdifferentiableAt_section_iff.1 (hσ.const_smul_section I)
    rw [hD.apply_eq_torusCauchyRiemannOperator hσ', hD.apply_eq_torusCauchyRiemannOperator hIσ, hμ]
    exact hT.complex_I_smul hσ

include hD in
/-- On every `C^1` section, `D` agrees with the normal operator `∂bar + ν + μ conj` with its
coefficients `ν = torusLinearCoeff D` and `μ = torusConjCoeff D`. -/
theorem apply_contMDiffSection_eq_torusCauchyRiemannOperator
    (s : Cₛ^1⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯) :
    D s = torusCauchyRiemannOperator Λ (torusLinearCoeff D) (torusConjCoeff D) s :=
  funext fun _ ↦ hD.apply_eq_torusCauchyRiemannOperator
    ((s.contMDiff_coe_trivial _).mdifferentiableAt (by simp))

section Sobolev

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ (V := Trivial (ℂ ⧸ Λ) ℂ) D univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

include hD in
/-- **The realization of a real Cauchy–Riemann operator on the trivial line over a torus.** For
`1 ≤ p < ∞`, the realization `W^{1,p} → Lᵖ` of a smooth real Cauchy–Riemann operator `D` on the
trivial line over `ℂ ⧸ Λ` is the realization of the normal operator `∂bar + ν + μ conj` with its
coefficients `ν = torusLinearCoeff D` and `μ = torusConjCoeff D`. -/
theorem sobolevL_eq_torusCauchyRiemannSobolevL (hp_top : p ≠ ⊤) :
    hD.sobolevL A hDs volume p = torusCauchyRiemannSobolevL A hDs.contMDiff_torusLinearCoeff
      hDs.contMDiff_torusConjCoeff p :=
  (sobolevL_congr volume p A _ _ hD hDs
    hD.apply_contMDiffSection_eq_torusCauchyRiemannOperator hp_top).trans
    (torusCauchyRiemannSobolevL_def A _ _ p).symm

include hD in
/-- **The determinant sign of a real Cauchy–Riemann operator on the trivial line over a torus**
is the untwisted sign `TauCeti.torusTwistSign` of the normal operator `∂bar + ν + μ conj` with its
coefficients, `1 < p < ∞`. -/
theorem detLineSign_canonicalDetLineOrientation_eq_torusTwistSign_zero
    [IsZLattice ℝ Λ.toIntSubmodule] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (hD.canonicalDetLineOrientation A hDs hp hp_top).detLineSign =
      torusTwistSign A hDs.contMDiff_torusLinearCoeff hDs.contMDiff_torusConjCoeff hp hp_top
        0 := by
  rw [torusTwistSign_zero,
    detLineSign_torusCanonicalDetLineOrientation_eq_detLineSign_canonicalDetLineOrientation]
  exact detLineSign_canonicalDetLineOrientation_congr A _ _ hD hDs
    hD.apply_contMDiffSection_eq_torusCauchyRiemannOperator hp hp_top

end Sobolev

end IsRealCauchyRiemannOperator

end TauCeti
