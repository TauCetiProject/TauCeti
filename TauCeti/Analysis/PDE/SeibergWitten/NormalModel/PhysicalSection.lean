/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Expansion
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Gauge
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.PDE.SeibergWitten.Rescaling

/-!
# Taubes's physical section of the large-parameter equations in a flat chart

In Taubes's construction of Seiberg–Witten solutions near a pseudoholomorphic curve, the
large-parameter equations at parameter `r` are solved near an approximate solution
`(b, χ)` (a real connection form `b`, for the connection `a = i b` on the line, and a normalized
spinor `χ`) by a contraction for the gauge-fixed **physical section**, a map of the increments
`(b', ζ)` to the gauge, curvature and spinor target. With `λ = √(2 r)` and the length scale
`h = λ⁻¹`, in a flat chart `V` and in the normalization of the large-parameter equations of
`TauCeti.Analysis.PDE.SeibergWitten.Rescaling`, it is

`S(b', ζ) = (λ⁻² d₀,r*(b', ζ), λ⁻² (F + ⋆F - (r / 4) ω + q(√r ψ) + η), (λ √r)⁻¹ D_B (√r ψ))`,

where `B = b + b'` and `ψ = χ + ζ` are the new fields, `F = -dB`, `q` is the quadratic two-form
(`TauCeti.SeibergWitten.quadraticTwoForm`), `η` is the forcing, and `D_B` is the flat Dirac
operator (`TauCeti.SeibergWitten.flatDirac`). Its zeros are the solutions of the large-parameter
equations `D_B ψ = 0`, `F + ⋆F = (r / 4) ω - q(√r ψ) - η` in the gauge slice through `(b, χ)`.

**The gauge-fixing row at coupling `c`.** The gauge row `d₀,r*` is the formal `L²` adjoint of the
charge-one infinitesimal gauge action `d₀ f = (-df, i f χ)` for the coefficient metric
`|b'|² + λ² |ζ|² / 4`, in which the spinor carries the weight `λ²` of the rescaled Hilbert norms
(`TauCeti.Analysis.PDE.SeibergWitten.RescaledNorm`). For a coupling `c` the row
`d₀,c*(b', ζ) = div b' + c Re⟪i χ, ζ⟫ / 4`
(`TauCeti.SeibergWitten.flatCoupledDeformationGauge`) is the row of the flat normal model
`TauCeti.SeibergWitten.flatDeformationGauge` with the spinor variation multiplied by `c`
(`flatCoupledDeformationGauge_eq_flatDeformationGauge_smul`), so it is that row at `c = 1`. It is
the formal adjoint of `d₀` for the metric `|b'|² + c |ζ|² / 4`
(`integral_mul_flatCoupledDeformationGauge`), its gauge Laplacian is
`d₀,c* d₀ f = -Δ f + c |χ|² f / 4`
(`flatCoupledDeformationGauge_neg_differentialOneForm_flatGaugeSpinor`), and under the dilation
`z ↦ x₀ + t • z` the row at coupling `t² c` of the pulled-back fields is `t²` times the row at
coupling `c` (`flatCoupledDeformationGauge_comp_add_smul`). The gauge row of the section is
`λ⁻² d₀,λ²*`; at `t = h` the dilation turns it into the row at coupling one.

**The section.** `TauCeti.SeibergWitten.flatPhysicalSection h ω η b χ b' ζ` is the section above,
with `h` in place of `r`: its curvature row is `h² (F + ⋆F) + q(ψ) / 2 - ω / 8 + h² η`, the flat
curvature side `TauCeti.SeibergWitten.flatCurvature` of `(h² B, ψ)` minus `ω / 8` plus `h² η`, and
its Dirac row is `h D_B ψ`. Its gauge row is the normal-model row of `(h² b', ζ)`
(`fst_flatPhysicalSection`). It has the following properties.

* **Zeros.** If `h² r = 1 / 2`, the section vanishes at a point exactly when `(b', ζ)` lies in the
  gauge slice `d₀,2r*(b', ζ) = 0` and `(B, ψ)` solves the large-parameter equations there
  (`flatPhysicalSection_eq_zero_iff`).
* **Dilation to the unit scale.** Blown up by `h` about `x₀`, that is pulled back along
  `z ↦ x₀ + h • z`, the four fields give the unit-scale section with forcing `h² η`
  (`flatPhysicalSection_comp_add_smul`), whose rows are the normal-model gauge row, the flat
  curvature side and the flat Dirac operator of the flat limiting equations
  (`flatPhysicalSection_one`). This identifies the rows of the physical section with those of the
  plane vortex normalization, with no remaining factor of `λ` in any row.
* **Exact expansion.** At every scale the section is its value at `(0, 0)`, plus its linear part,
  the normal-model rows of `(h² b', ζ)` with the Dirac row multiplied by `h`, plus the quadratic
  remainders `q(ζ) / 2` and `h i c(b') ζ` (`flatPhysicalSection_eq_add`). The value at `(0, 0)`
  is the error of the approximate solution, with vanishing gauge row. Along a line of increments
  `t ↦ (t b', t ζ)` the section is a quadratic polynomial in `t` (`flatPhysicalSection_smul`), so
  its derivative at `(0, 0)` is the linear part (`hasDerivAt_flatPhysicalSection_smul`).

## Main definitions

* `TauCeti.SeibergWitten.flatCoupledDeformationGauge`: the gauge-fixing row at coupling `c`.
* `TauCeti.SeibergWitten.flatPhysicalSection`: Taubes's physical section at scale `h`.

## Main results

* `TauCeti.SeibergWitten.integral_mul_flatCoupledDeformationGauge`: the coupled row is the formal
  adjoint of the gauge action for the coupled coefficient metric.
* `TauCeti.SeibergWitten.flatCoupledDeformationGauge_comp_add_smul`: its dilation law.
* `TauCeti.SeibergWitten.flatPhysicalSection_eq_zero_iff`: the zeros of the section.
* `TauCeti.SeibergWitten.flatPhysicalSection_comp_add_smul`: the dilation of the section to the
  unit scale.
* `TauCeti.SeibergWitten.flatPhysicalSection_eq_add`: its exact expansion.
* `TauCeti.SeibergWitten.hasDerivAt_flatPhysicalSection_smul`: its linear part is its first
  variation.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace Laplacian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {f : V → ℝ} {h : ℝ} {y : V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)]

/-! ### The gauge-fixing row at coupling `c` -/

variable (e) in
/-- The **gauge-fixing row at coupling `c`** of the linearized large-parameter equations at a
spinor `ψ`, applied to a variation `(b', ζ)`: the formal `L²` adjoint
`d₀,c*(b', ζ) = div b' + c Re⟪i ψ, ζ⟫ / 4` of the charge-one infinitesimal gauge action
`d₀ f = (-df, i f ψ)` for the coefficient metric `|b'|² + c |ζ|² / 4`
(`integral_mul_flatCoupledDeformationGauge`). At `c = λ² = 2 r` it is Taubes's gauge-fixing row
`d₀,r*`; at `c = 1` it is the gauge row `flatDeformationGauge` of the flat normal model. -/
def flatCoupledDeformationGauge (c : ℝ) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) : ℝ :=
  ∑ k, fderiv ℝ (fun y' ↦ b' y' (fun _ ↦ e k)) y (e k) +
    c * (⟪I • (ψ y : W), (ζ y : W)⟫_ℂ).re / 4

theorem flatCoupledDeformationGauge_def (c : ℝ) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e c b' ψ ζ y =
      ∑ k, fderiv ℝ (fun y' ↦ b' y' (fun _ ↦ e k)) y (e k) +
        c * (⟪I • (ψ y : W), (ζ y : W)⟫_ℂ).re / 4 :=
  (rfl)

/-- The gauge-fixing row at coupling `c` is the row of the flat normal model with the spinor
variation multiplied by `c`. -/
theorem flatCoupledDeformationGauge_eq_flatDeformationGauge_smul (c : ℝ)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e c b' ψ ζ y = flatDeformationGauge e b' ψ (c • ζ) y := by
  have hζ : (((c • ζ) y : positiveHalfSpinors o ρ) : W) = (c : ℂ) • (ζ y : W) :=
    (Complex.coe_smul c _).symm
  rw [flatCoupledDeformationGauge_def, flatDeformationGauge_def, hζ, inner_smul_right,
    re_ofReal_mul, mul_div_assoc]

/-- At coupling one, the gauge-fixing row is the gauge row of the flat normal model. -/
@[simp]
theorem flatCoupledDeformationGauge_one :
    flatCoupledDeformationGauge e 1 = flatDeformationGauge (o := o) (ρ := ρ) e := by
  ext b' ψ ζ y
  rw [flatCoupledDeformationGauge_def, flatDeformationGauge_def, one_mul]

/-- The gauge-fixing row at coupling `c` is linear in the variation `(b', ζ)`: scaling both by `t`
scales the row by `t`. No differentiability is needed. -/
theorem flatCoupledDeformationGauge_smul (c t : ℝ) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e c (t • b') ψ (t • ζ) y =
      t * flatCoupledDeformationGauge e c b' ψ ζ y := by
  have hk (k : Fin 4) : fderiv ℝ (fun y' ↦ (t • b') y' (fun _ ↦ e k)) y (e k) =
      t * fderiv ℝ (fun y' ↦ b' y' (fun _ ↦ e k)) y (e k) := by
    have hfun : (fun y' ↦ (t • b') y' (fun _ ↦ e k)) = t • fun y' ↦ b' y' (fun _ ↦ e k) := by
      ext y'
      simp
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  have hζ : (((t • ζ) y : positiveHalfSpinors o ρ) : W) = (t : ℂ) • (ζ y : W) :=
    (Complex.coe_smul t _).symm
  simp only [flatCoupledDeformationGauge_def, hk, ← Finset.mul_sum, hζ, inner_smul_right,
    re_ofReal_mul]
  ring

variable (e) in
/-- **The gauge Laplacian at coupling `c`**: the gauge-fixing row at coupling `c` of the
infinitesimal gauge action `d₀ f` at the spinor `ψ` is `d₀,c* d₀ f = -Δ f + c |ψ|² f / 4`,
wherever `df` is differentiable. -/
theorem flatCoupledDeformationGauge_neg_differentialOneForm_flatGaugeSpinor (c : ℝ)
    (ψ : V → positiveHalfSpinors o ρ) (hf : DifferentiableAt ℝ (fderiv ℝ f) y) :
    flatCoupledDeformationGauge e c (-differentialOneForm ℝ f) ψ (flatGaugeSpinor f ψ) y =
      -Δ f y + c * ‖(ψ y : W)‖ ^ 2 * f y / 4 := by
  have hinner : (⟪I • (ψ y : W), (flatGaugeSpinor f ψ y : W)⟫_ℂ).re = ‖(ψ y : W)‖ ^ 2 * f y := by
    rw [coe_flatGaugeSpinor, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      conj_I]
    simp [mul_re, mul_im, sq]
    ring
  have h₁ := flatDeformationGauge_neg_differentialOneForm_flatGaugeSpinor e ψ hf
  rw [flatDeformationGauge_def, hinner] at h₁
  rw [flatCoupledDeformationGauge_def, hinner]
  linear_combination h₁

/-- **The dilation of the gauge-fixing row.** Pulling a variation `(b', ζ)` and a spinor `ψ` back
along `z ↦ x₀ + t • z`, which turns the connection form into `z ↦ t • b' (x₀ + t • z)`,
multiplies the divergence by `t²`: the row at coupling `t² c` of the pulled-back fields at `y` is
`t²` times the row at coupling `c` at `x₀ + t • y`. No differentiability is needed. -/
theorem flatCoupledDeformationGauge_comp_add_smul (x₀ : V) (t c : ℝ)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e (t ^ 2 * c) (fun z ↦ t • b' (x₀ + t • z))
        (fun z ↦ ψ (x₀ + t • z)) (fun z ↦ ζ (x₀ + t • z)) y =
      t ^ 2 * flatCoupledDeformationGauge e c b' ψ ζ (x₀ + t • y) := by
  have hk (k : Fin 4) :
      fderiv ℝ (fun y' ↦ (t • b' (x₀ + t • y')) (fun _ ↦ e k)) y (e k) =
        t ^ 2 * fderiv ℝ (fun w ↦ b' w (fun _ ↦ e k)) (x₀ + t • y) (e k) := by
    have hfun : (fun y' ↦ (t • b' (x₀ + t • y')) (fun _ ↦ e k)) =
        t • fun y' ↦ (fun w ↦ b' w (fun _ ↦ e k)) (x₀ + t • y') := by
      ext y'
      simp
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_comp_add_smul (fun w ↦ b' w (fun _ ↦ e k)) x₀ t y]
    simp only [smul_apply, smul_eq_mul]
    ring
  simp only [flatCoupledDeformationGauge_def, hk, ← Finset.mul_sum]
  ring

section Adjoint

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- **The gauge-fixing row at coupling `c` is the formal adjoint of the infinitesimal gauge
action** for the coefficient metric `|b'|² + c |ζ|² / 4`: for a compactly supported `C¹` phase
`f` and a `C¹` connection variation `b'`,
`∫ f d₀,c*(b', ζ) = ∫ (∑ₖ (-df)(eₖ) b'(eₖ) + c Re⟪i f ψ, ζ⟫ / 4)`, where `d₀ f = (-df, i f ψ)`.
When `f d₀,c*(b', ζ)` is not integrable, both integrals vanish. -/
theorem integral_mul_flatCoupledDeformationGauge (c : ℝ) {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    (ψ ζ : V → positiveHalfSpinors o ρ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hb' : ContDiff ℝ 1 b') :
    ∫ y, f y * flatCoupledDeformationGauge e c b' ψ ζ y ∂μ =
      ∫ y, (∑ k, (-differentialOneForm ℝ f) y (fun _ ↦ e k) * b' y (fun _ ↦ e k) +
        c * (⟪(flatGaugeSpinor f ψ y : W), (ζ y : W)⟫_ℂ).re / 4) ∂μ := by
  simp_rw [flatCoupledDeformationGauge_eq_flatDeformationGauge_smul]
  rw [integral_mul_flatDeformationGauge ψ (c • ζ) hf hfc hb']
  congr 1
  ext y
  have hζ : (((c • ζ) y : positiveHalfSpinors o ρ) : W) = (c : ℂ) • (ζ y : W) :=
    (Complex.coe_smul c _).symm
  rw [hζ, inner_smul_right, re_ofReal_mul, mul_div_assoc]

end Adjoint

/-! ### The physical section -/

section Section

variable [FiniteDimensional ℂ W] (hkl : 2 + 2 = finrank ℝ V)

variable (e o ρ) in
/-- **Taubes's physical section in a flat chart** at scale `h = λ⁻¹ = (2 r)^(-1/2)`, with Kähler
form `ω` and forcing `η`, near the approximate solution `(b, χ)`, applied to the increments
`(b', ζ)`. With `B = b + b'`, `ψ = χ + ζ` and `F = -dB` it has the three rows

* gauge: `λ⁻² d₀,λ²*(b', ζ) = h² d₀,(h²)⁻¹*(b', ζ)`, the gauge-fixing row at `χ` for the coefficient
  metric `|b'|² + λ² |ζ|² / 4` (`flatCoupledDeformationGauge`), multiplied by `λ⁻²`;
* curvature: `λ⁻² (F + ⋆F - (r / 4) ω + q(√r ψ) + η) = h² (F + ⋆F) + q(ψ) / 2 - ω / 8 + h² η`,
  written as the flat curvature side `flatCurvature (h² B) ψ` minus `ω / 8` plus `h² η`;
* Dirac: `(λ √r)⁻¹ D_B (√r ψ) = h D_B ψ`.

Its zeros, for `h² r = 1 / 2`, are the solutions in the gauge slice through `(b, χ)` of the
large-parameter equations `D_B ψ = 0`, `F + ⋆F = (r / 4) ω - q(√r ψ) - η`
(`flatPhysicalSection_eq_zero_iff`). -/
def flatPhysicalSection (h : ℝ) (ω η : ⋀[ℝ]^2 V) (b : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (χ : V → positiveHalfSpinors o ρ) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ζ : V → positiveHalfSpinors o ρ) (y : V) : ℝ × ⋀[ℝ]^2 V × W :=
  (h ^ 2 * flatCoupledDeformationGauge e (h ^ 2)⁻¹ b' χ ζ y,
    flatCurvature o ρ hkl (h ^ 2 • (b + b')) (χ + ζ) y - (8⁻¹ : ℝ) • ω + h ^ 2 • η,
    (h : ℂ) • flatDirac ρ (b + b') (fun y' ↦ ((χ + ζ) y' : W)) y)

variable {ω η : ⋀[ℝ]^2 V} {b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {χ ζ : V → positiveHalfSpinors o ρ}

theorem flatPhysicalSection_def :
    flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y =
      (h ^ 2 * flatCoupledDeformationGauge e (h ^ 2)⁻¹ b' χ ζ y,
        flatCurvature o ρ hkl (h ^ 2 • (b + b')) (χ + ζ) y - (8⁻¹ : ℝ) • ω + h ^ 2 • η,
        (h : ℂ) • flatDirac ρ (b + b') (fun y' ↦ ((χ + ζ) y' : W)) y) :=
  (rfl)

/-- **The gauge row of the physical section** is the gauge row of the flat normal model applied
to `(h² b', ζ)`: `λ⁻² d₀,λ²*(b', ζ) = h² div b' + Re⟪i χ, ζ⟫ / 4`. -/
theorem fst_flatPhysicalSection (hh : h ≠ 0) :
    (flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y).1 =
      flatDeformationGauge e (h ^ 2 • b') χ ζ y := by
  rw [flatPhysicalSection_def, ← flatCoupledDeformationGauge_smul,
    ← flatCoupledDeformationGauge_one, flatCoupledDeformationGauge_eq_flatDeformationGauge_smul,
    flatCoupledDeformationGauge_eq_flatDeformationGauge_smul, one_smul,
    inv_smul_smul₀ (pow_ne_zero 2 hh)]

/-- The curvature row of the physical section is `h² (F + ⋆F) + q(ψ) / 2 - ω / 8 + h² η`, with
`F = -d(b + b')` and `ψ = χ + ζ`. -/
theorem snd_fst_flatPhysicalSection :
    (flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y).2.1 =
      h ^ 2 • ((alternatingFormEquiv V 2).symm (-extDeriv (b + b') y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b + b') y))) +
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl ((χ + ζ) y) : ⋀[ℝ]^2 V) - (8⁻¹ : ℝ) • ω +
        h ^ 2 • η := by
  rw [flatPhysicalSection_def, flatCurvature_def, extDeriv_smul, ← smul_neg, map_smul, map_smul,
    smul_add]

/-- The Dirac row of the physical section is `h D_B ψ`, with `B = b + b'` and `ψ = χ + ζ`. -/
theorem snd_snd_flatPhysicalSection :
    (flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y).2.2 =
      (h : ℂ) • flatDirac ρ (b + b') (fun y' ↦ ((χ + ζ) y' : W)) y :=
  (rfl)

/-- **The physical section at the unit scale** has the rows of the flat limiting equations: the
gauge row of the flat normal model, the flat curvature side minus `ω / 8` plus the forcing, and the
flat Dirac operator. -/
theorem flatPhysicalSection_one :
    flatPhysicalSection o ρ e hkl 1 ω η b χ b' ζ y =
      (flatDeformationGauge e b' χ ζ y,
        flatCurvature o ρ hkl (b + b') (χ + ζ) y - (8⁻¹ : ℝ) • ω + η,
        flatDirac ρ (b + b') (fun y' ↦ ((χ + ζ) y' : W)) y) := by
  rw [flatPhysicalSection_def]
  simp

/-- **The zeros of the physical section.** If `h² r = 1 / 2`, the physical section at scale `h`
vanishes at `y` exactly when the increment `(b', ζ)` lies in the gauge slice through `(b, χ)`,
`d₀,2r*(b', ζ) = 0` for the coefficient metric `|b'|² + 2 r |ζ|² / 4`, and the fields
`(B, ψ) = (b + b', χ + ζ)` solve the large-parameter Seiberg–Witten equations
`F + ⋆F = (r / 4) ω - q(√r ψ) - η`, `F = -dB`, and `D_B ψ = 0` at `y`. -/
theorem flatPhysicalSection_eq_zero_iff {r : ℝ} (hr : h ^ 2 * r = 1 / 2) :
    flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y = 0 ↔
      flatCoupledDeformationGauge e (2 * r) b' χ ζ y = 0 ∧
        (alternatingFormEquiv V 2).symm (-extDeriv (b + b') y) +
            o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b + b') y)) =
          (r / 4) • ω - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (χ + ζ) y) : ⋀[ℝ]^2 V) -
            η ∧
        flatDirac ρ (b + b') (fun y' ↦ ((χ + ζ) y' : W)) y = 0 := by
  have hh : h ≠ 0 := by
    rintro rfl
    norm_num at hr
  have hc : (h ^ 2)⁻¹ = 2 * r := by
    field_simp
    linear_combination -2 * hr
  have hcurv : (flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y).2.1 =
      h ^ 2 • (alternatingFormEquiv V 2).symm (-extDeriv (b + b') y) +
          o.hodgeStar hkl (h ^ 2 • (alternatingFormEquiv V 2).symm (-extDeriv (b + b') y)) -
        ((8⁻¹ : ℝ) • ω - (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl ((χ + ζ) y) : ⋀[ℝ]^2 V) -
          h ^ 2 • η) := by
    rw [snd_fst_flatPhysicalSection, map_smul]
    module
  have h₁ : (flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y).1 = 0 ↔
      flatCoupledDeformationGauge e (2 * r) b' χ ζ y = 0 := by
    rw [flatPhysicalSection_def, hc, mul_eq_zero, or_iff_right (pow_ne_zero 2 hh)]
  have h₂ : (flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y).2.2 = 0 ↔
      flatDirac ρ (b + b') (fun y' ↦ ((χ + ζ) y' : W)) y = 0 := by
    rw [snd_snd_flatPhysicalSection, smul_eq_zero, or_iff_right (ofReal_ne_zero.mpr hh)]
  have h₃ : (flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y).2.1 = 0 ↔
      (alternatingFormEquiv V 2).symm (-extDeriv (b + b') y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (b + b') y)) =
        (r / 4) • ω - (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (χ + ζ) y) : ⋀[ℝ]^2 V) - η := by
    rw [hcurv, sub_eq_zero, smul_add_hodgeStar_smul_eq_iff hkl hr]
  rw [Prod.ext_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, Prod.snd_zero, h₁,
    h₂, h₃]

/-- **The dilation of the physical section to the unit scale.** For `h ≠ 0`, blowing the reference
fields `(b, χ)` and the increments `(b', ζ)` up by `h` about `x₀`, that is pulling them back along
`z ↦ x₀ + h • z`, which turns a connection form `b` into `z ↦ h • b (x₀ + h • z)`, turns the
physical section at scale `h` with forcing `η` at `x₀ + h • y` into the physical section at the unit
scale with forcing `h² η` at `y`. Its rows there are those of the flat limiting equations
(`flatPhysicalSection_one`). -/
theorem flatPhysicalSection_comp_add_smul (hh : h ≠ 0) (x₀ : V) :
    flatPhysicalSection o ρ e hkl h ω η b χ b' ζ (x₀ + h • y) =
      flatPhysicalSection o ρ e hkl 1 ω (h ^ 2 • η) (fun z ↦ h • b (x₀ + h • z))
        (fun z ↦ χ (x₀ + h • z)) (fun z ↦ h • b' (x₀ + h • z)) (fun z ↦ ζ (x₀ + h • z)) y := by
  have hB : ((fun z ↦ h • b (x₀ + h • z)) + fun z ↦ h • b' (x₀ + h • z)) =
      fun z ↦ h • (b + b') (x₀ + h • z) := by
    ext1 z
    simp [smul_add]
  have hψ : ((fun z ↦ χ (x₀ + h • z)) + fun z ↦ ζ (x₀ + h • z)) =
      fun z ↦ (χ + ζ) (x₀ + h • z) :=
    rfl
  have hg := flatCoupledDeformationGauge_comp_add_smul (e := e) x₀ h (h ^ 2)⁻¹ b' χ ζ y
  rw [mul_inv_cancel₀ (pow_ne_zero 2 hh), flatCoupledDeformationGauge_one] at hg
  rw [flatPhysicalSection_one, hB, hψ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [flatPhysicalSection_def]
    exact hg.symm
  · rw [snd_fst_flatPhysicalSection, flatCurvature_comp_add_smul]
  · have hd := flatDirac_comp_add_smul ρ x₀ h (b + b') (fun w ↦ ((χ + ζ) w : W)) y
    rw [snd_snd_flatPhysicalSection, Complex.coe_smul, ← hd]

/-- **The exact expansion of the physical section.** For `h ≠ 0`, connection forms `b` and `b'`
differentiable at `y` and spinor fields `χ` and `ζ` differentiable at `y`, the physical section at
scale `h` near `(b, χ)` applied to the increments `(b', ζ)` is its value at `(0, 0)`, plus the rows
of the flat normal model at `(h² b', ζ)`, the Dirac row multiplied by `h`, plus the quadratic
remainders `q(ζ) / 2` and `h i c(b') ζ`:

`S(b', ζ) = S(0, 0) + (d₀*(h² b', ζ), F'_χ(h² b', ζ), h D'_{(b, χ)}(b', ζ))`
`  + (0, q(ζ) / 2, h i c(b') ζ)`.

The value `S(0, 0)` has vanishing gauge row and is the error of the approximate solution. -/
theorem flatPhysicalSection_eq_add (hh : h ≠ 0) (hb : DifferentiableAt ℝ b y)
    (hb' : DifferentiableAt ℝ b' y) (hχ : DifferentiableAt ℝ (fun y' ↦ (χ y' : W)) y)
    (hζ : DifferentiableAt ℝ (fun y' ↦ (ζ y' : W)) y) :
    flatPhysicalSection o ρ e hkl h ω η b χ b' ζ y =
      flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y +
        (flatDeformationGauge e (h ^ 2 • b') χ ζ y,
          flatDeformationCurvature o ρ hkl (h ^ 2 • b') χ ζ y,
          (h : ℂ) • flatDeformationDirac e b b' χ ζ y) +
        (0, (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ y) : ⋀[ℝ]^2 V),
          (h : ℂ) • flatDirac ρ b' (fun _ ↦ (ζ y : W)) y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [fst_flatPhysicalSection hkl hh, flatDeformationGauge_def]
  · simp only [Prod.snd_add, Prod.fst_add, flatPhysicalSection_def, add_zero, smul_add,
      flatCurvature_add hkl (hb.const_smul (h ^ 2)) (hb'.const_smul (h ^ 2))]
    abel
  · simp only [Prod.snd_add, snd_snd_flatPhysicalSection, add_zero,
      flatDirac_add_eq_add_flatDeformationDirac_add e hχ hζ, smul_add]

/-- **The physical section along a line of increments.** Under the hypotheses of
`flatPhysicalSection_eq_add`, the section at `(t b', t ζ)` is a quadratic polynomial in `t`: its
value at `(0, 0)`, plus `t` times its linear part, plus `t²` times its quadratic part. -/
theorem flatPhysicalSection_smul (hh : h ≠ 0) (hb : DifferentiableAt ℝ b y)
    (hb' : DifferentiableAt ℝ b' y) (hχ : DifferentiableAt ℝ (fun y' ↦ (χ y' : W)) y)
    (hζ : DifferentiableAt ℝ (fun y' ↦ (ζ y' : W)) y) (t : ℝ) :
    flatPhysicalSection o ρ e hkl h ω η b χ (t • b') (t • ζ) y =
      flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y +
        t • (flatDeformationGauge e (h ^ 2 • b') χ ζ y,
          flatDeformationCurvature o ρ hkl (h ^ 2 • b') χ ζ y,
          (h : ℂ) • flatDeformationDirac e b b' χ ζ y) +
        t ^ 2 • ((0 : ℝ), (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ y) : ⋀[ℝ]^2 V),
          (h : ℂ) • flatDirac ρ b' (fun _ ↦ (ζ y : W)) y) := by
  have hcoe : (fun y' ↦ ((t • ζ) y' : W)) = (t : ℂ) • fun y' ↦ (ζ y' : W) :=
    funext fun _ ↦ (Complex.coe_smul t _).symm
  have htζ : DifferentiableAt ℝ (fun y' ↦ ((t • ζ) y' : W)) y := by
    rw [hcoe]
    exact hζ.const_smul _
  have hconst : (fun _ : V ↦ ((t • ζ) y : W)) = (t : ℂ) • fun _ ↦ (ζ y : W) :=
    funext fun _ ↦ (Complex.coe_smul t _).symm
  have hq : quadraticTwoForm o ρ hkl ((t • ζ) y) = t ^ 2 • quadraticTwoForm o ρ hkl (ζ y) := by
    rw [Pi.smul_apply, ← Complex.coe_smul, quadraticTwoForm_smul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hg : flatDeformationGauge e (h ^ 2 • t • b') χ (t • ζ) y =
      t * flatDeformationGauge e (h ^ 2 • b') χ ζ y := by
    rw [smul_comm, ← flatCoupledDeformationGauge_one, flatCoupledDeformationGauge_smul]
  rw [flatPhysicalSection_eq_add hkl hh hb (hb'.const_smul t) hχ htζ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [hg]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_comm (h ^ 2) t,
      flatDeformationCurvature_smul, hq, Submodule.coe_smul, smul_comm (2⁻¹ : ℝ) (t ^ 2)]
  · have hD : flatDirac ρ (t • b') (fun _ ↦ ((t • ζ) y : W)) y =
        (t : ℂ) ^ 2 • flatDirac ρ b' (fun _ ↦ (ζ y : W)) y := by
      rw [hconst, flatDirac_smul, flatDirac_smul_connection_const, ← Complex.coe_smul, smul_smul,
        ← sq]
    have hD' : flatDeformationDirac e b (t • b') χ (t • ζ) y =
        (t : ℂ) • flatDeformationDirac e b b' χ ζ y := by
      rw [flatDeformationDirac_smul, Complex.coe_smul]
    simp only [Prod.snd_add, Prod.smul_snd]
    rw [hD, hD']
    simp only [← Complex.coe_smul, smul_smul]
    push_cast
    ring_nf

/-- **The linear part of the physical section is its first variation**: under the hypotheses of
`flatPhysicalSection_eq_add`, the derivative of `t ↦ S(t b', t ζ)` at `t = 0` is the linear part
`(d₀*(h² b', ζ), F'_χ(h² b', ζ), h D'_{(b, χ)}(b', ζ))`, the rows of the flat normal model at
`(h² b', ζ)` with the Dirac row multiplied by `h`. -/
theorem hasDerivAt_flatPhysicalSection_smul (hh : h ≠ 0) (hb : DifferentiableAt ℝ b y)
    (hb' : DifferentiableAt ℝ b' y) (hχ : DifferentiableAt ℝ (fun y' ↦ (χ y' : W)) y)
    (hζ : DifferentiableAt ℝ (fun y' ↦ (ζ y' : W)) y) :
    HasDerivAt (fun t : ℝ ↦ flatPhysicalSection o ρ e hkl h ω η b χ (t • b') (t • ζ) y)
      (flatDeformationGauge e (h ^ 2 • b') χ ζ y,
        flatDeformationCurvature o ρ hkl (h ^ 2 • b') χ ζ y,
        (h : ℂ) • flatDeformationDirac e b b' χ ζ y) 0 := by
  simp_rw [flatPhysicalSection_smul hkl hh hb hb' hχ hζ]
  exact hasDerivAt_add_smul_add_sq_smul _ _ _

end Section

end TauCeti.SeibergWitten
