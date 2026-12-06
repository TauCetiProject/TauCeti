/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Expansion
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Gauge
import TauCeti.Analysis.Calculus.Deriv.Mul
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

`S(b', ζ) = (λ⁻² d₀,λ²*(b', ζ), λ⁻² (F + ⋆F - (r / 4) ω + q(√r ψ) + η), (λ √r)⁻¹ D_B (√r ψ))`,

where `B = b + b'` and `ψ = χ + ζ` are the new fields, `F = -dB`, `q` is the quadratic two-form
(`TauCeti.SeibergWitten.quadraticTwoForm`), `η` is the forcing, and `D_B` is the flat Dirac
operator (`TauCeti.SeibergWitten.flatDirac`). It vanishes at a point exactly when the gauge row
`d₀,λ²*(b', ζ)` vanishes there and the large-parameter equations `D_B ψ = 0`,
`F + ⋆F = (r / 4) ω - q(√r ψ) - η` hold there.

**The gauge-fixing row.** The gauge row `d₀,λ²*` (Taubes writes `d₀,r*`; here, as in
`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Gauge`, the subscript is the coupling `λ² = 2 r`)
is the formal `L²` adjoint of the charge-one infinitesimal gauge action `d₀ f = (-df, i f χ)` for
the coefficient metric `|b'|² + λ² |ζ|² / 4`, in which the spinor carries the weight `λ²` of the
rescaled Hilbert norms (`TauCeti.Analysis.PDE.SeibergWitten.RescaledNorm`). It is the gauge-fixing
row at coupling `c = λ²`, `TauCeti.SeibergWitten.flatCoupledDeformationGauge` of
`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Gauge`. The gauge row of the section is
`λ⁻² d₀,λ²*`; at `t = h` the dilation `flatCoupledDeformationGauge_comp_add_smul` turns it into the
row at coupling one.

**The section.** `TauCeti.SeibergWitten.flatPhysicalSection h ω η b χ b' ζ` is the section above,
with `h` in place of `r`: its curvature row is `h² (F + ⋆F) + q(ψ) / 2 - ω / 8 + h² η`, the flat
curvature side `TauCeti.SeibergWitten.flatCurvature` of `(h² B, ψ)` minus `ω / 8` plus `h² η`, and
its Dirac row is `h D_B ψ`. Its gauge row is the normal-model row of `(h² b', ζ)`
(`fst_flatPhysicalSection`). It has the following properties.

* **Zeros.** If `h² r = 1 / 2`, the section vanishes at a point exactly when the gauge row
  `d₀,2r*(b', ζ)` vanishes there and `(B, ψ)` solves the large-parameter equations there
  (`flatPhysicalSection_eq_zero_iff`).
* **Dilation to the unit scale.** Blown up by `h` about `x₀`, that is pulled back along
  `z ↦ x₀ + h • z`, the four fields give the unit-scale section with forcing `h² η`
  (`flatPhysicalSection_comp_add_smul`), whose rows are the normal-model gauge row, the flat
  curvature side and the flat Dirac operator of the flat limiting equations
  (`flatPhysicalSection_one`). This identifies the rows of the physical section with those of the
  flat limiting equations of `TauCeti.Analysis.PDE.SeibergWitten.Rescaling`, with no remaining
  factor of `λ` in any row.
* **Exact expansion.** At every scale the section is its value at `(0, 0)`, plus its linear part,
  the gauge and curvature rows of the normal model at `(h² b', ζ)` and `h` times the Dirac row
  `D'_{(b, χ)}(b', ζ)` of the normal model at `(b', ζ)`, plus the quadratic remainders `q(ζ) / 2`
  and `h i c(b') ζ` (`flatPhysicalSection_eq_add`). The value at `(0, 0)` is the error of the
  approximate solution, with vanishing gauge row (`flatPhysicalSection_zero_zero`). Along a line
  of increments `t ↦ (t b', t ζ)` the section is a quadratic polynomial in `t`
  (`flatPhysicalSection_smul`), so its derivative at `(0, 0)` is the linear part
  (`hasDerivAt_flatPhysicalSection_smul`).
* **The derivative at every increment.** The section is exactly quadratic in the increments, so
  it has the same expansion about every increment `(b₀, ζ₀)`, with the quadratic remainders
  unchanged and the linear part replaced by its derivative there
  (`TauCeti.SeibergWitten.flatPhysicalSectionDeriv`, `flatPhysicalSection_add`,
  `flatPhysicalSection_add_smul`, `hasDerivAt_flatPhysicalSection_add_smul`). The derivative is
  made of the rows of the normal model at the moved pair `(b + b₀, χ + ζ₀)`, except the gauge row,
  which keeps the reference spinor `χ`: the section holds its reference gauge operator fixed in
  all increments. It is linear in the direction (`flatPhysicalSectionDeriv_smul`,
  `flatPhysicalSectionDeriv_add`), and moving the increment by `(δb, δζ)` changes it only through
  the quadratic terms of the equations, by `(0, q'(δζ, w) / 2, i c(h δb) w + i c(h v) δζ)` in the
  direction `(v, w)` (`flatPhysicalSectionDeriv_add_sub`).

## Main definitions

* `TauCeti.SeibergWitten.flatPhysicalSection`: Taubes's physical section at scale `h`.
* `TauCeti.SeibergWitten.flatPhysicalSectionDeriv`: its derivative at an increment.

## Main results

* `TauCeti.SeibergWitten.flatPhysicalSection_eq_zero_iff`: the zeros of the section.
* `TauCeti.SeibergWitten.flatPhysicalSection_comp_add_smul`: the dilation of the section to the
  unit scale.
* `TauCeti.SeibergWitten.flatPhysicalSection_eq_add`: its exact expansion.
* `TauCeti.SeibergWitten.hasDerivAt_flatPhysicalSection_smul`: its linear part is its first
  variation.
* `TauCeti.SeibergWitten.flatPhysicalSection_add`,
  `TauCeti.SeibergWitten.hasDerivAt_flatPhysicalSection_add_smul`: its exact expansion about
  every increment, whose linear part is the first variation there.
* `TauCeti.SeibergWitten.flatPhysicalSectionDeriv_add_sub`: the change of the derivative between
  two increments.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {f : V → ℝ} {h : ℝ} {y : V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)]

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

For `h² r = 1 / 2`, it vanishes at a point exactly when the gauge row `d₀,2r*(b', ζ)` vanishes
there and the large-parameter equations `D_B ψ = 0`, `F + ⋆F = (r / 4) ω - q(√r ψ) - η` hold there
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
  -- `h² d₀,h⁻²*(b', ζ) = d₀,h⁻²*(h² b', h² ζ) = d₀*(h² b', h⁻² h² ζ) = d₀*(h² b', ζ)`.
  rw [flatPhysicalSection_def, ← flatCoupledDeformationGauge_smul,
    flatCoupledDeformationGauge_eq_flatDeformationGauge_smul, inv_smul_smul₀ (pow_ne_zero 2 hh)]

/-- **The physical section at `(0, 0)`**, the error of the approximate solution `(b, χ)`: its
gauge row vanishes, its curvature row is `flatCurvature (h² b) χ - ω / 8 + h² η` and its Dirac row
is `h D_b χ`. -/
theorem flatPhysicalSection_zero_zero :
    flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y =
      (0, flatCurvature o ρ hkl (h ^ 2 • b) χ y - (8⁻¹ : ℝ) • ω + h ^ 2 • η,
        (h : ℂ) • flatDirac ρ b (fun y' ↦ (χ y' : W)) y) := by
  rw [flatPhysicalSection_def, flatCoupledDeformationGauge_zero, mul_zero, add_zero, add_zero]

/-- The gauge row of the physical section vanishes at `(0, 0)`. -/
@[simp]
theorem fst_flatPhysicalSection_zero_zero :
    (flatPhysicalSection o ρ e hkl h ω η b χ 0 0 y).1 = 0 := by
  rw [flatPhysicalSection_zero_zero]

/-- The curvature row of the physical section is `h² (F + ⋆F) + q(ψ) / 2 - ω / 8 + h² η`, with
`F = -d(b + b')` and `ψ = χ + ζ`. -/
theorem fst_snd_flatPhysicalSection :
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
vanishes at `y` exactly when the gauge row of the increment `(b', ζ)` at `χ` vanishes at `y`,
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
    rw [fst_snd_flatPhysicalSection, map_smul]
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
`z ↦ x₀ + h • z`, which turns a connection form `b` into `z ↦ h • b (x₀ + h • z)`, the physical
section at the unit scale with forcing `h² η` of the pulled-back fields at `y` is the physical
section at scale `h` with forcing `η` at `x₀ + h • y`. The rows on the left are those of the flat
limiting equations (`flatPhysicalSection_one`). -/
theorem flatPhysicalSection_comp_add_smul (hh : h ≠ 0) (x₀ : V) :
    flatPhysicalSection o ρ e hkl 1 ω (h ^ 2 • η) (fun z ↦ h • b (x₀ + h • z))
        (fun z ↦ χ (x₀ + h • z)) (fun z ↦ h • b' (x₀ + h • z)) (fun z ↦ ζ (x₀ + h • z)) y =
      flatPhysicalSection o ρ e hkl h ω η b χ b' ζ (x₀ + h • y) := by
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
    exact hg
  · rw [fst_snd_flatPhysicalSection, flatCurvature_comp_add_smul]
  · have hd := flatDirac_comp_add_smul ρ x₀ h (b + b') (fun w ↦ ((χ + ζ) w : W)) y
    rw [snd_snd_flatPhysicalSection, Complex.coe_smul, ← hd]

/-! ### The derivative of the physical section -/

variable (e o ρ) in
/-- **The derivative of the physical section** at scale `h` near `(b, χ)`, at the increment
`(b₀, ζ₀)`, in the direction `(v, w)`. Its rows are those of the flat normal model at the moved pair
`(b + b₀, χ + ζ₀)`, except the gauge row, which keeps the reference spinor `χ`:

* gauge: `d₀*(h² v, w) = h² div v + Re⟪i χ, w⟫ / 4`, the gauge row at `χ`;
* curvature: `F'_(χ + ζ₀)(h² v, w) = h² (F' + ⋆F') + q'(χ + ζ₀, w) / 2`, with `F' = -dv`;
* Dirac: `h D'_{(b + b₀, χ + ζ₀)}(v, w) = h (D_(b + b₀) w + i c(v) (χ + ζ₀))`.

The section holds its reference gauge operator fixed, so its gauge row is linear in the increment
and contributes the same row at every increment. Along a line of increments through `(b₀, ζ₀)` the
section is a quadratic polynomial whose linear coefficient is this derivative
(`flatPhysicalSection_add_smul`, `hasDerivAt_flatPhysicalSection_add_smul`). At `(0, 0)` it is
the linear part of the section (`flatPhysicalSectionDeriv_zero_zero`). -/
def flatPhysicalSectionDeriv (h : ℝ) (b : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (χ : V → positiveHalfSpinors o ρ) (b₀ : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ζ₀ : V → positiveHalfSpinors o ρ) (v : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (w : V → positiveHalfSpinors o ρ) (y : V) : ℝ × ⋀[ℝ]^2 V × W :=
  (flatDeformationGauge e (h ^ 2 • v) χ w y,
    flatDeformationCurvature o ρ hkl (h ^ 2 • v) (χ + ζ₀) w y,
    (h : ℂ) • flatDeformationDirac e (b + b₀) v (χ + ζ₀) w y)

variable {b₀ v : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ζ₀ w : V → positiveHalfSpinors o ρ}

theorem flatPhysicalSectionDeriv_def :
    flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y =
      (flatDeformationGauge e (h ^ 2 • v) χ w y,
        flatDeformationCurvature o ρ hkl (h ^ 2 • v) (χ + ζ₀) w y,
        (h : ℂ) • flatDeformationDirac e (b + b₀) v (χ + ζ₀) w y) :=
  (rfl)

/-- **The derivative of the physical section at `(0, 0)`** is its linear part: the gauge and
curvature rows of the flat normal model at `(h² v, w)` and `h` times its Dirac row
`D'_{(b, χ)}(v, w)`. -/
@[simp]
theorem flatPhysicalSectionDeriv_zero_zero :
    flatPhysicalSectionDeriv o ρ e hkl h b χ 0 0 v w y =
      (flatDeformationGauge e (h ^ 2 • v) χ w y,
        flatDeformationCurvature o ρ hkl (h ^ 2 • v) χ w y,
        (h : ℂ) • flatDeformationDirac e b v χ w y) := by
  rw [flatPhysicalSectionDeriv_def, add_zero, add_zero]

/-- The derivative of the physical section is linear in the direction: scaling the direction
`(v, w)` by `t` scales the derivative by `t`. -/
theorem flatPhysicalSectionDeriv_smul (t : ℝ) :
    flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ (t • v) (t • w) y =
      t • flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y := by
  have hg : flatDeformationGauge e (h ^ 2 • t • v) χ (t • w) y =
      t * flatDeformationGauge e (h ^ 2 • v) χ w y := by
    rw [smul_comm, ← flatCoupledDeformationGauge_one, flatCoupledDeformationGauge_smul]
  rw [flatPhysicalSectionDeriv_def, flatPhysicalSectionDeriv_def, hg, smul_comm (h ^ 2) t v,
    flatDeformationCurvature_smul, flatDeformationDirac_smul, smul_comm (h : ℂ) t, Prod.smul_mk,
    Prod.smul_mk, smul_eq_mul]

/-- The derivative of the physical section is additive in the direction, for directions
differentiable at the point. -/
theorem flatPhysicalSectionDeriv_add {v₁ v₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {w₁ w₂ : V → positiveHalfSpinors o ρ} (hv₁ : DifferentiableAt ℝ v₁ y)
    (hv₂ : DifferentiableAt ℝ v₂ y) (hw₁ : DifferentiableAt ℝ (fun y' ↦ (w₁ y' : W)) y)
    (hw₂ : DifferentiableAt ℝ (fun y' ↦ (w₂ y' : W)) y) :
    flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ (v₁ + v₂) (w₁ + w₂) y =
      flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v₁ w₁ y +
        flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v₂ w₂ y := by
  rw [flatPhysicalSectionDeriv_def, flatPhysicalSectionDeriv_def, flatPhysicalSectionDeriv_def,
    smul_add, ← flatCoupledDeformationGauge_one,
    flatCoupledDeformationGauge_add 1 χ (hv₁.const_smul _) (hv₂.const_smul _),
    flatDeformationCurvature_add hkl (hv₁.const_smul _) (hv₂.const_smul _),
    flatDeformationDirac_add hw₁ hw₂, smul_add, flatCoupledDeformationGauge_one, Prod.mk_add_mk,
    Prod.mk_add_mk]

/-- **The physical section along a line of increments.** For `h ≠ 0`, connection forms `b₀`,
`b + b₀` and `v` differentiable at `y` and spinor fields `χ + ζ₀` and `w` differentiable at `y`, the
physical section at scale `h` near `(b, χ)` at the increments `(b₀ + t v, ζ₀ + t w)` is a quadratic
polynomial in `t`: its value at `(b₀, ζ₀)`, plus `t` times its derivative at `(b₀, ζ₀)` in the
direction `(v, w)`, plus `t²` times the quadratic remainders `(0, q(w) / 2, h i c(v) w)`, which do
not depend on `(b₀, ζ₀)`. -/
theorem flatPhysicalSection_add_smul (hh : h ≠ 0) (hb₀ : DifferentiableAt ℝ b₀ y)
    (hbb₀ : DifferentiableAt ℝ (b + b₀) y) (hv : DifferentiableAt ℝ v y)
    (hχζ₀ : DifferentiableAt ℝ (fun y' ↦ ((χ + ζ₀) y' : W)) y)
    (hw : DifferentiableAt ℝ (fun y' ↦ (w y' : W)) y) (t : ℝ) :
    flatPhysicalSection o ρ e hkl h ω η b χ (b₀ + t • v) (ζ₀ + t • w) y =
      flatPhysicalSection o ρ e hkl h ω η b χ b₀ ζ₀ y +
        t • flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y +
        t ^ 2 • ((0 : ℝ), (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (w y) : ⋀[ℝ]^2 V),
          (h : ℂ) • flatDirac ρ v (fun _ ↦ (w y : W)) y) := by
  have hψ : χ + (ζ₀ + t • w) = (χ + ζ₀) + t • w := (add_assoc _ _ _).symm
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · -- The gauge row is linear in the increment.
    have hg : flatDeformationGauge e (h ^ 2 • (b₀ + t • v)) χ (ζ₀ + t • w) y =
        flatDeformationGauge e (h ^ 2 • b₀) χ ζ₀ y +
          t * flatDeformationGauge e (h ^ 2 • v) χ w y := by
      rw [smul_add, smul_comm (h ^ 2) t v, ← flatCoupledDeformationGauge_one,
        flatCoupledDeformationGauge_add 1 χ (hb₀.const_smul _) ((hv.const_smul _).const_smul t),
        flatCoupledDeformationGauge_smul]
    simp only [Prod.fst_add, Prod.smul_fst, fst_flatPhysicalSection hkl hh, hg,
      flatPhysicalSectionDeriv_def, smul_eq_mul, mul_zero, add_zero]
  · have hB : h ^ 2 • (b + (b₀ + t • v)) = h ^ 2 • (b + b₀) + t • (h ^ 2 • v) := by
      rw [← add_assoc, smul_add (h ^ 2) (b + b₀), smul_comm (h ^ 2) t v]
    rw [flatPhysicalSection_def, flatPhysicalSection_def, hB, hψ,
      flatCurvature_add_smul hkl (hbb₀.const_smul _) (hv.const_smul _) t,
      flatPhysicalSectionDeriv_def]
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
    abel
  · have hB : b + (b₀ + t • v) = (b + b₀) + t • v := (add_assoc _ _ _).symm
    simp only [Prod.snd_add, Prod.smul_snd, snd_snd_flatPhysicalSection,
      flatPhysicalSectionDeriv_def]
    rw [hB, hψ, flatDirac_add_smul e hχζ₀ hw t]
    simp only [smul_add, smul_comm (h : ℂ) t, smul_comm (h : ℂ) (t ^ 2)]

/-- **The exact expansion of the physical section at an increment.** Under the hypotheses of
`flatPhysicalSection_add_smul`,

`S(b₀ + v, ζ₀ + w) = S(b₀, ζ₀) + S'_{(b₀, ζ₀)}(v, w) + (0, q(w) / 2, h i c(v) w)`,

where `S'_{(b₀, ζ₀)}` is the derivative of the section at `(b₀, ζ₀)`
(`flatPhysicalSectionDeriv`). -/
theorem flatPhysicalSection_add (hh : h ≠ 0) (hb₀ : DifferentiableAt ℝ b₀ y)
    (hbb₀ : DifferentiableAt ℝ (b + b₀) y) (hv : DifferentiableAt ℝ v y)
    (hχζ₀ : DifferentiableAt ℝ (fun y' ↦ ((χ + ζ₀) y' : W)) y)
    (hw : DifferentiableAt ℝ (fun y' ↦ (w y' : W)) y) :
    flatPhysicalSection o ρ e hkl h ω η b χ (b₀ + v) (ζ₀ + w) y =
      flatPhysicalSection o ρ e hkl h ω η b χ b₀ ζ₀ y +
        flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y +
        ((0 : ℝ), (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (w y) : ⋀[ℝ]^2 V),
          (h : ℂ) • flatDirac ρ v (fun _ ↦ (w y : W)) y) := by
  simpa only [one_smul, one_pow] using flatPhysicalSection_add_smul hkl hh hb₀ hbb₀ hv hχζ₀ hw 1

/-- **The derivative of the physical section is its first variation**: under the hypotheses of
`flatPhysicalSection_add_smul`, the derivative of `t ↦ S(b₀ + t v, ζ₀ + t w)` at `t = 0` is the
derivative `S'_{(b₀, ζ₀)}(v, w)` of the section at `(b₀, ζ₀)` (`flatPhysicalSectionDeriv`). -/
theorem hasDerivAt_flatPhysicalSection_add_smul (hh : h ≠ 0) (hb₀ : DifferentiableAt ℝ b₀ y)
    (hbb₀ : DifferentiableAt ℝ (b + b₀) y) (hv : DifferentiableAt ℝ v y)
    (hχζ₀ : DifferentiableAt ℝ (fun y' ↦ ((χ + ζ₀) y' : W)) y)
    (hw : DifferentiableAt ℝ (fun y' ↦ (w y' : W)) y) :
    HasDerivAt (fun t : ℝ ↦ flatPhysicalSection o ρ e hkl h ω η b χ (b₀ + t • v) (ζ₀ + t • w) y)
      (flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y) 0 := by
  simp_rw [flatPhysicalSection_add_smul hkl hh hb₀ hbb₀ hv hχζ₀ hw]
  exact hasDerivAt_add_smul_add_sq_smul _ _ _

/-- **The exact expansion of the physical section.** For `h ≠ 0`, connection forms `b` and `b'`
differentiable at `y` and spinor fields `χ` and `ζ` differentiable at `y`, the physical section at
scale `h` near `(b, χ)` applied to the increments `(b', ζ)` is its value at `(0, 0)`, plus the gauge
and curvature rows of the flat normal model at `(h² b', ζ)` and `h` times its Dirac row
`D'_{(b, χ)}(b', ζ)` at `(b', ζ)`, plus the quadratic remainders `q(ζ) / 2` and `h i c(b') ζ`:

`S(b', ζ) = S(0, 0) + (d₀*(h² b', ζ), F'_χ(h² b', ζ), h D'_{(b, χ)}(b', ζ))`
`  + (0, q(ζ) / 2, h i c(b') ζ)`.

The value `S(0, 0)` has vanishing gauge row and is the error of the approximate solution
(`flatPhysicalSection_zero_zero`). This is `flatPhysicalSection_add` at the increment `(0, 0)`. -/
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
  simpa only [zero_add, flatPhysicalSectionDeriv_zero_zero] using
    flatPhysicalSection_add (e := e) (ω := ω) (η := η) (b₀ := 0) (ζ₀ := 0) hkl hh
      (differentiableAt_const _) (by simpa using hb) hb' (by simpa using hχ) hζ

/-- **The physical section along a line of increments.** Under the hypotheses of
`flatPhysicalSection_eq_add`, the section at `(t b', t ζ)` is a quadratic polynomial in `t`: its
value at `(0, 0)`, plus `t` times its linear part, plus `t²` times its quadratic part. This is
`flatPhysicalSection_add_smul` at the increment `(0, 0)`. -/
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
  simpa only [zero_add, flatPhysicalSectionDeriv_zero_zero] using
    flatPhysicalSection_add_smul (e := e) (ω := ω) (η := η) (b₀ := 0) (ζ₀ := 0) hkl hh
      (differentiableAt_const _) (by simpa using hb) hb' (by simpa using hχ) hζ t

/-- **The linear part of the physical section is its first variation**: under the hypotheses of
`flatPhysicalSection_eq_add`, the derivative of `t ↦ S(t b', t ζ)` at `t = 0` is the linear part
`(d₀*(h² b', ζ), F'_χ(h² b', ζ), h D'_{(b, χ)}(b', ζ))`: the gauge and curvature rows of the flat
normal model at `(h² b', ζ)` and `h` times its Dirac row at `(b', ζ)`. -/
theorem hasDerivAt_flatPhysicalSection_smul (hh : h ≠ 0) (hb : DifferentiableAt ℝ b y)
    (hb' : DifferentiableAt ℝ b' y) (hχ : DifferentiableAt ℝ (fun y' ↦ (χ y' : W)) y)
    (hζ : DifferentiableAt ℝ (fun y' ↦ (ζ y' : W)) y) :
    HasDerivAt (fun t : ℝ ↦ flatPhysicalSection o ρ e hkl h ω η b χ (t • b') (t • ζ) y)
      (flatDeformationGauge e (h ^ 2 • b') χ ζ y,
        flatDeformationCurvature o ρ hkl (h ^ 2 • b') χ ζ y,
        (h : ℂ) • flatDeformationDirac e b b' χ ζ y) 0 := by
  simpa only [zero_add, flatPhysicalSectionDeriv_zero_zero] using
    hasDerivAt_flatPhysicalSection_add_smul (e := e) (ω := ω) (η := η) (b₀ := 0) (ζ₀ := 0) hkl hh
      (differentiableAt_const _) (by simpa using hb) hb' (by simpa using hχ) hζ

/-- **The derivative of the physical section at two increments.** Moving the increment from
`(b₀, ζ₀)` to `(b₀ + δb, ζ₀ + δζ)` changes the derivative in the direction `(v, w)` only through the
quadratic terms of the equations: the gauge row does not change, the curvature row changes by
`q'(δζ, w) / 2` and the Dirac row by `i c(h δb) w + i c(h v) δζ`. No differentiability is
needed. -/
theorem flatPhysicalSectionDeriv_add_sub (δb : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (δζ : V → positiveHalfSpinors o ρ) :
    flatPhysicalSectionDeriv o ρ e hkl h b χ (b₀ + δb) (ζ₀ + δζ) v w y -
        flatPhysicalSectionDeriv o ρ e hkl h b χ b₀ ζ₀ v w y =
      ((0 : ℝ), (2⁻¹ : ℝ) • quadraticTwoFormPolarL o ρ hkl (δζ y) (w y),
        cliffordMulL o ρ ((h • δb) y) (w y) + cliffordMulL o ρ ((h • v) y) (δζ y)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [flatPhysicalSectionDeriv_def]
  · have hq : quadraticTwoFormPolar o ρ hkl ((χ + (ζ₀ + δζ)) y) (w y) =
        quadraticTwoFormPolar o ρ hkl ((χ + ζ₀) y) (w y) +
          quadraticTwoFormPolar o ρ hkl (δζ y) (w y) := by
      rw [← add_assoc, Pi.add_apply (χ + ζ₀), map_add, add_apply]
    simp only [flatPhysicalSectionDeriv_def, Prod.snd_sub, Prod.fst_sub,
      flatDeformationCurvature_def, hq, Submodule.coe_add, smul_add, quadraticTwoFormPolarL_apply]
    abel
  · -- `D'_{(B, ψ)}(v, w) = D_B w + i c(v) ψ`, and `D_(B + δb) w = D_B w + i c(δb) w`.
    have hD : flatDirac ρ (b + (b₀ + δb)) (fun y' ↦ (w y' : W)) y =
        flatDirac ρ (b + b₀) (fun y' ↦ (w y' : W)) y + cliffordMulL o ρ (δb y) (w y) := by
      rw [← add_assoc, flatDirac_add_connection, flatDirac_const_eq_cliffordMulL]
    have hc : cliffordMulL o ρ (v y) ((χ + (ζ₀ + δζ)) y) =
        cliffordMulL o ρ (v y) ((χ + ζ₀) y) + cliffordMulL o ρ (v y) (δζ y) := by
      rw [← add_assoc, Pi.add_apply (χ + ζ₀), map_add]
    simp only [flatPhysicalSectionDeriv_def, Prod.snd_sub,
      flatDeformationDirac_eq_flatDirac_add_flatDirac ρ, flatDirac_const_eq_cliffordMulL, hD, hc,
      Pi.smul_apply, map_smul, smul_apply, ← Complex.coe_smul, ← smul_sub,
      ← smul_add]
    congr 1
    abel

end Section

end TauCeti.SeibergWitten
