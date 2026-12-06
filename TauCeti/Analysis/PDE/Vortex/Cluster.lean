/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Existence
public import TauCeti.Analysis.PDE.Vortex.Flux.Basic
public import TauCeti.Analysis.PDE.Vortex.ModulusBound
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Plane vortices with split divisors

In the coordinates of `TauCeti.Vortex.equation`, a field `x = (b₁, b₂, p, q)` has connection
`a = i (b₁ ds + b₂ dt)` and section `α = 2 (p + i q)` (`TauCeti.Vortex.sectionValue`). This file
compares a plane vortex whose zero divisor splits as `D₁ + D₂` with the vortices of the two
clusters `D₁` and `D₂`.

**The product field.** The tensor product of two fields `x` and `y` is the field
`TauCeti.Vortex.mulField x y` with connection `a_x + a_y` and section `α_x α_y`. It satisfies the
holomorphicity rows `∂bar_a α = 0` whenever `x` and `y` do, and its zero divisor is the sum of
theirs (`TauCeti.Vortex.isZeroMultiplicity_sectionValue_mulField`). So if `x`, `y₁`, `y₂` are
vortices with divisors `D₁ + D₂`, `D₁`, `D₂`, the sections are related by `α_x = h α_{y₁} α_{y₂}`
for a nowhere-vanishing factor `h`, as regular as the fields
(`TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add`); for `C²` fields `h` is `C²`.

**The pointwise comparison.** Write `s = |α|²`. Off the zeros, the scalar equations
`Δ log s = (s - 1) / 4` of the three vortices give, for `w = log |h|²`,

`4 Δ w = s_x - s₁ - s₂ + 1 = |h|² s₁ s₂ - s₁ - s₂ + 1`,

and by continuity this holds everywhere. Where `w > 0`, that is `|h| > 1`, the right side is at
least `s₁ s₂ - s₁ - s₂ + 1 = (1 - s₁) (1 - s₂) ≥ 0`, because `s₁, s₂ ≤ 1`. Since `w → 0` at
infinity, the weak maximum principle gives `w ≤ 0`, that is

`|α_x| ≤ |α_{y₁}| |α_{y₂}|`

(`TauCeti.Vortex.norm_sectionValue_le_mul_of_add`). In particular adding zeros decreases the
modulus of a vortex: a vortex with divisor `D₁ + D₂` satisfies `|α_x| ≤ |α_{y₁}|` for every
vortex `y₁` with divisor `D₁` (`TauCeti.Vortex.norm_sectionValue_le_of_add`).

**The overlap identity.** The flux identity `∫ (1 - s) = 16 π deg D`
(`TauCeti.Vortex.integral_one_sub_normSq_eq_mul_card`) is additive in the divisor, so
`∫ (s₁ s₂ - s_x) = ∫ (1 - s₁) (1 - s₂)`. With the pointwise comparison this is an identity for
the `L¹` distance between `s_x` and the product `s₁ s₂`:

`∫ |s_x - s₁ s₂| = ∫ (1 - s₁) (1 - s₂)`

(`TauCeti.Vortex.integral_abs_sq_norm_sectionValue_sub_mul_eq`). The right side is the overlap of
the two defects `1 - s₁` and `1 - s₂`, each concentrated near its own cluster and decaying
exponentially away from it (`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp`). When the
clusters are far apart the overlap is small, and `|α_x|²` is close in `L¹` to the product
`|α_{y₁}|² |α_{y₂}|²`: if the second cluster is translated by `-a`, the `L¹` distance tends to
zero as `a → ∞`
(`TauCeti.Vortex.tendsto_integral_abs_sq_norm_sectionValue_sub_mul`).

**Uniform separation estimates.** The overlap is in fact exponentially small in the separation,
uniformly over all divisors of given degrees. A smooth framed vortex of degree `m` satisfies
`1 - |α(z)|² ≤ K exp (-c ρ)` wherever every zero is at distance at least `ρ` from `z`, with `K`
depending only on `m` and the rate `0 ≤ c < 1 / 2`
(`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`). By the triangle
inequality the two defects then overlap by `exp (-(c δ))` times radial exponentials about the
zeros of `D₁`, whenever every zero of `D₁` is at distance at least `δ` from every zero of `D₂`
(`TauCeti.integral_mul_le_mul_exp_of_forall_le_norm_sub`). Hence, for every rate `0 ≤ c < 1 / 2`,

`∫ (1 - s₁) (1 - s₂) ≤ K exp (-(c δ))`,  `∫ |s_x - s₁ s₂| ≤ K exp (-(c δ))`,

with `K` depending only on the degrees of `D₁` and `D₂` and on `c`, not on the vortices or on
the positions of the clusters
(`TauCeti.Vortex.exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp`,
`TauCeti.Vortex.exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`). These estimates
apply in the noncompact regime where the clusters move apart, possibly while each cluster also
moves or changes shape, which no compact window of divisors covers.

**The energy of the ratio.** The factor `h` in `α_x = h α_{y₁} α_{y₂}` measures how far `x` is from
the product of its clusters, and `g = |h|²` satisfies `0 < g ≤ 1`. Since
`Δ g = g Δ log g + ‖∇g‖² / g` and `4 Δ log g = (1 - s₁) (1 - s₂) - (1 - g) s₁ s₂`, integrating
`Δ g` and `Δ log g`, both of integral zero (`TauCeti.integral_laplacian_eq_zero_of_integrable`),
gives the energy identity

`4 ∫ ‖∇g‖² / g + ∫ (1 - g)² s₁ s₂ = ∫ (1 - g) (1 - s₁) (1 - s₂)`

(`TauCeti.Vortex.four_mul_integral_norm_gradient_sq_div_add_integral_eq`),
with an integrable energy density `‖∇g‖² / g = 4 ‖∇ |h|‖²`
(`TauCeti.Vortex.integrable_norm_gradient_sq_div_of_sectionValue_eq_mul`). No bound on `h`
beyond `|h| ≤ 1` and no decay of derivatives at infinity enter. The right side is at most the
overlap, so for clusters at distance at least `δ` both terms on the left are at most
`K exp (-(c δ))`, uniformly over all divisors of given degrees
(`TauCeti.Vortex.exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp`).

**Uniform pointwise comparison.** The overlap bound and the `L¹` comparison above also hold
pointwise, near the zeros included. Write `α_x = h α_{y₁} α_{y₂}` with `|h| ≤ 1`, so that
`u = -log |h|² ≥ 0` satisfies
`4 Δ u = (1 - |h|²) s₁ s₂ - (1 - s₁) (1 - s₂)`. The overlap `(1 - s₁) (1 - s₂)` is at most
`K exp (-(c δ))` at every point, by the triangle inequality between the two clusters
(`TauCeti.Vortex.exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp`), so `Δ u` is bounded
below by `-K exp (-(c δ)) / 4`, and the mean-value inequality for such functions bounds `u` at
every point by its average over a ball of fixed radius, up to `O(exp (-(c δ)))`. Off fixed discs
about the zeros, `s₁ s₂ ≥ 9 / 16` and `u` is controlled by `|s_x - s₁ s₂| = (1 - e^(-u)) s₁ s₂`,
whose integral is the `L¹` distance above; the discs fill at most half of the ball, where `u` is
at most its supremum `M`. This gives `M ≤ M / 2 + O((1 + M) exp (-(c δ)))`, hence
`M = O(exp (-(c δ)))`. So, uniformly over all divisors of given degrees,

`(1 - K exp (-(c δ))) s₁ s₂ ≤ s_x ≤ s₁ s₂`,  `|s_x - s₁ s₂| ≤ K exp (-(c δ))`

(`TauCeti.Vortex.exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue`,
`TauCeti.Vortex.exists_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`). The first bound is relative:
near the zeros, where both sides vanish, `|α_x|²` is still `|α_{y₁}|² |α_{y₂}|²` up to a factor
exponentially close to one.

## Main definitions

* `TauCeti.Vortex.mulField x y`: the tensor product field, with connection `a_x + a_y` and section
  `α_x α_y`.

## Main results

* `TauCeti.Vortex.sectionValue_mulField`: the section of the product field is `α_x α_y`.
* `TauCeti.Vortex.contDiff_mulField`, `TauCeti.Vortex.differentiable_mulField`: the product field
  is as regular as its factors.
* `TauCeti.Vortex.equation_mulField_apply_one_eq_zero_and_apply_two_eq_zero`: the product field
  satisfies the holomorphicity rows when both factors do.
* `TauCeti.Vortex.isZeroMultiplicity_sectionValue_mulField`: the zero multiplicities of the
  product field are the sums of those of the factors.
* `TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add`: `α_x = h α_{y₁} α_{y₂}` with
  `h` of class `C^k` and nowhere zero, for `C^k` solutions of the holomorphicity rows with
  zero multiplicities `m₁ + m₂`, `m₁` and `m₂`.
* `TauCeti.Vortex.norm_sectionValue_le_mul_of_add`: `|α_x| ≤ |α_{y₁}| |α_{y₂}|` for vortices with
  divisors `D₁ + D₂`, `D₁` and `D₂`.
* `TauCeti.Vortex.norm_sectionValue_le_of_add`: `|α_x| ≤ |α_{y₁}|` for vortices with divisors
  `D₁ + D₂` and `D₁`.
* `TauCeti.Vortex.integrable_one_sub_sq_norm_sectionValue_mul_one_sub`: the overlap
  `(1 - s₁) (1 - s₂)` is integrable when `1 - s₁` is integrable and `y₂` has continuous section
  with `s₂ → 1` at infinity.
* `TauCeti.Vortex.integrable_sq_norm_sectionValue_sub_mul`: the comparison error `s_x - s₁ s₂` of
  three vortices is integrable.
* `TauCeti.Vortex.integral_abs_sq_norm_sectionValue_sub_mul_eq`:
  `∫ |s_x - s₁ s₂| = ∫ (1 - s₁) (1 - s₂)`.
* `TauCeti.Vortex.tendsto_integral_abs_sq_norm_sectionValue_sub_mul`: the `L¹` distance between
  `|α_x|²` and `|α_{y₁}|² |α_{y₂}|²` tends to zero as the two clusters separate.
* `TauCeti.Vortex.exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp`,
  `TauCeti.Vortex.exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`: the overlap and the
  `L¹` distance are at most `K exp (-(c δ))` for clusters at distance at least `δ`, uniformly over
  all divisors of given degrees.
* `TauCeti.Vortex.integrable_norm_gradient_sq_div_of_sectionValue_eq_mul`,
  `TauCeti.Vortex.four_mul_integral_norm_gradient_sq_div_add_integral_eq`:
  for `α_x = h α_{y₁} α_{y₂}` and `g = |h|²`, the energy density `‖∇g‖² / g` is integrable and
  `4 ∫ ‖∇g‖² / g + ∫ (1 - g)² s₁ s₂ = ∫ (1 - g) (1 - s₁) (1 - s₂)`.
* `TauCeti.Vortex.exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp`: that
  energy is at most `K exp (-(c δ))` for clusters at distance at least `δ`, uniformly over all
  divisors of given degrees.
* `TauCeti.Vortex.exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp`: the overlap
  `(1 - s₁) (1 - s₂)` is at most `K exp (-(c δ))` at every point.
* `TauCeti.Vortex.exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue`: the relative bound
  `(1 - K exp (-(c δ))) |α_{y₁}|² |α_{y₂}|² ≤ |α_x|²` at every point.
* `TauCeti.Vortex.exists_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`: the pointwise distance
  `| |α_x|² - |α_{y₁}|² |α_{y₂}|² |` is at most `K exp (-(c δ))`, uniformly over all divisors of
  given degrees.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff

namespace TauCeti.Vortex

/-! ### The product field -/

/-- **The tensor product of two fields.** Its connection is the sum `a_x + a_y` of the
connections and its section is the product `α_x α_y` of the sections
(`TauCeti.Vortex.sectionValue_mulField`). -/
def mulField (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x z 0 + y z 0, x z 1 + y z 1, (sectionValue x z * sectionValue y z).re / 2,
    (sectionValue x z * sectionValue y z).im / 2]

section MulField

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)}

@[simp]
theorem mulField_apply_zero (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulField x y z 0 = x z 0 + y z 0 := (rfl)

@[simp]
theorem mulField_apply_one (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulField x y z 1 = x z 1 + y z 1 := (rfl)

@[simp]
theorem mulField_apply_two (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulField x y z 2 = (sectionValue x z * sectionValue y z).re / 2 := (rfl)

@[simp]
theorem mulField_apply_three (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    mulField x y z 3 = (sectionValue x z * sectionValue y z).im / 2 := (rfl)

/-- The section of the product field is the product of the sections. -/
@[simp]
theorem sectionValue_mulField (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    sectionValue (mulField x y) z = sectionValue x z * sectionValue y z := by
  rw [sectionValue_apply, mulField_apply_two, mulField_apply_three]
  apply Complex.ext <;> simp <;> ring

/-- The section coordinates of the product field are differentiable where those of the factors
are. -/
theorem differentiableAt_mulField_apply_two {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z) :
    DifferentiableAt ℝ (fun w ↦ mulField x y w 2) z := by
  have h : DifferentiableAt ℝ (fun w ↦ (sectionValue x w * sectionValue y w).re) z :=
    reCLM.differentiableAt.comp z ((differentiableAt_sectionValue hxp hxq).mul
      (differentiableAt_sectionValue hyp hyq))
  have h₂ : DifferentiableAt ℝ (fun w ↦ (sectionValue x w * sectionValue y w).re / 2) z :=
    h.mul_const (2⁻¹ : ℝ) |>.congr_of_eventuallyEq (.of_forall fun _ ↦ div_eq_mul_inv _ _)
  exact h₂.congr_of_eventuallyEq (.of_forall fun w ↦ mulField_apply_two x y w)

/-- The section coordinates of the product field are differentiable where those of the factors
are. -/
theorem differentiableAt_mulField_apply_three {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z) :
    DifferentiableAt ℝ (fun w ↦ mulField x y w 3) z := by
  have h : DifferentiableAt ℝ (fun w ↦ (sectionValue x w * sectionValue y w).im) z :=
    imCLM.differentiableAt.comp z ((differentiableAt_sectionValue hxp hxq).mul
      (differentiableAt_sectionValue hyp hyq))
  have h₂ : DifferentiableAt ℝ (fun w ↦ (sectionValue x w * sectionValue y w).im / 2) z :=
    h.mul_const (2⁻¹ : ℝ) |>.congr_of_eventuallyEq (.of_forall fun _ ↦ div_eq_mul_inv _ _)
  exact h₂.congr_of_eventuallyEq (.of_forall fun w ↦ mulField_apply_three x y w)

/-- The product field is differentiable when both factors are. -/
theorem differentiable_mulField (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) :
    Differentiable ℝ (mulField x y) := by
  have hc {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : Differentiable ℝ u) (i : Fin 4) :
      Differentiable ℝ fun w ↦ u w i :=
    (differentiable_piLp 2).1 hu i
  have h₀ : Differentiable ℝ fun w ↦ mulField x y w 0 := by
    simpa only [mulField_apply_zero] using (hc hx 0).fun_add (hc hy 0)
  have h₁ : Differentiable ℝ fun w ↦ mulField x y w 1 := by
    simpa only [mulField_apply_one] using (hc hx 1).fun_add (hc hy 1)
  have h₂ : Differentiable ℝ fun w ↦ mulField x y w 2 := fun w ↦
    differentiableAt_mulField_apply_two (hc hx 2 w) (hc hx 3 w) (hc hy 2 w) (hc hy 3 w)
  have h₃ : Differentiable ℝ fun w ↦ mulField x y w 3 := fun w ↦
    differentiableAt_mulField_apply_three (hc hx 2 w) (hc hx 3 w) (hc hy 2 w) (hc hy 3 w)
  -- `fin_cases` writes the index as `⟨i, _⟩`, which is the numeral `i` up to `rfl`.
  refine (differentiable_piLp 2).2 fun i ↦ ?_
  fin_cases i <;> assumption

/-- The product field is `C^n` when both factors are. -/
theorem contDiff_mulField {n : WithTop ℕ∞} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (mulField x y) := by
  have hc {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ n u) (i : Fin 4) :
      ContDiff ℝ n fun w ↦ u w i :=
    (contDiff_piLp 2).1 hu i
  have hs : ContDiff ℝ n fun w ↦ sectionValue x w * sectionValue y w :=
    (contDiff_sectionValue (hc hx 2) (hc hx 3)).mul (contDiff_sectionValue (hc hy 2) (hc hy 3))
  have h₀ : ContDiff ℝ n fun w ↦ mulField x y w 0 := by
    simpa only [mulField_apply_zero] using (hc hx 0).add (hc hy 0)
  have h₁ : ContDiff ℝ n fun w ↦ mulField x y w 1 := by
    simpa only [mulField_apply_one] using (hc hx 1).add (hc hy 1)
  have h₂ : ContDiff ℝ n fun w ↦ mulField x y w 2 := by
    simpa only [mulField_apply_two, Function.comp_apply, reCLM_apply] using
      (reCLM.contDiff.comp hs).div_const (2 : ℝ)
  have h₃ : ContDiff ℝ n fun w ↦ mulField x y w 3 := by
    simpa only [mulField_apply_three, Function.comp_apply, imCLM_apply] using
      (imCLM.contDiff.comp hs).div_const (2 : ℝ)
  -- `fin_cases` writes the index as `⟨i, _⟩`, which is the numeral `i` up to `rfl`.
  refine (contDiff_piLp 2).2 fun i ↦ ?_
  fin_cases i <;> assumption

/-- **The product of two holomorphic fields is holomorphic.** If `x` and `y` satisfy the
holomorphicity rows `∂bar_a α = 0` of the vortex equation at `z`, so does their tensor product
`mulField x y`, by the Leibniz rule for `∂bar`. -/
theorem equation_mulField_apply_one_eq_zero_and_apply_two_eq_zero {z : ℂ}
    (hxp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hxq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hyp : DifferentiableAt ℝ (fun w ↦ y w 2) z) (hyq : DifferentiableAt ℝ (fun w ↦ y w 3) z)
    (hx : equation x z 1 = 0 ∧ equation x z 2 = 0)
    (hy : equation y z 1 = 0 ∧ equation y z 2 = 0) :
    equation (mulField x y) z 1 = 0 ∧ equation (mulField x y) z 2 = 0 := by
  refine (conjWirtingerDeriv_apply_one_section_eq_mul_iff
    (differentiableAt_mulField_apply_two hxp hxq hyp hyq)
    (differentiableAt_mulField_apply_three hxp hxq hyp hyq)).1 ?_
  have hsec : sectionValue (mulField x y) = fun w ↦ sectionValue x w * sectionValue y w :=
    funext (sectionValue_mulField x y)
  rw [hsec, conjWirtingerDeriv_fun_mul (differentiableAt_sectionValue hxp hxq)
    (differentiableAt_sectionValue hyp hyq), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul,
    conjWirtingerDeriv_apply_one_section_eq_mul hxp hxq hx.1 hx.2,
    conjWirtingerDeriv_apply_one_section_eq_mul hyp hyq hy.1 hy.2, mulField_apply_zero,
    mulField_apply_one]
  push_cast
  ring

/-- **The zero divisor of the product field.** The zero multiplicities of the section of
`mulField x y` are the sums of those of `x` and `y`. -/
theorem isZeroMultiplicity_sectionValue_mulField {m₁ m₂ : ℂ → ℕ}
    (h₁ : IsZeroMultiplicity (sectionValue x) m₁) (h₂ : IsZeroMultiplicity (sectionValue y) m₂) :
    IsZeroMultiplicity (sectionValue (mulField x y)) (m₁ + m₂) := by
  rw [show sectionValue (mulField x y) = fun w ↦ sectionValue x w * sectionValue y w from
    funext (sectionValue_mulField x y)]
  exact h₁.mul h₂

end MulField

/-! ### The pointwise comparison -/

section Comparison

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- A component of a `C²` field is `C²`. -/
private theorem contDiff_apply {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ 2 u)
    (i : Fin 4) : ContDiff ℝ 2 fun w ↦ u w i :=
  (contDiff_piLp 2).1 hu i

/-- A component of a `C²` field is differentiable. -/
private theorem differentiable_apply {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ 2 u)
    (i : Fin 4) : Differentiable ℝ fun w ↦ u w i :=
  (contDiff_apply hu i).differentiable two_ne_zero

/-- The squared modulus `|α|²` of a `C²` field is continuous. -/
private theorem continuous_sq_norm_sectionValue {u : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hu : ContDiff ℝ 2 u) : Continuous fun z ↦ ‖sectionValue u z‖ ^ 2 :=
  (continuous_sectionValue hu.continuous).norm.pow 2

/-- For two `C²` vortices with `|α| → 1` at infinity, `|α_{y₁}|² |α_{y₂}|² ≤ 1`. -/
theorem sq_norm_sectionValue_mul_sq_norm_sectionValue_le_one (hy₁ : ContDiff ℝ 2 y₁)
    (hy₂ : ContDiff ℝ 2 y₂) (hy₁sol : ∀ z, equation y₁ z = 0) (hy₂sol : ∀ z, equation y₂ z = 0)
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (z : ℂ) :
    ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 ≤ 1 :=
  (mul_le_mul (sq_norm_sectionValue_le_one hy₁ hy₁sol hy₁lim z)
    (sq_norm_sectionValue_le_one hy₂ hy₂sol hy₂lim z) (by positivity) zero_le_one).trans_eq
      (one_mul 1)

/-- The logarithm of `|α|² = 4 (p² + q²)` is `C²` where the section does not vanish. -/
private theorem contDiffAt_log_normSq {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ 2 u)
    {z : ℂ} (hz : sectionValue u z ≠ 0) :
    ContDiffAt ℝ 2 (fun w ↦ Real.log (4 * (u w 2 ^ 2 + u w 3 ^ 2))) z :=
  (contDiff_normSq (contDiff_apply hu 2) (contDiff_apply hu 3)).contDiffAt.log <| by
    rw [← sq_norm_sectionValue]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hz)

/-- The scalar equation of a vortex in terms of `|α|²`: `Δ log |α|² = (|α|² - 1) / 4` at a point
where the section does not vanish. -/
private theorem laplacian_log_normSq_eq {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : ContDiff ℝ 2 u)
    (hsol : ∀ z, equation u z = 0) {z : ℂ} (hz : sectionValue u z ≠ 0) :
    Δ (fun w ↦ Real.log (4 * (u w 2 ^ 2 + u w 3 ^ 2))) z = (‖sectionValue u z‖ ^ 2 - 1) / 4 := by
  rw [laplacian_log_normSq_of_equation_eq_zero (contDiff_apply hu 2).contDiffAt
    (contDiff_apply hu 3).contDiffAt (by rwa [Ne, ← sectionValue_eq_zero_iff])
    (.of_forall hsol), sq_norm_sectionValue]

/-- **The scalar equation of the ratio.** If `α_x = h α_{y₁} α_{y₂}` for vortices `x`, `y₁`, `y₂`
and a nowhere-vanishing `C²` factor `h`, then off the zeros of `α_{y₁} α_{y₂}`,
`Δ log |h|² = (|α_x|² - |α_{y₁}|² - |α_{y₂}|² + 1) / 4`. -/
private theorem laplacian_log_norm_sq_eq_of_mul {h : ℂ → ℂ} {z : ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0) (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hz : sectionValue y₁ z * sectionValue y₂ z ≠ 0) :
    Δ (fun w ↦ Real.log (‖h w‖ ^ 2)) z =
      (‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 - ‖sectionValue y₂ z‖ ^ 2 + 1) / 4 := by
  have hz₁ : sectionValue y₁ z ≠ 0 := left_ne_zero_of_mul hz
  have hz₂ : sectionValue y₂ z ≠ 0 := right_ne_zero_of_mul hz
  have hzx : sectionValue x z ≠ 0 := by rw [hα z]; exact mul_ne_zero (hh₀ z) hz
  have hw : ContDiffAt ℝ 2 (fun w ↦ Real.log (‖h w‖ ^ 2)) z :=
    (hh.contDiffAt.norm_sq ℝ).log (pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ z)))
  -- Near `z`, `log |α_x|² = log |h|² + log |α_{y₁}|² + log |α_{y₂}|²`.
  have hev : (fun w ↦ Real.log (4 * (x w 2 ^ 2 + x w 3 ^ 2))) =ᶠ[𝓝 z]
      ((fun w ↦ Real.log (‖h w‖ ^ 2)) + fun w ↦ Real.log (4 * (y₁ w 2 ^ 2 + y₁ w 3 ^ 2))) +
        fun w ↦ Real.log (4 * (y₂ w 2 ^ 2 + y₂ w 3 ^ 2)) := by
    filter_upwards [(continuous_sectionValue hy₁.continuous).continuousAt.eventually_ne hz₁,
      (continuous_sectionValue hy₂.continuous).continuousAt.eventually_ne hz₂] with w hw₁ hw₂
    have hn (c : ℂ) (hc : c ≠ 0) : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
    simp only [Pi.add_apply, ← sq_norm_sectionValue, hα w, norm_mul, mul_pow]
    rw [Real.log_mul (hn _ (hh₀ w)) (mul_ne_zero (hn _ hw₁) (hn _ hw₂)),
      Real.log_mul (hn _ hw₁) (hn _ hw₂), add_assoc]
  have hΔ := (laplacian_congr_nhds hev).eq_of_nhds
  have hA : ContDiffAt ℝ 2 ((fun w ↦ Real.log (‖h w‖ ^ 2)) +
      fun w ↦ Real.log (4 * (y₁ w 2 ^ 2 + y₁ w 3 ^ 2))) z :=
    hw.add (contDiffAt_log_normSq hy₁ hz₁)
  rw [hA.laplacian_add (contDiffAt_log_normSq hy₂ hz₂),
    hw.laplacian_add (contDiffAt_log_normSq hy₁ hz₁), laplacian_log_normSq_eq hx hxsol hzx,
    laplacian_log_normSq_eq hy₁ hy₁sol hz₁, laplacian_log_normSq_eq hy₂ hy₂sol hz₂] at hΔ
  linarith

/-- If `α_x = h α_{y₁} α_{y₂}`, then `|α_x|² = |h|² (|α_{y₁}|² |α_{y₂}|²)`. -/
private theorem sq_norm_sectionValue_eq_mul_of_eq_mul {h : ℂ → ℂ}
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) (z : ℂ) :
    ‖sectionValue x z‖ ^ 2 = ‖h z‖ ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) := by
  rw [hα z, norm_mul, norm_mul, mul_pow, mul_pow]

/-- **The scalar equation of the ratio, everywhere.** If `α_x = h α_{y₁} α_{y₂}` for vortices `x`,
`y₁`, `y₂` and a nowhere-vanishing `C²` factor `h`, and the zeros of `α_{y₁} α_{y₂}` have empty
interior, then `Δ log |h|² = (|h|² |α_{y₁}|² |α_{y₂}|² - |α_{y₁}|² - |α_{y₂}|² + 1) / 4`
everywhere, by continuity from the complement of those zeros. -/
theorem laplacian_log_norm_sq_eq_of_sectionValue_eq_mul {h : ℂ → ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0) (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hdense : Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0}) :
    Δ (fun z ↦ Real.log (‖h z‖ ^ 2)) = fun z ↦
      (‖h z‖ ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) -
        ‖sectionValue y₁ z‖ ^ 2 - ‖sectionValue y₂ z‖ ^ 2 + 1) / 4 := by
  have hw : ContDiff ℝ 2 fun z ↦ Real.log (‖h z‖ ^ 2) :=
    (hh.norm_sq ℝ).log fun z ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ z))
  exact hw.continuous_laplacian.ext_on hdense
    (((((hh.continuous.norm.pow 2).mul ((continuous_sq_norm_sectionValue hy₁).mul
      (continuous_sq_norm_sectionValue hy₂))).sub (continuous_sq_norm_sectionValue hy₁)).sub
      (continuous_sq_norm_sectionValue hy₂)).add continuous_const |>.div_const 4)
    fun z hz ↦ by
      rw [laplacian_log_norm_sq_eq_of_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh hh₀ hα hz,
        sq_norm_sectionValue_eq_mul_of_eq_mul hα z]

/-- At infinity `|h|² = |α_x|² / (|α_{y₁}|² |α_{y₂}|²) → 1` when `α_x = h α_{y₁} α_{y₂}` and the
three sections have modulus tending to one. -/
private theorem tendsto_norm_sq_of_sectionValue_eq_mul {h : ℂ → ℂ}
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Tendsto (fun z ↦ ‖h z‖ ^ 2) (cocompact ℂ) (𝓝 1) := by
  simp_rw [← sq_norm_sectionValue] at hxlim hy₁lim hy₂lim
  have hdiv := hxlim.div (hy₁lim.mul hy₂lim) (by norm_num)
  rw [mul_one, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(hy₁lim.mul hy₂lim).eventually_ne (by norm_num : (1 : ℝ) * 1 ≠ 0)] with z hz
  rw [Pi.div_apply, div_eq_iff hz, sq_norm_sectionValue_eq_mul_of_eq_mul hα z]

/-- If `α_x = h α_{y₁} α_{y₂}` and the three sections have modulus tending to one at infinity, then
`log |h|² → 0` at infinity. -/
private theorem tendsto_log_norm_sq_of_sectionValue_eq_mul {h : ℂ → ℂ}
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Tendsto (fun z ↦ Real.log (‖h z‖ ^ 2)) (cocompact ℂ) (𝓝 0) := by
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_norm_sq_of_sectionValue_eq_mul hxlim hy₁lim hy₂lim hα)
  rwa [Real.log_one] at hlog

/-- **The maximum principle for the ratio.** If `α_x = h α_{y₁} α_{y₂}` for vortices `x`, `y₁`, `y₂`
with `|α| → 1` at infinity and a nowhere-vanishing `C²` factor `h`, and the zeros of
`α_{y₁} α_{y₂}` have empty interior, then `|h| ≤ 1`. -/
theorem norm_le_one_of_sectionValue_eq_mul {h : ℂ → ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hdense : Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0}) (z : ℂ) :
    ‖h z‖ ≤ 1 := by
  have hw : ContDiff ℝ 2 fun z ↦ Real.log (‖h z‖ ^ 2) :=
    (hh.norm_sq ℝ).log fun z ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ z))
  have hΔ := laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh
    hh₀ hα hdense
  -- Where `|h| > 1`, the right side is at least `(1 - |α_{y₁}|²) (1 - |α_{y₂}|²) ≥ 0`.
  have hpos (z : ℂ) (hz : 0 < Real.log (‖h z‖ ^ 2)) : 0 ≤ Δ (fun z ↦ Real.log (‖h z‖ ^ 2)) z := by
    have h₁ : 1 < ‖h z‖ ^ 2 := by
      rwa [Real.log_pos_iff (by positivity)] at hz
    have hs₁ := sq_norm_sectionValue_le_one hy₁ hy₁sol hy₁lim z
    have hs₂ := sq_norm_sectionValue_le_one hy₂ hy₂sol hy₂lim z
    have hs : 0 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 := by positivity
    rw [hΔ]
    nlinarith [mul_nonneg (sub_nonneg.2 hs₁) (sub_nonneg.2 hs₂)]
  have hw₀ := nonpos_of_tendsto_cocompact_of_laplacian_nonneg hw hpos
    (tendsto_log_norm_sq_of_sectionValue_eq_mul hxlim hy₁lim hy₂lim hα) z
  rw [Real.log_nonpos_iff (by positivity)] at hw₀
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hw₀

/-- **The zeros of a vortex with divisor `D₁ + D₂` against the two clusters.** Let `x`, `y₁`, `y₂`
be fields on the plane with `C^k` connection and differentiable section components (`1 ≤ k`),
solving the holomorphicity rows, with zero multiplicities `m₁ + m₂`, `m₁` and `m₂`. Then
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C^k` function `h`. -/
theorem exists_contDiff_sectionValue_eq_mul_mul_of_add {k : ℕ∞} (hk : 1 ≤ k) {m₁ m₂ : ℂ → ℕ}
    (hxb₁ : ContDiff ℝ k (fun w ↦ x w 0)) (hxb₂ : ContDiff ℝ k (fun w ↦ x w 1))
    (hxp : Differentiable ℝ (fun w ↦ x w 2)) (hxq : Differentiable ℝ (fun w ↦ x w 3))
    (hxhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hy₁b₁ : ContDiff ℝ k (fun w ↦ y₁ w 0)) (hy₁b₂ : ContDiff ℝ k (fun w ↦ y₁ w 1))
    (hy₁p : Differentiable ℝ (fun w ↦ y₁ w 2)) (hy₁q : Differentiable ℝ (fun w ↦ y₁ w 3))
    (hy₁hol : ∀ w, equation y₁ w 1 = 0 ∧ equation y₁ w 2 = 0)
    (hy₂b₁ : ContDiff ℝ k (fun w ↦ y₂ w 0)) (hy₂b₂ : ContDiff ℝ k (fun w ↦ y₂ w 1))
    (hy₂p : Differentiable ℝ (fun w ↦ y₂ w 2)) (hy₂q : Differentiable ℝ (fun w ↦ y₂ w 3))
    (hy₂hol : ∀ w, equation y₂ w 1 = 0 ∧ equation y₂ w 2 = 0)
    (hm : IsZeroMultiplicity (sectionValue x) (m₁ + m₂))
    (hm₁ : IsZeroMultiplicity (sectionValue y₁) m₁)
    (hm₂ : IsZeroMultiplicity (sectionValue y₂) m₂) :
    ∃ h : ℂ → ℂ, ContDiff ℝ k h ∧ (∀ z, h z ≠ 0) ∧
      ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z) := by
  -- The connection components of the product field are the sums of those of the factors.
  have hb₁ : ContDiff ℝ k fun w ↦ mulField y₁ y₂ w 0 := by
    simpa only [mulField_apply_zero] using hy₁b₁.add hy₂b₁
  have hb₂ : ContDiff ℝ k fun w ↦ mulField y₁ y₂ w 1 := by
    simpa only [mulField_apply_one] using hy₁b₂.add hy₂b₂
  obtain ⟨h, hh, hh₀, hα⟩ := exists_contDiff_sectionValue_eq_mul hk hxb₁ hxb₂ hxp hxq hxhol hb₁ hb₂
    (fun w ↦ differentiableAt_mulField_apply_two (hy₁p w) (hy₁q w) (hy₂p w) (hy₂q w))
    (fun w ↦ differentiableAt_mulField_apply_three (hy₁p w) (hy₁q w) (hy₂p w) (hy₂q w))
    (fun w ↦ equation_mulField_apply_one_eq_zero_and_apply_two_eq_zero (hy₁p w) (hy₁q w)
      (hy₂p w) (hy₂q w) (hy₁hol w) (hy₂hol w))
    (isZeroMultiplicity_iff.1 hm)
    (isZeroMultiplicity_iff.1 (isZeroMultiplicity_sectionValue_mulField hm₁ hm₂))
  exact ⟨h, hh, hh₀, fun z ↦ by rw [hα z, sectionValue_mulField]⟩

/-- **The zeros of a field with a nowhere-vanishing ratio to two others.** If
`α_x = h α_{y₁} α_{y₂}` for a continuous nowhere-vanishing `h`, and the sections of `y₁` and `y₂`
have zero multiplicities `m₁` and `m₂`, then the section of `x` has zero multiplicities `m₁ + m₂`.
This is the converse of `TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add`. -/
theorem isZeroMultiplicity_sectionValue_of_eq_mul_mul {m₁ m₂ : ℂ → ℕ} {h : ℂ → ℂ}
    (hh : Continuous h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hm₁ : IsZeroMultiplicity (sectionValue y₁) m₁)
    (hm₂ : IsZeroMultiplicity (sectionValue y₂) m₂) :
    IsZeroMultiplicity (sectionValue x) (m₁ + m₂) := by
  rw [funext hα]
  exact (hm₁.mul hm₂).mul_left_of_continuous hh hh₀

/-- **The product of two sections with finite divisors is nonzero on a dense set.** The zeros of
`α_{y₁} α_{y₂}` lie in the finite set `D₁ + D₂`, so they have empty interior. -/
theorem dense_setOf_sectionValue_mul_ne_zero {D₁ D₂ : Multiset ℂ}
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    Dense {z | sectionValue y₁ z * sectionValue y₂ z ≠ 0} := by
  have hsub : {z | sectionValue y₁ z * sectionValue y₂ z = 0} ⊆ ↑(D₁ + D₂).toFinset := by
    intro z hz
    rw [Set.mem_ofPred_eq, ← (hD₁.mul hD₂).pos_iff, Pi.add_apply, ← Multiset.count_add,
      Multiset.count_pos] at hz
    simpa using hz
  exact ((D₁ + D₂).toFinset.finite_toSet.subset hsub).countable.dense_compl ℝ

/-- **The ratio of a vortex to the vortices of its clusters.** Let `x`, `y₁`, `y₂` be `C²`
vortices on the plane with `|α| → 1` at infinity and zero divisors `D₁ + D₂`, `D₁` and `D₂`. Then
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` function `h` with `|h| ≤ 1`, whose logarithm
`log |h|²` tends to zero at infinity and satisfies the scalar equation
`Δ log |h|² = (|h|² |α_{y₁}|² |α_{y₂}|² - |α_{y₁}|² - |α_{y₂}|² + 1) / 4` everywhere. -/
private theorem exists_ratio_of_add {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    ∃ h : ℂ → ℂ, ContDiff ℝ 2 h ∧ (∀ z, h z ≠ 0) ∧ (∀ z, ‖h z‖ ≤ 1) ∧
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) ∧
      Tendsto (fun z ↦ Real.log (‖h z‖ ^ 2)) (cocompact ℂ) (𝓝 0) ∧
      Δ (fun z ↦ Real.log (‖h z‖ ^ 2)) = fun z ↦
        (‖h z‖ ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) -
          ‖sectionValue y₁ z‖ ^ 2 - ‖sectionValue y₂ z‖ ^ 2 + 1) / 4 := by
  have hhol (u : ℂ → EuclideanSpace ℝ (Fin 4)) (hsol : ∀ z, equation u z = 0) (w : ℂ) :
      equation u w 1 = 0 ∧ equation u w 2 = 0 := by
    simp [hsol w]
  have hcount : (Multiset.count · (D₁ + D₂)) = (Multiset.count · D₁) + (Multiset.count · D₂) :=
    funext fun z ↦ Multiset.count_add z D₁ D₂
  obtain ⟨h, hh, hh₀, hα⟩ := exists_contDiff_sectionValue_eq_mul_mul_of_add (k := 2) (by norm_num)
    (contDiff_apply hx 0) (contDiff_apply hx 1) (differentiable_apply hx 2)
    (differentiable_apply hx 3) (hhol x hxsol) (contDiff_apply hy₁ 0) (contDiff_apply hy₁ 1)
    (differentiable_apply hy₁ 2) (differentiable_apply hy₁ 3) (hhol y₁ hy₁sol)
    (contDiff_apply hy₂ 0) (contDiff_apply hy₂ 1) (differentiable_apply hy₂ 2)
    (differentiable_apply hy₂ 3) (hhol y₂ hy₂sol) (hcount ▸ hD) hD₁ hD₂
  have hdense := dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂
  exact ⟨h, hh, hh₀, norm_le_one_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim
    hy₁lim hy₂lim hh hh₀ hα hdense, hα,
    tendsto_log_norm_sq_of_sectionValue_eq_mul hxlim hy₁lim hy₂lim hα,
    laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh hh₀ hα hdense⟩

/-- **A vortex is dominated by the vortices of its clusters.** Let `x`, `y₁`, `y₂` be `C²`
vortices on the plane with `|α| → 1` at infinity and zero divisors `D₁ + D₂`, `D₁` and `D₂`.
Then `|α_x| ≤ |α_{y₁}| |α_{y₂}|` everywhere. -/
theorem norm_sectionValue_le_mul_of_add {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) (z : ℂ) :
    ‖sectionValue x z‖ ≤ ‖sectionValue y₁ z‖ * ‖sectionValue y₂ z‖ := by
  obtain ⟨h, -, -, hh₁, hα, -⟩ := exists_ratio_of_add hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim
    hy₂lim hD hD₁ hD₂
  rw [hα z, norm_mul, ← norm_mul (sectionValue y₁ z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hh₁ z)

/-- **Adding zeros decreases the modulus of a vortex.** Let `x` and `y` be `C²` vortices on the
plane with `|α| → 1` at infinity and zero divisors `D₁ + D₂` and `D₁`. Then `|α_x| ≤ |α_y|`
everywhere. -/
theorem norm_sectionValue_le_of_add {y : ℂ → EuclideanSpace ℝ (Fin 4)} {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hxsol : ∀ z, equation x z = 0) (hysol : ∀ z, equation y z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hylim : Tendsto (fun z ↦ 4 * (y z 2 ^ 2 + y z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y) (Multiset.count · D₁)) (z : ℂ) :
    ‖sectionValue x z‖ ≤ ‖sectionValue y z‖ := by
  -- A vortex with divisor `D₂` exists by Taubes's existence theorem.
  obtain ⟨y₂, hy₂, hy₂sol, hy₂fr, hD₂⟩ :=
    exists_contDiff_equation_eq_zero_isZeroMultiplicity (⟨D₂, rfl⟩ : Sym ℂ (Multiset.card D₂))
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hy₂fr
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have h₂ : ‖sectionValue y₂ z‖ ≤ 1 :=
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (sq_norm_sectionValue_le_one hy₂' hy₂sol hy₂lim z)
  calc ‖sectionValue x z‖ ≤ ‖sectionValue y z‖ * ‖sectionValue y₂ z‖ :=
        norm_sectionValue_le_mul_of_add hx hy hy₂' hxsol hysol hy₂sol hxlim hylim hy₂lim hD hD₁
          hD₂ z
    _ ≤ ‖sectionValue y z‖ := mul_le_of_le_one_right (norm_nonneg _) h₂

end Comparison

/-! ### The overlap identity -/

section Overlap

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- The defect `1 - |α|²` of a field with continuous section and `|α| → 1` at infinity is
bounded. -/
private theorem exists_forall_norm_one_sub_sq_norm_sectionValue_le
    {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : Continuous (sectionValue u))
    (hlim : Tendsto (fun z ↦ 4 * (u z 2 ^ 2 + u z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ C, ∀ z, ‖1 - ‖sectionValue u z‖ ^ 2‖ ≤ C := by
  -- The defect is continuous and vanishes at infinity.
  have h₀ : Tendsto (fun z ↦ 1 - ‖sectionValue u z‖ ^ 2) (cocompact ℂ) (𝓝 0) := by
    simpa only [sq_norm_sectionValue, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  let g : ZeroAtInftyContinuousMap ℂ ℝ := ⟨⟨_, continuous_const.sub (hu.norm.pow 2)⟩, h₀⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 g.isBounded_range
  exact ⟨C, fun z ↦ hC _ ⟨z, rfl⟩⟩

/-- The overlap `(1 - |α_{y₁}|²) (1 - |α_{y₂}|²)` is `μ`-integrable when the defect
`1 - |α_{y₁}|²` is `μ`-integrable and `y₂` has continuous section with `|α_{y₂}| → 1` at infinity.
The defect is integrable, for instance, when `μ` is an additive Haar measure and `y₁` is a `C²`
vortex with `|α| → 1` at infinity (`TauCeti.Vortex.integrable_one_sub_sq_norm_sectionValue`). -/
theorem integrable_one_sub_sq_norm_sectionValue_mul_one_sub {μ : Measure ℂ}
    (h₁ : Integrable (fun z ↦ 1 - ‖sectionValue y₁ z‖ ^ 2) μ) (hy₂ : Continuous (sectionValue y₂))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Integrable (fun z ↦ (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2)) μ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_one_sub_sq_norm_sectionValue_le hy₂ hy₂lim
  exact h₁.mul_bdd (continuous_const.sub (hy₂.norm.pow 2)).aestronglyMeasurable (.of_forall hC)

/-- The comparison error `|α_x|² - |α_{y₁}|² |α_{y₂}|²` of three vortices with `|α| → 1` at
infinity is integrable: it is a combination of the three defects and the overlap. -/
theorem integrable_sq_norm_sectionValue_sub_mul
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Integrable fun z ↦
      ‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 := by
  have hi₁ := integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁ hy₁sol hy₁lim
  refine (((hi₁.add (integrable_one_sub_sq_norm_sectionValue hy₂ hy₂sol hy₂lim)).sub
    (integrable_one_sub_sq_norm_sectionValue hx hxsol hxlim)).sub
    (integrable_one_sub_sq_norm_sectionValue_mul_one_sub hi₁
      (continuous_sectionValue hy₂.continuous) hy₂lim)).congr (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- **The overlap identity.** Let `x`, `y₁`, `y₂` be `C²` vortices on the plane with `|α| → 1` at
infinity and zero divisors `D₁ + D₂`, `D₁` and `D₂`. The `L¹` distance between `|α_x|²` and the
product `|α_{y₁}|² |α_{y₂}|²` is the overlap of the defects of `y₁` and `y₂`:

`∫ | |α_x|² - |α_{y₁}|² |α_{y₂}|² | = ∫ (1 - |α_{y₁}|²) (1 - |α_{y₂}|²)`. -/
theorem integral_abs_sq_norm_sectionValue_sub_mul_eq {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    ∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| =
      ∫ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) := by
  -- Pointwise, `|α_x|² ≤ |α_{y₁}|² |α_{y₂}|²`, so the absolute value is a sum of the three
  -- defects and the overlap.
  have hpt (z : ℂ) :
      |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| =
        (1 - ‖sectionValue x z‖ ^ 2) - (1 - ‖sectionValue y₁ z‖ ^ 2) -
          (1 - ‖sectionValue y₂ z‖ ^ 2) +
          (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_sectionValue_le_mul_of_add hx hy₁ hy₂
      hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim hD hD₁ hD₂ z) 2
    rw [mul_pow] at hle
    rw [abs_of_nonpos (sub_nonpos.2 hle)]
    ring
  have hix := integrable_one_sub_sq_norm_sectionValue (μ := volume) hx hxsol hxlim
  have hi₁ := integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁ hy₁sol hy₁lim
  have hi₂ := integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₂ hy₂sol hy₂lim
  have hi₃ : Integrable fun z ↦
      (1 - ‖sectionValue x z‖ ^ 2) - (1 - ‖sectionValue y₁ z‖ ^ 2) -
        (1 - ‖sectionValue y₂ z‖ ^ 2) :=
    (hix.sub hi₁).sub hi₂
  have hi₄ : Integrable fun z ↦ (1 - ‖sectionValue x z‖ ^ 2) - (1 - ‖sectionValue y₁ z‖ ^ 2) :=
    hix.sub hi₁
  rw [funext hpt, integral_add hi₃
      (integrable_one_sub_sq_norm_sectionValue_mul_one_sub hi₁
        (continuous_sectionValue hy₂.continuous) hy₂lim),
    integral_sub hi₄ hi₂, integral_sub hix hi₁,
    integral_one_sub_sq_norm_sectionValue_eq_mul_card hx hxsol hxlim hD,
    integral_one_sub_sq_norm_sectionValue_eq_mul_card hy₁ hy₁sol hy₁lim hD₁,
    integral_one_sub_sq_norm_sectionValue_eq_mul_card hy₂ hy₂sol hy₂lim hD₂, Multiset.card_add]
  push_cast
  ring

/-- The overlap of the defect of `y₁` with the defect of the translate `z ↦ y₂ (z + a)` tends to
zero as `a → ∞`, by dominated convergence: the absolute value of the integrand is at most
`C |1 - |α_{y₁}|²|`, where `C` bounds `|1 - |α_{y₂}|²|` and the defect of `y₁` is
`μ`-integrable, and the integrand tends to zero pointwise because `|α_{y₂}| → 1` at infinity. -/
private theorem tendsto_integral_one_sub_mul_one_sub_comp_add {μ : Measure ℂ}
    (h₁ : Integrable (fun z ↦ 1 - ‖sectionValue y₁ z‖ ^ 2) μ) (hy₂ : Continuous (sectionValue y₂))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    Tendsto (fun a ↦ ∫ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ (z + a)‖ ^ 2) ∂μ)
      (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_forall_norm_one_sub_sq_norm_sectionValue_le hy₂ hy₂lim
  have hlim₂ : Tendsto (fun z ↦ ‖sectionValue y₂ z‖ ^ 2) (cocompact ℂ) (𝓝 1) := by
    simpa only [sq_norm_sectionValue] using hy₂lim
  have hbound (a z : ℂ) : ‖(1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ (z + a)‖ ^ 2)‖ ≤
      C * ‖1 - ‖sectionValue y₁ z‖ ^ 2‖ := by
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (z + a)) (norm_nonneg _)
  have hpt (z : ℂ) : Tendsto (fun a ↦
      (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ (z + a)‖ ^ 2)) (cocompact ℂ) (𝓝 0) := by
    have h₂ : Tendsto (fun a ↦ ‖sectionValue y₂ (z + a)‖ ^ 2) (cocompact ℂ) (𝓝 1) :=
      hlim₂.comp (Homeomorph.addLeft z).isClosedEmbedding.tendsto_cocompact
    have h := (tendsto_const_nhds (x := 1 - ‖sectionValue y₁ z‖ ^ 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h₂)
    rwa [sub_self, mul_zero] at h
  simpa using tendsto_integral_filter_of_dominated_convergence (l := cocompact ℂ) (μ := μ)
    (f := fun _ ↦ (0 : ℝ)) (fun z ↦ C * ‖1 - ‖sectionValue y₁ z‖ ^ 2‖)
    (.of_forall fun a ↦ h₁.aestronglyMeasurable.mul (continuous_const.sub
      ((hy₂.comp (continuous_id.add continuous_const)).norm.pow 2)).aestronglyMeasurable)
    (.of_forall fun a ↦ .of_forall (hbound a)) (h₁.norm.const_mul C) (.of_forall hpt)

/-- **Separated clusters.** Let `y₁` and `y₂` be `C²` vortices on the plane with `|α| → 1` at
infinity and zero divisors `D₁` and `D₂`, and for each `a ∈ ℂ` let `x a` be a `C²` vortex with
`|α| → 1` at infinity whose zero divisor is `D₁` together with the translate `D₂ - a`. As the
second cluster moves off to infinity, `|α_{x a}|²` approaches `|α_{y₁}|² |α_{y₂}(· + a)|²` in
`L¹`:

`∫ | |α_{x a}(z)|² - |α_{y₁}(z)|² |α_{y₂}(z + a)|² | → 0`  as `a → ∞`. -/
theorem tendsto_integral_abs_sq_norm_sectionValue_sub_mul {D₁ D₂ : Multiset ℂ}
    {x : ℂ → ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ a, ContDiff ℝ 2 (x a)) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ a z, equation (x a) z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : ∀ a, Tendsto (fun z ↦ 4 * (x a z 2 ^ 2 + x a z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD : ∀ a, IsZeroMultiplicity (sectionValue (x a))
      (Multiset.count · (D₁ + D₂.map (· - a))))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) :
    Tendsto (fun a ↦ ∫ z, |‖sectionValue (x a) z‖ ^ 2 -
      ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ (z + a)‖ ^ 2|) (cocompact ℂ) (𝓝 0) := by
  -- The translate `z ↦ y₂ (z + a)` is a vortex with divisor `D₂ - a`, so the overlap identity
  -- applies to it.
  have hover (a : ℂ) : ∫ z, |‖sectionValue (x a) z‖ ^ 2 -
      ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ (z + a)‖ ^ 2| =
        ∫ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ (z + a)‖ ^ 2) := by
    simpa only [sectionValue_translateField] using
      integral_abs_sq_norm_sectionValue_sub_mul_eq (hx a) hy₁ (contDiff_translateField a hy₂)
        (hxsol a) hy₁sol (fun z ↦ by rw [equation_translateField]; exact hy₂sol _) (hxlim a)
        hy₁lim (tendsto_comp_translateField (f := fun v ↦ 4 * (v 2 ^ 2 + v 3 ^ 2)) hy₂lim a)
        (hD a) hD₁ (isZeroMultiplicity_sectionValue_translateField hD₂ a)
  simp_rw [hover]
  exact tendsto_integral_one_sub_mul_one_sub_comp_add
    (integrable_one_sub_sq_norm_sectionValue hy₁ hy₁sol hy₁lim)
    (continuous_sectionValue hy₂.continuous) hy₂lim

/-- **A common decay rate for the defects of separated clusters.** For every rate `0 ≤ c < 1 / 2`
there is a faster rate `b > c` such that, for every degree `m`, the defect `1 - |α|²` of a smooth
plane vortex with the degree-`m` end framing and zero divisor `D` is nonnegative and at most
`K exp (-(b ρ))` wherever every zero is at distance at least `ρ`, with `K ≥ 0` depending only on
`m` and `c`. The excess `b - c` is what the overlap of two such defects leaves over. -/
private theorem exists_rate_one_sub_sq_norm_sectionValue_le_mul_exp {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ b, c < b ∧ ∀ m : ℕ, ∃ K, 0 ≤ K ∧ ∀ (y : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ),
      ContDiff ℝ ∞ y → (∀ z, equation y z = 0) →
      Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y) (Multiset.count · D) →
      (∀ z, 0 ≤ 1 - ‖sectionValue y z‖ ^ 2) ∧
        ∀ z ρ, (∀ a ∈ D, ρ ≤ ‖z - a‖) → 1 - ‖sectionValue y z‖ ^ 2 ≤ K * Real.exp (-(b * ρ)) := by
  set b : ℝ := (2 * c + 1) / 4
  have hcb : c < b := by simp only [b]; linarith
  refine ⟨b, hcb, fun m ↦ ?_⟩
  obtain ⟨K, hK₀, hK⟩ := exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m
    (hc₀.trans hcb.le) (by simp only [b]; linarith)
  refine ⟨K, hK₀, fun y D hy hsol hframe hD ↦ ⟨one_sub_sq_norm_sectionValue_nonneg
    (hy.of_le (by simp)) hsol (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe),
    fun z ρ hρ ↦ ?_⟩⟩
  simpa only [sq_norm_sectionValue] using hK y D hy hsol hframe hD z ρ hρ

/-- **Uniform overlap of separated clusters.** For all degrees `m₁` and `m₂`, every rate
`0 ≤ c < 1 / 2` and every additive Haar measure `μ` on the plane there is a constant `K` with the
following property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂`
end framings and zero divisors `D₁` and `D₂`, and suppose every zero of `D₁` is at distance at
least `δ` from every zero of `D₂`. Then

`∫ (1 - |α_{y₁}|²) (1 - |α_{y₂}|²) dμ ≤ K exp (-(c δ))`.

The constant depends only on `m₁`, `m₂`, `c` and `μ`, not on the vortices or on the positions of
their zeros. -/
theorem exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp (μ : Measure ℂ)
    [μ.IsAddHaarMeasure] (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        ∫ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) ∂μ ≤
          K * Real.exp (-(c * δ)) := by
  -- Both defects decay at the faster rate `b`; the excess `b - c` pays for the integral in `z`.
  obtain ⟨b, hcb, hK⟩ := exists_rate_one_sub_sq_norm_sectionValue_le_mul_exp hc₀ hc
  obtain ⟨K₁, -, hK₁⟩ := hK m₁
  obtain ⟨K₂, -, hK₂⟩ := hK m₂
  refine ⟨K₁ * K₂ * (m₁ * ∫ z, Real.exp (-((b - c) * ‖z‖)) ∂μ),
    fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ ↦ ?_⟩
  obtain ⟨hf₀, hf⟩ := hK₁ y₁ D₁ hy₁ hy₁sol hframe₁ hD₁
  obtain ⟨hg₀, hg⟩ := hK₂ y₂ D₂ hy₂ hy₂sol hframe₂ hD₂
  have h := integral_mul_le_mul_exp_of_forall_le_norm_sub μ hc₀ hcb hf₀ hg₀ hf hg hδ
  rwa [hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁] at h

/-- **Uniform `L¹` comparison of a vortex with its separated clusters.** For all degrees `m₁` and
`m₂` and every rate `0 ≤ c < 1 / 2` there is a constant `K` with the following property. Let `y₁`
and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity and zero divisor
`D₁ + D₂`, and suppose every zero of `D₁` is at distance at least `δ` from every zero of `D₂`.
Then

`∫ | |α_x|² - |α_{y₁}|² |α_{y₂}|² | ≤ K exp (-(c δ))`.

The constant depends only on `m₁`, `m₂` and `c`, not on the vortices or on the positions of
their zeros. -/
theorem exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        ∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, hK⟩ :=
    exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp volume m₁ m₂ hc₀ hc
  refine ⟨K, fun x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ
    hδ ↦ ?_⟩
  rw [integral_abs_sq_norm_sectionValue_sub_mul_eq hx (hy₁.of_le (by simp)) (hy₂.of_le (by simp))
    hxsol hy₁sol hy₂sol hxlim (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁)
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) hD hD₁ hD₂]
  exact hK y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ

end Overlap

/-! ### The energy of the ratio -/

section Energy

open scoped Gradient

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℂ → ℂ}

/-- For `α_x = h α_{y₁} α_{y₂}`, the function `g = |h|²` satisfies the hypotheses of
`TauCeti.integral_norm_gradient_sq_div_eq`: `0 < g ≤ 1`, and `1 - g`, `log g` and
`Δ log g = ((1 - s₁) (1 - s₂) + (s_x - s₁ s₂)) / 4` are integrable. Off a compact set,
`s₁ s₂ ≥ 1 / 2`, so `1 - g ≤ 2 |s_x - s₁ s₂|` there. -/
private theorem integrable_one_sub_norm_sq_and_integrable_log_of_sectionValue_eq_mul
    {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    (∀ z, ‖h z‖ ^ 2 ≤ 1) ∧ (Integrable fun z ↦ 1 - ‖h z‖ ^ 2) ∧
      (Integrable fun z ↦ Real.log (‖h z‖ ^ 2)) ∧
      Integrable (Δ fun z ↦ Real.log (‖h z‖ ^ 2)) := by
  have hdense := dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂
  have hg₁ (z : ℂ) : ‖h z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (norm_le_one_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim hh hh₀
      hα hdense z)
  have hg₀ (z : ℂ) : 0 < ‖h z‖ ^ 2 := pow_pos (norm_pos_iff.2 (hh₀ z)) 2
  have hix := integrable_sq_norm_sectionValue_sub_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim
    hy₂lim
  have hslim : Tendsto (fun z ↦ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) (cocompact ℂ)
      (𝓝 1) := by
    simpa only [sq_norm_sectionValue, mul_one] using hy₁lim.mul hy₂lim
  have hcont : Continuous fun z ↦ ‖h z‖ ^ 2 := hh.continuous.norm.pow 2
  -- Where `s₁ s₂ ≥ 1 / 2`, which holds off a compact set, `|1 - g| ≤ 2 |s_x - s₁ s₂|`.
  have hgi : Integrable fun z ↦ 1 - ‖h z‖ ^ 2 := by
    refine LocallyIntegrable.integrable_of_isBigO_cocompact
      (continuous_const.sub hcont).locallyIntegrable (Asymptotics.IsBigO.of_bound 2 ?_)
      (hix.integrableAtFilter _)
    filter_upwards [hslim.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with z hs
    set S := ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_norm_sectionValue_eq_mul_of_eq_mul hα z,
      show ‖h z‖ ^ 2 * S - S = -((1 - ‖h z‖ ^ 2) * S) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ S)]
    nlinarith [abs_nonneg (1 - ‖h z‖ ^ 2)]
  refine ⟨hg₁, hgi, integrable_log_of_integrable_one_sub hcont (fun z ↦ (hg₀ z).ne')
    (tendsto_norm_sq_of_sectionValue_eq_mul hxlim hy₁lim hy₂lim hα) hgi,
    ((integrable_one_sub_sq_norm_sectionValue_mul_one_sub
      (integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁ hy₁sol hy₁lim)
      (continuous_sectionValue hy₂.continuous) hy₂lim).add hix).div_const 4 |>.congr
      (.of_forall fun z ↦ ?_)⟩
  rw [congrFun (laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol
    hh hh₀ hα hdense) z]
  simp only [Pi.add_apply]
  rw [sq_norm_sectionValue_eq_mul_of_eq_mul hα z]
  ring

/-- **The energy density of the ratio is integrable.** Let `x`, `y₁`, `y₂` be `C²` vortices on the
plane with `|α| → 1` at infinity, the zeros of `y₁` and `y₂` given by divisors `D₁` and `D₂`, and
let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` factor `h`. Then `‖∇ |h|²‖² / |h|²`, which
is `4 ‖∇ |h|‖²`, is integrable. -/
theorem integrable_norm_gradient_sq_div_of_sectionValue_eq_mul {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Integrable fun z ↦ ‖∇ (fun w ↦ ‖h w‖ ^ 2) z‖ ^ 2 / ‖h z‖ ^ 2 := by
  obtain ⟨hg₁, hgi, hwi, hΔwi⟩ :=
    integrable_one_sub_norm_sq_and_integrable_log_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol
      hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα
  exact integrable_norm_gradient_sq_div (hh.norm_sq ℝ)
    (fun z ↦ pow_pos (norm_pos_iff.2 (hh₀ z)) 2) hg₁ hgi hwi hΔwi

/-- **Integrability of the section defect against the clusters.** If `α_x = h α_{y₁} α_{y₂}` for
vortices `x`, `y₁`, `y₂` with `|α| → 1` at infinity and a continuous factor with `|h|² ≤ 1`, then
`(1 - |h|²)² |α_{y₁}|² |α_{y₂}|²` is integrable: it is at most
`| |α_x|² - |α_{y₁}|² |α_{y₂}|² |`. -/
theorem integrable_one_sub_sq_norm_sq_mul_of_sectionValue_eq_mul
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hh : Continuous h) (hh₁ : ∀ z, ‖h z‖ ^ 2 ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    Integrable fun z ↦
      (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) := by
  have hb : AEStronglyMeasurable (fun z ↦ 1 - ‖h z‖ ^ 2) volume :=
    (continuous_const.sub (hh.norm.pow 2)).aestronglyMeasurable
  have hb₁ : ∀ᵐ z ∂volume, ‖1 - ‖h z‖ ^ 2‖ ≤ 1 := .of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hh₁ z))]
    linarith [sq_nonneg ‖h z‖]
  exact ((integrable_sq_norm_sectionValue_sub_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hy₁lim
    hy₂lim).neg.bdd_mul hb hb₁).congr (.of_forall fun z ↦ by
      simp only [Pi.neg_apply, sq_norm_sectionValue_eq_mul_of_eq_mul hα z]
      ring)

/-- **The energy identity of a vortex against its clusters.** Let `x`, `y₁`, `y₂` be `C²` vortices
on the plane with `|α| → 1` at infinity, the zeros of `y₁` and `y₂` given by divisors `D₁` and
`D₂`, and let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` factor `h`, as for a vortex with
divisor `D₁ + D₂` (`TauCeti.Vortex.exists_contDiff_sectionValue_eq_mul_mul_of_add`). Write
`g = |h|²` and `sᵢ = |α_{yᵢ}|²`. Then

`4 ∫ ‖∇g‖² / g + ∫ (1 - g)² s₁ s₂ = ∫ (1 - g) (1 - s₁) (1 - s₂)`.

Both terms on the left are nonnegative, and `‖∇g‖² / g = 4 ‖∇ |h|‖²`. Under these hypotheses
`0 < g ≤ 1`, by the maximum principle for the ratio `h`, so the right side is at most the overlap
`∫ (1 - s₁) (1 - s₂)` of the defects of the clusters. -/
theorem four_mul_integral_norm_gradient_sq_div_add_integral_eq
    {D₁ D₂ : Multiset ℂ}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ 2 y₁) (hy₂ : ContDiff ℝ 2 y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₁lim : Tendsto (fun z ↦ 4 * (y₁ z 2 ^ 2 + y₁ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hy₂lim : Tendsto (fun z ↦ 4 * (y₂ z 2 ^ 2 + y₂ z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) :
    4 * (∫ z, ‖∇ (fun w ↦ ‖h w‖ ^ 2) z‖ ^ 2 / ‖h z‖ ^ 2) +
        ∫ z, (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) =
      ∫ z, (1 - ‖h z‖ ^ 2) *
        ((1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2)) := by
  obtain ⟨hg₁, hgi, hwi, hΔwi⟩ :=
    integrable_one_sub_norm_sq_and_integrable_log_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol
      hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα
  have hEq := integral_norm_gradient_sq_div_eq (μ := volume) (hh.norm_sq ℝ)
    (fun z ↦ pow_pos (norm_pos_iff.2 (hh₀ z)) 2) hg₁ hgi hwi hΔwi
  have hΔw := laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hh
    hh₀ hα (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂)
  have hb : AEStronglyMeasurable (fun z ↦ 1 - ‖h z‖ ^ 2) volume :=
    (continuous_const.sub (hh.continuous.norm.pow 2)).aestronglyMeasurable
  have hb₁ : ∀ᵐ z ∂volume, ‖1 - ‖h z‖ ^ 2‖ ≤ 1 := .of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hg₁ z))]
    linarith [sq_nonneg ‖h z‖]
  -- The two terms of `4 (1 - g) Δ log g = (1 - g) (1 - s₁) (1 - s₂) - (1 - g)² s₁ s₂` are
  -- integrable.
  have hA := (integrable_one_sub_sq_norm_sectionValue_mul_one_sub
    (integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁ hy₁sol hy₁lim)
    (continuous_sectionValue hy₂.continuous) hy₂lim).bdd_mul hb hb₁
  have hB := integrable_one_sub_sq_norm_sq_mul_of_sectionValue_eq_mul hx hy₁ hy₂ hxsol hy₁sol
    hy₂sol hxlim hy₁lim hy₂lim hh.continuous hg₁ hα
  have key : ∫ z, 4 * ((1 - ‖h z‖ ^ 2) * Δ (fun w ↦ Real.log (‖h w‖ ^ 2)) z) =
      (∫ z, (1 - ‖h z‖ ^ 2) * ((1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2))) -
        ∫ z, (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) := by
    rw [← integral_sub hA hB]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [congrFun hΔw z]
    ring
  rw [hEq, ← integral_const_mul, key]
  ring

/-- **Uniform energy bound for a vortex against its separated clusters.** For all degrees `m₁`
and `m₂` and every rate `0 ≤ c < 1 / 2` there is a constant `K` with the following property. Let
`y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity, and let
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C²` factor `h`. If every zero of `D₁` is at
distance at least `δ` from every zero of `D₂`, then, with `g = |h|²` and `sᵢ = |α_{yᵢ}|²`,

`4 ∫ ‖∇g‖² / g + ∫ (1 - g)² s₁ s₂ ≤ K exp (-(c δ))`.

So `|h|` is close to one in this energy, exponentially in the separation, uniformly over all
divisors of given degrees. The constant depends only on `m₁`, `m₂` and `c`. -/
theorem exists_four_mul_integral_norm_gradient_sq_div_add_integral_le_mul_exp (m₁ m₂ : ℕ)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ 2 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) →
        4 * (∫ z, ‖∇ (fun w ↦ ‖h w‖ ^ 2) z‖ ^ 2 / ‖h z‖ ^ 2) +
            ∫ z, (1 - ‖h z‖ ^ 2) ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, hK⟩ :=
    exists_integral_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp volume m₁ m₂ hc₀ hc
  refine ⟨K, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hh
    hh₀ hα δ hδ ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  have hg₁ := (integrable_one_sub_norm_sq_and_integrable_log_of_sectionValue_eq_mul hx hy₁' hy₂'
    hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα).1
  have hov₀ (z : ℂ) : 0 ≤ (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) :=
    mul_nonneg (one_sub_sq_norm_sectionValue_nonneg hy₁' hy₁sol hy₁lim z)
      (one_sub_sq_norm_sectionValue_nonneg hy₂' hy₂sol hy₂lim z)
  rw [four_mul_integral_norm_gradient_sq_div_add_integral_eq hx hy₁'
    hy₂' hxsol hy₁sol hy₂sol hxlim hy₁lim hy₂lim hD₁ hD₂ hh hh₀ hα]
  refine (integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg (sub_nonneg.2 (hg₁ z)) (hov₀ z))
    (integrable_one_sub_sq_norm_sectionValue_mul_one_sub
      (integrable_one_sub_sq_norm_sectionValue (μ := volume) hy₁' hy₁sol hy₁lim)
      (continuous_sectionValue hy₂'.continuous) hy₂lim)
    (.of_forall fun z ↦ mul_le_of_le_one_left (hov₀ z) (by linarith [sq_nonneg ‖h z‖]))).trans ?_
  exact hK y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ

end Energy

/-! ### Uniform pointwise comparison of separated clusters -/

section Pointwise

open scoped Real

variable {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- **Pointwise overlap of separated clusters.** For all degrees `m₁` and `m₂` and every rate
`0 ≤ c < 1 / 2` there is a constant `K` with the following property. Let `y₁` and `y₂` be smooth
plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero divisors `D₁` and `D₂`,
and suppose every zero of `D₁` is at distance at least `δ` from every zero of `D₂`. Then at every
point

`(1 - |α_{y₁}|²) (1 - |α_{y₂}|²) ≤ K exp (-(c δ))`.

The constant depends only on `m₁`, `m₂` and `c`, not on the vortices or on the positions of
their zeros. -/
theorem exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) ≤
          K * Real.exp (-(c * δ)) := by
  -- The excess `b - c` makes each of the `m₁` exponentials about the zeros of `D₁` at most one.
  obtain ⟨b, hcb, hK⟩ := exists_rate_one_sub_sq_norm_sectionValue_le_mul_exp hc₀ hc
  obtain ⟨K₁, hK₁₀, hK₁⟩ := hK m₁
  obtain ⟨K₂, hK₂₀, hK₂⟩ := hK m₂
  refine ⟨K₁ * K₂ * m₁,
    fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ z ↦ ?_⟩
  obtain ⟨hf₀, hf⟩ := hK₁ y₁ D₁ hy₁ hy₁sol hframe₁ hD₁
  obtain ⟨hg₀, hg⟩ := hK₂ y₂ D₂ hy₂ hy₂sol hframe₂ hD₂
  have h := mul_le_mul_exp_mul_sum_exp_of_forall_le_norm_sub hc₀ hcb hf₀ hg₀ hf hg hδ z
  have hsum : (D₁.map fun a ↦ Real.exp (-((b - c) * ‖z - a‖))).sum ≤ m₁ := by
    have h₁ := Multiset.sum_le_card_nsmul (D₁.map fun a ↦ Real.exp (-((b - c) * ‖z - a‖))) 1
      fun r hr ↦ by
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hr
        exact Real.exp_le_one_iff.2
          (neg_nonpos.2 (mul_nonneg (sub_nonneg.2 hcb.le) (norm_nonneg _)))
    rwa [Multiset.card_map, hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁, nsmul_one] at h₁
  calc _ ≤ _ := h
    _ ≤ K₁ * K₂ * Real.exp (-(c * δ)) * m₁ := by gcongr
    _ = K₁ * K₂ * m₁ * Real.exp (-(c * δ)) := by ring

/-- Off the discs of radius `√(m (16 m + 1) / (1 / 4))` about its zeros, a smooth plane vortex with
the degree-`m` end framing has `|α|² > 3 / 4`. -/
private theorem three_div_four_lt_sq_norm_sectionValue {u : ℂ → EuclideanSpace ℝ (Fin 4)} {m : ℕ}
    {D : Multiset ℂ} (hu : ContDiff ℝ ∞ u) (hsol : ∀ z, equation u z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue u z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (sectionValue u) (Multiset.count · D)) {L : ℝ}
    (hL : √(m * (16 * m + 1) / (1 / 4)) ≤ L) {z : ℂ} (hz : ∀ a ∈ D, L ≤ ‖z - a‖) :
    3 / 4 < ‖sectionValue u z‖ ^ 2 := by
  have h := one_sub_lt_normSq_of_forall_le_norm_sub hu hsol hframe hD
    (C := 16 * m + 1) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4) fun a ha ↦ hL.trans (hz a ha)
  rw [sq_norm_sectionValue]
  linarith

/-- If `|w| ≤ 1`, then `-log |w|² ≥ 0`. -/
private theorem neg_log_sq_norm_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ -Real.log (‖w‖ ^ 2) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (pow_le_one₀ (norm_nonneg _) hw))

/-- **The ratio against the comparison error.** Let `α_x = h α_{y₁} α_{y₂}` with `0 < |h| ≤ 1`,
write `u = -log |h|² ≥ 0` and `s = |α|²`, and suppose `u ≤ M`. At a point where
`s₁ s₂ ≥ 9 / 16`, `u ≤ (16 / 9) (1 + M) |s_x - s₁ s₂|`: with `t = |h|² = e^(-u)`,
`|s_x - s₁ s₂| = (1 - t) s₁ s₂` and `u ≤ (1 + u) (1 - t)`, since `1 + u ≤ e^u`. -/
private theorem neg_log_norm_sq_le_mul_abs {h : ℂ → ℂ} {M : ℝ} {z : ℂ} (hh₀ : h z ≠ 0)
    (hh₁ : ‖h z‖ ≤ 1) (hα : sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hM : -Real.log (‖h z‖ ^ 2) ≤ M)
    (hfar : 9 / 16 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) :
    -Real.log (‖h z‖ ^ 2) ≤ 16 / 9 * (1 + M) *
      |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| := by
  have ht₀ : 0 < ‖h z‖ ^ 2 := by positivity
  have ht₁ : ‖h z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hh₁
  have hq : |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| =
      (1 - ‖h z‖ ^ 2) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) := by
    simp only [hα, norm_mul, mul_pow]
    rw [abs_of_nonpos (by nlinarith)]
    ring
  have hexp : Real.exp (-Real.log (‖h z‖ ^ 2)) * ‖h z‖ ^ 2 = 1 := by
    rw [Real.exp_neg, Real.exp_log ht₀]
    exact inv_mul_cancel₀ ht₀.ne'
  have h₁ : -Real.log (‖h z‖ ^ 2) ≤ (1 + -Real.log (‖h z‖ ^ 2)) * (1 - ‖h z‖ ^ 2) := by
    nlinarith [Real.add_one_le_exp (-Real.log (‖h z‖ ^ 2))]
  have h₂ : (1 + -Real.log (‖h z‖ ^ 2)) * (1 - ‖h z‖ ^ 2) ≤ (1 + M) * (1 - ‖h z‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 ht₁)
  have hM₀ : 0 ≤ 1 + M := by linarith [Real.log_nonpos ht₀.le ht₁]
  rw [hq]
  nlinarith [mul_nonneg hM₀ (sub_nonneg.2 ht₁)]

/-- **The integral of the ratio over a ball.** In the setting of
`TauCeti.Vortex.neg_log_norm_sq_le_mul_abs`, suppose `0 < |h| ≤ 1` and `u = -log |h|² ≤ M`
everywhere, `u` is continuous, and `s₁ s₂ ≥ 9 / 16` at distance at least `L ≥ 0` from the `n` points
of `D`. Then over every ball `B`, `∫_B u ≤ M n π L² + (16 / 9) (1 + M) ∫ |s_x - s₁ s₂|`: on the
discs of radius `L` about the points of `D` the integrand is at most `M`, and off them it is at
most `(16 / 9) (1 + M) |s_x - s₁ s₂|`. -/
private theorem setIntegral_neg_log_norm_sq_le {D : Multiset ℂ} {h : ℂ → ℂ} {L M : ℝ}
    (hh : Continuous fun z ↦ -Real.log (‖h z‖ ^ 2)) (hh₀ : ∀ z, h z ≠ 0) (hh₁ : ∀ z, ‖h z‖ ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hL : 0 ≤ L) (hfar : ∀ z, (∀ a ∈ D, L ≤ ‖z - a‖) →
      9 / 16 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2)
    (hM : ∀ z, -Real.log (‖h z‖ ^ 2) ≤ M)
    (hq : Integrable fun z ↦
      |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|)
    (z₀ : ℂ) (R : ℝ) :
    ∫ z in Metric.ball z₀ R, -Real.log (‖h z‖ ^ 2) ≤ M * (Multiset.card D * (π * L ^ 2)) +
      16 / 9 * (1 + M) *
        ∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| := by
  set q : ℂ → ℝ := fun z ↦
    |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|
  have hM₀ : 0 ≤ M := (neg_log_sq_norm_nonneg (hh₁ 0)).trans (hM 0)
  set N : Set ℂ := ⋃ a ∈ D.toFinset, Metric.ball a L
  have hNm : MeasurableSet N := (isOpen_biUnion fun a _ ↦ Metric.isOpen_ball).measurableSet
  have hNfin : volume N < ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun a _ ↦ measure_ball_lt_top)
  -- The discs have total area at most `n π L²`.
  have hN : volume.real N ≤ Multiset.card D * (π * L ^ 2) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simp only [Complex.volume_real_ball _ hL, Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact Nat.cast_le.2 (Multiset.toFinset_card_le D)
  have hpt (z : ℂ) :
      -Real.log (‖h z‖ ^ 2) ≤ N.indicator (fun _ ↦ M) z + 16 / 9 * (1 + M) * q z := by
    by_cases hz : z ∈ N
    · rw [Set.indicator_of_mem hz]
      linarith [hM z, (by positivity : 0 ≤ 16 / 9 * (1 + M) * q z)]
    rw [Set.indicator_of_notMem hz, zero_add]
    refine neg_log_norm_sq_le_mul_abs (hh₀ z) (hh₁ z) (hα z) (hM z) (hfar z fun a ha ↦ ?_)
    simp only [N, Set.mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hz
    simpa [dist_eq_norm] using hz a (Multiset.mem_toFinset.2 ha)
  have hiN : Integrable (N.indicator fun _ ↦ M) (volume.restrict (Metric.ball z₀ R)) :=
    ((integrableOn_const hNfin.ne).integrable_indicator hNm).restrict
  calc ∫ z in Metric.ball z₀ R, -Real.log (‖h z‖ ^ 2)
      ≤ ∫ z in Metric.ball z₀ R, (N.indicator (fun _ ↦ M) z + 16 / 9 * (1 + M) * q z) :=
        setIntegral_mono ((hh.continuousOn.integrableOn_compact
          (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall)
          (hiN.add (hq.const_mul _).restrict) hpt
    _ = volume.real (N ∩ Metric.ball z₀ R) * M +
          16 / 9 * (1 + M) * ∫ z in Metric.ball z₀ R, q z := by
        rw [integral_add hiN (hq.const_mul _).restrict, integral_indicator_const _ hNm,
          measureReal_restrict_apply hNm, smul_eq_mul, integral_const_mul]
    _ ≤ volume.real N * M + 16 / 9 * (1 + M) * ∫ z, q z :=
        add_le_add (mul_le_mul_of_nonneg_right
          (measureReal_mono Set.inter_subset_left hNfin.ne) hM₀)
          (mul_le_mul_of_nonneg_left (setIntegral_le_integral hq
            (.of_forall fun z ↦ abs_nonneg _)) (by positivity))
    _ ≤ M * (Multiset.card D * (π * L ^ 2)) + 16 / 9 * (1 + M) * ∫ z, q z := by
        rw [mul_comm _ M]
        gcongr

/-- **The mean-value step.** Let `α_x = h α_{y₁} α_{y₂}` with `|h| ≤ 1` and
`Δ log |h|² = (|h|² s₁ s₂ - s₁ - s₂ + 1) / 4`, where `s = |α|²`, and write `u = -log |h|² ≥ 0`.
Suppose the overlap `(1 - s₁) (1 - s₂)` is at most `ε` everywhere, `s₁ s₂ ≥ 9 / 16` at distance at
least `L ≥ 0` from the `n` points of `D`, and `u ≤ M`. Then, with `S = 2 n L² + 1`,

`u z₀ ≤ M / 2 + (16 / 9) (1 + M) ∫ |s_x - s₁ s₂| / (π S) + ε S / 32`

at every point `z₀`. Indeed `Δ u ≥ -ε / 4`, so the mean-value inequality on the ball of radius
`√S` about `z₀`, of area `π S`, bounds `u z₀` by the average of `u` plus `ε S / 32`. The discs of
radius `L` about the points of `D` fill at most half of the ball, so
`TauCeti.Vortex.setIntegral_neg_log_norm_sq_le` bounds that average. -/
private theorem neg_log_norm_sq_le {D : Multiset ℂ} {h : ℂ → ℂ} {L M ε : ℝ}
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0) (hh₁ : ∀ z, ‖h z‖ ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hΔ : Δ (fun z ↦ Real.log (‖h z‖ ^ 2)) = fun z ↦
      (‖h z‖ ^ 2 * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) -
        ‖sectionValue y₁ z‖ ^ 2 - ‖sectionValue y₂ z‖ ^ 2 + 1) / 4)
    (hover : ∀ z, (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) ≤ ε)
    (hL : 0 ≤ L) (hfar : ∀ z, (∀ a ∈ D, L ≤ ‖z - a‖) →
      9 / 16 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2)
    (hM : ∀ z, -Real.log (‖h z‖ ^ 2) ≤ M)
    (hq : Integrable fun z ↦
      |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|)
    (z₀ : ℂ) :
    -Real.log (‖h z₀‖ ^ 2) ≤ M / 2 + 16 / 9 * (1 + M) *
      (∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|) /
        (π * (2 * Multiset.card D * L ^ 2 + 1)) +
      ε * (2 * Multiset.card D * L ^ 2 + 1) / 32 := by
  set n : ℝ := (Multiset.card D : ℝ)
  set S : ℝ := 2 * n * L ^ 2 + 1
  set u : ℂ → ℝ := -fun z ↦ Real.log (‖h z‖ ^ 2)
  set I : ℝ := ∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|
  have hR : √S ^ 2 = S := Real.sq_sqrt (by positivity)
  have ht₀ (z : ℂ) : 0 < ‖h z‖ ^ 2 := by have := hh₀ z; positivity
  have hM₀ : 0 ≤ M := (neg_log_sq_norm_nonneg (hh₁ z₀)).trans (hM z₀)
  have hu : ContDiff ℝ 2 u := ((hh.norm_sq ℝ).log fun z ↦ (ht₀ z).ne').neg
  -- Since `|h| ≤ 1`, `Δ u = ((1 - |h|²) s₁ s₂ - (1 - s₁) (1 - s₂)) / 4 ≥ -ε / 4`.
  have hΔu (z : ℂ) : -(ε / 4) ≤ Δ u z := by
    rw [laplacian_neg, Pi.neg_apply, hΔ]
    have := hover z
    nlinarith [mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg _) (hh₁ z)))
      (by positivity : 0 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2)]
  have hmv := mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume) (x₀ := z₀) (R := √S)
    hu.contDiffOn hu.continuous.continuousOn fun z _ ↦ hΔu z
  have hball : volume.real (Metric.ball z₀ √S) = π * S := by
    rw [Complex.volume_real_ball z₀ (Real.sqrt_nonneg _), hR]
  have hint : ∫ z in Metric.ball z₀ √S, u z ≤ M * (n * (π * L ^ 2)) + 16 / 9 * (1 + M) * I :=
    setIntegral_neg_log_norm_sq_le hu.continuous hh₀ hh₁ hα hL hfar hM hq z₀ √S
  rw [Complex.finrank_real_complex, hball, hR, Nat.cast_ofNat] at hmv
  -- The discs cover at most half of the ball: `M n π L² ≤ π S M / 2`. Divide by `π S`.
  have hπS : 0 < π * S := by positivity
  have hdisc : M * (n * (π * L ^ 2)) ≤ π * S * (M / 2) := by
    simp only [S]; nlinarith [Real.pi_pos]
  have hX : 16 / 9 * (1 + M) * I / (π * S) * (π * S) = 16 / 9 * (1 + M) * I :=
    div_mul_cancel₀ _ hπS.ne'
  have hkey : π * S * u z₀ ≤ π * S * (M / 2 + 16 / 9 * (1 + M) * I / (π * S) + ε * S / 32) := by
    linarith
  exact le_of_mul_le_mul_left hkey hπS

/-- **Absorbing the supremum.** Let `α_x = h α_{y₁} α_{y₂}` with `h` continuous, `0 < |h| ≤ 1` and
`log |h|² → 0` at infinity, and suppose that every bound `M` of `u = -log |h|²` satisfies
`u ≤ M / 2 + A (1 + M) ε + B ε` everywhere, with `B ≥ 0` and `ε > 0`. Then
`(1 - 4 (A + B) ε) |α_{y₁}|² |α_{y₂}|² ≤ |α_x|²`. Indeed, for the supremum `M` of `u`, the
hypothesis gives `M ≤ 4 (A + B) ε` when `A ε ≤ 1 / 4`, and `|h|² = e^(-u) ≥ 1 - M`; when
`A ε > 1 / 4` the left side is nonpositive. -/
private theorem one_sub_mul_mul_le_sq_norm_sectionValue {h : ℂ → ℂ} {A B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (hh : Continuous h) (hh₀ : ∀ z, h z ≠ 0)
    (hh₁ : ∀ z, ‖h z‖ ≤ 1)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hlim : Tendsto (fun z ↦ Real.log (‖h z‖ ^ 2)) (cocompact ℂ) (𝓝 0))
    (hstep : ∀ M, (∀ z, -Real.log (‖h z‖ ^ 2) ≤ M) →
      ∀ z, -Real.log (‖h z‖ ^ 2) ≤ M / 2 + A * (1 + M) * ε + B * ε) (z : ℂ) :
    (1 - 4 * (A + B) * ε) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
      ‖sectionValue x z‖ ^ 2 := by
  set u : ℂ → ℝ := fun z ↦ -Real.log (‖h z‖ ^ 2)
  have ht₀ (z : ℂ) : 0 < ‖h z‖ ^ 2 := by have := hh₀ z; positivity
  have hu₀ (z : ℂ) : 0 ≤ u z := neg_log_sq_norm_nonneg (hh₁ z)
  -- `u` is continuous and tends to zero at infinity, so it has a finite supremum `M ≥ 0`.
  have hbdd : BddAbove (Set.range u) := by
    let g : ZeroAtInftyContinuousMap ℂ ℝ :=
      ⟨⟨u, ((hh.norm.pow 2).log fun z ↦ (ht₀ z).ne').neg⟩,
        by simpa only [neg_zero] using hlim.neg⟩
    exact g.isBounded_range.bddAbove
  set M : ℝ := ⨆ z, u z
  have hM (z : ℂ) : u z ≤ M := le_ciSup hbdd z
  have hM₀ : 0 ≤ M := (hu₀ z).trans (hM z)
  have hMle : M ≤ M / 2 + A * (1 + M) * ε + B * ε := ciSup_le (hstep M hM)
  have hs : 0 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 := by positivity
  rcases le_or_gt (A * ε) (1 / 4) with hAε | hAε
  · -- Then `M ≤ 4 (A + B) ε`, and `|α_x|² = e^(-u) s₁ s₂ ≥ (1 - M) s₁ s₂` with `s = |α|²`.
    have hMε : M ≤ 4 * (A + B) * ε := by nlinarith
    have ht : 1 - 4 * (A + B) * ε ≤ ‖h z‖ ^ 2 := by
      have h₁ := Real.add_one_le_exp (-u z)
      rw [neg_neg, Real.exp_log (ht₀ z)] at h₁
      linarith [hM z]
    rw [hα z, norm_mul, norm_mul, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right ht hs
  · -- Otherwise `1 - 4 (A + B) ε < 0` and the bound is trivial.
    have h₁ : 1 - 4 * (A + B) * ε ≤ 0 := by nlinarith [mul_nonneg hB hε.le]
    exact (mul_nonpos_of_nonpos_of_nonneg h₁ hs).trans (by positivity)

/-- **Uniform relative comparison of a vortex with its separated clusters.** For all degrees `m₁`
and `m₂` and every rate `0 ≤ c < 1 / 2` there is a constant `K` with the following property. Let
`y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity and zero divisor
`D₁ + D₂`, and suppose every zero of `D₁` is at distance at least `δ` from every zero of `D₂`.
Then at every point

`(1 - K exp (-(c δ))) |α_{y₁}|² |α_{y₂}|² ≤ |α_x|²`.

Together with `|α_x| ≤ |α_{y₁}| |α_{y₂}|` (`TauCeti.Vortex.norm_sectionValue_le_mul_of_add`), this
says that `|α_x|²` is the product `|α_{y₁}|² |α_{y₂}|²` up to a factor exponentially close to one,
also near the zeros, where both sides vanish. The constant depends only on `m₁`, `m₂` and `c`,
not on the vortices or on the positions of their zeros. -/
theorem exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        (1 - K * Real.exp (-(c * δ))) * (‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2) ≤
          ‖sectionValue x z‖ ^ 2 := by
  obtain ⟨KI, hKI⟩ := exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp m₁ m₂ hc₀ hc
  obtain ⟨Kg, hKg⟩ := exists_one_sub_sq_norm_sectionValue_mul_one_sub_le_mul_exp m₁ m₂ hc₀ hc
  set L : ℝ := max √(m₁ * (16 * m₁ + 1) / (1 / 4)) √(m₂ * (16 * m₂ + 1) / (1 / 4))
  set S : ℝ := 2 * ((m₁ + m₂ : ℕ) : ℝ) * L ^ 2 + 1
  set A : ℝ := 16 / 9 * max KI 0 / (π * S)
  set B : ℝ := max Kg 0 * S / 32
  refine ⟨4 * (A + B), fun x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD
    hD₁ hD₂ δ hδ z ↦ ?_⟩
  set ε : ℝ := Real.exp (-(c * δ))
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  obtain ⟨h, hh, hh₀, hh₁, hα, hlim, hΔ⟩ := exists_ratio_of_add hx hy₁' hy₂' hxsol hy₁sol hy₂sol
    hxlim hy₁lim hy₂lim hD hD₁ hD₂
  -- The inputs of the mean-value step: the pointwise overlap bound, `s₁ s₂ ≥ 9 / 16` away from
  -- the zeros, and the `L¹` bound.
  have hover (z : ℂ) : (1 - ‖sectionValue y₁ z‖ ^ 2) * (1 - ‖sectionValue y₂ z‖ ^ 2) ≤
      max Kg 0 * ε :=
    (hKg y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ δ hδ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfar (z : ℂ) (hz : ∀ a ∈ D₁ + D₂, L ≤ ‖z - a‖) :
      9 / 16 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2 := by
    have h₁ := three_div_four_lt_sq_norm_sectionValue hy₁ hy₁sol hframe₁ hD₁ (le_max_left _ _)
      fun a ha ↦ hz a (Multiset.mem_add.2 (Or.inl ha))
    have h₂ := three_div_four_lt_sq_norm_sectionValue hy₂ hy₂sol hframe₂ hD₂ (le_max_right _ _)
      fun a ha ↦ hz a (Multiset.mem_add.2 (Or.inr ha))
    nlinarith
  have hI : (∫ z, |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2|) ≤
      max KI 0 * ε :=
    (hKI x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ hδ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hcard : (Multiset.card (D₁ + D₂) : ℝ) = ((m₁ + m₂ : ℕ) : ℝ) := by
    rw [Multiset.card_add, hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁,
      hD₂.card_eq_of_tendsto_mul_inv_pow hframe₂]
  -- The mean-value step bounds `u = -log |h|²` by `M / 2 + A (1 + M) ε + B ε` for every bound `M`.
  refine one_sub_mul_mul_le_sq_norm_sectionValue (by positivity) (Real.exp_pos _)
    hh.continuous hh₀ hh₁ hα hlim (fun M hM z₀ ↦ ?_) z
  have hM₀ : 0 ≤ M := (neg_log_sq_norm_nonneg (hh₁ z₀)).trans (hM z₀)
  have h₀ := neg_log_norm_sq_le hh hh₀ hh₁ hα hΔ hover (le_max_of_le_left (Real.sqrt_nonneg _))
    hfar hM (integrable_sq_norm_sectionValue_sub_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hxlim
      hy₁lim hy₂lim).abs z₀
  rw [hcard] at h₀
  calc -Real.log (‖h z₀‖ ^ 2) ≤ _ := h₀
    _ ≤ M / 2 + 16 / 9 * (1 + M) * (max KI 0 * ε) / (π * S) + max Kg 0 * ε * S / 32 := by
        refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hI ?_) (by positivity))) le_rfl
        linarith
    _ = M / 2 + A * (1 + M) * ε + B * ε := by simp only [A, B]; ring

/-- **Uniform pointwise comparison of a vortex with its separated clusters.** For all degrees `m₁`
and `m₂` and every rate `0 ≤ c < 1 / 2` there is a constant `K` with the following property. Let
`y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and zero
divisors `D₁` and `D₂`, let `x` be a `C²` vortex with `|α| → 1` at infinity and zero divisor
`D₁ + D₂`, and suppose every zero of `D₁` is at distance at least `δ` from every zero of `D₂`.
Then at every point

`| |α_x|² - |α_{y₁}|² |α_{y₂}|² | ≤ K exp (-(c δ))`.

This is the uniform counterpart of the `L¹` comparison
`TauCeti.Vortex.exists_integral_abs_sq_norm_sectionValue_sub_mul_le_mul_exp`. The constant depends
only on `m₁`, `m₂` and `c`, not on the vortices or on the positions of their zeros. -/
theorem exists_abs_sq_norm_sectionValue_sub_mul_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : c < 1 / 2) :
    ∃ K, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (Multiset.count · (D₁ + D₂)) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        |‖sectionValue x z‖ ^ 2 - ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2| ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, hK⟩ := exists_one_sub_mul_exp_mul_le_sq_norm_sectionValue m₁ m₂ hc₀ hc
  refine ⟨max K 0, fun x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁
    hD₂ δ hδ z ↦ ?_⟩
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hy₁lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hy₂lim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  have hlow := hK x y₁ y₂ D₁ D₂ hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD hD₁ hD₂ δ
    hδ z
  have hup := pow_le_pow_left₀ (norm_nonneg _) (norm_sectionValue_le_mul_of_add hx hy₁' hy₂' hxsol
    hy₁sol hy₂sol hxlim hy₁lim hy₂lim hD hD₁ hD₂ z) 2
  rw [mul_pow] at hup
  -- `|α_{y₁}|² |α_{y₂}|² - |α_x|² ≤ K ε |α_{y₁}|² |α_{y₂}|² ≤ max K 0 ε`, as `|α_{y_i}| ≤ 1`.
  have hs := sq_norm_sectionValue_mul_sq_norm_sectionValue_le_one hy₁' hy₂' hy₁sol hy₂sol hy₁lim
    hy₂lim z
  have hε : 0 ≤ max K 0 * Real.exp (-(c * δ)) := by positivity
  rw [abs_of_nonpos (sub_nonpos.2 hup)]
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos (-(c * δ))).le,
    mul_le_mul_of_nonneg_left hs hε, mul_nonneg hε (by positivity :
      0 ≤ ‖sectionValue y₁ z‖ ^ 2 * ‖sectionValue y₂ z‖ ^ 2)]

end Pointwise

end TauCeti.Vortex
