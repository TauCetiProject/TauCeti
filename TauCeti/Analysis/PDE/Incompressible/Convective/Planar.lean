/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Comp

/-!
# The convective term of a field in `H²` in dimension two

Let `E` be a real inner product space of dimension two with its Lebesgue measure. This file
bounds the convective term `(b · ∇) v = V (b)` of the Navier–Stokes equations in `L²` when `v` has
two derivatives in `L²`, and derives the nonlinear part of the `H¹` energy estimate in the plane.

Ladyzhenskaya's inequality for fields of operators, `‖V‖₄² ≤ 4 ‖V‖₂ ‖W‖₂` for `V` with weak
derivative `W` (`TauCeti.HasWeakFDerivOn.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two`), together
with Hölder's inequality `‖V (b)‖₂ ≤ ‖V‖₄ ‖b‖₄`, bounds the convective term
(`TauCeti.eLpNorm_apply_sq_le_of_finrank_eq_two`):

`‖V (b)‖₂² ≤ 4 ‖b‖₄² ‖V‖₂ ‖W‖₂`.

For the derivative `U` and the Hessian `V` of a field `u ∈ H²`, with `Δu = ∑ᵢ V (eᵢ) (eᵢ)`, the
Hessian is controlled by the Laplacian
(`TauCeti.HasWeakFDerivOn.eLpNorm_le_eLpNorm_sum_apply_apply`), and the Cauchy–Schwarz and Young
inequalities, through the dimension-independent absorption
`TauCeti.two_mul_abs_integral_inner_le_of_sq_le_mul`, absorb the convective term into the
dissipation (`TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_two`): for every `ν > 0`,

`2 |∫ ⟪(b · ∇) u, Δu⟫| ≤ ν ‖Δu‖₂² + 32 ν⁻³ ‖b‖₄⁴ ‖∇u‖₂²`.

For `b = u` Ladyzhenskaya's inequality turns the last term into `32 ν⁻³ ‖u‖₂² ‖∇u‖₂⁴`. This is
the bound behind the global `H¹` estimate of the two-dimensional Navier–Stokes equations, and it
applies equally to a mollified transporting field `b = ρ ⋆ u`, since `‖ρ ⋆ u‖₄ ≤ ‖ρ‖₁ ‖u‖₄`.

## Main statements

* `TauCeti.eLpNorm_apply_sq_le_of_finrank_eq_two`: the `L²` bound of the convective term.
* `TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_two`: the convective term against
  the Laplacian, absorbed into the dissipation.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, Gordon and
  Breach, 1969, Chapter 1, §1, Lemma 1, and Chapter 6, §4.
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016, §6.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal NNReal InnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [Fintype ι]

/-- **The convective term of a field in `H²`**, in dimension two. Let `V ∈ L²`, a field of
operators `E →L[ℝ] F`, have a weak derivative `W ∈ L²`, and let `b` be strongly measurable. Then
the convective term `(b · ∇) v = V (b)` satisfies

`‖V (b)‖₂² ≤ 4 ‖b‖₄² ‖V‖₂ ‖W‖₂`

with pointwise operator norms. When `V` and `W` are the derivative and the Hessian of a field
`v ∈ H²`, this is `‖(b · ∇) v‖₂² ≤ 4 ‖b‖₄² ‖∇v‖₂ ‖∇²v‖₂`. -/
theorem eLpNorm_apply_sq_le_of_finrank_eq_two (hE : finrank ℝ E = 2) {V : E → E →L[ℝ] F}
    {W : E → E →L[ℝ] E →L[ℝ] F} {b : E → E} (hV : HasWeakFDerivOn volume ⊤ V W)
    (hV2 : MemLp V 2) (hW2 : MemLp W 2) (hb : AEStronglyMeasurable b volume) :
    eLpNorm (fun x ↦ V x (b x)) 2 volume ^ 2 ≤
      4 * eLpNorm b 4 volume ^ 2 * (eLpNorm V 2 volume * eLpNorm W 2 volume) := by
  have hH := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2) (μ := volume)
    (fun (A : E →L[ℝ] F) (y : E) ↦ A y) 1 isBoundedBilinearMap_apply.continuous
    hV2.aestronglyMeasurable hb (ae_of_all _ fun x ↦ by simpa using (V x).le_opNorm (b x))
  rw [ENNReal.coe_one, one_mul] at hH
  calc eLpNorm (fun x ↦ V x (b x)) 2 volume ^ 2
      ≤ (eLpNorm V 4 volume * eLpNorm b 4 volume) ^ 2 := pow_le_pow_left₀ zero_le hH 2
    _ = eLpNorm b 4 volume ^ 2 * eLpNorm V 4 volume ^ 2 := by ring
    _ ≤ eLpNorm b 4 volume ^ 2 * (4 * (eLpNorm V 2 volume * eLpNorm W 2 volume)) := by
        gcongr
        exact hV.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two hE hV2 hW2
    _ = _ := by ring

omit [CompleteSpace F] in
/-- **The convective term against the Laplacian**, in dimension two. Let `u : E → F`, with values
in a finite-dimensional real inner product space, have a weak derivative `U ∈ L²` with a weak
derivative `V ∈ L²`, let `Δu = ∑ᵢ V (eᵢ) (eᵢ)` in an orthonormal basis `(eᵢ)`, and let `b : E → E`
lie in `L⁴`. For every `ν > 0`,

`2 |∫ ⟪(b · ∇) u, Δu⟫| ≤ ν ‖Δu‖₂² + 32 ν⁻³ ‖b‖₄⁴ ‖U‖₂²`.

For `F = E` and `b = u`, Ladyzhenskaya's inequality `‖u‖₄² ≤ ‖u‖₂ ‖U‖₂` makes the last term
`32 ν⁻³ ‖u‖₂² ‖U‖₂⁴`: this is the nonlinear part of the energy estimate
`d/dt ‖∇u‖₂² + ν ‖Δu‖₂² ≤ 32 ν⁻³ ‖u‖₂² ‖∇u‖₂⁴` of the two-dimensional Navier–Stokes equations. -/
theorem two_mul_abs_integral_inner_apply_le_of_finrank_eq_two [FiniteDimensional ℝ F]
    (hE : finrank ℝ E = 2) {ν : ℝ} (hν : 0 < ν) {u : E → F} {b : E → E} {U : E → E →L[ℝ] F}
    {V : E → E →L[ℝ] E →L[ℝ] F}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hU : HasWeakFDerivOn volume ⊤ U V) (hU2 : MemLp U 2)
    (hV2 : MemLp V 2) (hb : MemLp b 4) (e : OrthonormalBasis ι ℝ E) :
    2 * |∫ x, ⟪U x (b x), ∑ i, V x (e i) (e i)⟫_ℝ| ≤
      ν * (eLpNorm (fun x ↦ ∑ i, V x (e i) (e i)) 2 volume).toReal ^ 2 +
        32 / ν ^ 3 * (eLpNorm b 4 volume).toReal ^ 4 * (eLpNorm U 2 volume).toReal ^ 2 := by
  set Δ : E → F := fun x ↦ ∑ i, V x (e i) (e i)
  have hΔ : MemLp Δ 2 volume := hV2.sum_apply_apply e
  -- The Hessian is controlled by the Laplacian: `‖V‖₂ ≤ ‖Δu‖₂`.
  have hw := hu.eLpNorm_le_eLpNorm_sum_apply_apply hU hU2 hV2 e
  -- `‖(b · ∇) u‖₂² ≤ 4 ‖b‖₄² ‖U‖₂ ‖Δu‖₂`, all finite.
  have hB : eLpNorm (fun x ↦ U x (b x)) 2 volume ^ 2 ≤
      4 * eLpNorm b 4 volume ^ 2 * (eLpNorm U 2 volume * eLpNorm Δ 2 volume) := by
    refine (eLpNorm_apply_sq_le_of_finrank_eq_two hE hU hU2 hV2 hb.aestronglyMeasurable).trans ?_
    gcongr
  have hfin : 4 * eLpNorm b 4 volume ^ 2 * (eLpNorm U 2 volume * eLpNorm Δ 2 volume) ≠ ∞ := by
    have := hb.eLpNorm_ne_top
    have := hU2.eLpNorm_ne_top
    have := hΔ.eLpNorm_ne_top
    finiteness
  have hNfin : eLpNorm (fun x ↦ U x (b x)) 2 volume ≠ ∞ := by
    intro h
    rw [h, ENNReal.top_pow two_ne_zero] at hB
    exact hfin (top_le_iff.1 hB)
  have hN := ENNReal.toReal_mono hfin hB
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hN
  -- Cauchy–Schwarz and Young's inequality, with `A = 4 ‖b‖₄² ‖U‖₂`.
  refine (two_mul_abs_integral_inner_le_of_sq_le_mul hν hNfin hΔ.eLpNorm_ne_top
    (A := 4 * (eLpNorm b 4 volume).toReal ^ 2 * (eLpNorm U 2 volume).toReal)
    (hN.trans_eq (by ring))).trans_eq ?_
  ring

end TauCeti
