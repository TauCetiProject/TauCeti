/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.Inv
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

For the convective term of a divergence-free field `u ∈ H²` itself the nonlinear term vanishes
(`TauCeti.IsSolenoidalOn.integral_inner_apply_sum_apply_apply_eq_zero_of_finrank_eq_two`):

`∫ ⟪(u · ∇) u, Δu⟫ = 0`.

The field `x ↦ ∑ᵢ ⟪(u · ∇) u, ∂ᵢu⟫ eᵢ` is integrable with integrable weak divergence
`∑ᵢ ⟪∂ᵢ((u · ∇) u), ∂ᵢu⟫ + ⟪(u · ∇) u, Δu⟫`, so the integral of that divergence vanishes
(`TauCeti.HasWeakDivergenceOn.integral_eq_zero`). By the symmetry of the Hessian,
`∂ᵢ((u · ∇) u) = (u · ∇) ∂ᵢu + ∇u (∂ᵢu)`. The terms `⟪(u · ∇) ∂ᵢu, ∂ᵢu⟫` integrate to zero
because `u` is divergence-free (`TauCeti.IsSolenoidalOn.integral_inner_apply_self_eq_zero`), and
the terms `⟪∇u (∂ᵢu), ∂ᵢu⟫` add up to `trace ((∇u)⋆ (∇u)²)`, which vanishes pointwise for the
trace-free operator `∇u` of a plane (`ContinuousLinearMap.trace_star_mul_mul_eq_zero`). This is
the cancellation behind the `H¹` energy identity of the two-dimensional Navier–Stokes equations,
in which the enstrophy `‖∇u‖₂²` decreases.

## Main statements

* `TauCeti.eLpNorm_apply_sq_le_of_finrank_eq_two`: the `L²` bound of the convective term.
* `TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_two`: the convective term against
  the Laplacian, absorbed into the dissipation.
* `TauCeti.IsSolenoidalOn.integral_inner_apply_sum_apply_apply_eq_zero_of_finrank_eq_two`: for a
  divergence-free field the convective term is orthogonal to the Laplacian.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, Gordon and
  Breach, 1969, Chapter 1, §1, Lemma 1, and Chapter 6, §4.
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016, §6.1.
* R. Temam, *Infinite-Dimensional Dynamical Systems in Mechanics and Physics*, 2nd ed., Springer,
  1997, Chapter III (the orthogonality `b(u, u, Au) = 0` for space-periodic flows in two
  dimensions).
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

/-! ### Orthogonality of the convective term and the Laplacian -/

section Cancellation

variable {u : E → E} {U : E → E →L[ℝ] E} {V : E → E →L[ℝ] E →L[ℝ] E}

/-- The weak derivative along `e` of `x ↦ ⟪U x (u x), U x e⟫`, for a field `u ∈ L⁴` with
derivative `U ∈ L⁴` and Hessian `V ∈ L²`. -/
private theorem hasWeakLineDerivOn_inner_apply (hu : HasWeakFDerivOn volume ⊤ u U)
    (hU : HasWeakFDerivOn volume ⊤ U V) (hu4 : MemLp u 4) (hU4 : MemLp U 4) (hV2 : MemLp V 2)
    (e : E) :
    HasWeakLineDerivOn volume ⊤ (fun x ↦ ⟪U x (u x), U x e⟫_ℝ)
      (fun x ↦ ⟪V x e (u x) + U x (U x e), U x e⟫_ℝ + ⟪U x (u x), V x e e⟫_ℝ) e := by
  set r : ℝ≥0∞ := (4⁻¹ + 2⁻¹)⁻¹
  have : ENNReal.HolderTriple 2 4 r := by
    rw [show r = (2⁻¹ + 4⁻¹)⁻¹ by rw [add_comm]]
    exact .of 2 4
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h44 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ ≤ 1 := by
    rw [ENNReal.inv_four_add_inv_four]
    exact ENNReal.inv_le_one.2 (by norm_num)
  have h24 : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ ≤ 1 := calc
    (2 : ℝ≥0∞)⁻¹ + 4⁻¹ ≤ 2⁻¹ + 2⁻¹ := add_le_add_right (ENNReal.inv_le_inv.2 (by norm_num)) _
    _ = 1 := ENNReal.inv_two_add_inv_two
  set A := ContinuousLinearMap.id ℝ (E →L[ℝ] E)
  have hVe : MemLp (fun x ↦ V x e) 2 := hV2.apply e
  have hUe : MemLp (fun x ↦ U x e) 4 := (ContinuousLinearMap.apply ℝ E e).comp_memLp' hU4
  -- The derivative of `U (u)` along `e` is `V e (u) + U (U e)`, in `Lʳ` with `1/r = 1/4 + 1/2`
  -- on compact sets.
  have hy := (hU.hasWeakLineDerivOn e).bilin_of_memLp A (p := 4) (p' := 2) (q := 4) (q' := 4)
    (by simp) (by simp) (by simp) (by simp) h44 h24 h44 (hu.hasWeakLineDerivOn e)
    (fun K _ _ ↦ hU4.restrict K) (fun K _ _ ↦ hVe.restrict K) (fun K _ _ ↦ hu4.restrict K)
    (fun K _ _ ↦ hUe.restrict K)
  have hY (K : Set E) (hK : IsCompact K) :
      MemLp (fun x ↦ A (V x e) (u x) + A (U x) (U x e)) r (volume.restrict K) := by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact ((A.memLp_of_bilin r hVe hu4).restrict K).add
      (((A.memLp_of_bilin 2 hU4 hUe).restrict K).mono_exponent (ENNReal.HolderTriple.le 2 4 r))
  have hψ := hy.bilin_of_memLp (innerSL ℝ) (p := 2) (p' := r) (q := 4) (q' := 2) (by simp)
    (by simp [r]) (by simp) (by simp) h24 (ENNReal.HolderConjugate.inv_add_inv_eq_one r 4).le
    ENNReal.inv_two_add_inv_two.le
    ((hU.hasWeakLineDerivOn e).clm_comp (ContinuousLinearMap.apply ℝ E e))
    (fun K _ _ ↦ (A.memLp_of_bilin 2 hU4 hu4).restrict K) (fun K hK _ ↦ hY K hK)
    (fun K _ _ ↦ hUe.restrict K) (fun K _ _ ↦ (hV2.apply_apply e e).restrict K)
  have hB (a b : E) : innerSL ℝ a b = ⟪a, b⟫_ℝ := innerSL_apply_apply (𝕜 := ℝ) a b
  simpa only [hB, inner_add_left, A, ContinuousLinearMap.id_apply, ContinuousLinearMap.apply_apply]
    using hψ

/-- For a divergence-free field `u`, `∫ ⟪V e (u), U e⟫ = 0`: by the symmetry of the Hessian
`V e (u) = V (u) e` is the convective derivative of the column `U e`, and the convective form
vanishes on its diagonal. -/
private theorem integral_inner_apply_apply_eq_zero (hdiv : IsSolenoidalOn volume ⊤ u)
    (hu : HasWeakFDerivOn volume ⊤ u U) (hU : HasWeakFDerivOn volume ⊤ U V) (hu4 : MemLp u 4)
    (hU2 : MemLp U 2) (hU4 : MemLp U 4) (hV2 : MemLp V 2) (e : E) :
    ∫ x, ⟪V x e (u x), U x e⟫_ℝ = 0 := by
  have hsym : ∀ᵐ x ∂volume, (V x).flip = V x := by simpa using hu.ae_flip_eq hU
  set L := ContinuousLinearMap.apply ℝ E e
  have hL : ‖L‖ ≤ ‖e‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) fun T ↦ by
      rw [ContinuousLinearMap.apply_apply, mul_comm]
      exact T.le_opNorm e
  -- `ContinuousLinearMap.comp_memLp'` does not apply on the doubly nested operator space: its two
  -- topologies do not unify because `nhds` is not exposed, so the bound is proved by hand.
  have hZ2 : MemLp (fun x ↦ L.comp (V x)) 2 :=
    hV2.of_le_mul (c := ‖e‖)
      ((continuous_const.clm_comp continuous_id).comp_aestronglyMeasurable
        hV2.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (L.opNorm_comp_le (V x)).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
  have h := hdiv.integral_inner_apply_self_eq_zero (hU.clm_comp L) hu4 (L.comp_memLp' hU2)
    (L.comp_memLp' hU4) hZ2
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hsym] with x hx
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [← hx, ContinuousLinearMap.flip_apply, hx]

/-- Ladyzhenskaya's inequality puts a field `u ∈ L²` with derivative `U ∈ L²` and Hessian
`V ∈ L²` in `L⁴`, with `U ∈ L⁴`. -/
private theorem memLp_four_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (hu : HasWeakFDerivOn volume ⊤ u U) (hU : HasWeakFDerivOn volume ⊤ U V) (hu2 : MemLp u 2)
    (hU2 : MemLp U 2) (hV2 : MemLp V 2) : MemLp u 4 ∧ MemLp U 4 :=
  ⟨memLp_iff.2 ((ENNReal.pow_lt_top_iff.1
    ((hu.eLpNorm_four_sq_le_of_finrank_eq_two hE hu2 hU2).trans_lt
      (ENNReal.mul_lt_top hu2.eLpNorm_lt_top hU2.eLpNorm_lt_top))).resolve_right two_ne_zero),
  memLp_iff.2 ((ENNReal.pow_lt_top_iff.1
    ((hU.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two hE hU2 hV2).trans_lt
      (ENNReal.mul_lt_top (by simp)
        (ENNReal.mul_lt_top hU2.eLpNorm_lt_top hV2.eLpNorm_lt_top)))).resolve_right two_ne_zero)⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a trace-free operator `A` of a plane, `∑ᵢ ⟪A (A eᵢ), A eᵢ⟫ = 0` in every orthonormal basis
(`ContinuousLinearMap.trace_star_mul_mul_eq_zero`). -/
private theorem sum_inner_apply_apply_eq_zero (hE : finrank ℝ E = 2) {A : E →L[ℝ] E}
    (hA : LinearMap.trace ℝ E A = 0) (e : OrthonormalBasis ι ℝ E) :
    ∑ i, ⟪A (A (e i)), A (e i)⟫_ℝ = 0 := by
  have h := ContinuousLinearMap.trace_star_mul_mul_eq_zero hE hA
  rw [LinearMap.trace_eq_sum_inner _ e] at h
  simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm] using h

/-- **The convective term is orthogonal to the Laplacian in the plane.** Let `E` have dimension
two, and let a divergence-free field `u ∈ L²(E; E)` have a weak derivative `U ∈ L²` with a weak
derivative `V ∈ L²`, so that `Δu = ∑ᵢ V (eᵢ) (eᵢ)` in an orthonormal basis `(eᵢ)`. Then

`∫ ⟪(u · ∇) u, Δu⟫ = 0`.

This is the cancellation behind the `H¹` energy identity of the two-dimensional Navier–Stokes
equations: integrating by parts, `∫ ⟪(u · ∇) u, Δu⟫ = -∑ᵢ ∫ ⟪(u · ∇) ∂ᵢu, ∂ᵢu⟫ -
∫ tr ((∇u)⋆ (∇u)²)`, where the first term vanishes because `u` is divergence-free and the second
pointwise because `∇u` is a trace-free operator of a plane
(`ContinuousLinearMap.trace_star_mul_mul_eq_zero`). Ladyzhenskaya's inequality puts `u` and `U`
in `L⁴`, which makes every term integrable. -/
theorem IsSolenoidalOn.integral_inner_apply_sum_apply_apply_eq_zero_of_finrank_eq_two
    (hdiv : IsSolenoidalOn volume ⊤ u) (hE : finrank ℝ E = 2) (hu : HasWeakFDerivOn volume ⊤ u U)
    (hU : HasWeakFDerivOn volume ⊤ U V) (hu2 : MemLp u 2) (hU2 : MemLp U 2) (hV2 : MemLp V 2)
    (e : OrthonormalBasis ι ℝ E) :
    ∫ x, ⟪U x (u x), ∑ i, V x (e i) (e i)⟫_ℝ = 0 := by
  obtain ⟨hu4, hU4⟩ := memLp_four_of_finrank_eq_two hE hu hU hu2 hU2 hV2
  have htr : ∀ᵐ x ∂volume, LinearMap.trace ℝ E (U x) = 0 := by
    have h := hu.hasWeakDivergenceOn.ae_eq (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hdiv)
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx using hx
  have : ENNReal.HolderTriple 2 4 (4⁻¹ + 2⁻¹)⁻¹ := by
    rw [show ((4 : ℝ≥0∞)⁻¹ + 2⁻¹)⁻¹ = (2⁻¹ + 4⁻¹)⁻¹ by rw [add_comm]]
    exact .of 2 4
  set A := ContinuousLinearMap.id ℝ (E →L[ℝ] E)
  have hB (a b : E) : innerSL ℝ a b = ⟪a, b⟫_ℝ := innerSL_apply_apply (𝕜 := ℝ) a b
  -- The field `∑ᵢ ⟪U (u), U eᵢ⟫ eᵢ` is integrable, with divergence `G`.
  set G := fun x ↦ ∑ i, (⟪V x (e i) (u x) + U x (U x (e i)), U x (e i)⟫_ℝ +
    ⟪U x (u x), V x (e i) (e i)⟫_ℝ)
  have hΨ : HasWeakDivergenceOn volume ⊤ (fun x ↦ ∑ i, ⟪U x (u x), U x (e i)⟫_ℝ • e i) G := by
    simpa only [Finset.sum_fn] using HasWeakDivergenceOn.sum Finset.univ fun i _ ↦
      (hasWeakLineDerivOn_inner_apply hu hU hu4 hU4 hV2 (e i)).hasWeakDivergenceOn_smul_const
  have hy2 : MemLp (fun x ↦ U x (u x)) 2 := A.memLp_of_bilin 2 hU4 hu4
  have hψ (i : ι) : Integrable (fun x ↦ ⟪U x (u x), U x (e i)⟫_ℝ) := by
    have h := (innerSL ℝ).memLp_of_bilin 1 hy2
      ((ContinuousLinearMap.apply ℝ E (e i)).comp_memLp' hU2)
    simp only [hB] at h
    exact memLp_one_iff_integrable.1 h
  have hΨi : Integrable (fun x ↦ ∑ i, ⟪U x (u x), U x (e i)⟫_ℝ • e i) :=
    integrable_finsetSum _ fun i _ ↦ (hψ i).smul_const (e i)
  have h₁ (i : ι) : Integrable (fun x ↦ ⟪V x (e i) (u x), U x (e i)⟫_ℝ) := by
    have h := (innerSL ℝ).memLp_of_bilin 1
      (A.memLp_of_bilin (4⁻¹ + 2⁻¹)⁻¹ (hV2.apply (e i)) hu4)
      ((ContinuousLinearMap.apply ℝ E (e i)).comp_memLp' hU4)
    simp only [hB, A, ContinuousLinearMap.id_apply] at h
    exact memLp_one_iff_integrable.1 h
  have h₂ : Integrable (fun x ↦ ⟪U x (u x), ∑ i, V x (e i) (e i)⟫_ℝ) := by
    have h := (innerSL ℝ).memLp_of_bilin 1 hy2 (hV2.sum_apply_apply e)
    simp only [hB] at h
    exact memLp_one_iff_integrable.1 h
  -- Pointwise, the cubic terms `⟪U (U eᵢ), U eᵢ⟫` add up to `0`, since `U` is trace-free.
  have hG : G =ᵐ[volume] fun x ↦ ∑ i, ⟪V x (e i) (u x), U x (e i)⟫_ℝ +
      ⟪U x (u x), ∑ i, V x (e i) (e i)⟫_ℝ := by
    filter_upwards [htr] with x hx
    simp only [G, inner_add_left, Finset.sum_add_distrib, inner_sum,
      sum_inner_apply_apply_eq_zero hE hx e, add_zero]
  have key := hΨ.integral_eq_zero hΨi
    (((integrable_finsetSum _ fun i _ ↦ h₁ i).add h₂).congr hG.symm)
  rw [integral_congr_ae hG, integral_add (integrable_finsetSum _ fun i _ ↦ h₁ i) h₂,
    integral_finsetSum _ fun i _ ↦ h₁ i] at key
  simpa [integral_inner_apply_apply_eq_zero hdiv hu hU hu4 hU2 hU4 hV2] using key

end Cancellation

end TauCeti
