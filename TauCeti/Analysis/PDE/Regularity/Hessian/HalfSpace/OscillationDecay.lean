/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.PDE.Ellipticity.Contraction
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.PDE.Regularity.Hessian.OscillationDecay
import TauCeti.Analysis.PDE.Regularity.Hessian.SmallMeanOscillation
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Linear
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Decay of the mean oscillation of the Hessian at a flat boundary for constant coefficients

Let `H = {x | c₀ < ⟪x, ν⟫}` be an open half-space of `ℝⁿ`, `ν ≠ 0`, let `z` lie on its boundary
hyperplane, and write `B_t⁺ = B(z, t) ∩ H`. Let `A` be a constant matrix, uniformly elliptic with
constants `0 < λ ≤ Λ` and not necessarily symmetric, and let `u ∈ W^{2,p}(H)`, `1 ≤ p < ∞`, have
zero boundary values, in the sense that its first-order part lies in `W^{1,p}_0(H)`, and solve

`∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on `B_r⁺`.

This file proves that for every `γ ≥ 1` the `L^γ` distance of a tangential column `D²u τ`,
`⟪τ, ν⟫ = 0`, from the multiples of `ν` decays linearly on the half-balls: there is `C`, depending
only on `n`, `λ` and `Λ`, such that for `0 < ρ ≤ r` some real `t` has

`⨍_{B_ρ⁺} ‖D²u τ - t ν‖^γ ≤ (C ρ / r)^γ ‖τ‖^γ ⨍_{B_r⁺} ‖D²u‖^γ`

whenever `‖D²u‖^γ` is integrable on `B_r⁺`
(`TauCeti.PDE.exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le`).

It is the boundary counterpart of the interior decay on balls (in the `TauCeti.PDE` namespace,
`setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero`), and
the `L^γ` counterpart, for constant coefficients, of the square mean estimates on half-balls in
`TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.MeanOscillation`. No square integrability of
`D²u` is assumed. With `1 < γ < 2` this is the decay of the frozen problem that the boundary
hypothesis of Krylov's sharp function method in `L^γ`
(`TauCeti.PDE.exists_eLpNorm_le_of_forall_setAverage_ball_inter_norm_sub_rpow_le`) asks for in the
`W^{2,q}` theory up to a flat boundary with `1 < q ≤ 2`, where solutions need not have square
integrable second derivatives.

Only multiples of `ν` are compared with `D²u τ`: they are the columns `D²v τ = t ‖τ‖² ν` of the
functions `v(x) = t (⟪x, ν⟫ - c₀) ⟪x, τ⟫`, which vanish on the hyperplane, and the tangential
columns of the Hessian of a function vanishing on the hyperplane are normal there.

For `1 < γ ≤ p < ∞` the same holds with a right-hand side: if `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` on `B_r⁺`, then
there are `C₁` and `C₂`, depending only on `n`, `γ`, `λ` and `Λ`, such that for `0 < ρ ≤ r` some
real `t` has

`⨍_{B_ρ⁺} ‖D²u τ - t ν‖^γ ≤ (C₁ ρ / r)^γ ‖τ‖^γ ⨍_{B_r⁺} ‖D²u‖^γ`
`  + C₂ (r / ρ)^(n + 1) ‖τ‖^γ ⨍_{B_r⁺} |f|^γ`

(`TauCeti.PDE.exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le_add`, in
`ℝ^{n+1}`). This is the comparison of a solution on a half-ball with the frozen problem in
`W^{2,γ}`: with `f = f₀ + ∑ᵢⱼ (A - a)ᵢⱼ ∂ᵢ∂ⱼu` for a solution of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f₀` with
variable coefficients `a` frozen at `A`, it is the half-ball estimate of the sharp function method
at a flat boundary in `L^γ`.

## The argument

* **The symmetric part.** The weak Hessian is symmetric, so only the symmetric part `S` of `A`
  enters the equation (`TauCeti.PDE.sum_coefficientSymmetricPart_mul_inner_apply_single`).
* **A shear.** Let `s` be the conormal shear vector of `S` (`TauCeti.PDE.conormalShearVector`) and
  `L x = x + ⟪ν, x⟫ s`. The shear `L` preserves `⟪·, ν⟫`, hence `H`, and Lebesgue measure, and it
  fixes the tangential directions. The function `w = u ∘ L` lies in `W^{2,p}(H)` with zero boundary
  values, has Hessian `L† ∘ D²u (L ·) ∘ L`, and solves the equation with the matrix `B` pulled back
  by `L` (`TauCeti.PDE.pullbackPrincipal`,
  `TauCeti.PDE.sum_mul_inner_adjoint_comp_comp_apply_single`), whose form is invariant under the
  reflection `R` in `ν⊥`
  (`TauCeti.PDE.matrixBilinearForm_pullbackPrincipal_reflection_of_fderiv_eq`).
* **The odd reflection.** The odd reflection of `w` across the hyperplane lies in `W^{2,p}` of the
  whole space, with Hessian `D²w` on `H` and `-R ∘ D²w (ρ x) ∘ R` below the hyperplane
  (`TauCeti.Wkp.exists_value_ae_eq_sub_comp_hyperplaneReflection`). Since `B` is invariant under
  `R`, it solves the equation with the constant matrix `B` on the whole ball, and the interior decay
  applies on the balls centred at points of the hyperplane. Its tangential columns are odd, so
  their average over such a ball is a multiple of `ν`
  (`TauCeti.setAverage_eq_inner_div_smul_of_ae_comp_hyperplaneReflection`), and the half-ball
  averages of reflection-invariant quantities are ball averages
  (`TauCeti.setAverage_ball_eq_setAverage_setOf_lt_inner_inter_ball`).
* **Back to `u`.** The shear and its inverse distort balls centred on the hyperplane by at most
  `κ = 1 + Λ / λ`, which gives the estimate for `ρ ≤ r / κ²`; larger radii are handled by the
  trivial estimate.
* **A right-hand side.** With `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` on `B_r⁺`, the sheared function solves the
  equation with the right-hand side `f ∘ L`, and the odd reflection solves it on the whole ball
  with the odd reflection of `f ∘ L`, whose `L^γ` mean over the ball is that of `f ∘ L` over the
  half-ball.
  In place of the decay for the homogeneous equation, the one-ball estimate on the whole space
  (`TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le`) applies: it
  splits the reflected function on the ball into the solution of the Dirichlet problem with this
  right-hand side, bounded in `W^{2,γ}`, and a solution of the homogeneous equation. The shear
  preserves Lebesgue measure, so the mean of `|f ∘ L|^γ` is controlled by that of `|f|^γ` on a
  larger half-ball.

## Main declarations

* `TauCeti.PDE.exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le`: the
  decay of the `L^γ` distance of the tangential columns of the Hessian from the multiples of the
  normal, at a flat boundary, for constant coefficients.
* `TauCeti.PDE.exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le_add`: the
  same estimate with a right-hand side, for `1 < γ`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies
  in Mathematics **96**, AMS, 2008 (estimates near a flat boundary through the tangential
  derivatives).
* H. Dong, D. Kim, *On the `Lₚ`-solvability of higher order parabolic and elliptic systems with
  BMO coefficients*, Arch. Ration. Mech. Anal. **199** (2011), 889–941 (mean oscillation estimates
  of the frozen problem in `L^q`, `q > 1`).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 6.1 (reduction of a constant-coefficient operator by a linear change of variables) and
  Lemma 9.12 (reflection across a flat boundary portion).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι]

/-! ### Half-balls -/

section HalfBall

/-- A ball meets the half-space `H = {x | c₀ < ⟪x, ν⟫}` in `{y | c₀ < ⟪y, ν⟫} ∩ B(x, ρ)`. -/
private theorem ball_inter_eq_setOf_lt_inner_inter_ball {ν : EuclideanSpace ℝ ι} {c₀ : ℝ}
    {H : Opens (EuclideanSpace ℝ ι)} (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (x : EuclideanSpace ℝ ι)
    (ρ : ℝ) : ball x ρ ∩ (H : Set (EuclideanSpace ℝ ι)) = {y | c₀ < ⟪y, ν⟫_ℝ} ∩ ball x ρ := by
  ext y; simp [hH, and_comm]

end HalfBall

/-! ### The odd reflection of a Hessian field -/

section Field

variable {ν : EuclideanSpace ℝ ι} {c₀ : ℝ} {H : Set (EuclideanSpace ℝ ι)}

/-- The odd reflection of an endomorphism field `D` given on `H`: `D` on `H` and
`-R ∘ D (ρ x) ∘ R` off it, where `ρ` is the reflection in `{x | ⟪x, ν⟫ = c₀}` and `R` its linear
part. It is the weak Hessian of the odd reflection of a function whose Hessian is `D`. -/
@[irreducible] private def reflField (ν : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (H : Set (EuclideanSpace ℝ ι))
    (D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  H.indicator D x - ((ℝ ∙ ν)ᗮ.reflection : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ∘L
    H.indicator D (hyperplaneReflection ν c₀ x) ∘L
      ((ℝ ∙ ν)ᗮ.reflection : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)

private theorem reflField_eq
    (D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    reflField ν c₀ H D = fun x => H.indicator D x -
      ((ℝ ∙ ν)ᗮ.reflection : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ∘L
        H.indicator D (hyperplaneReflection ν c₀ x) ∘L
          ((ℝ ∙ ν)ᗮ.reflection : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := by
  funext x
  simp only [reflField]

private theorem reflField_hyperplaneReflection
    (D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    reflField ν c₀ H D (hyperplaneReflection ν c₀ x) v =
      -(ℝ ∙ ν)ᗮ.reflection (reflField ν c₀ H D x ((ℝ ∙ ν)ᗮ.reflection v)) := by
  simp only [reflField, hyperplaneReflection_hyperplaneReflection, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_sub, Submodule.reflection_reflection]
  abel

private theorem reflField_of_mem (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ H) : reflField ν c₀ H D x = D x := by
  have hρx : hyperplaneReflection ν c₀ x ∉ H := by
    rw [hH, inner_hyperplaneReflection hν]
    linarith [(hH x).1 hx]
  ext v
  simp [reflField, indicator_of_mem hx, indicator_of_notMem hρx]

private theorem reflField_eq_zero_of_notMem
    (D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) {x : EuclideanSpace ℝ ι}
    (hx : x ∉ H) (hρx : hyperplaneReflection ν c₀ x ∉ H) : reflField ν c₀ H D x = 0 := by
  ext v
  simp [reflField, indicator_of_notMem hx, indicator_of_notMem hρx]

private theorem norm_reflField_hyperplaneReflection
    (D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    ‖reflField ν c₀ H D (hyperplaneReflection ν c₀ x)‖ = ‖reflField ν c₀ H D x‖ := by
  have h : reflField ν c₀ H D (hyperplaneReflection ν c₀ x) =
      -(((ℝ ∙ ν)ᗮ.reflection : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ∘L
        reflField ν c₀ H D x ∘L
          ((ℝ ∙ ν)ᗮ.reflection : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) := by
    ext v
    simp [reflField_hyperplaneReflection]
  rw [h, norm_neg]
  exact (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp _ _).trans
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _)

end Field

/-! ### The reflected equation -/

section Reflected

variable [DecidableEq ι] {ν z : EuclideanSpace ℝ ι} {c₀ R : ℝ} {H : Opens (EuclideanSpace ℝ ι)}

/-- **The reflected field solves the equation.** If the form of `B` is invariant under the
reflection `R` in `ν⊥` and `D` solves `∑ᵢⱼ Bᵢⱼ ⟪D eᵢ, eⱼ⟫ = f` on the half-ball `B(z, r) ∩ H`
centred on the hyperplane, then the odd reflection of `D` solves it on the whole ball with the odd
reflection of `f` on the right, `f` on `H` and `-f ∘ ρ` on the other side. -/
private theorem ae_sum_mul_inner_reflField_eq {B : Matrix ι ι ℝ}
    (hBR : ∀ ξ η : EuclideanSpace ℝ ι, matrixBilinearForm B ((ℝ ∙ ν)ᗮ.reflection ξ)
      ((ℝ ∙ ν)ᗮ.reflection η) = matrixBilinearForm B ξ η)
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀)
    {D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {f : EuclideanSpace ℝ ι → ℝ}
    (heq : ∀ᵐ x ∂volume.restrict (ball z R ∩ H), ∑ i, ∑ j, B i j *
      ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∀ᵐ x ∂volume.restrict (ball z R), ∑ i, ∑ j, B i j *
      ⟪reflField ν c₀ H D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        (H : Set (EuclideanSpace ℝ ι)).indicator f x -
          (H : Set (EuclideanSpace ℝ ι)).indicator f (hyperplaneReflection ν c₀ x) := by
  set RC := ((ℝ ∙ ν)ᗮ.reflection : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  have hHm : MeasurableSet (H : Set (EuclideanSpace ℝ ι)) := H.isOpen.measurableSet
  have h1 : ∀ᵐ x ∂volume.restrict (ball z R), x ∈ (H : Set (EuclideanSpace ℝ ι)) → ∑ i, ∑ j, B i j *
      ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x := by
    rw [← ae_restrict_iff' hHm, Measure.restrict_restrict hHm, inter_comm]
    exact heq
  have h2 := (measurePreserving_restrict_hyperplaneReflection (μ := volume)
    (mapsTo_hyperplaneReflection_ball hz R) measurableSet_ball).quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2] with x hx1 hx2
  by_cases hx : x ∈ H
  · have hρx : hyperplaneReflection ν c₀ x ∉ (H : Set (EuclideanSpace ℝ ι)) := by
      rw [SetLike.mem_coe, hH, inner_hyperplaneReflection hν]
      linarith [(hH x).1 hx]
    rw [reflField_of_mem hν hH D hx, indicator_of_mem (SetLike.mem_coe.2 hx),
      indicator_of_notMem hρx, sub_zero]
    exact hx1 hx
  by_cases hρx : hyperplaneReflection ν c₀ x ∈ H
  · -- Off `H`, the field is `-R† D(ρ x) R`, and conjugating by `R` does not change `B`.
    have hG : reflField ν c₀ H D x = -(RC.adjoint ∘L D (hyperplaneReflection ν c₀ x) ∘L RC) := by
      ext v
      simp [RC, reflField, indicator_of_notMem hx, indicator_of_mem hρx]
    have hB : ∀ k l, matrixBilinearForm B (RC.adjoint (EuclideanSpace.single k 1))
        (RC.adjoint (EuclideanSpace.single l 1)) = B k l := fun k l => by
      simp [RC, hBR, matrixBilinearForm_apply]
    rw [hG, indicator_of_notMem hx, indicator_of_mem hρx, zero_sub]
    simp only [neg_apply, inner_neg_left, mul_neg, Finset.sum_neg_distrib, neg_inj,
      sum_mul_inner_adjoint_comp_comp_apply_single, hB]
    exact hx2 hρx
  · rw [reflField_eq_zero_of_notMem D hx hρx, indicator_of_notMem hx, indicator_of_notMem hρx]
    simp

omit [DecidableEq ι] in
/-- **The reflected field is in `L^q`.** If `D` lies in `L^q` on the half-ball `B(z, r) ∩ H`
centred on the hyperplane, then the odd reflection of `D` lies in `L^q` on the whole ball. -/
private theorem memLp_reflField (hz : ⟪z, ν⟫_ℝ = c₀)
    {D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {q : ℝ≥0∞}
    (hD : MemLp D q (volume.restrict (ball z R ∩ H))) :
    MemLp (reflField ν c₀ H D) q (volume.restrict (ball z R)) := by
  set RC := ((ℝ ∙ ν)ᗮ.reflection : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
  -- Conjugation `A ↦ R ∘ A ∘ R` by the linear part `R` of the reflection.
  set Φ := (ContinuousLinearMap.compL ℝ _ _ _ RC).comp
    ((ContinuousLinearMap.compL ℝ _ _ (EuclideanSpace ℝ ι)).flip RC)
  have hind (y : EuclideanSpace ℝ ι) : (H : Set (EuclideanSpace ℝ ι)).indicator
      (fun x => Φ (D x)) y = RC ∘L (H : Set (EuclideanSpace ℝ ι)).indicator D y ∘L RC := by
    by_cases hy : y ∈ (H : Set (EuclideanSpace ℝ ι)) <;> simp [Φ, hy]
  rw [reflField_eq]
  simpa only [Function.comp_def, hind] using memLp_indicator_sub_indicator_comp_hyperplaneReflection
    H.isOpen.measurableSet measurableSet_ball (mapsTo_hyperplaneReflection_ball hz R) hD
    (Φ.comp_memLp' hD)

end Reflected

/-! ### Decay for coefficients compatible with the reflection -/

section Decay

variable [DecidableEq ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν z τ : EuclideanSpace ℝ ι} {c₀ R s γ : ℝ}
  {H : Opens (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] [Fact (1 ≤ p)] in
/-- **The tangential column of an odd field.** Let `G` be odd under the reflection `ρ` in the
hyperplane, `G (ρ x) = -R ∘ G x ∘ R`, and equal to `D` on `H`. Then for a tangential `τ` the
`L^γ` distance of `D τ` from a suitable multiple of `ν` on the half-ball `B(z, s) ∩ H` is at most
`‖τ‖` times the `L^γ` mean oscillation of `G` on the ball `B(z, s)`. -/
private theorem exists_setAverage_ball_inter_norm_apply_sub_smul_rpow_le (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) (hτ : ⟪τ, ν⟫_ℝ = 0) (hγ : 1 ≤ γ)
    {G D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hfield : ∀ x v, G (hyperplaneReflection ν c₀ x) v =
      -(ℝ ∙ ν)ᗮ.reflection (G x ((ℝ ∙ ν)ᗮ.reflection v)))
    (hmemH : ∀ x ∈ (H : Set (EuclideanSpace ℝ ι)), G x = D x)
    (hGγ : MemLp G (ENNReal.ofReal γ) (volume.restrict (ball z s))) :
    ∃ t : ℝ, ⨍ x in ball z s ∩ H, ‖D x τ - t • ν‖ ^ γ ≤
      ‖τ‖ ^ γ * ⨍ x in ball z s, ‖G x - ⨍ y in ball z s, G y‖ ^ γ := by
  have : IsFiniteMeasure (volume.restrict (ball z s)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  -- The tangential column of the average is a multiple of `ν`, by the symmetry of `G`.
  have hRτ : (ℝ ∙ ν)ᗮ.reflection τ = τ := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ((real_inner_comm τ ν).trans hτ))
  have hgρ : ∀ x, G (hyperplaneReflection ν c₀ x) τ = -(ℝ ∙ ν)ᗮ.reflection (G x τ) := fun x => by
    rw [hfield, hRτ]
  have hP := setAverage_eq_inner_div_smul_of_ae_comp_hyperplaneReflection (μ := volume)
    (G := fun x => G x τ) (mapsTo_hyperplaneReflection_ball hz s) measurableSet_ball
    (ae_of_all _ hgρ)
  have hMP : (⨍ y in ball z s, G y) τ = ⨍ y in ball z s, G y τ := by
    simp only [setAverage_eq, smul_apply,
      ContinuousLinearMap.integral_apply (hGγ.integrable (ENNReal.one_le_ofReal.2 hγ))]
  generalize ⨍ y in ball z s, G y τ = P at hP hMP
  have hRP : (ℝ ∙ ν)ᗮ.reflection P = -P := by
    rw [hP, map_smul, Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg]
  refine ⟨⟪P, ν⟫_ℝ / ‖ν‖ ^ 2, ?_⟩
  rw [← hP]
  -- The `L^γ` integrability of the column and of the oscillation of `G` on `B(z, s)`.
  have hcol : IntegrableOn (fun y => ‖G y τ - P‖ ^ γ) (ball z s) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) τ).comp_memLp'
      hGγ).integrable_norm_sub_const_rpow hγ0 P
  have hosc : IntegrableOn (fun y => ‖τ‖ ^ γ * ‖G y - ⨍ y in ball z s, G y‖ ^ γ) (ball z s) :=
    (hGγ.integrable_norm_sub_const_rpow hγ0 _).const_mul _
  -- The half-ball average of the column is its ball average, by the symmetry of `G`.
  rw [setAverage_congr_fun (measurableSet_ball.inter H.isOpen.measurableSet)
    (ae_of_all _ fun x hx => by rw [← hmemH x hx.2]), ball_inter_eq_setOf_lt_inner_inter_ball hH]
  rw [← setAverage_ball_eq_setAverage_setOf_lt_inner_inter_ball hν hz (fun y => ?_) hcol]
  · -- The column deviates from `P` by at most `‖τ‖` times the deviation of `G` from its average.
    rw [← average_const_mul]
    refine average_mono_ae hcol hosc (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← hMP, ← sub_apply, ← Real.mul_rpow (by positivity) (by positivity), mul_comm ‖τ‖]
    exact Real.rpow_le_rpow (by positivity) ((G x - _).le_opNorm τ) hγ0.le
  · rw [hgρ, show -(ℝ ∙ ν)ᗮ.reflection (G y τ) - P = -(ℝ ∙ ν)ᗮ.reflection (G y τ - P) by
      rw [map_sub, hRP]; abel, norm_neg, LinearIsometryEquiv.norm_map]

omit [DecidableEq ι] [Fact (1 ≤ p)] in
/-- The ball average of `‖G‖^γ` for a field `G` whose norm is invariant under the reflection, and
which agrees with `D` on `H`, is the half-ball average of `‖D‖^γ`. -/
private theorem setAverage_ball_norm_rpow_eq (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hz : ⟪z, ν⟫_ℝ = c₀) {G D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hnorm : ∀ x, ‖G (hyperplaneReflection ν c₀ x)‖ = ‖G x‖)
    (hmemH : ∀ x ∈ (H : Set (EuclideanSpace ℝ ι)), G x = D x)
    (hGint : IntegrableOn (fun x => ‖G x‖ ^ γ) (ball z R)) :
    ⨍ x in ball z R, ‖G x‖ ^ γ = ⨍ x in ball z R ∩ H, ‖D x‖ ^ γ := by
  rw [setAverage_ball_eq_setAverage_setOf_lt_inner_inter_ball hν hz (fun y => by rw [hnorm])
    hGint, ← ball_inter_eq_setOf_lt_inner_inter_ball hH]
  exact setAverage_congr_fun (measurableSet_ball.inter H.isOpen.measurableSet)
    (ae_of_all _ fun x hx => by rw [hmemH x hx.2])

/-- **Decay at a flat boundary for coefficients compatible with the reflection.** If the form of
`B` is invariant under the reflection in `ν⊥`, the decay of the `L^γ` mean oscillation of the
Hessian for constant coefficients on balls passes, through the odd reflection, to the tangential
columns on half-balls centred on the hyperplane. -/
private theorem exists_setAverage_ball_inter_le_of_reflection {B : Matrix ι ι ℝ} {lB LB : ℝ}
    (hlB : 0 < lB) (hB : ∀ ξ : EuclideanSpace ℝ ι, lB * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ)
    (hB' : ∀ ξ : EuclideanSpace ℝ ι, B.toQuadraticForm' ξ ≤ LB * ‖ξ‖ ^ 2)
    (hBR : ∀ ξ η : EuclideanSpace ℝ ι, matrixBilinearForm B ((ℝ ∙ ν)ᗮ.reflection ξ)
      ((ℝ ∙ ν)ᗮ.reflection η) = matrixBilinearForm B ξ η)
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) (hτ : ⟪τ, ν⟫_ℝ = 0)
    {w : Wkp volume H p 2} (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume H p)
    (heq : ∀ᵐ x ∂volume.restrict (ball z R ∩ H), ∑ i, ∑ j, B i j *
      ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0)
    (hγ : 1 ≤ γ) (hint : IntegrableOn (fun x => ‖Wkp.iteratedGradient 1 w x‖ ^ γ) (ball z R ∩ H))
    (hs : 0 ≤ s) (hsR : s ≤ R) :
    ∃ t : ℝ, ⨍ x in ball z s ∩ H, ‖Wkp.iteratedGradient 1 w x τ - t • ν‖ ^ γ ≤
      (2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) * √(LB / lB) ^ (Fintype.card ι + 1) *
        (s / R)) ^ γ * ‖τ‖ ^ γ * ⨍ x in ball z R ∩ H, ‖Wkp.iteratedGradient 1 w x‖ ^ γ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  obtain ⟨V, -, hVG⟩ := Wkp.exists_value_ae_eq_sub_comp_hyperplaneReflection hν hH w hw0
  -- `hVG` says that the Hessian of the reflection `V` is the reflected field `G`.
  replace hVG : (Wkp.iteratedGradient 1 V : EuclideanSpace ℝ ι → _) =ᵐ[volume]
      reflField ν c₀ H (Wkp.iteratedGradient 1 w) := by rwa [reflField_eq]
  -- The reflected field lies in `L^γ` on the ball, as the Hessian of `w` does on the half-ball.
  have hGγR := memLp_reflField (H := H) hz ((memLp_ofReal_iff_integrable_norm_rpow hγ0
    ((Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w)).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl))).2 hint)
  have hGint : IntegrableOn (fun x => ‖reflField ν c₀ H (Wkp.iteratedGradient 1 w) x‖ ^ γ)
      (ball z R) := (memLp_ofReal_iff_integrable_norm_rpow hγ0 hGγR.aestronglyMeasurable).1 hGγR
  have heqV : ∀ᵐ x ∂volume.restrict (ball z R), ∑ i, ∑ j, B i j *
      ⟪Wkp.iteratedGradient 1 V x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        0 := by
    filter_upwards [ae_restrict_of_ae hVG, ae_sum_mul_inner_reflField_eq hBR hν hH hz heq]
      with x hx h
    rw [hx, h]
    simp
  have hintV : IntegrableOn (fun x => ‖Wkp.iteratedGradient 1 V x - 0‖ ^ γ) (ball z R) := by
    refine hGint.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hVG] with x hx
    rw [hx, sub_zero]
  have hdec := setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le_of_sum_mul_inner_eq_zero
    (mu := volume) (Omega := ⊤) (A := B) (c := 0) hlB hB hB' V (subset_univ _) heqV hγ hintV hs hsR
  -- Name the reflected field `G`.
  have hfield := reflField_hyperplaneReflection (ν := ν) (c₀ := c₀) (H := (H : Set _))
    (Wkp.iteratedGradient 1 w)
  have hnorm := norm_reflField_hyperplaneReflection (ν := ν) (c₀ := c₀) (H := (H : Set _))
    (Wkp.iteratedGradient 1 w)
  have hmemH : ∀ x ∈ (H : Set (EuclideanSpace ℝ ι)),
      reflField ν c₀ H (Wkp.iteratedGradient 1 w) x = Wkp.iteratedGradient 1 w x :=
    fun x hx => reflField_of_mem hν hH _ hx
  generalize reflField ν c₀ H (Wkp.iteratedGradient 1 w) = G at hVG hGγR hGint hfield hnorm hmemH
  have hGγ := hGγR.mono_measure (Measure.restrict_mono (ball_subset_ball hsR) le_rfl)
  obtain ⟨t, ht⟩ := exists_setAverage_ball_inter_norm_apply_sub_smul_rpow_le hν hH hz hτ hγ
    hfield hmemH hGγ
  refine ⟨t, ht.trans ?_⟩
  -- Back to the Hessian of the reflection, where the decay estimate applies.
  have hae := ae_restrict_of_ae (s := ball z s) hVG
  have h3 : ⨍ x in ball z s, ‖G x - ⨍ y in ball z s, G y‖ ^ γ =
      ⨍ x in ball z s, ‖Wkp.iteratedGradient 1 V x -
        ⨍ y in ball z s, Wkp.iteratedGradient 1 V y‖ ^ γ := by
    exact average_congr (hae.mono fun x hx => by dsimp only; rw [hx, average_congr hae])
  have h4 : ⨍ x in ball z R, ‖Wkp.iteratedGradient 1 V x - 0‖ ^ γ =
      ⨍ x in ball z R ∩ H, ‖Wkp.iteratedGradient 1 w x‖ ^ γ := by
    rw [← setAverage_ball_norm_rpow_eq hν hH hz hnorm hmemH hGint]
    exact average_congr ((ae_restrict_of_ae (s := ball z R) hVG).mono fun x hx => by
      dsimp only; rw [hx, sub_zero])
  rw [h3, ← h4, mul_comm ((_ : ℝ) ^ γ) (‖τ‖ ^ γ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hdec (by positivity)

end Decay

/-! ### Transfer along the shear -/

section Shear

variable [DecidableEq ι] {ν s z z' τ : EuclideanSpace ℝ ι} {c₀ κ : ℝ}
  {H : Opens (EuclideanSpace ℝ ι)}
  {Du Dw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}

omit [DecidableEq ι] in
/-- The shear `L x = x + ⟪ν, x⟫ s` maps `B(z', r / κ) ∩ H` into `B(L z', r) ∩ H` when `‖L‖ ≤ κ`. -/
private theorem mapsTo_transvectionL_ball_inter (hs : ⟪ν, s⟫_ℝ = 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hκ : 0 < κ) (hL : ‖transvectionL ν s‖ ≤ κ) (r : ℝ) :
    MapsTo (transvectionL ν s) (ball z' (r / κ) ∩ H) (ball (transvectionL ν s z') r ∩ H) :=
  fun y hy => by
    refine ⟨?_, by
      have h := hy.2
      rw [SetLike.mem_coe, hH] at h ⊢
      rwa [real_inner_comm, inner_transvectionL hs, real_inner_comm]⟩
    rw [mem_ball, dist_eq_norm, ← map_sub]
    calc ‖transvectionL ν s (y - z')‖ ≤ κ * ‖y - z'‖ :=
          ((transvectionL ν s).le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
      _ < κ * (r / κ) := mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact hy.1) hκ
      _ = r := mul_div_cancel₀ r hκ.ne'

/-- **The equation in sheared coordinates.** If `Dw y = L† ∘ Du (L y) ∘ L` for the shear
`L x = x + ⟪ν, x⟫ s`, and `Du` solves `∑ᵢⱼ Sᵢⱼ ⟪Du eᵢ, eⱼ⟫ = f` on `B(L z', r) ∩ H`, then `Dw`
solves the equation with the pulled-back matrix and the right-hand side `f ∘ L` on
`B(z', r / κ) ∩ H`. -/
private theorem ae_sum_pullbackPrincipal_mul_inner_eq {S : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hs : ⟪ν, s⟫_ℝ = 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hκ : 0 < κ)
    (hL : ‖transvectionL ν s‖ ≤ κ) {r : ℝ}
    (hD : ∀ᵐ y ∂volume.restrict H,
      Dw y = transvectionL s ν ∘L Du (transvectionL ν s y) ∘L transvectionL ν s)
    (heq : ∀ᵐ x ∂volume.restrict (ball (transvectionL ν s z') r ∩ H), ∑ i, ∑ j, S i j *
      ⟪Du x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x) :
    ∀ᵐ y ∂volume.restrict (ball z' (r / κ) ∩ H), ∑ k, ∑ l,
      pullbackPrincipal (transvectionL ν s) (fun _ => S) 0 k l *
        ⟪Dw y (EuclideanSpace.single k 1), EuclideanSpace.single l 1⟫_ℝ =
          f (transvectionL ν s y) := by
  have hsν : ⟪s, ν⟫_ℝ = 0 := (real_inner_comm ν s).trans hs
  have hpull : ∀ᵐ y ∂volume.restrict (ball z' (r / κ) ∩ H), ∑ i, ∑ j, S i j *
      ⟪Du (transvectionL ν s y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f (transvectionL ν s y) := by
    have h := ((measurePreserving_transvectionL volume hs).restrict_preimage
      (measurableSet_ball.inter H.isOpen.measurableSet)).quasiMeasurePreserving.ae heq
    exact ae_restrict_of_ae_restrict_of_subset
      (fun y hy => mapsTo_transvectionL_ball_inter hs hH hκ hL r hy) h
  have hB : ∀ k l, pullbackPrincipal (transvectionL ν s) (fun _ => S) 0 k l =
      matrixBilinearForm S ((transvectionL ν (-s)).adjoint (EuclideanSpace.single k 1))
        ((transvectionL ν (-s)).adjoint (EuclideanSpace.single l 1)) := fun k l => by
    have h := congrArg (fun β => β (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))
      (matrixBilinearForm_pullbackPrincipal_of_fderiv_eq_transvectionL (fun _ => S) hs
        (ContinuousLinearMap.fderiv (transvectionL ν s) (x := 0)))
    simpa [adjoint_transvectionL, matrixBilinearForm_apply] using h
  filter_upwards [hpull, ae_restrict_of_ae_restrict_of_subset inter_subset_right hD]
    with y h1 h2
  have hconj : (transvectionL ν (-s)).adjoint ∘L Dw y ∘L transvectionL ν (-s) =
      Du (transvectionL ν s y) := by
    ext v
    simp only [h2, ContinuousLinearMap.comp_apply, adjoint_transvectionL,
      transvectionL_transvectionL_neg hs, transvectionL_neg_left,
      transvectionL_neg_transvectionL hsν]
  simp only [hB]
  rw [← sum_mul_inner_adjoint_comp_comp_apply_single, hconj]
  exact h1

omit [DecidableEq ι] in
/-- **Back to the original coordinates.** If `Dw y = L† ∘ Du (L y) ∘ L` on `H` for the shear
`L x = x + ⟪ν, x⟫ s`, whose inverse and the transpose of its inverse have norm at most `κ`, then
the tangential column of `Du` on a half-ball is controlled by that of `Dw` on a half-ball `κ`
times as large. -/
private theorem setIntegral_ball_inter_norm_apply_sub_rpow_le (hs : ⟪ν, s⟫_ℝ = 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hκ : 0 < κ) (hLi : ‖transvectionL ν (-s)‖ ≤ κ)
    (hM : ‖transvectionL (-s) ν‖ ≤ κ) (hτ : ⟪ν, τ⟫_ℝ = 0)
    (hD : ∀ᵐ y ∂volume.restrict H,
      Dw y = transvectionL s ν ∘L Du (transvectionL ν s y) ∘L transvectionL ν s)
    {γ ρ t : ℝ} (hγ : 0 ≤ γ)
    (hgi : IntegrableOn (fun y => ‖Dw y τ - t • ν‖ ^ γ) (ball z' (κ * ρ) ∩ H)) :
    ∫ x in ball (transvectionL ν s z') ρ ∩ H, ‖Du x τ - t • ν‖ ^ γ ≤
      κ ^ γ * ∫ y in ball z' (κ * ρ) ∩ H, ‖Dw y τ - t • ν‖ ^ γ := by
  have hsν : ⟪s, ν⟫_ℝ = 0 := (real_inner_comm ν s).trans hs
  -- The preimage of the half-ball under the shear lies in the larger half-ball.
  have hpre : transvectionL ν s ⁻¹' (ball (transvectionL ν s z') ρ ∩ H) ⊆ ball z' (κ * ρ) ∩ H := by
    intro y hy
    refine ⟨?_, by
      have h : c₀ < ⟪transvectionL ν s y, ν⟫_ℝ := (hH _).1 hy.2
      rw [real_inner_comm, inner_transvectionL hs, real_inner_comm] at h
      exact (hH y).2 h⟩
    have h1 : y - z' = transvectionL ν (-s) (transvectionL ν s y - transvectionL ν s z') := by
      rw [← map_sub, transvectionL_neg_transvectionL hs]
    have hρ : ‖transvectionL ν s y - transvectionL ν s z'‖ < ρ := by
      rw [← dist_eq_norm]; exact hy.1
    rw [mem_ball, dist_eq_norm, h1]
    calc _ ≤ κ * ‖transvectionL ν s y - transvectionL ν s z'‖ :=
          ((transvectionL ν (-s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hLi (norm_nonneg _))
      _ < κ * ρ := mul_lt_mul_of_pos_left hρ hκ
  -- Pointwise, `Du (L y) τ - t ν = M (Dw y τ - t ν)` with `M` the inverse transpose of `L`.
  have hbound : ∀ᵐ y ∂volume.restrict (transvectionL ν s ⁻¹' (ball (transvectionL ν s z') ρ ∩ H)),
      ‖Du (transvectionL ν s y) τ - t • ν‖ ^ γ ≤ κ ^ γ * ‖Dw y τ - t • ν‖ ^ γ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hpre.trans inter_subset_right) hD]
      with y hy
    have hMν : transvectionL (-s) ν ν = ν := by
      rw [transvectionL_apply, inner_neg_left, hsν, neg_zero, zero_smul, add_zero]
    have heq : Du (transvectionL ν s y) τ - t • ν = transvectionL (-s) ν (Dw y τ - t • ν) := by
      rw [hy, map_sub, map_smul, hMν, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, transvectionL_apply_of_inner_eq_zero s hτ,
        transvectionL_neg_left, transvectionL_neg_transvectionL hsν]
    rw [heq, ← Real.mul_rpow hκ.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (((transvectionL (-s) ν).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) hγ
  rw [← (measurePreserving_transvectionL volume hs).setIntegral_preimage_emb
    (measurableEmbedding_transvectionL hs)]
  calc _ ≤ ∫ y in transvectionL ν s ⁻¹' (ball (transvectionL ν s z') ρ ∩ H),
        κ ^ γ * ‖Dw y τ - t • ν‖ ^ γ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
          ((hgi.mono_set hpre).const_mul _) hbound
    _ = κ ^ γ * ∫ y in transvectionL ν s ⁻¹' (ball (transvectionL ν s z') ρ ∩ H),
        ‖Dw y τ - t • ν‖ ^ γ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set hgi
        (ae_of_all _ fun _ => by positivity) (ae_of_all _ hpre)) (by positivity)

omit [DecidableEq ι] in
/-- **The Hessian in sheared coordinates is controlled.** If `Dw y = L† ∘ Du (L y) ∘ L` on `H` for
the shear `L x = x + ⟪ν, x⟫ s`, with `L` and its transpose of norm at most `κ`, then `‖Dw‖^γ` is
integrable on `B(z', r / κ) ∩ H` with integral at most `(κ²)^γ` times that of `‖Du‖^γ` on
`B(L z', r) ∩ H`. -/
private theorem integrableOn_and_setIntegral_ball_inter_norm_rpow_le (hs : ⟪ν, s⟫_ℝ = 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hκ : 0 < κ) (hL : ‖transvectionL ν s‖ ≤ κ)
    (hLt : ‖transvectionL s ν‖ ≤ κ)
    (hD : ∀ᵐ y ∂volume.restrict H,
      Dw y = transvectionL s ν ∘L Du (transvectionL ν s y) ∘L transvectionL ν s)
    (hDw : AEStronglyMeasurable Dw (volume.restrict H)) {γ r : ℝ} (hγ : 0 ≤ γ)
    (hint : IntegrableOn (fun x => ‖Du x‖ ^ γ) (ball (transvectionL ν s z') r ∩ H)) :
    IntegrableOn (fun y => ‖Dw y‖ ^ γ) (ball z' (r / κ) ∩ H) ∧
      ∫ y in ball z' (r / κ) ∩ H, ‖Dw y‖ ^ γ ≤
        (κ ^ 2) ^ γ * ∫ x in ball (transvectionL ν s z') r ∩ H, ‖Du x‖ ^ γ := by
  have hmaps := mapsTo_transvectionL_ball_inter (z' := z') hs hH hκ hL r
  have hcomp := ((measurePreserving_transvectionL volume hs).integrableOn_comp_preimage
    (measurableEmbedding_transvectionL hs)).2 hint
  have hbound : ∀ᵐ y ∂volume.restrict (ball z' (r / κ) ∩ H),
      ‖Dw y‖ ^ γ ≤ (κ ^ 2) ^ γ * ‖Du (transvectionL ν s y)‖ ^ γ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hD] with y hy
    rw [hy, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hγ
    have h1 := ContinuousLinearMap.opNorm_comp_le (transvectionL s ν)
      (Du (transvectionL ν s y) ∘L transvectionL ν s)
    have h2 := ContinuousLinearMap.opNorm_comp_le (Du (transvectionL ν s y)) (transvectionL ν s)
    calc _ ≤ ‖transvectionL s ν‖ * (‖Du (transvectionL ν s y)‖ * ‖transvectionL ν s‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ ≤ κ * (‖Du (transvectionL ν s y)‖ * κ) := by gcongr
      _ = _ := by ring
  have hint' : IntegrableOn (fun y => (κ ^ 2) ^ γ * ‖Du (transvectionL ν s y)‖ ^ γ)
      (ball z' (r / κ) ∩ H) := (hcomp.mono_set fun y hy => hmaps hy).const_mul _
  have hmeas : AEStronglyMeasurable (fun y => ‖Dw y‖ ^ γ)
      (volume.restrict (ball z' (r / κ) ∩ H)) :=
    ((hDw.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).norm.aemeasurable
      |>.pow_const γ).aestronglyMeasurable
  refine ⟨hint'.mono' hmeas (hbound.mono fun y hy => by rwa [Real.norm_of_nonneg (by positivity)]),
    ?_⟩
  calc _ ≤ ∫ y in ball z' (r / κ) ∩ H, (κ ^ 2) ^ γ * ‖Du (transvectionL ν s y)‖ ^ γ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) hint' hbound
    _ = (κ ^ 2) ^ γ * ∫ y in ball z' (r / κ) ∩ H, ‖Du (transvectionL ν s y)‖ ^ γ :=
        integral_const_mul _ _
    _ ≤ (κ ^ 2) ^ γ * ∫ y in transvectionL ν s ⁻¹' (ball (transvectionL ν s z') r ∩ H),
        ‖Du (transvectionL ν s y)‖ ^ γ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hcomp
          (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun y hy => hmaps hy)) (by positivity)
    _ = _ := congrArg _ ((measurePreserving_transvectionL volume hs).setIntegral_preimage_emb
          (measurableEmbedding_transvectionL hs) (fun x => ‖Du x‖ ^ γ) _)

end Shear

/-! ### The decay estimate for general constant coefficients -/

section Main

variable [DecidableEq ι] {ν z τ : EuclideanSpace ℝ ι} {c₀ : ℝ} {H : Opens (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
/-- A half-ball centred on the boundary hyperplane has half the measure of a ball of the same
radius. -/
private theorem measureReal_ball_inter_eq (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ⟪x, ν⟫_ℝ = c₀) (ρ : ℝ) :
    volume.real (ball x ρ ∩ H) = volume.real (ball (0 : EuclideanSpace ℝ ι) ρ) / 2 := by
  rw [ball_inter_eq_setOf_lt_inner_inter_ball hH, measureReal_def,
    Measure.addHaar_setOf_lt_inner_inter_ball volume hν hx,
    ENNReal.toReal_div, ← measureReal_def, Measure.addHaar_real_ball_center, ENNReal.toReal_ofNat]

omit [DecidableEq ι] in
/-- Half-balls centred on the boundary hyperplane scale like balls: the measure of `B(x, a) ∩ H`
is `(a / b)ⁿ` times that of `B(x, b) ∩ H`. -/
private theorem measureReal_ball_inter_eq_div_pow_mul (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) {x : EuclideanSpace ℝ ι} (hx : ⟪x, ν⟫_ℝ = c₀) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) :
    volume.real (ball x a ∩ H) = (a / b) ^ Fintype.card ι * volume.real (ball x b ∩ H) := by
  rw [ball_inter_eq_setOf_lt_inner_inter_ball hH, ball_inter_eq_setOf_lt_inner_inter_ball hH,
    Measure.addHaar_real_setOf_lt_inner_inter_ball_eq_div_pow_mul volume hν hx ha hb,
    finrank_euclideanSpace]

omit [DecidableEq ι] in
/-- A half-ball of positive radius centred on the boundary hyperplane has positive measure. -/
private theorem measureReal_ball_inter_pos (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ⟪x, ν⟫_ℝ = c₀) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < volume.real (ball x ρ ∩ H) := by
  rw [ball_inter_eq_setOf_lt_inner_inter_ball hH]
  exact Measure.addHaar_real_setOf_lt_inner_inter_ball_pos volume hν hx hρ

omit [DecidableEq ι] in
/-- **The trivial estimate on smaller half-balls.** For `0 < ρ ≤ r`, the mean of `‖Du τ‖^γ` over
`B(z, ρ) ∩ H` is at most `‖τ‖^γ (r / ρ)ⁿ` times the mean of `‖Du‖^γ` over `B(z, r) ∩ H`. -/
private theorem setAverage_ball_inter_norm_apply_rpow_le (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) {γ ρ r : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) {Du : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hDu : AEStronglyMeasurable Du (volume.restrict (ball z r ∩ H)))
    (hint : IntegrableOn (fun x => ‖Du x‖ ^ γ) (ball z r ∩ H)) :
    ⨍ x in ball z ρ ∩ H, ‖Du x τ‖ ^ γ ≤
      ‖τ‖ ^ γ * ((r / ρ) ^ Fintype.card ι * ⨍ x in ball z r ∩ H, ‖Du x‖ ^ γ) := by
  have hsub : ball z ρ ∩ (H : Set (EuclideanSpace ℝ ι)) ⊆ ball z r ∩ H :=
    inter_subset_inter_left _ (ball_subset_ball hρr)
  have hintρ := (hint.mono_set hsub).const_mul (‖τ‖ ^ γ)
  have hle : ∀ x, ‖Du x τ‖ ^ γ ≤ ‖τ‖ ^ γ * ‖Du x‖ ^ γ := fun x => by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _), mul_comm ‖τ‖]
    exact Real.rpow_le_rpow (norm_nonneg _) ((Du x).le_opNorm τ) hγ
  have hcol : IntegrableOn (fun x => ‖Du x τ‖ ^ γ) (ball z ρ ∩ H) :=
    hintρ.mono' (((ContinuousLinearMap.apply ℝ _ τ).continuous.comp_aestronglyMeasurable
      (hDu.mono_measure (Measure.restrict_mono hsub le_rfl))).norm.aemeasurable.pow_const
        γ).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hle x)
  have hratio : volume.real (ball z r ∩ (H : Set (EuclideanSpace ℝ ι))) /
      volume.real (ball z ρ ∩ H) = (r / ρ) ^ Fintype.card ι := by
    have hvr := (measureReal_ball_inter_pos hν hH hz (hρ.trans_le hρr)).ne'
    rw [measureReal_ball_inter_eq_div_pow_mul hν hH hz hρ.le (hρ.trans_le hρr), div_pow, div_pow]
    field_simp
  calc ⨍ x in ball z ρ ∩ H, ‖Du x τ‖ ^ γ ≤ ⨍ x in ball z ρ ∩ H, ‖τ‖ ^ γ * ‖Du x‖ ^ γ :=
        average_mono_ae hcol hintρ (ae_of_all _ hle)
    _ = ‖τ‖ ^ γ * ⨍ x in ball z ρ ∩ H, ‖Du x‖ ^ γ := average_const_mul _ _ _
    _ ≤ _ := by
        gcongr
        rw [← hratio]
        exact setAverage_le_div_mul_setAverage_of_subset hsub
          (measure_inter_lt_top_of_left_ne_top measure_ball_lt_top.ne).ne hint
          (ae_of_all _ fun _ => by positivity)

omit [DecidableEq ι] in
/-- **The decay estimate at large radii.** For `r / κ² < ρ ≤ r`, the tangential column of `Du`
on `B(z, ρ) ∩ H` is bounded by `(κ^(2n + 2) ρ / r)^γ ‖τ‖^γ` times the mean of `‖Du‖^γ` on
`B(z, r) ∩ H`. -/
private theorem setAverage_ball_inter_norm_apply_rpow_le_of_lt (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) {κ γ ρ r : ℝ} (hκ : 1 ≤ κ)
    (hγ : 1 ≤ γ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hlarge : r / κ ^ 2 < ρ)
    {Du : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hDu : AEStronglyMeasurable Du (volume.restrict (ball z r ∩ H)))
    (hint : IntegrableOn (fun x => ‖Du x‖ ^ γ) (ball z r ∩ H)) :
    ⨍ x in ball z ρ ∩ H, ‖Du x τ‖ ^ γ ≤ (κ ^ (2 * Fintype.card ι + 2) * (ρ / r)) ^ γ *
      ‖τ‖ ^ γ * ⨍ x in ball z r ∩ H, ‖Du x‖ ^ γ := by
  have hr : 0 < r := hρ.trans_le hρr
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  -- `(r / ρ)ⁿ ≤ κ^(2n) ≤ (κ^(2n + 2) ρ / r)^γ`, since `κ² ρ / r > 1`.
  have hlt : r < ρ * κ ^ 2 := by rwa [div_lt_iff₀ (by positivity)] at hlarge
  have h1 : 1 ≤ κ ^ 2 * (ρ / r) := by
    rw [← mul_div_assoc, le_div_iff₀ hr]
    linarith
  have hκn : (r / ρ) ^ Fintype.card ι ≤ κ ^ (2 * Fintype.card ι) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ hρ]
    linarith
  have hY : κ ^ (2 * Fintype.card ι) ≤ κ ^ (2 * Fintype.card ι + 2) * (ρ / r) := by
    calc κ ^ (2 * Fintype.card ι) = κ ^ (2 * Fintype.card ι) * 1 := (mul_one _).symm
      _ ≤ κ ^ (2 * Fintype.card ι) * (κ ^ 2 * (ρ / r)) := by gcongr
      _ = _ := by ring
  refine (setAverage_ball_inter_norm_apply_rpow_le hν hH hz hγ0 hρ hρr hDu hint).trans ?_
  have hA : 0 ≤ ⨍ x in ball z r ∩ H, ‖Du x‖ ^ γ := average_nonneg fun _ => by positivity
  calc ‖τ‖ ^ γ * ((r / ρ) ^ Fintype.card ι * ⨍ x in ball z r ∩ H, ‖Du x‖ ^ γ)
      ≤ ‖τ‖ ^ γ * ((κ ^ (2 * Fintype.card ι + 2) * (ρ / r)) ^ γ *
          ⨍ x in ball z r ∩ H, ‖Du x‖ ^ γ) := by
        gcongr
        exact hκn.trans ((Real.self_le_rpow_of_one_le (one_le_pow₀ hκ) hγ).trans
          (Real.rpow_le_rpow (by positivity) hY hγ0))
    _ = _ := by ring

/-- The bookkeeping of the constants at small radii. -/
private theorem rpow_mul_le_rpow {κ γ C₀ a T X : ℝ} (n : ℕ) (hκ : 1 ≤ κ) (hγ : 1 ≤ γ)
    (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hT : 0 ≤ T) (hX : 0 ≤ X) :
    κ ^ γ * κ ^ n * ((C₀ * (κ ^ 2 * a)) ^ γ * T * ((κ ^ 2) ^ γ * κ ^ n * X)) ≤
      (κ ^ (2 * n + 5) * C₀ * a) ^ γ * T * X := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have h1 : κ ^ γ * (C₀ * (κ ^ 2 * a)) ^ γ * (κ ^ 2) ^ γ = (κ ^ 5 * C₀ * a) ^ γ := by
    rw [← Real.mul_rpow hκ0 (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have h2 : κ ^ (2 * n) ≤ (κ ^ (2 * n)) ^ γ := Real.self_le_rpow_of_one_le (one_le_pow₀ hκ) hγ
  calc κ ^ γ * κ ^ n * ((C₀ * (κ ^ 2 * a)) ^ γ * T * ((κ ^ 2) ^ γ * κ ^ n * X))
      = κ ^ (2 * n) * (κ ^ γ * (C₀ * (κ ^ 2 * a)) ^ γ * (κ ^ 2) ^ γ) * T * X := by ring
    _ ≤ (κ ^ (2 * n)) ^ γ * (κ ^ 5 * C₀ * a) ^ γ * T * X := by rw [h1]; gcongr
    _ = _ := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 3
        ring

/-- **The pulled-back matrix.** For `S` symmetric and uniformly elliptic with constants `λ, Λ`
and the shear `L x = x + ⟪ν, x⟫ s` along its conormal shear vector `s`, with `L` and its inverse of
norm at most `κ`, the matrix `B` pulled back by `L` is uniformly elliptic with constants `λ / κ²`
and `κⁿ κ² Λ`, and its form is invariant under the reflection in `ν⊥`. The last component states
the ellipticity in the form `TauCeti.PDE.UniformlyEllipticOn`, with the bilinear upper bound. -/
private theorem pullbackPrincipal_transvectionL_spec {S : Matrix ι ι ℝ} {lam Lam κ : ℝ}
    (hS : UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ ι => S) lam Lam) (hSs : S.IsSymm)
    (hν : ν ≠ 0) (hq : matrixBilinearForm S ν ν ≠ 0) (hs : ⟪ν, conormalShearVector S ν⟫_ℝ = 0)
    (hL : ‖transvectionL ν (conormalShearVector S ν)‖ ≤ κ)
    (hLi : ‖transvectionL ν (-conormalShearVector S ν)‖ ≤ κ) :
    (∀ ξ : EuclideanSpace ℝ ι, 1 * lam / κ ^ 2 * ‖ξ‖ ^ 2 ≤
      (pullbackPrincipal (transvectionL ν (conormalShearVector S ν)) (fun _ => S)
        0).toQuadraticForm' ξ) ∧
      (∀ ξ : EuclideanSpace ℝ ι,
        (pullbackPrincipal (transvectionL ν (conormalShearVector S ν)) (fun _ => S)
          0).toQuadraticForm' ξ ≤ κ ^ Fintype.card ι * κ ^ 2 * Lam * ‖ξ‖ ^ 2) ∧
      (∀ ξ η : EuclideanSpace ℝ ι,
        matrixBilinearForm (pullbackPrincipal (transvectionL ν (conormalShearVector S ν))
          (fun _ => S) 0) ((ℝ ∙ ν)ᗮ.reflection ξ) ((ℝ ∙ ν)ᗮ.reflection η) =
        matrixBilinearForm (pullbackPrincipal (transvectionL ν (conormalShearVector S ν))
          (fun _ => S) 0) ξ η) ∧
      UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ ι =>
        pullbackPrincipal (transvectionL ν (conormalShearVector S ν)) (fun _ => S) 0)
        (1 * lam / κ ^ 2) (κ ^ Fintype.card ι * κ ^ 2 * Lam) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hν (Subsingleton.elim _ _)
  have hBe := UniformlyEllipticOn.pullbackPrincipal (Φ := transvectionL ν (conormalShearVector S ν))
    (L := κ) (L' := κ) hS (mapsTo_univ _ _) univ_nonempty
    (fun x _ => by rw [ContinuousLinearMap.fderiv]; exact hL)
    (fun x _ v => by
      rw [ContinuousLinearMap.fderiv]
      calc ‖v‖ = ‖transvectionL ν (-conormalShearVector S ν)
              (transvectionL ν (conormalShearVector S ν) v)‖ := by
            rw [transvectionL_neg_transvectionL hs]
        _ ≤ κ * ‖transvectionL ν (conormalShearVector S ν) v‖ :=
            ((transvectionL ν _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hLi
              (norm_nonneg _)))
    one_pos (fun x _ => by rw [abs_det_fderiv_transvectionL hs])
  -- The pulled-back field does not depend on the point, since the shear is linear.
  have hconst : pullbackPrincipal (transvectionL ν (conormalShearVector S ν)) (fun _ => S) =
      fun _ => pullbackPrincipal (transvectionL ν (conormalShearVector S ν)) (fun _ => S) 0 := by
    funext x
    simp only [pullbackPrincipal_apply, ContinuousLinearMap.fderiv]
  refine ⟨hBe.lower_bound (mem_univ 0), fun ξ => ?_,
    matrixBilinearForm_pullbackPrincipal_reflection_of_fderiv_eq (x := 0) hν hq
      (fun η ξ => by rw [← matrixBilinearForm_transpose_apply, hSs.eq])
      (ContinuousLinearMap.fderiv _), hconst ▸ hBe⟩
  rw [Matrix.toQuadraticForm'_apply]
  exact (le_abs_self _).trans ((hBe.upper_bound (mem_univ 0) ξ ξ).trans_eq (by ring))

omit [DecidableEq ι] in
/-- **The small radii, back from the sheared coordinates.** Let `Dw y = L† ∘ Du (L y) ∘ L` on `H`
for the shear `L x = x + ⟪ν, x⟫ s`, with `L`, `L⁻¹` and their transposes of norm at most
`κ ≥ 1`, and let `z = L z'`. A decay estimate for the tangential column of `Dw` between the
half-balls of radii `κ ρ` and `r / κ` around `z'`, up to an additive term `X ≥ 0`, gives one for
`Du` between those of radii `ρ` and `r` around `z`, up to `κ^γ κⁿ X`. -/
private theorem setAverage_ball_inter_le_of_transvectionL {s z' : EuclideanSpace ℝ ι} {κ C₀ : ℝ}
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) (hz' : ⟪z', ν⟫_ℝ = c₀)
    (hτ : ⟪τ, ν⟫_ℝ = 0) (hs : ⟪ν, s⟫_ℝ = 0) (hκ1 : 1 ≤ κ) (hC₀ : 0 ≤ C₀)
    (hL : ‖transvectionL ν s‖ ≤ κ) (hLi : ‖transvectionL ν (-s)‖ ≤ κ)
    (hLt : ‖transvectionL s ν‖ ≤ κ) (hM : ‖transvectionL (-s) ν‖ ≤ κ)
    (hzz : transvectionL ν s z' = z)
    {Du Dw : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hD : ∀ᵐ y ∂volume.restrict H,
      Dw y = transvectionL s ν ∘L Du (transvectionL ν s y) ∘L transvectionL ν s)
    (hDw : AEStronglyMeasurable Dw (volume.restrict H)) {r ρ γ t X : ℝ} (hγ : 1 ≤ γ) (hρ : 0 < ρ)
    (hκρ : κ * ρ ≤ r / κ) (hint : IntegrableOn (fun x => ‖Du x‖ ^ γ) (ball z r ∩ H))
    (ht : ⨍ x in ball z' (κ * ρ) ∩ H, ‖Dw x τ - t • ν‖ ^ γ ≤
      (C₀ * (κ * ρ / (r / κ))) ^ γ * ‖τ‖ ^ γ * (⨍ x in ball z' (r / κ) ∩ H, ‖Dw x‖ ^ γ) + X) :
    ⨍ x in ball z ρ ∩ H, ‖Du x τ - t • ν‖ ^ γ ≤
      (κ ^ (2 * Fintype.card ι + 5) * C₀ * (ρ / r)) ^ γ * ‖τ‖ ^ γ *
        (⨍ x in ball z r ∩ H, ‖Du x‖ ^ γ) + κ ^ γ * κ ^ Fintype.card ι * X := by
  have hκ : 0 < κ := zero_lt_one.trans_le hκ1
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hr : 0 < r := by
    have h := (mul_pos hκ hρ).trans_le hκρ
    rwa [div_pos_iff_of_pos_right hκ] at h
  rw [← hzz] at hint
  obtain ⟨hintw, hRHS⟩ := integrableOn_and_setIntegral_ball_inter_norm_rpow_le hs hH hκ hL hLt hD
    hDw hγ0 hint
  -- The column of `Dw` lies in `L^γ` on the half-ball of radius `κ ρ`.
  have hgi : IntegrableOn (fun y => ‖Dw y τ - t • ν‖ ^ γ) (ball z' (κ * ρ) ∩ H) := by
    have : IsFiniteMeasure (volume.restrict (ball z' (r / κ) ∩ (H : Set (EuclideanSpace ℝ ι)))) :=
      isFiniteMeasure_restrict.2 (measure_inter_lt_top_of_left_ne_top measure_ball_lt_top.ne).ne
    have hγ0' : 0 < γ := zero_lt_one.trans_le hγ
    have hDγ := (memLp_ofReal_iff_integrable_norm_rpow hγ0'
      (hDw.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))).2 hintw
    exact IntegrableOn.mono_set (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) τ).comp_memLp'
      hDγ).integrable_norm_sub_const_rpow hγ0' (t • ν))
      (inter_subset_inter_left _ (ball_subset_ball hκρ))
  have hLHS := setIntegral_ball_inter_norm_apply_sub_rpow_le hs hH hκ hLi hM
    ((real_inner_comm τ ν).trans hτ) hD hγ0 hgi
  rw [hzz] at hLHS hRHS
  -- The half-balls around `z` and `z'` have the same measure at equal radii.
  have hA1 := setAverage_le_mul_mul_setAverage_of_setIntegral_le
    (measureReal_ball_inter_pos hν hH hz hρ)
    (pow_pos hκ (Fintype.card ι)) (by
      rw [measureReal_ball_inter_eq_div_pow_mul hν hH hz' (by positivity) hρ,
        measureReal_ball_inter_eq hν hH hz', measureReal_ball_inter_eq hν hH hz,
        mul_div_cancel_right₀ _ hρ.ne']) hLHS
  have hA2 := setAverage_le_mul_mul_setAverage_of_setIntegral_le
    (measureReal_ball_inter_pos hν hH hz' (div_pos hr hκ)) (pow_pos hκ (Fintype.card ι)) (by
      rw [measureReal_ball_inter_eq_div_pow_mul hν hH hz hr.le (div_pos hr hκ),
        measureReal_ball_inter_eq hν hH hz, measureReal_ball_inter_eq hν hH hz',
        div_div_cancel₀ hr.ne']) hRHS
  rw [show κ * ρ / (r / κ) = κ ^ 2 * (ρ / r) by field_simp] at ht
  refine hA1.trans ?_
  calc κ ^ γ * κ ^ Fintype.card ι * ⨍ x in ball z' (κ * ρ) ∩ H, ‖Dw x τ - t • ν‖ ^ γ
      ≤ κ ^ γ * κ ^ Fintype.card ι * ((C₀ * (κ ^ 2 * (ρ / r))) ^ γ * ‖τ‖ ^ γ *
          ((κ ^ 2) ^ γ * κ ^ Fintype.card ι * ⨍ x in ball z r ∩ H, ‖Du x‖ ^ γ) + X) := by
        gcongr
        exact ht.trans (by gcongr)
    _ = κ ^ γ * κ ^ Fintype.card ι * ((C₀ * (κ ^ 2 * (ρ / r))) ^ γ * ‖τ‖ ^ γ *
          ((κ ^ 2) ^ γ * κ ^ Fintype.card ι * ⨍ x in ball z r ∩ H, ‖Du x‖ ^ γ)) +
        κ ^ γ * κ ^ Fintype.card ι * X := by ring
    _ ≤ _ := add_le_add_left (rpow_mul_le_rpow (Fintype.card ι) hκ1 hγ hC₀
        (div_nonneg hρ.le hr.le) (Real.rpow_nonneg (norm_nonneg τ) γ)
        (average_nonneg fun x => Real.rpow_nonneg (norm_nonneg (Du x)) γ)) _

/-- **The shear along the conormal shear vector.** Let `S` be symmetric and uniformly elliptic with
constants `λ, Λ`, let `κ = 1 + Λ / λ`, and let `L x = x + ⟪ν, x⟫ s` be the shear along the conormal
shear vector `s` of `S`. Then `L`, its inverse and their transposes have norm at most `κ`, the
matrix `B` pulled back by `L` has the properties of `pullbackPrincipal_transvectionL_spec`, the
function `w = u ∘ L` has zero boundary values with `D²w = L† ∘ D²u (L ·) ∘ L` on `H`, and
`z' = L⁻¹ z` lies on the hyperplane with `L z' = z`. -/
private theorem exists_transvectionL_comp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {S : Matrix ι ι ℝ} {lam Lam : ℝ}
    (hS : UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ ι => S) lam Lam) (hSs : S.IsSymm)
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀)
    {u : Wkp volume H p 2} (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) :
    ∃ (s z' : EuclideanSpace ℝ ι) (w : Wkp volume H p 2), ⟪ν, s⟫_ℝ = 0 ∧
      ‖transvectionL ν s‖ ≤ 1 + Lam / lam ∧ ‖transvectionL ν (-s)‖ ≤ 1 + Lam / lam ∧
      ‖transvectionL s ν‖ ≤ 1 + Lam / lam ∧ ‖transvectionL (-s) ν‖ ≤ 1 + Lam / lam ∧
      ((∀ ξ : EuclideanSpace ℝ ι, 1 * lam / (1 + Lam / lam) ^ 2 * ‖ξ‖ ^ 2 ≤
        (pullbackPrincipal (transvectionL ν s) (fun _ => S) 0).toQuadraticForm' ξ) ∧
      (∀ ξ : EuclideanSpace ℝ ι,
        (pullbackPrincipal (transvectionL ν s) (fun _ => S) 0).toQuadraticForm' ξ ≤
          (1 + Lam / lam) ^ Fintype.card ι * (1 + Lam / lam) ^ 2 * Lam * ‖ξ‖ ^ 2) ∧
      (∀ ξ η : EuclideanSpace ℝ ι,
        matrixBilinearForm (pullbackPrincipal (transvectionL ν s) (fun _ => S) 0)
          ((ℝ ∙ ν)ᗮ.reflection ξ) ((ℝ ∙ ν)ᗮ.reflection η) =
        matrixBilinearForm (pullbackPrincipal (transvectionL ν s) (fun _ => S) 0) ξ η) ∧
      UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ ι =>
        pullbackPrincipal (transvectionL ν s) (fun _ => S) 0)
        (1 * lam / (1 + Lam / lam) ^ 2)
        ((1 + Lam / lam) ^ Fintype.card ι * (1 + Lam / lam) ^ 2 * Lam)) ∧
      Wkp.firstOrder 1 w ∈ w1p0Submodule volume H p ∧
      (∀ᵐ y ∂volume.restrict H, Wkp.iteratedGradient 1 w y =
        transvectionL s ν ∘L Wkp.iteratedGradient 1 u (transvectionL ν s y) ∘L
          transvectionL ν s) ∧
      transvectionL ν s z' = z ∧ ⟪z', ν⟫_ℝ = c₀ := by
  have hlam := hS.pos
  have hS₁ := hS.lower_bound (mem_univ 0)
  have hS₂ := hS.upper_bound (mem_univ 0)
  have hq := (matrixBilinearForm_self_pos hlam hν hS₁).ne'
  have hs := inner_conormalShearVector_right_eq_zero hν hq
  have hL := norm_transvectionL_conormalShearVector_right_le hlam hν hS₁ hS₂
  have hLi := norm_transvectionL_neg_conormalShearVector_right_le hlam hν hS₁ hS₂
  set s := conormalShearVector S ν
  -- The sheared function `w = u ∘ L`, with `D²w = L† ∘ D²u (L ·) ∘ L`.
  have hHH : (H : Set (EuclideanSpace ℝ ι)) = transvectionEquivL hs ⁻¹' H := by
    ext x
    simp only [mem_preimage, SetLike.mem_coe, hH, transvectionEquivL_apply]
    rw [real_inner_comm ν (transvectionL ν s x), inner_transvectionL hs, real_inner_comm x ν]
  obtain ⟨w, -, hwD, hw0⟩ := Wkp.exists_value_ae_eq_comp_continuousLinearEquiv hp
    (transvectionEquivL hs) hHH u
  have hD : ∀ᵐ y ∂volume.restrict H, Wkp.iteratedGradient 1 w y =
      transvectionL s ν ∘L Wkp.iteratedGradient 1 u (transvectionL ν s y) ∘L transvectionL ν s := by
    have hLe : ((transvectionEquivL hs : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) = transvectionL ν s := by
      ext v; simp
    filter_upwards [hwD] with y hy
    rw [hy, hLe, adjoint_transvectionL, transvectionEquivL_apply]
  -- The point `z' = L⁻¹ z`.
  refine ⟨s, transvectionL ν (-s) z, w, hs, hL, hLi,
    norm_transvectionL_conormalShearVector_left_le hlam hν hS₁ hS₂,
    norm_transvectionL_neg_conormalShearVector_left_le hlam hν hS₁ hS₂,
    pullbackPrincipal_transvectionL_spec hS hSs hν hq hs hL hLi, hw0 hu0, hD,
    transvectionL_transvectionL_neg hs z, ?_⟩
  rw [real_inner_comm, inner_transvectionL (by rw [inner_neg_right, hs, neg_zero]),
    real_inner_comm, hz]

/-- **The decay estimate at small radii, for a symmetric matrix.** In the coordinates of the
shear along the conormal shear vector `s` of `S`, the pulled-back matrix is compatible with the
reflection, and the decay estimate there transfers back, for `ρ ≤ r / κ²` with `κ = 1 + Λ / λ`. -/
private theorem exists_setAverage_ball_inter_le_of_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {S : Matrix ι ι ℝ} {lam Lam : ℝ}
    (hS : UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ ι => S) lam Lam) (hSs : S.IsSymm)
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) (hτ : ⟪τ, ν⟫_ℝ = 0)
    {u : Wkp volume H p 2} (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) {r ρ γ : ℝ}
    (heq : ∀ᵐ x ∂volume.restrict (ball z r ∩ H), ∑ i, ∑ j, S i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = 0)
    (hγ : 1 ≤ γ) (hint : IntegrableOn (fun x => ‖Wkp.iteratedGradient 1 u x‖ ^ γ) (ball z r ∩ H))
    (hρ : 0 < ρ) (hsmall : ρ ≤ r / (1 + Lam / lam) ^ 2) :
    ∃ t : ℝ, ⨍ x in ball z ρ ∩ H, ‖Wkp.iteratedGradient 1 u x τ - t • ν‖ ^ γ ≤
      ((1 + Lam / lam) ^ (2 * Fintype.card ι + 5) *
        (2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) *
          √((1 + Lam / lam) ^ Fintype.card ι * (1 + Lam / lam) ^ 2 * Lam /
            (1 * lam / (1 + Lam / lam) ^ 2)) ^ (Fintype.card ι + 1)) * (ρ / r)) ^ γ *
        ‖τ‖ ^ γ * ⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ := by
  have hlam := hS.pos
  have hκ1 : 1 ≤ 1 + Lam / lam := le_add_of_nonneg_right (div_nonneg hS.upper_nonneg hlam.le)
  have hκ : 0 < 1 + Lam / lam := zero_lt_one.trans_le hκ1
  obtain ⟨s, z', w, hs, hL, hLi, hLt, hM, ⟨hB, hB', hBR, -⟩, hw0, hD, hzz, hz'⟩ :=
    exists_transvectionL_comp hp hS hSs hν hH hz hu0
  -- The decay estimate in the sheared coordinates, around `z' = L⁻¹ z`.
  have hκρ : (1 + Lam / lam) * ρ ≤ r / (1 + Lam / lam) := by
    rw [le_div_iff₀ hκ]
    rw [le_div_iff₀ (by positivity)] at hsmall
    linarith
  rw [← hzz] at heq
  obtain ⟨hintw, -⟩ := integrableOn_and_setIntegral_ball_inter_norm_rpow_le hs hH hκ hL hLt hD
    (Lp.aestronglyMeasurable _) (zero_le_one.trans hγ) (by rwa [hzz])
  obtain ⟨t, ht⟩ := exists_setAverage_ball_inter_le_of_reflection (by positivity) hB hB' hBR hν hH
    hz' hτ hw0 (ae_sum_pullbackPrincipal_mul_inner_eq (f := fun _ => 0) hs hH hκ hL hD heq)
    hγ hintw (by positivity) hκρ
  exact ⟨t, (setAverage_ball_inter_le_of_transvectionL hν hH hz hz' hτ hs hκ1 (by positivity) hL
    hLi hLt hM hzz hD (Lp.aestronglyMeasurable _) hγ hρ hκρ hint
    (ht.trans (le_add_of_nonneg_right le_rfl))).trans_eq (by rw [mul_zero, add_zero])⟩

/-- **Decay of the `L^γ` mean oscillation of the Hessian at a flat boundary, for constant
coefficients.** Let `0 < λ`. There is `C > 0`, depending only on the dimension `n`, `λ` and `Λ`,
with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `z` lie on its boundary
hyperplane, let `τ` be tangential, `⟪τ, ν⟫ = 0`, and let `A` be a constant matrix, uniformly
elliptic with constants `λ, Λ` and not necessarily symmetric. Let `u ∈ W^{2,p}(H)`, `1 ≤ p < ∞`,
have first-order part in `W^{1,p}_0(H)` and solve `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = 0` almost everywhere on
`B_r⁺ = B(z, r) ∩ H`, and let `γ ≥ 1` with `‖D²u‖^γ` integrable on `B_r⁺`. Then for `0 < ρ ≤ r`
there is a real `t` with

`⨍_{B_ρ⁺} ‖D²u τ - t ν‖^γ ≤ (C ρ / r)^γ ‖τ‖^γ ⨍_{B_r⁺} ‖D²u‖^γ`.

Only multiples of `ν` are compared with the tangential column `D²u τ`: on the hyperplane, where
`u` vanishes, the tangential columns of a smooth Hessian are normal. -/
theorem exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {H : Opens (EuclideanSpace ℝ ι)}
      {A : Matrix ι ι ℝ} {ν z τ : EuclideanSpace ℝ ι} {c₀ r ρ γ : ℝ} {u : Wkp volume H p 2},
      p ≠ ⊤ → UniformlyEllipticOn (ball z r) (fun _ => A) lam Lam → ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ⟪z, ν⟫_ℝ = c₀ → ⟪τ, ν⟫_ℝ = 0 →
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      (∀ᵐ x ∂volume.restrict (ball z r ∩ H), ∑ i, ∑ j, A i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          0) →
      1 ≤ γ → IntegrableOn (fun x => ‖Wkp.iteratedGradient 1 u x‖ ^ γ) (ball z r ∩ H) →
      0 < ρ → ρ ≤ r →
      ∃ t : ℝ, ⨍ x in ball z ρ ∩ H, ‖Wkp.iteratedGradient 1 u x τ - t • ν‖ ^ γ ≤
        (C * (ρ / r)) ^ γ * ‖τ‖ ^ γ * ⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ := by
  refine ⟨(1 + |Lam / lam|) ^ (2 * Fintype.card ι + 5) *
    (2 ^ (3 * Fintype.card ι + 4) * (Fintype.card ι + 1) *
      √((1 + |Lam / lam|) ^ Fintype.card ι * (1 + |Lam / lam|) ^ 2 * Lam /
        (1 * lam / (1 + |Lam / lam|) ^ 2)) ^ (Fintype.card ι + 1) + 1), by positivity, ?_⟩
  intro p _ H A ν z τ c₀ r ρ γ u hp hA hν hH hz hτ hu0 heq hγ hint hρ hρr
  rw [abs_of_nonneg (div_nonneg hA.upper_nonneg hlam.le)]
  have hLam : 0 ≤ Lam := hA.upper_nonneg
  have hr : 0 < r := hρ.trans_le hρr
  have hκ1 : 1 ≤ 1 + Lam / lam := le_add_of_nonneg_right (div_nonneg hA.upper_nonneg hlam.le)
  -- Only the symmetric part of `A` enters, since the weak Hessian is symmetric.
  have hS := hA.coefficientSymmetricPart.const_of_mem (mem_ball_self (hρ.trans_le hρr)) univ
  have heqS : ∀ᵐ x ∂volume.restrict (ball z r ∩ H), ∑ i, ∑ j, coefficientSymmetricPart A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        0 := by
    filter_upwards [heq, ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (Wkp.adjoint_iteratedGradient_one_ae_eq u)] with x h1 h2
    rw [sum_coefficientSymmetricPart_mul_inner_apply_single A h2]
    exact h1
  rcases le_or_gt ρ (r / (1 + Lam / lam) ^ 2) with hsmall | hlarge
  · obtain ⟨t, ht⟩ := exists_setAverage_ball_inter_le_of_le hp hS
      (coefficientSymmetricPart_isSymm A) hν hH hz hτ hu0 heqS hγ hint hρ hsmall
    refine ⟨t, ht.trans ?_⟩
    have hA : 0 ≤ ⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ :=
      average_nonneg fun _ => by positivity
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  · refine ⟨0, ?_⟩
    simp only [zero_smul, sub_zero]
    refine (setAverage_ball_inter_norm_apply_rpow_le_of_lt hν hH hz hκ1 hγ hρ hρr hlarge
      ((Lp.aestronglyMeasurable _).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)) hint).trans ?_
    have hA : 0 ≤ ⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ :=
      average_nonneg fun _ => by positivity
    gcongr
    calc (1 + Lam / lam) ^ (2 * Fintype.card ι + 2)
        ≤ (1 + Lam / lam) ^ (2 * Fintype.card ι + 5) :=
          pow_le_pow_right₀ hκ1 (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_left (by positivity))

end Main

/-! ### The estimate with a right-hand side -/

section RightHandSide

omit [Fintype ι] in
/-- **The right-hand side in sheared coordinates.** For the shear `L x = x + ⟪ν, x⟫ s` with
`‖L‖ ≤ κ`, and points `z'` and `z = L z'` of the boundary hyperplane, the mean of `|f ∘ L|^γ` over
`B(z', r / κ) ∩ H` is at most `κⁿ` times the mean of `|f|^γ` over `B(z, r) ∩ H`. -/
private theorem setAverage_ball_inter_norm_comp_transvectionL_rpow_le [Fintype ι]
    {ν s z z' : EuclideanSpace ℝ ι} {c₀ κ r γ : ℝ} {H : Opens (EuclideanSpace ℝ ι)} (hν : ν ≠ 0)
    (hs : ⟪ν, s⟫_ℝ = 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀)
    (hz' : ⟪z', ν⟫_ℝ = c₀) (hzz : transvectionL ν s z' = z) (hκ : 0 < κ)
    (hL : ‖transvectionL ν s‖ ≤ κ) (hr : 0 < r) {f : EuclideanSpace ℝ ι → ℝ}
    (hint : IntegrableOn (fun x => ‖f x‖ ^ γ) (ball z r ∩ H)) :
    ⨍ y in ball z' (r / κ) ∩ H, ‖f (transvectionL ν s y)‖ ^ γ ≤
      κ ^ Fintype.card ι * ⨍ x in ball z r ∩ H, ‖f x‖ ^ γ := by
  have hmaps := mapsTo_transvectionL_ball_inter (z' := z') hs hH hκ hL r
  rw [hzz] at hmaps
  have hcomp := ((measurePreserving_transvectionL volume hs).integrableOn_comp_preimage
    (measurableEmbedding_transvectionL hs)).2 hint
  -- The shear preserves Lebesgue measure and maps the smaller half-ball into the larger one.
  have hI : ∫ y in ball z' (r / κ) ∩ H, ‖f (transvectionL ν s y)‖ ^ γ ≤
      1 * ∫ x in ball z r ∩ H, ‖f x‖ ^ γ := by
    rw [one_mul]
    calc _ ≤ ∫ y in transvectionL ν s ⁻¹' (ball z r ∩ H), ‖f (transvectionL ν s y)‖ ^ γ :=
          setIntegral_mono_set hcomp (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
            (ae_of_all _ fun y hy => hmaps hy)
      _ = _ := (measurePreserving_transvectionL volume hs).setIntegral_preimage_emb
          (measurableEmbedding_transvectionL hs) (fun x => ‖f x‖ ^ γ) _
  have h := setAverage_le_mul_mul_setAverage_of_setIntegral_le
    (measureReal_ball_inter_pos hν hH hz' (div_pos hr hκ)) (pow_pos hκ (Fintype.card ι)) (by
      rw [measureReal_ball_inter_eq_div_pow_mul hν hH hz hr.le (div_pos hr hκ),
        measureReal_ball_inter_eq hν hH hz, measureReal_ball_inter_eq hν hH hz',
        div_div_cancel₀ hr.ne']) hI
  rwa [one_mul] at h

variable {n : ℕ} {ν z τ : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}
  {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

omit [Fintype ι] in
/-- On a ball `B`, the weak Hessian of `u ∈ W^{2,p}(Ω)` lies in `L^γ(B ∩ Ω)` for `γ ≤ p`. -/
private theorem memLp_iteratedGradient_ball_inter {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {γ : ℝ} (hγp : ENNReal.ofReal γ ≤ p)
    (u : Wkp volume Ω p 2) (c : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) :
    MemLp (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal γ)
      (volume.restrict (ball c R ∩ Ω)) := by
  have : IsFiniteMeasure
      (volume.restrict (ball c R ∩ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :=
    isFiniteMeasure_restrict.2 (measure_inter_lt_top_of_left_ne_top measure_ball_lt_top.ne).ne
  have h := (Lp.memLp (Wkp.iteratedGradient 1 u)).restrict (ball c R)
  rw [Measure.restrict_restrict measurableSet_ball] at h
  exact h.mono_exponent hγp

omit [Fintype ι] in
/-- **The right-hand side of the reflected equation.** Let the form of `B` be invariant under the
reflection in `ν⊥`, let `D` solve `∑ᵢⱼ Bᵢⱼ ⟪D eᵢ, eⱼ⟫ = f` on the half-ball `B(z, R) ∩ H` centred
on the hyperplane, and let `E` agree almost everywhere with the odd reflection of `D` and lie in
`L^γ(B(z, R))`. Then the mean of `|∑ᵢⱼ Bᵢⱼ ⟪E eᵢ, eⱼ⟫|^γ` over the ball is the mean of `|f|^γ`
over the half-ball. -/
private theorem setAverage_ball_norm_contraction_rpow_eq
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {γ R : ℝ} (hγ0 : 0 < γ)
    (hBR : ∀ ξ η : EuclideanSpace ℝ (Fin (n + 1)), matrixBilinearForm B ((ℝ ∙ ν)ᗮ.reflection ξ)
      ((ℝ ∙ ν)ᗮ.reflection η) = matrixBilinearForm B ξ η)
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀)
    {D E : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (heq : ∀ᵐ x ∂volume.restrict (ball z R ∩ H), ∑ i, ∑ j, B i j *
      ⟪D x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x)
    (hE : E =ᵐ[volume] reflField ν c₀ H D)
    (hEγ : MemLp E (ENNReal.ofReal γ) (volume.restrict (ball z R))) :
    ⨍ x in ball z R, ‖Matrix.contraction B (E x)‖ ^ γ = ⨍ x in ball z R ∩ H, ‖f x‖ ^ γ := by
  -- The contraction of `E` with `B` is the odd reflection `g` of `f` on `B(z, R)`.
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x =>
    (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator f x -
      (H : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator f (hyperplaneReflection ν c₀ x)
  have hcg : ∀ᵐ x ∂volume.restrict (ball z R),
      ‖Matrix.contraction B (E x)‖ ^ γ = ‖g x‖ ^ γ := by
    filter_upwards [ae_restrict_of_ae hE, ae_sum_mul_inner_reflField_eq hBR hν hH hz heq]
      with x hx h
    rw [Matrix.contraction_apply, hx, h]
  have hgσ : ∀ x, ‖g (hyperplaneReflection ν c₀ x)‖ ^ γ = ‖g x‖ ^ γ := fun x => by
    simp only [g, hyperplaneReflection_hyperplaneReflection]
    rw [← norm_neg, neg_sub]
  have hgint : IntegrableOn (fun x => ‖g x‖ ^ γ) (ball z R) := by
    have hc := (Matrix.contraction B).comp_memLp' hEγ
    exact ((memLp_ofReal_iff_integrable_norm_rpow hγ0 hc.aestronglyMeasurable).1 hc).congr hcg
  -- `|g|^γ` is invariant under the reflection, and `g = f` on `H`.
  rw [average_congr hcg, setAverage_ball_eq_setAverage_setOf_lt_inner_inter_ball hν hz hgσ hgint,
    ← ball_inter_eq_setOf_lt_inner_inter_ball hH]
  refine setAverage_congr_fun (measurableSet_ball.inter H.isOpen.measurableSet)
    (ae_of_all _ fun x hx => ?_)
  have hρx : hyperplaneReflection ν c₀ x ∉ (H : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [SetLike.mem_coe, hH, inner_hyperplaneReflection hν]
    linarith [(hH x).1 hx.2]
  simp only [g, indicator_of_mem hx.2, indicator_of_notMem hρx, sub_zero]

omit [Fintype ι] in
/-- **The estimate with a right-hand side for coefficients compatible with the reflection.** Let
the form of `B` be invariant under the reflection in `ν⊥`, and let `C₁, C₂` be constants of the
one-ball estimate for `B` in the whole space
(`TauCeti.PDE.exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le`). If
`w ∈ W^{2,p}(H)`, `γ ≤ p`, has zero boundary values and solves `∑ᵢⱼ Bᵢⱼ ∂ᵢ∂ⱼw = f` on the
half-ball `B(z, R) ∩ H` centred on the hyperplane, then the odd reflection of `w` solves the
equation on the whole ball with the odd reflection of `f` on the right, and the one-ball estimate
for it passes to the tangential columns of `D²w` on the half-balls. -/
private theorem exists_setAverage_ball_inter_le_add_of_reflection {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {γ C₁ C₂ : ℝ}
    (hone : ∀ (V : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ p 2)
      {c : EuclideanSpace ℝ (Fin (n + 1))} {ρ κ : ℝ}, 0 < ρ → 1 ≤ κ →
      ⨍ y in ball c ρ,
          ‖Wkp.iteratedGradient 1 V y - ⨍ x in ball c ρ, Wkp.iteratedGradient 1 V x‖ ^ γ ≤
        C₁ / κ ^ γ * (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 V y‖ ^ γ) +
          C₂ * κ ^ (n + 1) *
            ⨍ y in ball c (κ * ρ), ‖Matrix.contraction B (Wkp.iteratedGradient 1 V y)‖ ^ γ)
    (hBR : ∀ ξ η : EuclideanSpace ℝ (Fin (n + 1)), matrixBilinearForm B ((ℝ ∙ ν)ᗮ.reflection ξ)
      ((ℝ ∙ ν)ᗮ.reflection η) = matrixBilinearForm B ξ η)
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) (hτ : ⟪τ, ν⟫_ℝ = 0)
    (hγ : 1 ≤ γ) (hγp : ENNReal.ofReal γ ≤ p) {w : Wkp volume H p 2}
    (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume H p) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {s R : ℝ}
    (heq : ∀ᵐ x ∂volume.restrict (ball z R ∩ H), ∑ i, ∑ j, B i j *
      ⟪Wkp.iteratedGradient 1 w x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x)
    (hs : 0 < s) (hsR : s ≤ R) :
    ∃ t : ℝ, ⨍ x in ball z s ∩ H, ‖Wkp.iteratedGradient 1 w x τ - t • ν‖ ^ γ ≤
      ‖τ‖ ^ γ * (C₁ * (s / R) ^ γ * (⨍ x in ball z R ∩ H, ‖Wkp.iteratedGradient 1 w x‖ ^ γ) +
        C₂ * (R / s) ^ (n + 1) * ⨍ x in ball z R ∩ H, ‖f x‖ ^ γ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  obtain ⟨V, -, hVG⟩ := Wkp.exists_value_ae_eq_sub_comp_hyperplaneReflection hν hH w hw0
  -- `hVG` says that the Hessian of the reflection `V` is the reflected field.
  replace hVG : (Wkp.iteratedGradient 1 V : EuclideanSpace ℝ (Fin (n + 1)) → _) =ᵐ[volume]
      reflField ν c₀ H (Wkp.iteratedGradient 1 w) := by rwa [reflField_eq]
  -- The Hessian of `V` lies in `L^γ` on `B(z, R)`, and its contraction with `B` is controlled by
  -- the right-hand side on the half-ball.
  have hVγ : MemLp (Wkp.iteratedGradient 1 V : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (ENNReal.ofReal γ) (volume.restrict (ball z R)) := by
    simpa only [TopologicalSpace.Opens.coe_top, inter_univ] using
      memLp_iteratedGradient_ball_inter hγp V z R
  have h5 := setAverage_ball_norm_contraction_rpow_eq hγ0 hBR hν hH hz heq hVG hVγ
  -- The Hessian of `V` is the reflected field `G`, which has the symmetries of an odd field.
  have hGγR : MemLp (reflField ν c₀ H (Wkp.iteratedGradient 1 w)) (ENNReal.ofReal γ)
      (volume.restrict (ball z R)) := hVγ.ae_eq (ae_restrict_of_ae hVG)
  have hGint : IntegrableOn (fun x => ‖reflField ν c₀ H (Wkp.iteratedGradient 1 w) x‖ ^ γ)
      (ball z R) := (memLp_ofReal_iff_integrable_norm_rpow hγ0 hGγR.aestronglyMeasurable).1 hGγR
  have hfield := reflField_hyperplaneReflection (ν := ν) (c₀ := c₀) (H := (H : Set _))
    (Wkp.iteratedGradient 1 w)
  have hnorm := norm_reflField_hyperplaneReflection (ν := ν) (c₀ := c₀) (H := (H : Set _))
    (Wkp.iteratedGradient 1 w)
  have hmemH : ∀ x ∈ (H : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      reflField ν c₀ H (Wkp.iteratedGradient 1 w) x = Wkp.iteratedGradient 1 w x :=
    fun x hx => reflField_of_mem hν hH _ hx
  generalize reflField ν c₀ H (Wkp.iteratedGradient 1 w) = G at hVG hGγR hGint hfield hnorm hmemH
  obtain ⟨t, ht⟩ := exists_setAverage_ball_inter_norm_apply_sub_smul_rpow_le hν hH hz hτ hγ
    hfield hmemH (hGγR.mono_measure (Measure.restrict_mono (ball_subset_ball hsR) le_rfl))
  refine ⟨t, ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  -- The one-ball estimate for `V` on `B(z, s) ⊆ B(z, R)`, with `κ = R / s`.
  have h1 := hone V (c := z) hs ((one_le_div hs).2 hsR)
  rw [div_mul_cancel₀ R hs.ne'] at h1
  have hae := ae_restrict_of_ae (s := ball z s) hVG
  have h3 : ⨍ x in ball z s, ‖G x - ⨍ y in ball z s, G y‖ ^ γ =
      ⨍ x in ball z s, ‖Wkp.iteratedGradient 1 V x -
        ⨍ y in ball z s, Wkp.iteratedGradient 1 V y‖ ^ γ :=
    average_congr (hae.mono fun x hx => by dsimp only; rw [hx, average_congr hae])
  have h4 : ⨍ x in ball z R, ‖Wkp.iteratedGradient 1 V x‖ ^ γ =
      ⨍ x in ball z R ∩ H, ‖Wkp.iteratedGradient 1 w x‖ ^ γ := by
    rw [← setAverage_ball_norm_rpow_eq hν hH hz hnorm hmemH hGint]
    exact average_congr ((ae_restrict_of_ae (s := ball z R) hVG).mono fun x hx => by
      dsimp only; rw [hx])
  rw [h3]
  refine h1.trans_eq ?_
  rw [h4, h5, ← inv_div s R, Real.inv_rpow (div_nonneg hs.le (hs.le.trans hsR)), div_inv_eq_mul]

omit [Fintype ι] in
/-- **The estimate with a right-hand side at small radii, for a symmetric matrix.** In the
coordinates of the shear along the conormal shear vector of `S`, the pulled-back matrix is
compatible with the reflection, and the estimate there transfers back, for `ρ ≤ r / κ²` with
`κ = 1 + Λ / λ`; `hone` is the one-ball estimate for the elliptic constants of the pulled-back
matrix. -/
private theorem exists_setAverage_ball_inter_le_add_of_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam γ C₁ C₂ : ℝ}
    (hone : ∀ {s : ℝ≥0∞} [Fact (1 ≤ s)], ENNReal.ofReal γ ≤ s →
      ∀ (V : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ s 2)
        {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {c : EuclideanSpace ℝ (Fin (n + 1))}
        {ρ κ : ℝ}, 0 < ρ → 1 ≤ κ → UniformlyEllipticOn (ball c (κ * ρ)) (fun _ => B)
          (1 * lam / (1 + Lam / lam) ^ 2)
          ((1 + Lam / lam) ^ Fintype.card (Fin (n + 1)) * (1 + Lam / lam) ^ 2 * Lam) →
        ⨍ y in ball c ρ,
            ‖Wkp.iteratedGradient 1 V y - ⨍ x in ball c ρ, Wkp.iteratedGradient 1 V x‖ ^ γ ≤
          C₁ / κ ^ γ * (⨍ y in ball c (κ * ρ), ‖Wkp.iteratedGradient 1 V y‖ ^ γ) +
            C₂ * κ ^ (n + 1) *
              ⨍ y in ball c (κ * ρ), ‖Matrix.contraction B (Wkp.iteratedGradient 1 V y)‖ ^ γ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hS : UniformlyEllipticOn univ (fun _ : EuclideanSpace ℝ (Fin (n + 1)) => S) lam Lam)
    (hSs : S.IsSymm) (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀)
    (hτ : ⟪τ, ν⟫_ℝ = 0) (hγ : 1 ≤ γ) (hγp : ENNReal.ofReal γ ≤ p) {u : Wkp volume H p 2}
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r ρ : ℝ}
    (heq : ∀ᵐ x ∂volume.restrict (ball z r ∩ H), ∑ i, ∑ j, S i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ = f x)
    (hρ : 0 < ρ) (hsmall : ρ ≤ r / (1 + Lam / lam) ^ 2) :
    ∃ t : ℝ, ⨍ x in ball z ρ ∩ H, ‖Wkp.iteratedGradient 1 u x τ - t • ν‖ ^ γ ≤
      ((1 + Lam / lam) ^ (2 * Fintype.card (Fin (n + 1)) + 5) * C₁ ^ γ⁻¹ * (ρ / r)) ^ γ *
          ‖τ‖ ^ γ * (⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ) +
        (1 + Lam / lam) ^ γ * (1 + Lam / lam) ^ Fintype.card (Fin (n + 1)) *
          (‖τ‖ ^ γ * (C₂ * (r / ρ) ^ (n + 1) *
            ((1 + Lam / lam) ^ Fintype.card (Fin (n + 1)) *
              ⨍ x in ball z r ∩ H, ‖f x‖ ^ γ))) := by
  have hlam := hS.pos
  have hκ1 : 1 ≤ 1 + Lam / lam := le_add_of_nonneg_right (div_nonneg hS.upper_nonneg hlam.le)
  have hκ : 0 < 1 + Lam / lam := zero_lt_one.trans_le hκ1
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hr : 0 < r := by
    have h := hρ.trans_le hsmall
    rwa [div_pos_iff_of_pos_right (by positivity)] at h
  obtain ⟨s, z', w, hs, hL, hLi, hLt, hM, ⟨-, -, hBR, hBu⟩, hw0, hD, hzz, hz'⟩ :=
    exists_transvectionL_comp hp hS hSs hν hH hz hu0
  have hκρ : (1 + Lam / lam) * ρ ≤ r / (1 + Lam / lam) := by
    rw [le_div_iff₀ hκ]
    rw [le_div_iff₀ (by positivity)] at hsmall
    linarith
  -- `D²u` and the right-hand side lie in `L^γ` on `B(z, r) ∩ H`.
  have hDu := memLp_iteratedGradient_ball_inter hγp u z r
  have hint : IntegrableOn (fun x => ‖Wkp.iteratedGradient 1 u x‖ ^ γ) (ball z r ∩ H) :=
    (memLp_ofReal_iff_integrable_norm_rpow hγ0 hDu.aestronglyMeasurable).1 hDu
  have hfint : IntegrableOn (fun x => ‖f x‖ ^ γ) (ball z r ∩ H) := by
    have hc := (Matrix.contraction S).comp_memLp' hDu
    refine ((memLp_ofReal_iff_integrable_norm_rpow hγ0 hc.aestronglyMeasurable).1 hc).congr ?_
    filter_upwards [heq] with x hx
    rw [Function.comp_apply, Matrix.contraction_apply, hx]
  -- The estimate in the sheared coordinates, around `z'` with radii `κ ρ` and `r / κ`.
  rw [← hzz] at heq
  obtain ⟨t, ht⟩ := exists_setAverage_ball_inter_le_add_of_reflection
    (fun V {_} {_} {_} hρ' hκ' => hone hγp V hρ' hκ' (hBu.mono_set (subset_univ _))) hBR hν hH
    hz' hτ hγ hγp hw0 (ae_sum_pullbackPrincipal_mul_inner_eq hs hH hκ hL hD heq)
    (by positivity : 0 < (1 + Lam / lam) * ρ) hκρ
  have hf := setAverage_ball_inter_norm_comp_transvectionL_rpow_le hν hs hH hz hz' hzz hκ hL hr
    hfint
  refine ⟨t, (setAverage_ball_inter_le_of_transvectionL (C₀ := C₁ ^ γ⁻¹)
    (X := ‖τ‖ ^ γ * (C₂ * (r / (1 + Lam / lam) / ((1 + Lam / lam) * ρ)) ^ (n + 1) *
      ⨍ y in ball z' (r / (1 + Lam / lam)) ∩ H, ‖f (transvectionL ν s y)‖ ^ γ))
    hν hH hz hz' hτ hs hκ1 (Real.rpow_nonneg hC₁ _) hL hLi hLt hM hzz hD
    (Lp.aestronglyMeasurable _) hγ hρ hκρ hint (ht.trans_eq ?_)).trans ?_⟩
  · rw [Real.mul_rpow (Real.rpow_nonneg hC₁ _) (by positivity), Real.rpow_inv_rpow hC₁ hγ0.ne']
    ring
  · -- The radii of the sheared estimate and the change of variables in the right-hand side.
    have hrad : r / (1 + Lam / lam) / ((1 + Lam / lam) * ρ) ≤ r / ρ := by
      rw [div_div]
      refine div_le_div_of_nonneg_left hr.le hρ ?_
      calc ρ = 1 * (1 * ρ) := by ring
        _ ≤ _ := by gcongr
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad _) hC₂) hf
        (average_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
      (by positivity)) (by positivity))

omit [Fintype ι] in
/-- **The `L^γ` mean oscillation of the Hessian at a flat boundary, for constant coefficients and
a right-hand side.** Let `0 < λ` and `1 < γ`. There are `C₁ > 0` and `C₂ ≥ 0`, depending only on
the dimension `n`, `γ`, `λ` and `Λ`, with the following property. Let
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `z` lie on its boundary hyperplane, let `τ` be
tangential, `⟪τ, ν⟫ = 0`, and let `A` be a constant matrix, uniformly elliptic with constants
`λ, Λ` and not necessarily symmetric. Let `u ∈ W^{2,p}(H)`, `γ ≤ p < ∞`, have first-order part in
`W^{1,p}_0(H)` and solve `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `B_r⁺ = B(z, r) ∩ H`. Then for
`0 < ρ ≤ r` there is a real `t` with

`⨍_{B_ρ⁺} ‖D²u τ - t ν‖^γ ≤ (C₁ ρ / r)^γ ‖τ‖^γ ⨍_{B_r⁺} ‖D²u‖^γ`
`  + C₂ (r / ρ)^(n + 1) ‖τ‖^γ ⨍_{B_r⁺} |f|^γ`.

This compares `u` on the half-ball with the solution of the frozen problem: the first term is the
decay of the homogeneous equation
(`TauCeti.PDE.exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le`), the
second the `W^{2,γ}` bound for the difference. No square integrability of `D²u` is assumed. -/
theorem exists_setAverage_ball_inter_norm_iteratedGradient_apply_sub_smul_rpow_le_add
    {lam Lam γ : ℝ} (hlam : 0 < lam) (hγ : 1 < γ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)]
      {H : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {ν z τ : EuclideanSpace ℝ (Fin (n + 1))} {c₀ r ρ : ℝ} {u : Wkp volume H p 2}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      p ≠ ⊤ → ENNReal.ofReal γ ≤ p → UniformlyEllipticOn (ball z r) (fun _ => A) lam Lam →
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ⟪z, ν⟫_ℝ = c₀ → ⟪τ, ν⟫_ℝ = 0 →
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p →
      (∀ᵐ x ∂volume.restrict (ball z r ∩ H), ∑ i, ∑ j, A i j *
        ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
          f x) →
      0 < ρ → ρ ≤ r →
      ∃ t : ℝ, ⨍ x in ball z ρ ∩ H, ‖Wkp.iteratedGradient 1 u x τ - t • ν‖ ^ γ ≤
        (C₁ * (ρ / r)) ^ γ * ‖τ‖ ^ γ *
            (⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ) +
          C₂ * (r / ρ) ^ (n + 1) * ‖τ‖ ^ γ * ⨍ x in ball z r ∩ H, ‖f x‖ ^ γ := by
  -- The one-ball estimate for the elliptic constants of the pulled-back matrices.
  obtain ⟨C₁, C₂, hC₁, hC₂, hone⟩ :=
    exists_setAverage_ball_norm_iteratedGradient_sub_setAverage_rpow_le (n := n)
      (lam := 1 * lam / (1 + |Lam / lam|) ^ 2)
      (Lam := (1 + |Lam / lam|) ^ Fintype.card (Fin (n + 1)) * (1 + |Lam / lam|) ^ 2 * Lam)
      (by positivity) hγ
  refine ⟨(1 + |Lam / lam|) ^ (2 * Fintype.card (Fin (n + 1)) + 5) * (C₁ ^ γ⁻¹ + 1),
    (1 + |Lam / lam|) ^ γ * (1 + |Lam / lam|) ^ Fintype.card (Fin (n + 1)) *
      (1 + |Lam / lam|) ^ Fintype.card (Fin (n + 1)) * C₂, by positivity, by positivity, ?_⟩
  intro p _ H A ν z τ c₀ r ρ u f hp hγp hA hν hH hz hτ hu0 heq hρ hρr
  rw [abs_of_nonneg (div_nonneg hA.upper_nonneg hlam.le)] at hone ⊢
  have hr : 0 < r := hρ.trans_le hρr
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hκ1 : 1 ≤ 1 + Lam / lam := le_add_of_nonneg_right (div_nonneg hA.upper_nonneg hlam.le)
  have hF : 0 ≤ ⨍ x in ball z r ∩ H, ‖f x‖ ^ γ :=
    average_nonneg fun x => Real.rpow_nonneg (norm_nonneg (f x)) γ
  -- Only the symmetric part of `A` enters, since the weak Hessian is symmetric.
  have hS := hA.coefficientSymmetricPart.const_of_mem (mem_ball_self hr) univ
  have heqS : ∀ᵐ x ∂volume.restrict (ball z r ∩ H), ∑ i, ∑ j, coefficientSymmetricPart A i j *
      ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
        f x := by
    filter_upwards [heq, ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (Wkp.adjoint_iteratedGradient_one_ae_eq u)] with x h1 h2
    rw [sum_coefficientSymmetricPart_mul_inner_apply_single A h2]
    exact h1
  rcases le_or_gt ρ (r / (1 + Lam / lam) ^ 2) with hsmall | hlarge
  · obtain ⟨t, ht⟩ := exists_setAverage_ball_inter_le_add_of_le hp hone hC₁ hC₂ hS
      (coefficientSymmetricPart_isSymm A) hν hH hz hτ hγ.le hγp hu0 heqS hρ hsmall
    refine ⟨t, ht.trans (add_le_add ?_ (le_of_eq (by ring)))⟩
    have hA : 0 ≤ ⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ :=
      average_nonneg fun _ => by positivity
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  · refine ⟨0, ?_⟩
    simp only [zero_smul, sub_zero]
    have hDu := memLp_iteratedGradient_ball_inter hγp u z r
    refine ((setAverage_ball_inter_norm_apply_rpow_le_of_lt hν hH hz hκ1 hγ.le hρ hρr hlarge
      hDu.aestronglyMeasurable
      ((memLp_ofReal_iff_integrable_norm_rpow hγ0 hDu.aestronglyMeasurable).1 hDu)).trans ?_).trans
      (le_add_of_nonneg_right (by positivity))
    have hA : 0 ≤ ⨍ x in ball z r ∩ H, ‖Wkp.iteratedGradient 1 u x‖ ^ γ :=
      average_nonneg fun _ => by positivity
    gcongr
    calc (1 + Lam / lam) ^ (2 * Fintype.card (Fin (n + 1)) + 2)
        ≤ (1 + Lam / lam) ^ (2 * Fintype.card (Fin (n + 1)) + 5) :=
          pow_le_pow_right₀ hκ1 (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_left (Real.rpow_nonneg hC₁ _))

end RightHandSide

end PDE

end TauCeti
