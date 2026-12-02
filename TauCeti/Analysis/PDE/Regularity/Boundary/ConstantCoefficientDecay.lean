/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.HyperplaneReflection
public import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.InnerProductSpace.Transvection
import TauCeti.Analysis.PDE.Ellipticity.ConormalShear
import TauCeti.Analysis.PDE.EnergyForm.ConstantCoefficient
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Comparison
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Decay estimates at a flat boundary for constant coefficients

Let `H = {x | c₀ < ⟪x, ν⟫}`, let `z` lie on its boundary hyperplane, and let `A` be a constant
matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖`, `λ > 0`. Let `u ∈ H¹(U)`,
`B(z, r) ⊆ U`, vanish on `U ∖ H` and solve `-div(A ∇u) = 0` weakly on `U ∩ H`: zero boundary values
on the flat part of the boundary. With `B_s⁺ = B(z, s) ∩ H` and `0 ≤ ρ ≤ r`, this file proves the
half-ball versions of the decay estimates for constant coefficients on balls
(`TauCeti.PDE.setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero` and
`TauCeti.PDE.setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_forall_energyFormH1_eq_zero`),
with `C` depending only on `n`, `λ` and `Λ`:

* `∫_{B_ρ⁺} ‖∇u‖² ≤ C (ρ / r)ⁿ ∫_{B_r⁺} ‖∇u‖²`
  (`TauCeti.PDE.exists_setIntegral_ball_inter_norm_gradient_sq_le`);
* `∫_{B_ρ⁺} ‖∇u - p_ρ‖² ≤ C (ρ / r)^(n + 2) ∫_{B_r⁺} ‖∇u - t ν‖²` for every real `t`, where `p_ρ`
  is the multiple of `ν` closest to `∇u` in `L²(B_ρ⁺)`
  (`TauCeti.PDE.exists_setIntegral_ball_inter_norm_gradient_sub_inner_setAverage_div_smul_sq_le`).

The first estimate also holds on balls whose centres need not lie on the hyperplane: for
`B(x₀, R) ⊆ U` with `x₀` anywhere, every `z ∈ B(x₀, R / 4)` and `0 ≤ ρ ≤ R / 4`,

* `∫_{B(z, ρ)} ‖∇u‖² ≤ C (ρ / R)ⁿ ∫_{B(x₀, R)} ‖∇u‖²`
  (`TauCeti.PDE.exists_setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero`),
  and in averaged form
  `⨍_{B(z, ρ)} ‖∇u‖² ≤ C ⨍_{B(x₀, R)} ‖∇u‖²`
  (`TauCeti.PDE.exists_setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero`).

This is the bound on the frozen problem that the Caffarelli–Peral and Byun–Wang approach to
`W^{1,p}` estimates needs at balls near the boundary: it bounds the averages of `‖∇u‖²` over all
balls `B(z, ρ)` with `z ∈ B(x₀, R / 4)` and `0 < ρ ≤ R / 4` by a fixed multiple of its average over
`B(x₀, R)`, wherever the hyperplane lies.

Only multiples of the normal are compared with `∇u`: `t ν` is the gradient of `t (⟪x, ν⟫ - c₀)`,
which vanishes on the hyperplane. These are the decay estimates of the frozen problem at boundary
points in Campanato's approach to `C^{1,α}` estimates up to a flat boundary; for the Laplacian on
`ℝ × E` they are `TauCeti.WeaklyHarmonicOn.setIntegral_ball_inter_normalHalfSpace_norm_sq_le` and
`TauCeti.WeaklyHarmonicOn.setIntegral_ball_inter_normalHalfSpace_norm_sub_sq_le`.

## The argument

Tested against `H¹₀`, the constant-coefficient equation only sees the symmetric part of `A`
(`TauCeti.PDE.energyFormH1_const_coefficientSymmetricPart`), which has the same constants, so `A`
may be taken symmetric. The odd reflection of `u` solves the equation with coefficient `A` above
the hyperplane and `R A R` below it, `R` the linear part of the reflection; this is constant
exactly when `A ν ∥ ν`.
The shear `P y = y + (⟪ν, y⟫ - c₀) s`, `s = A ν / ⟪ν, A ν⟫ - ν / ‖ν‖²`, fixes the hyperplane,
preserves `H` and the Lebesgue measure, and turns `A` into a constant `B` with `B ν ∥ ν`. So the
odd reflection of `u ∘ P` solves `-div(B ∇w) = 0` on a whole ball centred at `z`
(`TauCeti.PDE.energyFormH1_reflectPrincipal_sub_compHyperplaneReflectionL`), where the estimates
on balls apply. As `P`, `P⁻¹` and their transposes have norm at most `κ = 1 + Λ / λ`, these
transfer back to `u`; radii with `κ² ρ > r` are handled by the trivial estimate.

For a ball `B(z, ρ)` near the boundary, with `t` the signed distance of `z` from the hyperplane,
there are three cases. If `|t| ≤ ρ`, then `B(z, ρ) ⊆ B(z', 2ρ)` for the foot `z'` of the
perpendicular from `z`, and the half-ball estimate at `z'` applies; `∇u` vanishes outside `H`. If
`t < -ρ`, then `B(z, ρ)` lies outside `H` and carries no mass. If `t > ρ`, then `B(z, s) ⊆ H` for
`s = min t (R / 4)`: the interior estimate on balls bounds the mass on `B(z, ρ)` by that on
`B(z, s)`, which the first case at radius `t` bounds when `t ≤ R / 4`.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5.
* D. Gilbarg, N. S. Trudinger, *Elliptic PDE of Second Order*, Theorem 8.33 and its proof.
* L. A. Caffarelli, I. Peral, *On W^{1,p} estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace InnerProductSpace Metric Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The shear as a change of variables -/

section ShearMap

variable {A : Matrix ι ι ℝ} {ν : EuclideanSpace ℝ ι} {c₀ : ℝ}

/-- The affine shear `y ↦ y + (⟪ν, y⟫ - c₀) s` along the conormal shear vector `s` of `A`. When
`⟪ν, s⟫ = 0`, it fixes the hyperplane `⟪ν, y⟫ = c₀` pointwise and preserves `⟪ν, ·⟫`. -/
private def boundaryShear (A : Matrix ι ι ℝ) (ν : EuclideanSpace ℝ ι) (c₀ : ℝ)
    (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
  (transvectionEquivL h).toHomeomorph.trans (Homeomorph.subRight (c₀ • conormalShearVector A ν))

private theorem boundaryShear_apply (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (y : EuclideanSpace ℝ ι) :
    boundaryShear A ν c₀ h y =
      transvectionL ν (conormalShearVector A ν) y - c₀ • conormalShearVector A ν := by
  rw [boundaryShear, Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph,
    transvectionEquivL_apply, Homeomorph.subRight_apply]

private theorem boundaryShear_symm_apply (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (x : EuclideanSpace ℝ ι) :
    (boundaryShear A ν c₀ h).symm x =
      transvectionL ν (-conormalShearVector A ν) x + c₀ • conormalShearVector A ν := by
  rw [Homeomorph.symm_apply_eq, boundaryShear_apply, map_add, transvectionL_transvectionL_neg h,
    map_smul, transvectionL_apply ν _ (conormalShearVector A ν), h, zero_smul, add_zero,
    add_sub_cancel_right]

private theorem coe_boundaryShear (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) :
    ⇑(boundaryShear A ν c₀ h) =
      fun y => transvectionL ν (conormalShearVector A ν) y - c₀ • conormalShearVector A ν :=
  funext (boundaryShear_apply h)

private theorem coe_boundaryShear_symm (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) :
    ⇑(boundaryShear A ν c₀ h).symm =
      fun x => transvectionL ν (-conormalShearVector A ν) x + c₀ • conormalShearVector A ν :=
  funext (boundaryShear_symm_apply h)

private theorem inner_boundaryShear (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (y : EuclideanSpace ℝ ι) :
    ⟪boundaryShear A ν c₀ h y, ν⟫_ℝ = ⟪y, ν⟫_ℝ := by
  rw [boundaryShear_apply, real_inner_comm, inner_sub_right, inner_transvectionL h,
    inner_smul_right, h, mul_zero, sub_zero, real_inner_comm]

/-- The shear fixes the points of the hyperplane `⟪x, ν⟫ = c₀`. -/
private theorem boundaryShear_eq_self (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    {z : EuclideanSpace ℝ ι} (hz : ⟪z, ν⟫_ℝ = c₀) :
    boundaryShear A ν c₀ h z = z := by
  rw [boundaryShear_apply, transvectionL_apply, real_inner_comm, hz, add_sub_cancel_right]

private theorem dist_boundaryShear_le (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    {z : EuclideanSpace ℝ ι} (hz : ⟪z, ν⟫_ℝ = c₀) (y : EuclideanSpace ℝ ι) :
    dist (boundaryShear A ν c₀ h y) z ≤
      ‖transvectionL ν (conormalShearVector A ν)‖ * dist y z := by
  conv_lhs => rw [← boundaryShear_eq_self h hz]
  rw [dist_eq_norm, dist_eq_norm, boundaryShear_apply, boundaryShear_apply,
    sub_sub_sub_cancel_right, ← map_sub]
  exact (transvectionL ν _).le_opNorm _

private theorem dist_boundaryShear_symm_le (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    {z : EuclideanSpace ℝ ι} (hz : ⟪z, ν⟫_ℝ = c₀) (x : EuclideanSpace ℝ ι) :
    dist ((boundaryShear A ν c₀ h).symm x) z ≤
      ‖transvectionL ν (-conormalShearVector A ν)‖ * dist x z := by
  conv_lhs => rw [← (boundaryShear A ν c₀ h).symm_apply_apply z, boundaryShear_eq_self h hz]
  rw [dist_eq_norm, dist_eq_norm, boundaryShear_symm_apply, boundaryShear_symm_apply,
    add_sub_add_right_eq_sub, ← map_sub]
  exact (transvectionL ν _).le_opNorm _

/-- The shear preserves the Lebesgue measure: its linear part has determinant one. -/
private theorem measurePreserving_boundaryShear (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) :
    MeasurePreserving (boundaryShear A ν c₀ h) volume volume := by
  rw [coe_boundaryShear]
  exact (measurePreserving_sub_right volume _).comp (measurePreserving_transvectionL volume h)

private theorem fderiv_boundaryShear (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (y : EuclideanSpace ℝ ι) :
    fderiv ℝ (boundaryShear A ν c₀ h) y = transvectionL ν (conormalShearVector A ν) := by
  rw [coe_boundaryShear]
  exact ((transvectionL ν _).hasFDerivAt.sub_const _).fderiv

private theorem fderiv_boundaryShear_symm (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (boundaryShear A ν c₀ h).symm x = transvectionL ν (-conormalShearVector A ν) := by
  rw [coe_boundaryShear_symm]
  exact ((transvectionL ν _).hasFDerivAt.add_const _).fderiv

private theorem abs_det_fderiv_boundaryShear (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (y : EuclideanSpace ℝ ι) : |(fderiv ℝ (boundaryShear A ν c₀ h) y).det| = 1 := by
  rw [fderiv_boundaryShear, det_transvectionL, h, add_zero, abs_one]

private theorem abs_det_fderiv_boundaryShear_symm (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (x : EuclideanSpace ℝ ι) : |(fderiv ℝ (boundaryShear A ν c₀ h).symm x).det| = 1 := by
  rw [fderiv_boundaryShear_symm, det_transvectionL, inner_neg_right, h, neg_zero, add_zero, abs_one]

private theorem boundaryShear_mem_iff (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    {H : Set (EuclideanSpace ℝ ι)} (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (y : EuclideanSpace ℝ ι) :
    boundaryShear A ν c₀ h y ∈ H ↔ y ∈ H := by
  rw [hH, hH, inner_boundaryShear h]

private theorem mapsTo_boundaryShear_ball (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    {z : EuclideanSpace ℝ ι} (hz : ⟪z, ν⟫_ℝ = c₀) {r κ : ℝ} (hκ : 0 < κ)
    (hL : ‖transvectionL ν (conormalShearVector A ν)‖ ≤ κ) :
    MapsTo (boundaryShear A ν c₀ h) (ball z (r / κ)) (ball z r) := fun y hy => by
  rw [mem_ball] at hy ⊢
  calc dist (boundaryShear A ν c₀ h y) z ≤ ‖transvectionL ν (conormalShearVector A ν)‖ * dist y z :=
        dist_boundaryShear_le h hz y
    _ ≤ κ * dist y z := mul_le_mul_of_nonneg_right hL dist_nonneg
    _ < κ * (r / κ) := mul_lt_mul_of_pos_left hy hκ
    _ = r := mul_div_cancel₀ r hκ.ne'

private theorem differentiable_boundaryShear (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) :
    Differentiable ℝ (boundaryShear A ν c₀ h) := by
  rw [coe_boundaryShear]
  exact fun _ => ((transvectionL ν _).hasFDerivAt.sub_const _).differentiableAt

private theorem differentiable_boundaryShear_symm (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) :
    Differentiable ℝ (boundaryShear A ν c₀ h).symm := by
  rw [coe_boundaryShear_symm]
  exact fun _ => ((transvectionL ν _).hasFDerivAt.add_const _).differentiableAt

/-- The preimage of `B(z, R) ∩ H` under the inverse shear lies in `U ∩ H` whenever
`B(z, κ R) ⊆ U` and the shear has norm at most `κ`. -/
private theorem preimage_boundaryShear_symm_subset (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    {z : EuclideanSpace ℝ ι} (hz : ⟪z, ν⟫_ℝ = c₀) {r κ : ℝ} (hκ : 0 < κ)
    (hL : ‖transvectionL ν (conormalShearVector A ν)‖ ≤ κ) {H U : Set (EuclideanSpace ℝ ι)}
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hball : ball z r ⊆ U) :
    (boundaryShear A ν c₀ h).symm ⁻¹' (ball z (r / κ) ∩ H) ⊆ U ∩ H := fun x hx => by
  have hxr := mapsTo_boundaryShear_ball h hz hκ hL hx.1
  have hxH := (boundaryShear_mem_iff h hH _).2 hx.2
  rw [Homeomorph.apply_symm_apply] at hxr hxH
  exact ⟨hball hxr, hxH⟩

/-- Almost-everywhere statements pull back along the measure-preserving shear. -/
private theorem ae_restrict_comp_boundaryShear (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    {S T : Set (EuclideanSpace ℝ ι)} (hST : MapsTo (boundaryShear A ν c₀ h) S T)
    (hT : MeasurableSet T) {p : EuclideanSpace ℝ ι → Prop} (hp : ∀ᵐ x ∂volume.restrict T, p x) :
    ∀ᵐ y ∂volume.restrict S, p (boundaryShear A ν c₀ h y) :=
  ae_restrict_of_ae_restrict_of_subset hST
    (((measurePreserving_boundaryShear h).restrict_preimage hT).quasiMeasurePreserving.ae hp)

/-- The pulled-back coefficients of a constant matrix are constant, with no lower-order terms. -/
private theorem energyFormH1_pullback_boundaryShear (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (z : EuclideanSpace ℝ ι) (Ω : Opens (EuclideanSpace ℝ ι)) :
    energyFormH1 (mu := volume) (Omega := Ω) (pullbackPrincipal (boundaryShear A ν c₀ h)
        fun _ => A) (pullbackDrift (boundaryShear A ν c₀ h) 0)
        (pullbackDensity (boundaryShear A ν c₀ h) 0) =
      energyFormH1 (fun _ => pullbackPrincipal (boundaryShear A ν c₀ h) (fun _ => A) z) 0 0 := by
  have hA : pullbackPrincipal (boundaryShear A ν c₀ h) (fun _ => A) =
      fun _ => pullbackPrincipal (boundaryShear A ν c₀ h) (fun _ => A) z := by
    funext y; simp only [pullbackPrincipal_apply, fderiv_boundaryShear]
  rw [hA, pullbackDrift_zero, pullbackDensity_zero]

/-- Precomposition with the shear, `W^{1,2}(V) → W^{1,2}(U)`, for open `U` mapped into `V` and a
bound `κ` on the norm of its linear part. -/
private def boundaryShearCompL (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) {κ : ℝ}
    (hL : ‖transvectionL ν (conormalShearVector A ν)‖ ≤ κ) {U V : Opens (EuclideanSpace ℝ ι)}
    (hUV : MapsTo (boundaryShear A ν c₀ h) U V) : W1p volume V 2 →L[ℝ] W1p volume U 2 :=
  W1p.compL (boundaryShear A ν c₀ h) ENNReal.ofNat_ne_top
    (differentiable_boundaryShear h).differentiableOn (boundaryShear A ν c₀ h).injective.injOn hUV
    (fun y _ => (congrArg norm (fderiv_boundaryShear h y)).trans_le hL) one_pos
    (fun y _ => (abs_det_fderiv_boundaryShear h y).ge)

private theorem value_boundaryShearCompL_ae (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) {κ : ℝ}
    (hL : ‖transvectionL ν (conormalShearVector A ν)‖ ≤ κ) {U V : Opens (EuclideanSpace ℝ ι)}
    (hUV : MapsTo (boundaryShear A ν c₀ h) U V) (u : W1p volume V 2) :
    W1p.value (boundaryShearCompL h hL hUV u) =ᵐ[volume.restrict U]
      fun y => W1p.value u (boundaryShear A ν c₀ h y) :=
  W1p.value_compL_ae _ _ _ _ _ _ _ _ u

/-- The weak gradient of `u ∘ P` is `K (∇u ∘ P)`, for the transposed shear `K x = x + ⟪s, x⟫ ν`. -/
private theorem gradient_boundaryShearCompL_ae (h : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) {κ : ℝ}
    (hL : ‖transvectionL ν (conormalShearVector A ν)‖ ≤ κ) {U V : Opens (EuclideanSpace ℝ ι)}
    (hUV : MapsTo (boundaryShear A ν c₀ h) U V) (u : W1p volume V 2) :
    W1p.gradient (boundaryShearCompL h hL hUV u) =ᵐ[volume.restrict U]
      fun y => transvectionL (conormalShearVector A ν) ν
        (W1p.gradient u (boundaryShear A ν c₀ h y)) := by
  refine (W1p.gradient_compL_ae _ _ _ _ _ _ _ _ u).trans (ae_of_all _ fun y => ?_)
  dsimp only
  rw [fderiv_boundaryShear, adjoint_transvectionL]

end ShearMap

/-! ### The weak equation in sheared coordinates -/

section Transfer

variable {A : Matrix ι ι ℝ} {ν z : EuclideanSpace ℝ ι} {c₀ r κ : ℝ}
  {U H : Opens (EuclideanSpace ℝ ι)}

/-- **The weak equation in sheared coordinates.** Let `u ∈ H¹(U)` solve `-div(A ∇u) = 0` weakly
on `U ∩ H`, with `ball z r ⊆ U` and `z` on the hyperplane, and let `h ∈ H¹(ball z (r / κ))` agree
almost everywhere with `u ∘ P` for the shear `P`. Then `h` solves weakly on `ball z (r / κ) ∩ H`
the equation with the constant pulled-back matrix. -/
private theorem forall_energyFormH1_restrictL_eq_zero_of_comp_boundaryShear
    (hs : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hz : ⟪z, ν⟫_ℝ = c₀) (hκ : 0 < κ) (hL : ‖transvectionL ν (conormalShearVector A ν)‖ ≤ κ)
    (hL' : ‖transvectionL ν (-conormalShearVector A ν)‖ ≤ κ) (hball : ball z r ⊆ U)
    {u : W1p volume U 2} (hu : ∀ v : W1p0 volume (U ⊓ H) 2,
      energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u) (v : W1p volume (U ⊓ H) 2) = 0)
    {h : W1p volume (⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2}
    (hval : ∀ᵐ y ∂volume.restrict (ball z (r / κ)),
      W1p.value h y = W1p.value u (boundaryShear A ν c₀ hs y))
    (v : W1p0 volume ((⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2) :
    energyFormH1 (fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) 0 0
      (W1p.restrictL inf_le_left h)
      (v : W1p volume ((⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2) =
        0 := by
  set P := boundaryShear A ν c₀ hs
  have hLb : ∀ y, ‖fderiv ℝ P y‖ ≤ κ := fun y => by rw [fderiv_boundaryShear]; exact hL
  have hLb' : ∀ x, ‖fderiv ℝ P.symm x‖ ≤ κ := fun x => by rw [fderiv_boundaryShear_symm]; exact hL'
  have hPd := differentiable_boundaryShear hs (c₀ := c₀)
  -- The image `V` of `ball z (r / κ) ∩ H` under the shear lies in `U ∩ H`, where `u` solves the
  -- equation; the change of variables carries the equation back to `ball z (r / κ) ∩ H`.
  let V : Opens (EuclideanSpace ℝ ι) :=
    ⟨P.symm ⁻¹' (ball z (r / κ) ∩ H), (isOpen_ball.inter H.isOpen).preimage P.symm.continuous⟩
  have hVUH : V ≤ U ⊓ H := preimage_boundaryShear_symm_subset hs hz hκ hL hH hball
  have hu' : ∀ v : W1p0 volume V 2, energyFormH1 (fun _ => A) 0 0
      (W1p.restrictL (hVUH.trans inf_le_left) u) (v : W1p volume V 2) =
        ∫ x in V, (0 : EuclideanSpace ℝ ι → ℝ) x * W1p.value (v : W1p volume V 2) x := by
    intro v
    have h1 := energyFormH1_restrictL_eq_setIntegral (a := fun _ => A) (b := 0) (c := 0) hVUH
      (u := W1p.restrictL inf_le_left u) (f := 0) (fun v => by rw [hu v]; simp) v
    rwa [W1p.restrictL_restrictL] at h1
  have hPV : MapsTo P (ball z (r / κ) ∩ H) V := fun y hy =>
    (by rwa [P.symm_apply_apply] : P.symm (P y) ∈ ball z (r / κ) ∩ (H : Set (EuclideanSpace ℝ ι)))
  have hcomp := energyFormH1_compL_eq_setIntegral (mu := volume)
    (U := (⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) (V := V)
    hPd.differentiableOn P.injective.injOn hPV (fun y _ => hLb y) one_pos
    (fun y _ => (abs_det_fderiv_boundaryShear hs y).ge)
    (differentiable_boundaryShear_symm hs).differentiableOn (fun x hx => hx) (fun x _ => hLb' x)
    one_pos
    (fun x _ => (abs_det_fderiv_boundaryShear_symm hs x).ge) (fun y _ => P.symm_apply_apply y)
    (fun x _ => P.apply_symm_apply x) hu'
  have hid : boundaryShearCompL hs hL hPV (W1p.restrictL (hVUH.trans inf_le_left) u) =
      W1p.restrictL inf_le_left h := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [value_boundaryShearCompL_ae hs hL hPV
        (W1p.restrictL (hVUH.trans inf_le_left) u),
      ae_restrict_comp_boundaryShear hs hPV V.isOpen.measurableSet
        (W1p.value_restrictL_ae (hVUH.trans inf_le_left) u),
      W1p.value_restrictL_ae inf_le_left h,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hval] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have key : energyFormH1 (pullbackPrincipal P fun _ => A) (pullbackDrift P 0)
      (pullbackDensity P 0) (boundaryShearCompL hs hL
        (U := (⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) (V := V) hPV
        (W1p.restrictL (hVUH.trans inf_le_left) u)) =
      energyFormH1 (fun _ => pullbackPrincipal P (fun _ => A) z) 0 0
        (W1p.restrictL (inf_le_left : (⟨ball z (r / κ), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ ι)) ⊓ H ≤ _) h) := by
    rw [hid, energyFormH1_pullback_boundaryShear hs z]
  -- `boundaryShearCompL hs hL hPV` is by definition the `W1p.compL` appearing in `hcomp`.
  exact (congrFun key _).symm.trans ((hcomp v).trans (by simp))

/-- **Pulling a weak solution back along the shear.** Let `u ∈ H¹(U)` vanish on `U ∖ H` and
solve `-div(A ∇u) = 0` weakly on `U ∩ H`, and let `ball z r ⊆ U` with `z` on the hyperplane. If
the shear `P` and its inverse have linear parts of norm at most `κ`, then `h = u ∘ P` lies in
`H¹(ball z (r / κ))`, vanishes off `H`, has gradient `K (∇u ∘ P)` with `K` the transposed shear,
and solves weakly on `ball z (r / κ) ∩ H` the equation with the constant pulled-back matrix. -/
private theorem exists_comp_boundaryShear (hs : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) (hκ : 0 < κ)
    (hL : ‖transvectionL ν (conormalShearVector A ν)‖ ≤ κ)
    (hL' : ‖transvectionL ν (-conormalShearVector A ν)‖ ≤ κ) (hball : ball z r ⊆ U)
    {u : W1p volume U 2} (hu0 : ∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0)
    (hu : ∀ v : W1p0 volume (U ⊓ H) 2,
      energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u) (v : W1p volume (U ⊓ H) 2) = 0) :
    ∃ h : W1p volume (⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2,
      (∀ v : W1p0 volume ((⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2,
        energyFormH1 (fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) 0 0
          (W1p.restrictL inf_le_left h)
          (v : W1p volume ((⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2) =
            0) ∧
      (∀ᵐ y ∂volume.restrict (ball z (r / κ)), y ∉ H → W1p.value h y = 0) ∧
      (∀ᵐ y ∂volume.restrict (ball z (r / κ)),
        W1p.gradient h y = transvectionL (conormalShearVector A ν) ν
          (W1p.gradient u (boundaryShear A ν c₀ hs y))) := by
  set P := boundaryShear A ν c₀ hs
  have hBr : (⟨ball z r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ U := hball
  have hPY := mapsTo_boundaryShear_ball hs hz hκ hL (r := r)
  obtain ⟨h, hh⟩ : ∃ h, boundaryShearCompL hs hL (U := ⟨ball z (r / κ), isOpen_ball⟩)
      (V := ⟨ball z r, isOpen_ball⟩) hPY (W1p.restrictL hBr u) = h := ⟨_, rfl⟩
  have hval : ∀ᵐ y ∂volume.restrict (ball z (r / κ)), W1p.value h y = W1p.value u (P y) := by
    rw [← hh]
    filter_upwards [value_boundaryShearCompL_ae hs hL (U := ⟨ball z (r / κ), isOpen_ball⟩)
      (V := ⟨ball z r, isOpen_ball⟩) hPY (W1p.restrictL hBr u),
      ae_restrict_comp_boundaryShear hs hPY measurableSet_ball (W1p.value_restrictL_ae hBr u)]
      with y h1 h2
    rw [h1, h2]
  refine ⟨h, forall_energyFormH1_restrictL_eq_zero_of_comp_boundaryShear hs hH hz hκ hL hL'
    hball hu hval, ?_, ?_⟩
  · filter_upwards [hval, ae_restrict_comp_boundaryShear hs hPY measurableSet_ball
      (ae_restrict_of_ae_restrict_of_subset hball hu0)] with y h1 h2 hy
    rw [h1, h2 fun hPy => hy ((boundaryShear_mem_iff hs (H := (H : Set _)) hH y).1 hPy)]
  · rw [← hh]
    filter_upwards [gradient_boundaryShearCompL_ae hs hL (U := ⟨ball z (r / κ), isOpen_ball⟩)
      (V := ⟨ball z r, isOpen_ball⟩) hPY (W1p.restrictL hBr u),
      ae_restrict_comp_boundaryShear hs hPY measurableSet_ball
        (W1p.gradient_restrictL_ae hBr u)] with y h1 h2
    rw [h1, h2]

/-- The energy integrand of the reflected constant coefficient `B` is that of `B` itself. -/
private theorem energyIntegrand_reflectPrincipal_pullbackPrincipal
    (hν : ν ≠ 0) (hq : matrixBilinearForm A ν ν ≠ 0)
    (hAs : ∀ η ξ : EuclideanSpace ℝ ι, matrixBilinearForm A η ξ = matrixBilinearForm A ξ η)
    (hs : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) (x : EuclideanSpace ℝ ι) :
    energyIntegrand
        (reflectPrincipal ν c₀ (fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z)
          x) (reflectDrift ν c₀ 0 x) (reflectDensity ν c₀ 0 x) =
      energyIntegrand (pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) 0 0 := by
  rw [reflectDrift_zero, reflectDensity_zero, Pi.zero_apply, Pi.zero_apply]
  rcases lt_or_ge ⟪x, ν⟫_ℝ c₀ with hx | hx
  · rw [reflectPrincipal_of_lt hx]
    refine ContinuousLinearMap.ext fun W => ContinuousLinearMap.ext fun W' => ?_
    have h := energyIntegrand_pullback_hyperplaneReflection (ν := ν) (c₀ := c₀) (x := x)
      (a := fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) (b := 0) (c := 0)
      W W'
    rw [pullbackDrift_zero, pullbackDensity_zero, Pi.zero_apply, Pi.zero_apply] at h
    rw [h]
    simp only [energyIntegrand_apply, Pi.zero_apply, driftForm_apply, inner_zero_left,
      matrixBilinearForm_pullbackPrincipal_reflection_of_fderiv_eq hν hq hAs
        (fderiv_boundaryShear hs z)]
  · rw [reflectPrincipal_of_le hx]

/-- The pulled-back matrix is uniformly elliptic, with constants `λ / κ²` and `Λ κ²` when the
transposed shear and its inverse have norm at most `κ`. -/
private theorem toQuadraticForm'_pullbackPrincipal_boundaryShear_bounds {lam Lam : ℝ}
    (hlam : 0 < lam) (hs : ⟪ν, conormalShearVector A ν⟫_ℝ = 0)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) (hLam : 0 ≤ Lam)
    (hκ : 0 < κ) (hK : ‖transvectionL (conormalShearVector A ν) ν‖ ≤ κ)
    (hK' : ‖transvectionL (conormalShearVector A ν) (-ν)‖ ≤ κ) (ξ : EuclideanSpace ℝ ι) :
    lam / κ ^ 2 * ‖ξ‖ ^ 2 ≤
        (pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z).toQuadraticForm' ξ ∧
      (pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z).toQuadraticForm' ξ ≤
        Lam * κ ^ 2 * ‖ξ‖ ^ 2 := by
  set s := conormalShearVector A ν
  set ζ := transvectionL s (-ν) ξ
  have hξ : transvectionL s ν ζ = ξ :=
    transvectionL_transvectionL_neg (by rw [real_inner_comm]; exact hs) ξ
  have hQ : (pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z).toQuadraticForm' ξ =
      A.toQuadraticForm' ζ := by
    rw [toQuadraticForm'_apply, toQuadraticForm'_apply, ← matrixBilinearForm_apply,
      ← matrixBilinearForm_apply, matrixBilinearForm_pullbackPrincipal_of_fderiv_eq_transvectionL
        (fun _ => A) hs (fderiv_boundaryShear hs z), ContinuousLinearMap.bilinearComp_apply,
        transvectionL_neg_left]
  have h1 : ‖ξ‖ ≤ κ * ‖ζ‖ := by
    conv_lhs => rw [← hξ]
    exact ((transvectionL s ν).le_opNorm ζ).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  have h2 : ‖ζ‖ ≤ κ * ‖ξ‖ :=
    ((transvectionL s (-ν)).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hK' (norm_nonneg _))
  rw [hQ]
  have hlo := hA ζ
  have hup : A.toQuadraticForm' ζ ≤ Lam * ‖ζ‖ * ‖ζ‖ := by
    rw [toQuadraticForm'_apply]; exact (le_abs_self _).trans (hA' ζ ζ)
  constructor
  · have h3 : ‖ξ‖ ^ 2 ≤ κ ^ 2 * ‖ζ‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc lam / κ ^ 2 * ‖ξ‖ ^ 2 ≤ lam / κ ^ 2 * (κ ^ 2 * ‖ζ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = lam * ‖ζ‖ ^ 2 := by field_simp
      _ ≤ _ := hlo
  · calc A.toQuadraticForm' ζ ≤ Lam * ‖ζ‖ * ‖ζ‖ := hup
      _ = Lam * ‖ζ‖ ^ 2 := by ring
      _ ≤ Lam * (κ * ‖ξ‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hLam
      _ = Lam * κ ^ 2 * ‖ξ‖ ^ 2 := by ring

/-- **The odd reflection solves the constant-coefficient equation.** If `h ∈ H¹(B(z, R))`
vanishes off `H` and solves weakly on `B(z, R) ∩ H` the equation with the pulled-back matrix
`B`, then its odd reflection `h - h ∘ ρ` solves the same equation weakly on all of `B(z, R)`. -/
private theorem energyFormH1_sub_compHyperplaneReflectionL_eq_zero (hν : ν ≠ 0)
    (hq : matrixBilinearForm A ν ν ≠ 0)
    (hAs : ∀ η ξ : EuclideanSpace ℝ ι, matrixBilinearForm A η ξ = matrixBilinearForm A ξ η)
    (hs : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hz : ⟪z, ν⟫_ℝ = c₀) {R : ℝ}
    {h : W1p volume (⟨ball z R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2}
    (heq : ∀ v : W1p0 volume ((⟨ball z R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2,
      energyFormH1 (fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) 0 0
        (W1p.restrictL inf_le_left h)
        (v : W1p volume ((⟨ball z R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ⊓ H) 2) = 0)
    (hvan : ∀ᵐ y ∂volume.restrict (ball z R), y ∉ H → W1p.value h y = 0)
    (v : W1p0 volume (⟨ball z R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2) :
    energyFormH1 (fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) 0 0
      (h - W1p.compHyperplaneReflectionL (U := ⟨ball z R, isOpen_ball⟩) ENNReal.ofNat_ne_top ν c₀
        (mapsTo_hyperplaneReflection_ball hz R) h)
      (v : W1p volume (⟨ball z R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2) = 0 := by
  -- The reflected coefficient has the energy integrand of `B`, so the reflection principle
  -- applies with the constant coefficient `B` on the whole ball.
  have hint := energyIntegrand_reflectPrincipal_pullbackPrincipal (z := z) (c₀ := c₀) hν hq hAs hs
  have hcoeff : MemLp (fun x => energyIntegrand (reflectPrincipal ν c₀
      (fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) x)
        (reflectDrift ν c₀ 0 x) (reflectDensity ν c₀ 0 x)) ⊤ (volume.restrict (ball z R)) := by
    rw [show (fun x => energyIntegrand (reflectPrincipal ν c₀
        (fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) x)
          (reflectDrift ν c₀ 0 x) (reflectDensity ν c₀ 0 x)) =
        fun _ => energyIntegrand (pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z)
          0 0 from funext hint]
    exact memLp_top_const
      (energyIntegrand (pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) 0 0)
  have he : energyFormH1 (mu := volume)
      (Omega := (⟨ball z R, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)))
      (reflectPrincipal ν c₀ fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs)
        (fun _ => A) z) (reflectDrift ν c₀ 0) (reflectDensity ν c₀ 0) =
      energyFormH1 (fun _ => pullbackPrincipal (boundaryShear A ν c₀ hs) (fun _ => A) z) 0 0 := by
    funext u' v'
    rw [energyFormH1_def, energyFormH1_def]
    simp only [hint, Pi.zero_apply]
  have hr := energyFormH1_reflectPrincipal_sub_compHyperplaneReflectionL (mu := volume)
    (U := ⟨ball z R, isOpen_ball⟩) (H := H) hν hH (mapsTo_hyperplaneReflection_ball hz R) hcoeff
    hvan (ℓ := 0) (fun v => (heq v).trans (zero_apply _).symm) v
  exact (congrFun (congrFun he _) _).symm.trans (hr.trans (zero_apply _))

/-- **Back to `u`.** If `∇h = K (∇u ∘ P)` on `B(z, r / κ)` for the shear `P` and its transpose
`K`, both of norm at most `κ`, then for every real `t`,
`∫_{B(z, r / κ) ∩ H} ‖∇h - t ν‖² ≤ κ² ∫_{B(z, r) ∩ H} ‖∇u - t ν‖²`. -/
private theorem setIntegral_ball_inter_norm_gradient_sub_sq_le_of_comp_boundaryShear
    (hs : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hz : ⟪z, ν⟫_ℝ = c₀) (hκ : 0 < κ) (hL : ‖transvectionL ν (conormalShearVector A ν)‖ ≤ κ)
    (hK : ‖transvectionL (conormalShearVector A ν) ν‖ ≤ κ) (hball : ball z r ⊆ U)
    {u : W1p volume U 2}
    {h : W1p volume (⟨ball z (r / κ), isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2}
    (hgrad : ∀ᵐ y ∂volume.restrict (ball z (r / κ)), W1p.gradient h y =
      transvectionL (conormalShearVector A ν) ν (W1p.gradient u (boundaryShear A ν c₀ hs y)))
    (t : ℝ) :
    ∫ y in ball z (r / κ) ∩ H, ‖W1p.gradient h y - t • ν‖ ^ 2 ≤
      κ ^ 2 * ∫ x in ball z r ∩ H, ‖W1p.gradient u x - t • ν‖ ^ 2 := by
  set P := boundaryShear A ν c₀ hs
  have hP := measurePreserving_boundaryShear hs (c₀ := c₀)
  have hPe := P.measurableEmbedding
  have hgint : IntegrableOn (fun x => ‖W1p.gradient u x - t • ν‖ ^ 2) (ball z r ∩ H) :=
    (Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset
      (inter_subset_left.trans hball) measure_ball_inter_ne_top (t • ν)
  -- The shear maps `B(z, r / κ) ∩ H` into `B(z, r) ∩ H`.
  have hYP : ball z (r / κ) ∩ (H : Set (EuclideanSpace ℝ ι)) ⊆ P ⁻¹' (ball z r ∩ H) :=
    fun y hy => ⟨mapsTo_boundaryShear_ball hs hz hκ hL hy.1,
      (boundaryShear_mem_iff hs (H := (H : Set _)) hH y).2 hy.2⟩
  have hgPint : IntegrableOn (fun y => ‖W1p.gradient u (P y) - t • ν‖ ^ 2)
      (P ⁻¹' (ball z r ∩ H)) := (hP.integrableOn_comp_preimage hPe).2 hgint
  have hKν : transvectionL (conormalShearVector A ν) ν ν = ν :=
    transvectionL_apply_of_inner_eq_zero ν ((real_inner_comm ν _).trans hs)
  calc _ ≤ ∫ y in ball z (r / κ) ∩ H, κ ^ 2 * ‖W1p.gradient u (P y) - t • ν‖ ^ 2 := by
        have hhint : IntegrableOn (fun y => ‖W1p.gradient h y - t • ν‖ ^ 2) (ball z (r / κ)) :=
          (Lp.memLp (W1p.gradient h)).integrableOn_norm_sub_sq_of_subset subset_rfl
            measure_ball_lt_top.ne (t • ν)
        refine integral_mono_ae (hhint.mono_set inter_subset_left)
          ((hgPint.mono_set hYP).const_mul _) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hgrad] with y hy
        rw [hy, ← mul_pow]
        have hb := (transvectionL (conormalShearVector A ν) ν).le_opNorm
          (W1p.gradient u (P y) - t • ν)
        rw [map_sub, map_smul, hKν] at hb
        gcongr
        exact hb.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    _ = κ ^ 2 * ∫ y in ball z (r / κ) ∩ H, ‖W1p.gradient u (P y) - t • ν‖ ^ 2 :=
        integral_const_mul _ _
    _ ≤ κ ^ 2 * ∫ x in ball z r ∩ H, ‖W1p.gradient u x - t • ν‖ ^ 2 := by
        gcongr
        rw [← hP.setIntegral_preimage_emb hPe (fun x => ‖W1p.gradient u x - t • ν‖ ^ 2)]
        exact setIntegral_mono_set hgPint (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall hYP)

/-- If `∇w = K (∇u ∘ P)` above the hyperplane, then for every vector `c`,
`∫_{B(z, ρ) ∩ H} ‖∇u - K⁻¹ c‖² ≤ κ² ∫_{B(z, κ ρ)} ‖∇w - c‖²`. -/
private theorem setIntegral_ball_inter_norm_gradient_sub_sq_le_of_boundaryShear
    (hs : ⟪ν, conormalShearVector A ν⟫_ℝ = 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hz : ⟪z, ν⟫_ℝ = c₀) (hκ : 0 < κ) (hL' : ‖transvectionL ν (-conormalShearVector A ν)‖ ≤ κ)
    (hK' : ‖transvectionL (conormalShearVector A ν) (-ν)‖ ≤ κ) {ρ : ℝ} {u : W1p volume U 2}
    (hρU : ball z ρ ⊆ U)
    {w : W1p volume (⟨ball z r, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2}
    (hw : ∀ᵐ y ∂volume.restrict (ball z r ∩ H), W1p.gradient w y =
      transvectionL (conormalShearVector A ν) ν (W1p.gradient u (boundaryShear A ν c₀ hs y)))
    (hρ : κ * ρ ≤ r) (c : EuclideanSpace ℝ ι) :
    ∫ x in ball z ρ ∩ H, ‖W1p.gradient u x - transvectionL (conormalShearVector A ν) (-ν) c‖ ^ 2 ≤
      κ ^ 2 * ∫ y in ball z (κ * ρ), ‖W1p.gradient w y - c‖ ^ 2 := by
  set s := conormalShearVector A ν
  set P := boundaryShear A ν c₀ hs
  have hP := measurePreserving_boundaryShear hs (c₀ := c₀)
  have hPe := P.measurableEmbedding
  have hgint : IntegrableOn (fun x => ‖W1p.gradient u x - transvectionL s (-ν) c‖ ^ 2)
      (ball z ρ ∩ H) :=
    (Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset
      (inter_subset_left.trans hρU) measure_ball_inter_ne_top _
  have hwint : IntegrableOn (fun y => ‖W1p.gradient w y - c‖ ^ 2) (ball z r) :=
    (Lp.memLp (W1p.gradient w)).integrableOn_norm_sub_sq_of_subset subset_rfl
      measure_ball_lt_top.ne c
  -- The preimage of `B(z, ρ) ∩ H` under the shear lies in `B(z, κ ρ) ∩ H`.
  have hpre : P ⁻¹' (ball z ρ ∩ H) ⊆ ball z (κ * ρ) ∩ H := fun y hy => by
    refine ⟨?_, by
      have h := hy.2
      rwa [SetLike.mem_coe, hH, inner_boundaryShear hs, ← hH] at h⟩
    have hy1 : dist (P y) z < ρ := hy.1
    rw [mem_ball]
    calc dist y z = dist (P.symm (P y)) z := by rw [P.symm_apply_apply]
      _ ≤ ‖transvectionL ν (-s)‖ * dist (P y) z := dist_boundaryShear_symm_le hs hz (P y)
      _ ≤ κ * dist (P y) z := mul_le_mul_of_nonneg_right hL' dist_nonneg
      _ < κ * ρ := mul_lt_mul_of_pos_left hy1 hκ
  have hpre' : P ⁻¹' (ball z ρ ∩ H) ⊆ ball z r ∩ H :=
    hpre.trans (inter_subset_inter_left _ (ball_subset_ball hρ))
  have hKinv : ∀ a, transvectionL s (-ν) (transvectionL s ν a) = a := fun a => by
    simpa using transvectionL_transvectionL_neg (ν := s) (s := -ν)
      (by rw [inner_neg_right, real_inner_comm, hs, neg_zero]) a
  rw [← hP.setIntegral_preimage_emb hPe (fun x => ‖W1p.gradient u x - transvectionL s (-ν) c‖ ^ 2)]
  calc _ ≤ ∫ y in P ⁻¹' (ball z ρ ∩ H), κ ^ 2 * ‖W1p.gradient w y - c‖ ^ 2 := by
        refine integral_mono_ae ((hP.integrableOn_comp_preimage hPe).2 hgint)
          ((hwint.mono_set (hpre'.trans inter_subset_left)).const_mul _) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hpre' hw] with y hy
        rw [hy, ← hKinv (W1p.gradient u (P y)), ← map_sub, hKinv, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (((transvectionL s (-ν)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hK' (norm_nonneg _))) 2
    _ = κ ^ 2 * ∫ y in P ⁻¹' (ball z ρ ∩ H), ‖W1p.gradient w y - c‖ ^ 2 := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set
          (hwint.mono_set (ball_subset_ball hρ))
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall (hpre.trans inter_subset_left))) (by positivity)

/-- **The reflected sheared solution.** With `κ = 1 + Λ / λ`, there are a constant matrix `B` with
ellipticity constants `λ / κ²` and `Λ κ²`, a linear map `M` fixing `ν` and a weak solution `w` of
`-div(B ∇w) = 0` on `B(z, r / κ)`, odd under the reflection, whose ball integrals control the
half-ball integrals of `u`, and conversely. -/
private theorem exists_boundaryReflection {lam Lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) (hz : ⟪z, ν⟫_ℝ = c₀) (hball : ball z r ⊆ U)
    {u : W1p volume U 2} (hu0 : ∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0)
    (hu : ∀ v : W1p0 volume (U ⊓ H) 2,
      energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u) (v : W1p volume (U ⊓ H) 2) = 0) :
    ∃ (B : Matrix ι ι ℝ) (M : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
      (w : W1p volume (⟨ball z (r / (1 + Lam / lam)), isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ ι)) 2),
      (∀ ξ : EuclideanSpace ℝ ι, lam / (1 + Lam / lam) ^ 2 * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) ∧
      (∀ ξ : EuclideanSpace ℝ ι, B.toQuadraticForm' ξ ≤ Lam * (1 + Lam / lam) ^ 2 * ‖ξ‖ ^ 2) ∧
      (∀ v : W1p0 volume (⟨ball z (r / (1 + Lam / lam)), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ ι)) 2,
        energyFormH1 (fun _ => B) 0 0 w (v : W1p volume (⟨ball z (r / (1 + Lam / lam)),
          isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) 2) = 0) ∧
      (∀ ρ, (1 + Lam / lam) * ρ ≤ r / (1 + Lam / lam) → ball z ρ ⊆ U →
        ∀ c, ∫ x in ball z ρ ∩ H, ‖W1p.gradient u x - M c‖ ^ 2 ≤
          (1 + Lam / lam) ^ 2 * ∫ y in ball z ((1 + Lam / lam) * ρ), ‖W1p.gradient w y - c‖ ^ 2) ∧
      (∀ t : ℝ, M (t • ν) = t • ν) ∧
      (∀ᵐ y ∂volume.restrict (ball z (r / (1 + Lam / lam))), W1p.gradient w
        (hyperplaneReflection ν c₀ y) = -(ℝ ∙ ν)ᗮ.reflection (W1p.gradient w y)) ∧
      ∀ t : ℝ, ∫ y in ball z (r / (1 + Lam / lam)), ‖W1p.gradient w y - t • ν‖ ^ 2 ≤
        2 * (1 + Lam / lam) ^ 2 * ∫ x in ball z r ∩ H, ‖W1p.gradient u x - t • ν‖ ^ 2 := by
  -- Only the symmetric part of `A` enters the weak equation, with the same constants.
  wlog hAs : A.IsSymm generalizing A
  · exact this (by simpa using hA) (abs_dotProduct_coefficientSymmetricPart_mulVec_le hA')
      (fun v => (energyFormH1_const_coefficientSymmetricPart A _ v).trans (hu v))
      (coefficientSymmetricPart_isSymm A)
  have hq := (matrixBilinearForm_self_pos hlam hν hA).ne'
  have hs := inner_conormalShearVector_right_eq_zero hν hq
  have hL := norm_transvectionL_conormalShearVector_right_le hlam hν hA hA'
  have hL' := norm_transvectionL_neg_conormalShearVector_right_le hlam hν hA hA'
  have hK := norm_transvectionL_conormalShearVector_left_le hlam hν hA hA'
  have hK' := norm_transvectionL_neg_conormalShearVector_left_le hlam hν hA hA'
  rw [transvectionL_neg_left] at hK'
  have hLam := nonneg_of_abs_dotProduct_mulVec_le hν (hA' ν ν)
  set κ := 1 + Lam / lam
  have hκ : 0 < κ := by positivity
  have hAs' : ∀ η ξ : EuclideanSpace ℝ ι, matrixBilinearForm A η ξ = matrixBilinearForm A ξ η :=
    fun η ξ => by rw [← matrixBilinearForm_transpose_apply, hAs.eq]
  -- The odd reflection `w` of `h = u ∘ P` across the hyperplane.
  obtain ⟨h, heq, hvan, hgrad⟩ := exists_comp_boundaryShear hs hH hz hκ hL hL' hball hu0 hu
  have hYρ := mapsTo_hyperplaneReflection_ball hz (r / κ)
  -- Above the hyperplane the reflected part vanishes, so `∇w = ∇h = K (∇u ∘ P)` there.
  have hw1 : ∀ᵐ y ∂volume.restrict (ball z (r / κ) ∩ H),
      W1p.gradient (h - W1p.compHyperplaneReflectionL (U := ⟨ball z (r / κ), isOpen_ball⟩)
        ENNReal.ofNat_ne_top ν c₀ hYρ h) y =
      transvectionL (conormalShearVector A ν) ν (W1p.gradient u (boundaryShear A ν c₀ hs y)) := by
    have hgh0 := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_inner_lt hH hvan
    have hsub : MeasurableSet (ball z (r / κ) ∩ (H : Set (EuclideanSpace ℝ ι))) :=
      measurableSet_ball.inter H.isOpen.measurableSet
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (Lp.coeFn_sub (W1p.gradient h) (W1p.gradient (W1p.compHyperplaneReflectionL
        (U := ⟨ball z (r / κ), isOpen_ball⟩) ENNReal.ofNat_ne_top ν c₀ hYρ h))),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (W1p.gradient_compHyperplaneReflectionL_ae ENNReal.ofNat_ne_top hYρ h),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left
        ((measurePreserving_restrict_hyperplaneReflection hYρ
          measurableSet_ball).quasiMeasurePreserving.ae hgh0),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hgrad, ae_restrict_mem hsub]
      with y h1 h2 h3 h4 hy
    rw [W1p.gradient_sub, h1, Pi.sub_apply, h2,
      h3 ((inner_hyperplaneReflection_lt_iff hν c₀).2 ((hH y).1 hy.2)), map_zero, sub_zero, h4]
  refine ⟨_, _, _, fun ξ => (toQuadraticForm'_pullbackPrincipal_boundaryShear_bounds (z := z)
    hlam hs hA hA' hLam hκ hK hK' ξ).1, fun ξ =>
    (toQuadraticForm'_pullbackPrincipal_boundaryShear_bounds hlam hs hA hA' hLam hκ hK hK' ξ).2,
    energyFormH1_sub_compHyperplaneReflectionL_eq_zero hν hq hAs' hs hH hz heq hvan,
    fun ρ hρ hρU c => setIntegral_ball_inter_norm_gradient_sub_sq_le_of_boundaryShear hs hH hz hκ
      hL' hK' hρU hw1 hρ c, fun t => ?_,
    W1p.gradient_sub_compHyperplaneReflectionL_hyperplaneReflection_ae ENNReal.ofNat_ne_top hYρ h,
    fun t => ?_⟩
  · rw [map_smul, transvectionL_apply_of_inner_eq_zero _ ((real_inner_comm ν _).trans hs)]
  · calc _ ≤ 2 * ∫ y in ball z (r / κ) ∩ H, ‖W1p.gradient h y - t • ν‖ ^ 2 :=
          W1p.setIntegral_norm_gradient_sub_compHyperplaneReflectionL_sub_smul_sq_le hν hH hYρ
            measure_ball_lt_top.ne hvan t
      _ ≤ 2 * (κ ^ 2 * ∫ x in ball z r ∩ H, ‖W1p.gradient u x - t • ν‖ ^ 2) := by
          gcongr
          exact setIntegral_ball_inter_norm_gradient_sub_sq_le_of_comp_boundaryShear hs hH hz hκ hL
            hK hball hgrad t
      _ = _ := by ring

end Transfer

/-! ### Decay estimates -/

section Decay

/-- The bookkeeping of the decay estimates: a bound at radii `κ ρ ≤ r / κ` and the trivial bound
at the other radii combine into one decay estimate with exponent `m`. -/
private theorem le_mul_div_pow_mul_of_le {X Z D κ ρ r : ℝ} (m : ℕ) (hκ : 1 ≤ κ) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (hsmall : κ * ρ ≤ r / κ → X ≤ κ ^ 2 * (D * (κ * ρ / (r / κ)) ^ m * (2 * κ ^ 2 * Z)))
    (hlarge : X ≤ Z) :
    X ≤ (2 * (κ ^ 2) ^ (m + 2) * D + (κ ^ 2) ^ m + 1) * (ρ / r) ^ m * Z := by
  have hr : 0 < r := hρ.trans_le hρr
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have hp : 0 ≤ (κ ^ 2) ^ m := by positivity
  rcases le_or_gt (κ * ρ) (r / κ) with hs | hl
  · have hscale : (κ * ρ / (r / κ)) ^ m = (κ ^ 2) ^ m * (ρ / r) ^ m := by
      rw [← mul_pow]; congr 1; field_simp
    calc X ≤ κ ^ 2 * (D * (κ * ρ / (r / κ)) ^ m * (2 * κ ^ 2 * Z)) := hsmall hs
      _ = 2 * (κ ^ 2) ^ (m + 2) * D * (ρ / r) ^ m * Z := by rw [hscale]; ring
      _ ≤ _ := by gcongr; linarith
  · have h1 : 1 ≤ (κ ^ 2) ^ m * (ρ / r) ^ m := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [div_lt_iff₀ hκ0] at hl
      rw [mul_div_assoc', le_div_iff₀ hr]
      nlinarith
    calc X ≤ Z := hlarge
      _ ≤ (κ ^ 2) ^ m * (ρ / r) ^ m * Z := le_mul_of_one_le_left hZ h1
      _ ≤ _ := by
          gcongr
          nlinarith [(by positivity : (0 : ℝ) ≤ 2 * (κ ^ 2) ^ (m + 2) * D)]

/-- **Decay of the `L²` mass of the gradient at a flat boundary, for constant coefficients.** Let
`n` be the dimension and `0 < λ`. There is `C > 0`, depending only on `n`, `λ` and `Λ`, with the
following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `z` lie on the boundary
hyperplane, and let `A` be a matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖`.
Let `u ∈ H¹(U)` vanish on `U ∖ H`, where `ball z r ⊆ U`, and solve `-div(A ∇u) = 0` weakly on
`U ∩ H`. Then for `0 ≤ ρ ≤ r`,

`∫_{B(z, ρ) ∩ H} ‖∇u‖² ≤ C (ρ / r)ⁿ ∫_{B(z, r) ∩ H} ‖∇u‖²`. -/
theorem exists_setIntegral_ball_inter_norm_gradient_sq_le {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U H : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
      {ν z : EuclideanSpace ℝ ι} {c₀ r ρ : ℝ} {u : W1p volume U 2},
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) → ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ⟪z, ν⟫_ℝ = c₀ → ball z r ⊆ U →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 volume (U ⊓ H) 2, energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u)
        (v : W1p volume (U ⊓ H) 2) = 0) →
      0 ≤ ρ → ρ ≤ r →
      ∫ x in ball z ρ ∩ H, ‖W1p.gradient u x‖ ^ 2 ≤
        C * (ρ / r) ^ Fintype.card ι * ∫ x in ball z r ∩ H, ‖W1p.gradient u x‖ ^ 2 := by
  set κ := 1 + Lam / lam
  set n := Fintype.card ι
  set D := 2 ^ n * √(Lam * κ ^ 2 / (lam / κ ^ 2)) ^ n
  refine ⟨2 * (κ ^ 2) ^ (n + 2) * D + (κ ^ 2) ^ n + 1, by positivity, ?_⟩
  intro U H A ν z c₀ r ρ u hA hA' hν hH hz hball hu0 hu hρ hρr
  have hLam := nonneg_of_abs_dotProduct_mulVec_le hν (hA' ν ν)
  have hI : 0 ≤ ∫ x in ball z r ∩ H, ‖W1p.gradient u x‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_ball.inter H.isOpen.measurableSet) fun _ _ => by positivity
  rcases hρ.eq_or_lt with rfl | hρ0
  · rw [ball_zero, empty_inter, Measure.restrict_empty, integral_zero_measure]
    positivity
  refine le_mul_div_pow_mul_of_le n (le_add_of_nonneg_right (div_nonneg hLam hlam.le)) hρ0 hρr hI
    (by positivity) (fun hsmall => ?_) (setIntegral_mono_set
      (by simpa using ((Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset
        (inter_subset_left.trans hball) measure_ball_inter_ne_top 0))
      (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall (inter_subset_inter_left _ (ball_subset_ball hρr))))
  obtain ⟨B, M, w, hB, hB', hw, hT, -, -, hR⟩ :=
    exists_boundaryReflection hlam hA hA' hν hH hz hball hu0 hu
  have : 0 < κ := add_pos_of_pos_of_nonneg one_pos (div_nonneg hLam hlam.le)
  have hr : 0 < r := hρ0.trans_le hρr
  have h1 := hT ρ hsmall ((ball_subset_ball hρr).trans hball) 0
  simp only [map_zero, sub_zero] at h1
  have h3 := hR 0
  simp only [zero_smul, sub_zero] at h3
  calc _ ≤ κ ^ 2 * ∫ y in ball z (κ * ρ), ‖W1p.gradient w y‖ ^ 2 := h1
    _ ≤ κ ^ 2 * (D * (κ * ρ / (r / κ)) ^ n *
          ∫ y in ball z (r / κ), ‖W1p.gradient w y‖ ^ 2) := by
        gcongr
        exact setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero
          (Omega := ⟨ball z (r / κ), isOpen_ball⟩) (by positivity) hB hB' hw subset_rfl
          (by positivity) hsmall
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
        (by positivity)

/-- **Decay of the gradient's distance to the normal constants at a flat boundary, for constant
coefficients.** Let `n` be the dimension and `0 < λ`. There is `C > 0`, depending only on `n`, `λ`
and `Λ`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, let `z` lie on the
boundary hyperplane, and let `A` be a matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ` and
`|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖`. Let `u ∈ H¹(U)` vanish on `U ∖ H`, where `ball z r ⊆ U`, and solve
`-div(A ∇u) = 0` weakly on `U ∩ H`. Write `B_s⁺ = B(z, s) ∩ H`. Then for `0 ≤ ρ ≤ r` and real `t`,

`∫_{B_ρ⁺} ‖∇u - p_ρ‖² ≤ C (ρ / r)^(n + 2) ∫_{B_r⁺} ‖∇u - t ν‖²`,

where `p_ρ = (⟪(∇u)_{B_ρ⁺}, ν⟫ / ‖ν‖²) ν` is the multiple of `ν` closest to `∇u` in `L²(B_ρ⁺)`
(`TauCeti.setIntegral_norm_sub_inner_setAverage_div_smul_sq_le_of_subset`), so that the
estimate can be iterated. The multiples of `ν` are the gradients of the linear functions
`t (⟪x, ν⟫ - c₀)`, which vanish on the hyperplane and solve the equation. -/
theorem exists_setIntegral_ball_inter_norm_gradient_sub_inner_setAverage_div_smul_sq_le
    {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U H : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
      {ν z : EuclideanSpace ℝ ι} {c₀ r ρ : ℝ} {u : W1p volume U 2},
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) → ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ⟪z, ν⟫_ℝ = c₀ → ball z r ⊆ U →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 volume (U ⊓ H) 2, energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u)
        (v : W1p volume (U ⊓ H) 2) = 0) →
      0 ≤ ρ → ρ ≤ r → ∀ t : ℝ,
      ∫ x in ball z ρ ∩ H, ‖W1p.gradient u x -
          (⟪⨍ y in ball z ρ ∩ H, W1p.gradient u y, ν⟫_ℝ / ‖ν‖ ^ 2) • ν‖ ^ 2 ≤
        C * (ρ / r) ^ (Fintype.card ι + 2) *
          ∫ x in ball z r ∩ H, ‖W1p.gradient u x - t • ν‖ ^ 2 := by
  set κ := 1 + Lam / lam
  set n := Fintype.card ι
  set D := 2 ^ (3 * n + 10) * (n + 1) ^ 2 * √(Lam * κ ^ 2 / (lam / κ ^ 2)) ^ (n + 2)
  refine ⟨2 * (κ ^ 2) ^ (n + 2 + 2) * D + (κ ^ 2) ^ (n + 2) + 1, by positivity, ?_⟩
  intro U H A ν z c₀ r ρ u hA hA' hν hH hz hball hu0 hu hρ hρr t
  have hLam := nonneg_of_abs_dotProduct_mulVec_le hν (hA' ν ν)
  have hI : 0 ≤ ∫ x in ball z r ∩ H, ‖W1p.gradient u x - t • ν‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_ball.inter H.isOpen.measurableSet) fun _ _ => by positivity
  rcases hρ.eq_or_lt with rfl | hρ0
  · rw [ball_zero, empty_inter, Measure.restrict_empty, integral_zero_measure]
    positivity
  refine le_mul_div_pow_mul_of_le (n + 2) (le_add_of_nonneg_right (div_nonneg hLam hlam.le)) hρ0
    hρr hI (by positivity) (fun hsmall => ?_)
    (setIntegral_norm_sub_inner_setAverage_div_smul_sq_le_of_subset
      (inter_subset_inter_left _ (ball_subset_ball hρr)) measure_ball_inter_ne_top
      ((Lp.memLp (W1p.gradient u)).mono_measure
        (Measure.restrict_mono (inter_subset_left.trans hball) le_rfl)) ν t)
  obtain ⟨B, M, w, hB, hB', hw, hT, hM, hodd, hR⟩ :=
    exists_boundaryReflection hlam hA hA' hν hH hz hball hu0 hu
  have : 0 < κ := add_pos_of_pos_of_nonneg one_pos (div_nonneg hLam hlam.le)
  have hr : 0 < r := hρ0.trans_le hρr
  -- The average `m` of the odd field `∇w` over a ball centred on the hyperplane is normal.
  set m := ⨍ y in ball z (κ * ρ), W1p.gradient w y
  have hm : m = (⟪m, ν⟫_ℝ / ‖ν‖ ^ 2) • ν :=
    setAverage_eq_inner_div_smul_of_ae_comp_hyperplaneReflection
      (mapsTo_hyperplaneReflection_ball hz _) measurableSet_ball
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hsmall) hodd)
  have hMm : M m = (⟪m, ν⟫_ℝ / ‖ν‖ ^ 2) • ν := (congrArg M hm).trans (hM _)
  -- Among the multiples of `ν`, the projection of the average of `∇u` is the best constant.
  calc _ ≤ ∫ x in ball z ρ ∩ H, ‖W1p.gradient u x - M m‖ ^ 2 := by
        rw [hMm]
        exact setIntegral_norm_sub_inner_setAverage_div_smul_sq_le_of_subset subset_rfl
          measure_ball_inter_ne_top ((Lp.memLp (W1p.gradient u)).mono_measure
            (Measure.restrict_mono (inter_subset_left.trans ((ball_subset_ball hρr).trans hball))
              le_rfl)) ν _
    _ ≤ κ ^ 2 * ∫ y in ball z (κ * ρ), ‖W1p.gradient w y - m‖ ^ 2 :=
        hT ρ hsmall ((ball_subset_ball hρr).trans hball) m
    _ ≤ κ ^ 2 * (D * (κ * ρ / (r / κ)) ^ (n + 2) *
          ∫ y in ball z (r / κ), ‖W1p.gradient w y - t • ν‖ ^ 2) := by
        gcongr
        exact setIntegral_ball_norm_gradient_sub_setAverage_sq_le_of_forall_energyFormH1_eq_zero
          (Omega := ⟨ball z (r / κ), isOpen_ball⟩) (by positivity) hB hB' hw subset_rfl (t • ν)
          (by positivity) hsmall
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR t) (by positivity))
        (by positivity)

end Decay

/-! ### Balls near the boundary -/

section NearBoundary

omit [DecidableEq ι] in
/-- A function in `H¹(U)` that vanishes on `U ∖ H`, for the half-space `H = {x | c₀ < ⟪x, ν⟫}`,
carries no gradient mass outside `H`: `∫_S ‖∇u‖² = ∫_{S ∩ H} ‖∇u‖²` for measurable `S ⊆ U`. -/
private theorem setIntegral_inter_norm_gradient_sq_eq {U H : Opens (EuclideanSpace ℝ ι)}
    {ν : EuclideanSpace ℝ ι} {c₀ : ℝ} {u : W1p volume U 2} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hu0 : ∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0)
    {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    ∫ x in S ∩ H, ‖W1p.gradient u x‖ ^ 2 = ∫ x in S, ‖W1p.gradient u x‖ ^ 2 := by
  refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS.nullMeasurableSet
    inter_subset_left ?_).symm
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1
      (W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_inner_lt hH hu0),
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_setOf_inner_eq volume hν c₀)]
    with x hx hxeq hxS
  have hle : ⟪x, ν⟫_ℝ ≤ c₀ := not_lt.1 fun h => hxS.2 ⟨hxS.1, (hH x).2 h⟩
  rw [hx (hSU hxS.1) (hle.lt_of_ne hxeq), norm_zero, zero_pow two_ne_zero]

omit [DecidableEq ι] in
/-- The `L²` mass of the weak gradient over a subset of `B(x₀, R) ⊆ U` is at most its mass over
`B(x₀, R)`. -/
private theorem setIntegral_norm_gradient_sq_le_of_subset_ball {U : Opens (EuclideanSpace ℝ ι)}
    {x₀ : EuclideanSpace ℝ ι} {R : ℝ} {u : W1p volume U 2} (hball : ball x₀ R ⊆ U)
    {S : Set (EuclideanSpace ℝ ι)} (hS : S ⊆ ball x₀ R) :
    ∫ x in S, ‖W1p.gradient u x‖ ^ 2 ≤ ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
  have hint : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (ball x₀ R) := by
    simpa using (Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset hball
      measure_ball_lt_top.ne 0
  exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall hS)

/-- The boundary step: on a ball `B(z, σ)` whose centre lies within `σ` of the hyperplane
`⟪x, ν⟫ = c₀`, the `L²` mass of `∇u` in `H` decays like `σⁿ`, by the decay estimate at the foot of
the perpendicular from `z`. -/
private theorem exists_setIntegral_ball_inter_norm_gradient_sq_le_of_abs_le {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U H : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
      {ν x₀ z : EuclideanSpace ℝ ι} {c₀ R σ : ℝ} {u : W1p volume U 2},
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) → ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ball x₀ R ⊆ U →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 volume (U ⊓ H) 2, energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u)
        (v : W1p volume (U ⊓ H) 2) = 0) →
      z ∈ ball x₀ (R / 4) → 0 ≤ σ → σ ≤ R / 4 → |⟪z, ν⟫_ℝ - c₀| ≤ σ * ‖ν‖ →
      ∫ x in ball z σ ∩ H, ‖W1p.gradient u x‖ ^ 2 ≤
        C * (σ / R) ^ Fintype.card ι * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hdecay⟩ := exists_setIntegral_ball_inter_norm_gradient_sq_le (Lam := Lam)
    (ι := ι) hlam
  refine ⟨4 ^ Fintype.card ι * C₀, by positivity, ?_⟩
  intro U H A ν x₀ z c₀ R σ u hA hA' hν hH hball hu0 hu hz hσ hσR hzσ
  have hR : 0 < R := by linarith [dist_nonneg.trans_lt (mem_ball.1 hz)]
  -- The foot `z'` of the perpendicular from `z` lies on the hyperplane, within `σ` of `z`.
  set z' := z - ((⟪z, ν⟫_ℝ - c₀) / ‖ν‖ ^ 2) • ν
  have hzz' : dist z z' ≤ σ := by
    rw [dist_eq_norm, sub_sub_cancel, norm_div_norm_sq_smul_self,
      div_le_iff₀ (norm_pos_iff.2 hν)]
    exact hzσ
  have hball' : ball z' (R / 2) ⊆ ball x₀ R := ball_subset_ball' (by
    linarith [dist_triangle z' z x₀, dist_comm z z', mem_ball.1 hz])
  have hint : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (ball z' (2 * σ) ∩ H) := by
    simpa using (Lp.memLp (W1p.gradient u)).integrableOn_norm_sub_sq_of_subset
      (inter_subset_left.trans (((ball_subset_ball (by linarith)).trans hball').trans hball))
      measure_ball_inter_ne_top 0
  calc ∫ x in ball z σ ∩ H, ‖W1p.gradient u x‖ ^ 2
      ≤ ∫ x in ball z' (2 * σ) ∩ H, ‖W1p.gradient u x‖ ^ 2 :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall
            (inter_subset_inter_left _ (ball_subset_ball' (by linarith))))
    _ ≤ C₀ * (2 * σ / (R / 2)) ^ Fintype.card ι *
          ∫ x in ball z' (R / 2) ∩ H, ‖W1p.gradient u x‖ ^ 2 :=
        hdecay hA hA' hν hH (real_inner_sub_div_norm_sq_smul_self_eq hν z c₀) (hball'.trans hball)
          hu0 hu (by positivity) (by linarith)
    _ ≤ C₀ * (2 * σ / (R / 2)) ^ Fintype.card ι * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (setIntegral_norm_gradient_sq_le_of_subset_ball hball
          (inter_subset_left.trans hball')) (by positivity)
    _ = 4 ^ Fintype.card ι * C₀ * (σ / R) ^ Fintype.card ι *
          ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
        rw [show 2 * σ / (R / 2) = 4 * (σ / R) by field_simp; ring, mul_pow]
        ring

/-- The interior step: on a ball `B(z, ρ)` whose centre lies in `H` at distance `t > ρ` from the
hyperplane, the interior decay estimate on `B(z, s) ⊆ H`, `s = min t (R / 4)`, combines with the
boundary step at radius `t`, or with the trivial bound when `s = R / 4`. -/
private theorem exists_setIntegral_ball_norm_gradient_sq_le_of_mul_lt {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U H : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
      {ν x₀ z : EuclideanSpace ℝ ι} {c₀ R ρ : ℝ} {u : W1p volume U 2},
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) → ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ball x₀ R ⊆ U →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 volume (U ⊓ H) 2, energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u)
        (v : W1p volume (U ⊓ H) 2) = 0) →
      z ∈ ball x₀ (R / 4) → 0 ≤ ρ → ρ ≤ R / 4 → ρ * ‖ν‖ < ⟪z, ν⟫_ℝ - c₀ →
      ∫ x in ball z ρ, ‖W1p.gradient u x‖ ^ 2 ≤
        C * (ρ / R) ^ Fintype.card ι * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hbdry⟩ :=
    exists_setIntegral_ball_inter_norm_gradient_sq_le_of_abs_le (Lam := Lam) (ι := ι) hlam
  set n := Fintype.card ι
  set D := 2 ^ n * √(Lam / lam) ^ n
  refine ⟨(D + 1) * (C₀ + 4 ^ n), by positivity, ?_⟩
  intro U H A ν x₀ z c₀ R ρ u hA hA' hν hH hball hu0 hu hz hρ hρR hgt
  have hν' : 0 < ‖ν‖ := norm_pos_iff.2 hν
  have hR : 0 < R := by linarith [dist_nonneg.trans_lt (mem_ball.1 hz)]
  have hpos : 0 < ⟪z, ν⟫_ℝ - c₀ := (mul_nonneg hρ hν'.le).trans_lt hgt
  set t := (⟪z, ν⟫_ℝ - c₀) / ‖ν‖
  set s := min t (R / 4)
  have hs0 : 0 < s := lt_min (div_pos hpos hν') (by positivity)
  have hρs : ρ ≤ s := le_min (by rw [le_div_iff₀ hν']; exact hgt.le) hρR
  have hzs : ball z s ⊆ ball x₀ R := ball_subset_ball' (by
    linarith [mem_ball.1 hz, min_le_right t (R / 4)])
  have hsH : ball z s ⊆ U ⊓ H := fun x hx => ⟨(hzs.trans hball) hx, (hH x).2
    (ball_subset_setOf_lt_inner hν (by
      linarith [(le_div_iff₀ hν').1 (min_le_left t (R / 4))]) hx)⟩
  -- The interior estimate for the restriction of `u` to `U ∩ H`, read on `u`.
  have hint : ∀ {r}, ball z r ⊆ U ⊓ H → ∫ x in ball z r, ‖W1p.gradient
      (W1p.restrictL inf_le_left u) x‖ ^ 2 = ∫ x in ball z r, ‖W1p.gradient u x‖ ^ 2 :=
    fun hr => integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hr
      (W1p.gradient_restrictL_ae inf_le_left u)).mono fun x hx => congrArg (‖·‖ ^ 2) hx)
  have hinterior := setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero hlam hA
    (fun ξ => by
      rw [Matrix.toQuadraticForm'_apply]
      nlinarith [le_abs_self (ξ ⬝ᵥ (A *ᵥ ξ)), hA' ξ ξ]) hu hsH hρ hρs
  rw [hint ((ball_subset_ball hρs).trans hsH), hint hsH] at hinterior
  have hmass : ∫ x in ball z s, ‖W1p.gradient u x‖ ^ 2 ≤
      (C₀ + 4 ^ n) * (s / R) ^ n * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
    rcases le_total t (R / 4) with htR | htR
    · have hst : s = t := min_eq_left htR
      rw [← setIntegral_inter_norm_gradient_sq_eq hν hH hu0 measurableSet_ball (hzs.trans hball)]
      calc _ ≤ C₀ * (s / R) ^ n * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 :=
            hbdry hA hA' hν hH hball hu0 hu hz hs0.le (min_le_right _ _)
              ((abs_of_pos hpos).trans_le (by rw [hst, div_mul_cancel₀ _ hν'.ne']))
        _ ≤ _ := by gcongr; linarith [(by positivity : (0 : ℝ) ≤ 4 ^ n)]
    · calc _ ≤ ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 :=
            setIntegral_norm_gradient_sq_le_of_subset_ball hball hzs
        _ = 4 ^ n * (s / R) ^ n * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
            have hsq : s = R / 4 := min_eq_right htR
            rw [hsq, ← mul_pow, show 4 * (R / 4 / R) = 1 by field_simp, one_pow, one_mul]
        _ ≤ _ := by gcongr; linarith
  calc _ ≤ D * (ρ / s) ^ n * ∫ x in ball z s, ‖W1p.gradient u x‖ ^ 2 := hinterior
    _ ≤ D * (ρ / s) ^ n * ((C₀ + 4 ^ n) * (s / R) ^ n *
          ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2) := by gcongr
    _ = D * (C₀ + 4 ^ n) * (ρ / R) ^ n * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
        rw [show ρ / R = ρ / s * (s / R) by field_simp, mul_pow]
        ring
    _ ≤ _ := by gcongr; linarith

/-- **Decay of the `L²` mass of the gradient on balls near a flat boundary, for constant
coefficients.** Let `n` be the dimension and `0 < λ`. There is `C > 0`, depending only on `n`, `λ`
and `Λ`, with the following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and let `A` be a
matrix with `λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖`. Let `u ∈ H¹(U)` vanish on `U ∖ H`, where
`ball x₀ R ⊆ U`, and solve `-div(A ∇u) = 0` weakly on `U ∩ H`. Then for every `z ∈ B(x₀, R / 4)`
and `0 ≤ ρ ≤ R / 4`,

`∫_{B(z, ρ)} ‖∇u‖² ≤ C (ρ / R)ⁿ ∫_{B(x₀, R)} ‖∇u‖²`.

Neither `x₀` nor `z` need lie on the hyperplane, and `B(z, ρ)` may meet it or not. -/
theorem exists_setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U H : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
      {ν x₀ z : EuclideanSpace ℝ ι} {c₀ R ρ : ℝ} {u : W1p volume U 2},
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) → ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ball x₀ R ⊆ U →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 volume (U ⊓ H) 2, energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u)
        (v : W1p volume (U ⊓ H) 2) = 0) →
      z ∈ ball x₀ (R / 4) → 0 ≤ ρ → ρ ≤ R / 4 →
      ∫ x in ball z ρ, ‖W1p.gradient u x‖ ^ 2 ≤
        C * (ρ / R) ^ Fintype.card ι * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hbdry⟩ :=
    exists_setIntegral_ball_inter_norm_gradient_sq_le_of_abs_le (Lam := Lam) (ι := ι) hlam
  obtain ⟨C₂, hC₂, hint⟩ :=
    exists_setIntegral_ball_norm_gradient_sq_le_of_mul_lt (Lam := Lam) (ι := ι) hlam
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro U H A ν x₀ z c₀ R ρ u hA hA' hν hH hball hu0 hu hz hρ hρR
  have hR : 0 < R := by linarith [dist_nonneg.trans_lt (mem_ball.1 hz)]
  have hmass := setIntegral_inter_norm_gradient_sq_eq hν hH hu0 measurableSet_ball
    ((ball_subset_ball' (by linarith [mem_ball.1 hz]) : ball z ρ ⊆ ball x₀ R).trans hball)
  rcases le_or_gt (⟪z, ν⟫_ℝ - c₀) (ρ * ‖ν‖) with hle | hgt
  · rcases le_or_gt (-(ρ * ‖ν‖)) (⟪z, ν⟫_ℝ - c₀) with hge | hlt
    · -- `z` lies within `ρ` of the hyperplane.
      rw [← hmass]
      calc _ ≤ C₁ * (ρ / R) ^ Fintype.card ι * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 :=
            hbdry hA hA' hν hH hball hu0 hu hz hρ hρR (abs_le.2 ⟨hge, hle⟩)
        _ ≤ _ := by gcongr; linarith
    · -- `B(z, ρ)` lies below the hyperplane, where `∇u` vanishes.
      have hempty : ball z ρ ∩ H = ∅ := eq_empty_of_forall_notMem fun x hx =>
        lt_asymm ((hH x).1 hx.2)
          (closedBall_subset_setOf_inner_lt (by linarith) (ball_subset_closedBall hx.1))
      rw [← hmass, hempty, Measure.restrict_empty, integral_zero_measure]
      positivity
  · -- `z` lies in `H` at distance more than `ρ` from the hyperplane.
    calc _ ≤ C₂ * (ρ / R) ^ Fintype.card ι * ∫ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 :=
          hint hA hA' hν hH hball hu0 hu hz hρ hρR hgt
      _ ≤ _ := by gcongr; linarith

/-- **The gradient's `L²` averages on balls near a flat boundary, for constant coefficients.** Let
`n` be the dimension and `0 < λ`. There is `C > 0`, depending only on `n`, `λ` and `Λ`, with the
following property. Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and let `A` be a matrix with
`λ ‖ξ‖² ≤ ξᵀ A ξ` and `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖`. Let `u ∈ H¹(U)` vanish on `U ∖ H`, where
`ball x₀ R ⊆ U`, and solve `-div(A ∇u) = 0` weakly on `U ∩ H`. Then for every `z ∈ B(x₀, R / 4)`
and `0 < ρ ≤ R / 4`,

`⨍_{B(z, ρ)} ‖∇u‖² ≤ C ⨍_{B(x₀, R)} ‖∇u‖²`.

This is the counterpart near a flat boundary of the interior bound
`TauCeti.PDE.setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_eq_zero`: it bounds the
averages of `‖∇u‖²` over all balls `B(z, ρ)` with `z ∈ B(x₀, R / 4)` and `0 < ρ ≤ R / 4` by a fixed
multiple of its average over `B(x₀, R)`, uniformly in the position of the hyperplane. -/
theorem exists_setAverage_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero {lam Lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U H : Opens (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
      {ν x₀ z : EuclideanSpace ℝ ι} {c₀ R ρ : ℝ} {u : W1p volume U 2},
      (∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      (∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) → ν ≠ 0 →
      (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → ball x₀ R ⊆ U →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ v : W1p0 volume (U ⊓ H) 2, energyFormH1 (fun _ => A) 0 0 (W1p.restrictL inf_le_left u)
        (v : W1p volume (U ⊓ H) 2) = 0) →
      z ∈ ball x₀ (R / 4) → 0 < ρ → ρ ≤ R / 4 →
      ⨍ x in ball z ρ, ‖W1p.gradient u x‖ ^ 2 ≤ C * ⨍ x in ball x₀ R, ‖W1p.gradient u x‖ ^ 2 := by
  obtain ⟨C, hC, hmass⟩ :=
    exists_setIntegral_ball_norm_gradient_sq_le_of_forall_energyFormH1_inf_eq_zero (Lam := Lam)
      (ι := ι) hlam
  refine ⟨C, hC, ?_⟩
  intro U H A ν x₀ z c₀ R ρ u hA hA' hν hH hball hu0 hu hz hρ hρR
  have hR : 0 < R := by linarith [dist_nonneg.trans_lt (mem_ball.1 hz)]
  have h := hmass hA hA' hν hH hball hu0 hu hz hρ.le hρR
  have hvol := volume.addHaar_real_ball_div_addHaar_real_ball x₀ z hR hρ
  rw [finrank_euclideanSpace] at hvol
  have hmρ : 0 < volume.real (ball z ρ) := measureReal_ball_pos volume z hρ
  have ht : volume.real (ball x₀ R) = (R / ρ) ^ Fintype.card ι * volume.real (ball z ρ) := by
    rw [← inv_div ρ R, inv_pow, ← hvol, inv_div, div_mul_cancel₀ _ hmρ.ne']
  refine (setAverage_le_mul_mul_setAverage_of_setIntegral_le hmρ (by positivity) ht h).trans_eq ?_
  rw [mul_assoc C, ← mul_pow, div_mul_div_cancel₀ hR.ne', div_self hρ.ne', one_pow, mul_one]

end NearBoundary

end PDE

end TauCeti
