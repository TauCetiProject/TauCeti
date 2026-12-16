/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic
public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Connection
import TauCeti.MeasureTheory.Function.Lp.Slice

/-!
# The slow equation of the normal model along a moving divisor

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on `ℂ_base × ℂ_normal` by plane vortices in the normal factor whose zero divisors move
with the base point: for `σ : ℂ → ℂᵐ`, collisions of zeros included, the model is
`X (w, z) = y_{σ w}(z)`, with `y_c` the normalized plane vortex of divisor coordinates `c`
(`TauCeti.Vortex.normalizedVortex`). The linearized equations at this family act on a normal
family `Ξ` and a paired family `Η` of plane fields over the base `w = s + i t`, and the paired row
of the normal model is

`P (w, ·) = L_{y_{σ w}}* Η (w, ·) + pairedBaseCoupling (D_w Ξ (w, ·))`,

with `pairedBaseCoupling D = D 1 + J (D i)` (`TauCeti.SeibergWitten.pairedBaseCoupling`, in
`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic`). At a vortex of degree `m ≥ 1`
the gauge-fixed operator `L_{y_c}` has a kernel `K_c` of real dimension `2m`, with frame
`F_c : ℂᵐ → L²` and kernel coordinates `κ_c`, its orthogonal left inverse
(`TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric`). The *slow* variables of the model are the
kernel coordinates `γ w = κ_{σ w} (u w)` of the classes `u w ∈ L²` of the normal slices
`Ξ (w, ·)`, and the *slow equation* is the kernel component `κ_{σ w} [P (w, ·)]` of the paired
row. This file computes it.

**The slow equation.** For a compactly supported `C¹` family `Ξ`, a compactly supported `C¹`
paired slice `η = Η (w, ·)` and `σ` differentiable at `w`, the slices `u` are differentiable in
`L²` with derivative the class of `D_w Ξ (w, ·)`
(`MeasureTheory.Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff`), so the class of `P (w, ·)` is
`[L_{y_{σ w}}* η] + ∂_s u + J ∂_t u`. The first term has no kernel component
(`TauCeti.Vortex.`
`orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_of_ae_eq_gaugeFixedAdjoint`), and the
kernel component of the other two along the moving divisor is computed in `TauCeti.Vortex.`
`orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub`.
Hence

`κ_{σ w} [P (w, ·)] = ∇_s γ + i ∇_t γ - (∂_{∂_s σ} κ + i ∂_{∂_t σ} κ)_{σ w} (u w - Π_{σ w} u w)`

(`TauCeti.SeibergWitten.orthogonalLeftInverse_gaugeFixedAdjoint_add_pairedBaseCoupling_eq`), where
`∇_d γ = ∂_d γ + A_{σ w}(∂_d σ) γ` is the covariant derivative of the `L²` connection of the
kernel bundle (`TauCeti.Vortex.normalizedVortexKernelConnectionForm`) and `Π_c` the orthogonal
projection onto `K_c`. The paired slice `η` does not enter. So the slow block of the moving
normal model is twice the Cauchy–Riemann operator `∂bar^A` of the kernel bundle pulled back by
`σ`, coupled to the fast part `u - Π_σ u` only through the derivative of the moving projection.
Over a compact window of divisors that coupling is at most a constant times
`(|∂_s σ| + |∂_t σ|) ‖u w - Π_{σ w} u w‖`
(`TauCeti.SeibergWitten.`
`exists_norm_orthogonalLeftInverse_gaugeFixedAdjoint_add_pairedBaseCoupling_sub_le`).
In Taubes's coordinates, rescaled by `h = (2r)^(-1/2)`, a divisor varying smoothly along the curve
has `∂σ = O(h)`, and the fast part is controlled by the coercivity of the normal model modulo the
moving kernel
(`TauCeti.SeibergWitten.`
`exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`).

For a frozen divisor the coupling vanishes and this is the slow family `2 ∂bar γ` of the frozen
model (`TauCeti.SeibergWitten.integral_inner_gaugeFixedAdjoint_add_pairedBaseCoupling`).

## Main results

* `TauCeti.SeibergWitten.orthogonalLeftInverse_gaugeFixedAdjoint_add_pairedBaseCoupling_eq`: the
  kernel coordinates of the paired row of the normal model along a moving divisor.
* `TauCeti.SeibergWitten.`
  `exists_norm_orthogonalLeftInverse_gaugeFixedAdjoint_add_pairedBaseCoupling_sub_le`:
  they differ from `∇_s γ + i ∇_t γ` by at most a window constant times
  `(|∂_s σ| + |∂_t σ|) ‖u w - Π_{σ w} u w‖`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped ContDiff

namespace TauCeti.SeibergWitten

local notation "L²ℝ⁴" => Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)

/-- The complex structure `J` of variations as a bounded operator on `ℝ⁴`. -/
local notation "Jℝ⁴" =>
  (Vortex.variationComplexStructure : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

variable {m : ℕ} (hm : 0 < m) {σ : ℂ → Fin m → ℂ} {Ξ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
  {η : ℂ → EuclideanSpace ℝ (Fin 4)} {u : ℂ → L²ℝ⁴} {w : ℂ} {q : L²ℝ⁴}

include hm in
/-- The kernel coordinates of the class `q` of the paired row are those of `∂_s u + J ∂_t u`:
the paired slice contributes `L_{y_{σ w}}* η`, which has no kernel component. -/
private theorem orthogonalLeftInverse_eq_of_ae_eq_gaugeFixedAdjoint_add_pairedBaseCoupling
    (hΞ : ContDiff ℝ 1 Ξ) (hΞc : HasCompactSupport Ξ) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η) (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z))
    (hq : q =ᵐ[volume] fun z ↦
      Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ w)) η z +
        pairedBaseCoupling (fderiv ℝ (fun w' ↦ Ξ (w', z)) w)) :
    DifferentiableAt ℝ u w ∧
      (Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse q =
        (Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
          (fderiv ℝ u w 1 + (Jℝ⁴).compLpL 2 volume (fderiv ℝ u w I)) := by
  obtain ⟨L, hL, hLv⟩ := Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff hΞ hΞc hu w
  refine ⟨hL.differentiableAt, ?_⟩
  rw [hL.fderiv]
  -- The difference is the class of `L_{y_{σ w}}* η`.
  have hdiff : q - (L 1 + (Jℝ⁴).compLpL 2 volume (L I)) =ᵐ[volume]
      Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ w)) η := by
    filter_upwards [Lp.coeFn_sub q (L 1 + (Jℝ⁴).compLpL 2 volume (L I)),
      Lp.coeFn_add (L 1) ((Jℝ⁴).compLpL 2 volume (L I)),
      (Jℝ⁴).coeFn_compLpL (L I), hq, hLv 1, hLv I] with z h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, h₄, h₅, h₆, pairedBaseCoupling_apply]
    simp
  have h0 :=
    Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_of_ae_eq_gaugeFixedAdjoint hm
      (σ w) hη hηc hdiff
  rwa [map_sub, sub_eq_zero] at h0

include hm in
/-- **The slow equation of the normal model along a moving divisor.** Let `σ : ℂ → ℂᵐ` be a
family of divisor coordinates, differentiable at `w`, `Ξ` a compactly supported `C¹` family of
plane fields over the base `w = s + i t`, and `η` a compactly supported `C¹` plane field, the
paired slice at `w`. Let `u w' ∈ L²` be the class of the normal
slice `Ξ (w', ·)`, with slow coordinates `γ w' = κ_{σ w'} (u w')`, and `q` the class of the paired
row `L_{y_{σ w}}* η + pairedBaseCoupling (D_w Ξ (w, ·))` of the normal model at the moving
vortices. Then the kernel coordinates of `q` are
`∇_s γ + i ∇_t γ`, for the covariant derivative `∇_d γ = ∂_d γ + A_{σ w}(∂_d σ) γ` of the `L²`
connection of the kernel bundle, minus `(∂_{∂_s σ} κ + i ∂_{∂_t σ} κ)` applied to the fast part
`u w - Π_{σ w} (u w)`. -/
theorem orthogonalLeftInverse_gaugeFixedAdjoint_add_pairedBaseCoupling_eq
    (hσ : DifferentiableAt ℝ σ w) (hΞ : ContDiff ℝ 1 Ξ) (hΞc : HasCompactSupport Ξ)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z))
    (hq : q =ᵐ[volume] fun z ↦
      Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ w)) η z +
        pairedBaseCoupling (fderiv ℝ (fun w' ↦ Ξ (w', z)) w)) :
    (Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse q =
        (fderiv ℝ (fun w' ↦
              (Vortex.normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w 1 +
            Vortex.normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1)
              ((Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) +
          I • (fderiv ℝ (fun w' ↦
              (Vortex.normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w I +
            Vortex.normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I)
              ((Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) -
          (fderiv ℝ (fun c ↦ (Vortex.normalizedVortexKernelFrame hm c).orthogonalLeftInverse)
              (σ w) (fderiv ℝ σ w 1)
              (u w - (Vortex.weakGaugeFixedKernel
                (Vortex.normalizedVortex (σ w))).starProjection (u w)) +
            I • fderiv ℝ (fun c ↦ (Vortex.normalizedVortexKernelFrame hm c).orthogonalLeftInverse)
              (σ w) (fderiv ℝ σ w I)
              (u w - (Vortex.weakGaugeFixedKernel
                (Vortex.normalizedVortex (σ w))).starProjection (u w))) := by
  obtain ⟨hud, hκ⟩ :=
    orthogonalLeftInverse_eq_of_ae_eq_gaugeFixedAdjoint_add_pairedBaseCoupling hm hΞ hΞc hη hηc
      hu hq
  exact hκ.trans
    (Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub
      hm hσ hud)

include hm in
/-- **The slow equation couples to the fast part at the order of the velocity of the divisor.**
Over a compact window `S` of divisor coordinates there is `C ≥ 0` such that, in the setting of
`TauCeti.SeibergWitten.orthogonalLeftInverse_gaugeFixedAdjoint_add_pairedBaseCoupling_eq` with
`σ w ∈ S`, the kernel coordinates of the class of the paired row differ from `∇_s γ + i ∇_t γ` by
at most `C (|∂_s σ| + |∂_t σ|) ‖u w - Π_{σ w} (u w)‖`. -/
theorem exists_norm_orthogonalLeftInverse_gaugeFixedAdjoint_add_pairedBaseCoupling_sub_le
    {S : Set (Fin m → ℂ)} (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : ℂ → Fin m → ℂ) (Ξ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4))
      (η : ℂ → EuclideanSpace ℝ (Fin 4)) (u : ℂ → L²ℝ⁴) (w : ℂ) (q : L²ℝ⁴), σ w ∈ S →
      DifferentiableAt ℝ σ w → ContDiff ℝ 1 Ξ → HasCompactSupport Ξ → ContDiff ℝ 1 η →
      HasCompactSupport η →
      (∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) →
      (q =ᵐ[volume] fun z ↦
        Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ w)) η z +
          pairedBaseCoupling (fderiv ℝ (fun w' ↦ Ξ (w', z)) w)) →
      ‖(Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse q -
          ((fderiv ℝ (fun w' ↦
                (Vortex.normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w 1 +
              Vortex.normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1)
                ((Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) +
            I • (fderiv ℝ (fun w' ↦
                (Vortex.normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w I +
              Vortex.normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I)
                ((Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))))‖ ≤
        C * (‖fderiv ℝ σ w 1‖ + ‖fderiv ℝ σ w I‖) *
          ‖u w - (Vortex.weakGaugeFixedKernel
            (Vortex.normalizedVortex (σ w))).starProjection (u w)‖ := by
  obtain ⟨C, hC, hb⟩ :=
    Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le_mul_norm_sub hm hS
  refine ⟨C, hC, fun σ Ξ η u w q hw hσ hΞ hΞc hη hηc hu hq ↦ ?_⟩
  obtain ⟨hud, hκ⟩ :=
    orthogonalLeftInverse_eq_of_ae_eq_gaugeFixedAdjoint_add_pairedBaseCoupling hm hΞ hΞc hη hηc
      hu hq
  rw [hκ]
  exact hb σ u w hw hσ hud

end TauCeti.SeibergWitten
