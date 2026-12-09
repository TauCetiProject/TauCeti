/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap
import TauCeti.Analysis.Normed.Operator.CompactFamily

/-!
# The `L²` connection of the vortex kernel bundle and its Cauchy–Riemann operator

For `c ∈ ℂᵐ`, `m ≥ 1`, let `y_c` be the normalized plane vortex whose zero divisor has the
symmetric coordinates `c` (`TauCeti.Vortex.normalizedVortex`), collisions of zeros included, let
`F_c : ℂᵐ → L²(ℂ; ℝ⁴)`, `v ↦ [E_c⁻¹ v]`, be its kernel frame
(`TauCeti.Vortex.normalizedVortexKernelFrame`), and let `κ_c` be the orthogonal left inverse of
`F_c`, so that `F_c ∘ κ_c` is the `L²`-orthogonal projection `Π_c` onto the weak kernel `K_c` of
the gauge-fixed operator at `y_c`. The kernels `K_c` form a vector bundle over the divisor space,
and `F` is a smooth frame of it. In Taubes's construction of Seiberg–Witten solutions near a
pseudoholomorphic curve the divisor moves with the base point `w` of the curve, `c = σ w`, the
slow variables are sections `w ↦ F_{σ w} (γ w)` of the pulled-back kernel bundle, and the slow
equations are the kernel components of the paired row of the normal model. This file computes
those kernel components in the frame `F`.

**The connection form.** The orthogonal projection of the derivative of the frame back onto the
kernel defines the *`L²` connection* of the kernel bundle, with connection form

`A_c(a) v = κ_c ((∂_a F)_c v)`

in the frame `F` (`TauCeti.Vortex.normalizedVortexKernelConnectionForm`). It is smooth in `c`
(`TauCeti.Vortex.contDiff_normalizedVortexKernelConnectionForm`) and uniformly bounded over
compact windows of divisors
(`TauCeti.Vortex.exists_norm_normalizedVortexKernelConnectionForm_apply_le`). It is compatible
with the two structures of the kernel bundle:

* the `L²` metric `g_c(v, w) = ⟪F_c v, F_c w⟫` (`TauCeti.Vortex.normalizedVortexKernelMetric`):
  `∂_a g_c(v, w) = g_c(A_c(a) v, w) + g_c(v, A_c(a) w)`
  (`TauCeti.Vortex.fderiv_normalizedVortexKernelMetric_apply`), because `F_c w` lies in the
  kernel, so `⟪(∂_a F)_c v, F_c w⟫ = ⟪Π_c (∂_a F)_c v, F_c w⟫`;
* the complex structure: the complex structure `J` of variations, acting on `L²` fields
  pointwise, preserves the kernels and is multiplication by `i` in divisor coordinates,
  `J (F_c v) = F_c (i v)` (`TauCeti.Vortex.compLpL_normalizedVortexKernelFrame_apply`). It
  commutes with the projections `Π_c`, so `κ_c (J u) = i κ_c u`
  (`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply`), and the
  connection form is complex linear: `A_c(a) (i v) = i A_c(a) v`
  (`TauCeti.Vortex.normalizedVortexKernelConnectionForm_apply_I_smul`).

So the `L²` connection is a Hermitian connection on the complex kernel bundle over the divisor
space, read in the frame of divisor coordinates.

**Covariant derivatives.** Along a family `σ` of divisor coordinates and a family `γ` of kernel
coordinates, the kernel component of the derivative of the kernel fields `F_{σ x} (γ x)` is the
covariant derivative of `γ`:

`κ_{σ x} (∂_d (F_σ γ)) = ∂_d γ + A_{σ x}(∂_d σ) γ`

(`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply`), the
derivative of `F_σ γ` being `F_σ (∂_d γ) + (∂_{∂_d σ} F) γ`
(`HasFDerivAt.normalizedVortexKernelFrame_apply`).

**The Cauchy–Riemann operator.** Over the base `w = s + i t`, the base coupling of the paired row
of the normal model on an `L²` family `Ξ` is `∂_s Ξ + J ∂_t Ξ`. On the kernel-valued family
`Ξ w = F_{σ w} (γ w)` its kernel component, in divisor coordinates, is

`κ_{σ w} (∂_s Ξ + J ∂_t Ξ) = (∇_s γ + i ∇_t γ)`,  `∇_d γ = ∂_d γ + A_{σ w}(∂_d σ) γ`

(`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv`):
twice the Cauchy–Riemann operator `∂bar^A` of the kernel bundle pulled back by `σ`. For a constant
divisor the connection terms vanish and this is `2 ∂bar γ`, the slow block of the frozen model
(`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_gaugeFixedKernelEquivCoeff_symm`). The motion of
the divisor contributes the zeroth-order term `A(∂_s σ) γ + i A(∂_t σ) γ`, which over a compact
window of divisors is at most a constant times `(|∂_s σ| + |∂_t σ|) |γ|`
(`TauCeti.Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le`).
In Taubes's rescaled coordinates `∂σ = O(h)`, so it is a perturbation of order `h` of `2 ∂bar`.

**Arbitrary families.** A family `u` of `L²` fields along the moving divisor need not take values
in the kernels; its slow coordinates are `γ y = κ_{σ y} (u y)`, the divisor coordinates of
`Π_{σ y} (u y)`. Differentiating `κ_c (F_c v) = v` gives `(∂_a κ)_c (F_c v) = -A_c(a) v`
(`TauCeti.Vortex.fderiv_orthogonalLeftInverse_apply_normalizedVortexKernelFrame`),
so the derivative of `κ_σ` only sees the fast part `u - Π_σ u` beyond the connection term:

`κ_{σ x} (∂_d u) = ∇_d γ - (∂_{∂_d σ} κ)_{σ x} (u x - Π_{σ x} (u x))`

(`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_eq_add_sub`). Hence the
kernel coordinates of `∂_s u + J ∂_t u` are `∇_s γ + i ∇_t γ` up to a term bounded over a compact
window by a constant times `(|∂_s σ| + |∂_t σ|) ‖u - Π_σ u‖`
(`TauCeti.Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le_mul_norm_sub`):
the motion of the divisor couples the slow equation to the fast part only at order `|∂σ|`.

## Main definitions

* `TauCeti.Vortex.normalizedVortexKernelConnectionForm`: the connection form `A_c` of the `L²`
  connection of the kernel bundle in the frame of divisor coordinates.

## Main results

* `TauCeti.Vortex.fderiv_normalizedVortexKernelMetric_apply`: the connection is metric.
* `TauCeti.Vortex.normalizedVortexKernelConnectionForm_apply_I_smul`: the connection is complex
  linear.
* `TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply`: kernel
  components of derivatives of kernel fields are covariant derivatives.
* `TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv`:
  the kernel component of `∂_s Ξ + J ∂_t Ξ` on a kernel-valued family is `∇_s γ + i ∇_t γ`.
* `TauCeti.Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le`:
  it differs from `∂_s γ + i ∂_t γ` by at most a window constant times
  `(|∂_s σ| + |∂_t σ|) |γ|`.
* `TauCeti.Vortex.`
  `orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub`:
  for an arbitrary family `u` of `L²` fields with slow coordinates `γ = κ_σ u`, the kernel
  coordinates of `∂_s u + J ∂_t u` are `∇_s γ + i ∇_t γ` minus the derivative of `κ_σ` applied to
  the fast part `u - Π_σ u`.
* `TauCeti.Vortex.exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le_mul_norm_sub`:
  that correction is at most a window constant times `(|∂_s σ| + |∂_t σ|) ‖u - Π_σ u‖`.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
* T. M. Samols, *Vortex scattering*, Comm. Math. Phys. 145 (1992), 149–179 (the `L²` metric on
  the moduli space of vortices).
-/

public section

noncomputable section

open MeasureTheory Module Complex
open scoped RealInnerProductSpace ContDiff

namespace TauCeti.Vortex

local notation "L²ℝ⁴" => Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)

/-- The complex structure `J` of variations as a bounded operator on `ℝ⁴`. -/
local notation "Jℝ⁴" =>
  (variationComplexStructure : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

variable {m : ℕ} (hm : 0 < m)

/-! ### The connection form -/

section ConnectionForm

/-- **The `L²` connection form of the vortex kernel bundle.** In the frame
`F_c : v ↦ [E_c⁻¹ v]` of the kernels of the gauge-fixed operators at the normalized vortices `y_c`
(`TauCeti.Vortex.normalizedVortexKernelFrame`), the `L²` connection, the orthogonal projection of
the derivative onto the kernel, has connection form `A_c(a) v = κ_c ((∂_a F)_c v)`, where `κ_c` is
the orthogonal left inverse of `F_c`, reading the kernel component in divisor coordinates. -/
def normalizedVortexKernelConnectionForm (c : Fin m → ℂ) :
    (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  (ContinuousLinearMap.compL ℝ (Fin m → ℂ) L²ℝ⁴ (Fin m → ℂ)
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse).comp
    (fderiv ℝ (normalizedVortexKernelFrame hm) c)

@[simp]
theorem normalizedVortexKernelConnectionForm_apply (c a v : Fin m → ℂ) :
    normalizedVortexKernelConnectionForm hm c a v =
      (normalizedVortexKernelFrame hm c).orthogonalLeftInverse
        (fderiv ℝ (normalizedVortexKernelFrame hm) c a v) :=
  (rfl)

/-- **The connection form is smooth in the divisor**, in operator norm, collisions of zeros
included. -/
theorem contDiff_normalizedVortexKernelConnectionForm :
    ContDiff ℝ ∞ (normalizedVortexKernelConnectionForm hm) := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ (normalizedVortexKernelFrame hm)) :=
    (contDiff_normalizedVortexKernelFrame hm).fderiv_right (m := ∞) (by simp)
  -- The divisor coordinates are finite-dimensional, so smoothness is checked on each `A_c(a) v`.
  refine contDiff_clm_apply_iff.2 fun a ↦ contDiff_clm_apply_iff.2 fun v ↦ ?_
  simp only [normalizedVortexKernelConnectionForm_apply]
  exact (contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).clm_apply
    ((hF.clm_apply contDiff_const).clm_apply contDiff_const)

/-- **The connection form is uniformly bounded over a compact window of divisors.** For a compact
set `S` of divisor coordinates there is `C ≥ 0` with `|A_c(a) v| ≤ C |a| |v|` for every `c ∈ S`. -/
theorem exists_norm_normalizedVortexKernelConnectionForm_apply_le {S : Set (Fin m → ℂ)}
    (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ c ∈ S, ∀ a v,
      ‖normalizedVortexKernelConnectionForm hm c a v‖ ≤ C * ‖a‖ * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := hS.exists_forall_norm_apply_le_mul_norm
    (contDiff_normalizedVortexKernelConnectionForm hm).continuous.continuousOn
  exact ⟨C, hC, fun c hc a v ↦ ((normalizedVortexKernelConnectionForm hm c a).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h c hc a) (norm_nonneg v))⟩

/-- The derivative of a kernel field `c ↦ F_c v` with fixed divisor coordinates `v`. -/
private theorem hasFDerivAt_normalizedVortexKernelFrame_apply (c v : Fin m → ℂ) :
    HasFDerivAt (fun c' ↦ normalizedVortexKernelFrame hm c' v)
      ((fderiv ℝ (normalizedVortexKernelFrame hm) c).flip v) c := by
  simpa using (hasFDerivAt_id c).normalizedVortexKernelFrame_apply hm (hasFDerivAt_const v c)

/-- The derivative of the kernel frame intertwines the complex structure of variations with
multiplication by `i`, as the frame does. -/
private theorem fderiv_normalizedVortexKernelFrame_apply_I_smul (c a v : Fin m → ℂ) :
    fderiv ℝ (normalizedVortexKernelFrame hm) c a (I • v) =
      (Jℝ⁴).compLpL 2 volume (fderiv ℝ (normalizedVortexKernelFrame hm) c a v) := by
  have h₁ := hasFDerivAt_normalizedVortexKernelFrame_apply hm c (I • v)
  have h₂ := ((Jℝ⁴).compLpL 2 volume).hasFDerivAt.comp c
    (hasFDerivAt_normalizedVortexKernelFrame_apply hm c v)
  simp_rw [Function.comp_def, compLpL_normalizedVortexKernelFrame_apply] at h₂
  exact congr($(h₁.unique h₂) a)

/-- **The connection form is complex linear**: `A_c(a) (i v) = i A_c(a) v`. The `L²` connection
of the kernel bundle preserves its complex structure. -/
theorem normalizedVortexKernelConnectionForm_apply_I_smul (c a v : Fin m → ℂ) :
    normalizedVortexKernelConnectionForm hm c a (I • v) =
      I • normalizedVortexKernelConnectionForm hm c a v := by
  rw [normalizedVortexKernelConnectionForm_apply, fderiv_normalizedVortexKernelFrame_apply_I_smul,
    orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply,
    normalizedVortexKernelConnectionForm_apply]

/-- The derivative of the frame, paired with a kernel field, only sees its kernel component:
`⟪(∂_a F)_c v, F_c w⟫ = ⟪F_c (A_c(a) v), F_c w⟫`. -/
private theorem inner_fderiv_normalizedVortexKernelFrame_apply (c a v w : Fin m → ℂ) :
    ⟪fderiv ℝ (normalizedVortexKernelFrame hm) c a v, normalizedVortexKernelFrame hm c w⟫ =
      ⟪normalizedVortexKernelFrame hm c (normalizedVortexKernelConnectionForm hm c a v),
        normalizedVortexKernelFrame hm c w⟫ := by
  have hw : normalizedVortexKernelFrame hm c w ∈ weakGaugeFixedKernel (normalizedVortex c) := by
    rw [← range_normalizedVortexKernelFrame hm c]
    exact ⟨w, rfl⟩
  rw [normalizedVortexKernelConnectionForm_apply,
    normalizedVortexKernelFrame_orthogonalLeftInverse_apply,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hw]

/-- **The connection is metric.** The derivative of the `L²` metric `g_c` of the kernel bundle in
a direction `a` of the divisor coordinates is
`∂_a g_c(v, w) = g_c(A_c(a) v, w) + g_c(v, A_c(a) w)`. -/
theorem fderiv_normalizedVortexKernelMetric_apply (c a v w : Fin m → ℂ) :
    fderiv ℝ (fun c' ↦ normalizedVortexKernelMetric hm c' v w) c a =
      normalizedVortexKernelMetric hm c (normalizedVortexKernelConnectionForm hm c a v) w +
        normalizedVortexKernelMetric hm c v (normalizedVortexKernelConnectionForm hm c a w) := by
  simp_rw [normalizedVortexKernelMetric_apply]
  rw [((hasFDerivAt_normalizedVortexKernelFrame_apply hm c v).inner ℝ
    (hasFDerivAt_normalizedVortexKernelFrame_apply hm c w)).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.flip_apply]
  rw [inner_fderiv_normalizedVortexKernelFrame_apply,
    real_inner_comm (fderiv ℝ (normalizedVortexKernelFrame hm) c a w),
    inner_fderiv_normalizedVortexKernelFrame_apply,
    real_inner_comm _ (normalizedVortexKernelFrame hm c v),
    add_comm]

end ConnectionForm

/-! ### Covariant derivatives and the Cauchy–Riemann operator -/

section Covariant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The kernel component of the derivative of a kernel field is its covariant derivative.** Let
`σ` be a family of divisor coordinates and `γ` a family of kernel coordinates, differentiable at
`x`. The kernel coordinates at `y_{σ x}` of the derivative in a direction `d` of the kernel fields
`F_{σ y} (γ y)` are `∂_d γ + A_{σ x}(∂_d σ) γ`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply {σ γ : X → Fin m → ℂ}
    {x : X} (hσ : DifferentiableAt ℝ σ x) (hγ : DifferentiableAt ℝ γ x) (d : X) :
    (normalizedVortexKernelFrame hm (σ x)).orthogonalLeftInverse
        (fderiv ℝ (fun y ↦ normalizedVortexKernelFrame hm (σ y) (γ y)) x d) =
      fderiv ℝ γ x d + normalizedVortexKernelConnectionForm hm (σ x) (fderiv ℝ σ x d) (γ x) := by
  rw [(hσ.hasFDerivAt.normalizedVortexKernelFrame_apply hm hγ.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, map_add,
    orthogonalLeftInverse_normalizedVortexKernelFrame_apply,
    normalizedVortexKernelConnectionForm_apply]

/-- **The projection of the derivative of a kernel field onto the kernel.** In the setting of
`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply`, the
`L²`-orthogonal projection onto the weak kernel at `y_{σ x}` of the derivative of `F_{σ y} (γ y)`
in a direction `d` is the kernel field `F_{σ x} (∂_d γ + A_{σ x}(∂_d σ) γ)`. -/
theorem starProjection_weakGaugeFixedKernel_fderiv_normalizedVortexKernelFrame_apply
    {σ γ : X → Fin m → ℂ} {x : X} (hσ : DifferentiableAt ℝ σ x) (hγ : DifferentiableAt ℝ γ x)
    (d : X) :
    (weakGaugeFixedKernel (normalizedVortex (σ x))).starProjection
        (fderiv ℝ (fun y ↦ normalizedVortexKernelFrame hm (σ y) (γ y)) x d) =
      normalizedVortexKernelFrame hm (σ x)
        (fderiv ℝ γ x d +
          normalizedVortexKernelConnectionForm hm (σ x) (fderiv ℝ σ x d) (γ x)) := by
  rw [← normalizedVortexKernelFrame_orthogonalLeftInverse_apply,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply hm hσ hγ]

variable {σ γ : ℂ → Fin m → ℂ} {w : ℂ}

/-- **The kernel component of the paired base coupling on a kernel-valued family.** Let
`σ, γ : ℂ → ℂᵐ` be a family of divisor coordinates and a family of kernel coordinates over the base
`w = s + i t`, real differentiable at `w`, and `Ξ w' = F_{σ w'} (γ w')` the kernel-valued family of
`L²` fields. The kernel coordinates at `y_{σ w}` of `∂_s Ξ + J ∂_t Ξ`, with `J` the complex
structure of variations acting pointwise, are `∇_s γ + i ∇_t γ`, for the covariant derivative
`∇_d γ = ∂_d γ + A_{σ w}(∂_d σ) γ` of the `L²` connection: twice the Cauchy–Riemann operator of
the kernel bundle pulled back by `σ`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv
    (hσ : DifferentiableAt ℝ σ w) (hγ : DifferentiableAt ℝ γ w) :
    (normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
        (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w 1 +
          (Jℝ⁴).compLpL 2 volume
            (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w I)) =
      (fderiv ℝ γ w 1 + normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1) (γ w)) +
        I • (fderiv ℝ γ w I +
          normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I) (γ w)) := by
  rw [map_add, orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply hm,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply hm hσ hγ,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_apply hm hσ hγ]

/-- **The kernel component of the paired base coupling vanishes exactly on solutions of the
Cauchy–Riemann equation of the kernel bundle.** In the setting of
`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv`,
`∂_s Ξ + J ∂_t Ξ` is `L²`-orthogonal to the weak kernel at `y_{σ w}` exactly when
`∇_s γ + i ∇_t γ = 0` at `w`. -/
theorem fderiv_add_compLpL_fderiv_mem_orthogonal_weakGaugeFixedKernel_iff
    (hσ : DifferentiableAt ℝ σ w) (hγ : DifferentiableAt ℝ γ w) :
    fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w 1 +
        (Jℝ⁴).compLpL 2 volume
          (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w I) ∈
        (weakGaugeFixedKernel (normalizedVortex (σ w)))ᗮ ↔
      (fderiv ℝ γ w 1 + normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1) (γ w)) +
        I • (fderiv ℝ γ w I +
          normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I) (γ w)) = 0 := by
  rw [← orthogonalLeftInverse_normalizedVortexKernelFrame_eq_zero_iff hm,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv hm hσ hγ]

/-- **The motion of the divisor perturbs the Cauchy–Riemann operator by a bounded zeroth-order
term.** Over a compact window `S` of divisor coordinates there is `C ≥ 0` such that, in the
setting of
`TauCeti.Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv` with
`σ w ∈ S`, the kernel coordinates of `∂_s Ξ + J ∂_t Ξ` differ from `∂_s γ + i ∂_t γ`, those of the
frozen model, by at most `C (|∂_s σ| + |∂_t σ|) |γ w|`. -/
theorem exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le
    {S : Set (Fin m → ℂ)} (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ (σ γ : ℂ → Fin m → ℂ) (w : ℂ), σ w ∈ S → DifferentiableAt ℝ σ w →
      DifferentiableAt ℝ γ w →
      ‖(normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
          (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w 1 +
            (Jℝ⁴).compLpL 2 volume
              (fderiv ℝ (fun w' ↦ normalizedVortexKernelFrame hm (σ w') (γ w')) w I)) -
          (fderiv ℝ γ w 1 + I • fderiv ℝ γ w I)‖ ≤
        C * (‖fderiv ℝ σ w 1‖ + ‖fderiv ℝ σ w I‖) * ‖γ w‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_normalizedVortexKernelConnectionForm_apply_le hm hS
  refine ⟨C, hC, fun σ γ w hw hσ hγ ↦ ?_⟩
  rw [orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv hm hσ hγ,
    smul_add, show ∀ a b c d : Fin m → ℂ, a + b + (c + d) - (a + c) = b + d from
      fun _ _ _ _ ↦ by abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul, mul_add, add_mul]
  exact add_le_add (h _ hw _ _) (h _ hw _ _)

end Covariant

/-! ### The kernel component of the derivative of an arbitrary family -/

section Arbitrary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The derivative of the kernel coordinates on a kernel field is minus the connection form.**
Differentiating `κ_c (F_c v) = v` in a direction `a` of the divisor coordinates gives
`(∂_a κ)_c (F_c v) = -A_c(a) v`. -/
theorem fderiv_orthogonalLeftInverse_apply_normalizedVortexKernelFrame (c a v : Fin m → ℂ) :
    fderiv ℝ (fun c' ↦ (normalizedVortexKernelFrame hm c').orthogonalLeftInverse) c a
        (normalizedVortexKernelFrame hm c v) =
      -normalizedVortexKernelConnectionForm hm c a v :=
  ((contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).differentiable (by simp)
    c).hasFDerivAt.apply_apply_eq_neg_of_eventually_comp_eq_id
    (((contDiff_normalizedVortexKernelFrame hm).differentiable (by simp) c).hasFDerivAt)
    (.of_forall fun c' ↦ ContinuousLinearMap.orthogonalLeftInverse_comp_self
      (hasLeftInverse_normalizedVortexKernelFrame hm c')) a v

/-- **The kernel component of the derivative of an arbitrary family of `L²` fields.** Let `σ` be a
family of divisor coordinates and `u` a family of `L²` fields, differentiable at `x`, with slow
coordinates `γ y = κ_{σ y} (u y)`. The kernel coordinates at `y_{σ x}` of the derivative of `u` in
a direction `d` are the covariant derivative `∂_d γ + A_{σ x}(∂_d σ) γ` minus the derivative of the
kernel coordinates `κ` in the direction `∂_d σ`, applied to the fast part `u x - Π_{σ x} (u x)`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_eq_add_sub {σ : X → Fin m → ℂ}
    {u : X → L²ℝ⁴} {x : X} (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) (d : X) :
    (normalizedVortexKernelFrame hm (σ x)).orthogonalLeftInverse (fderiv ℝ u x d) =
      fderiv ℝ (fun y ↦ (normalizedVortexKernelFrame hm (σ y)).orthogonalLeftInverse (u y)) x d +
        normalizedVortexKernelConnectionForm hm (σ x) (fderiv ℝ σ x d)
          ((normalizedVortexKernelFrame hm (σ x)).orthogonalLeftInverse (u x)) -
        fderiv ℝ (fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (σ x)
          (fderiv ℝ σ x d)
          (u x - (weakGaugeFixedKernel (normalizedVortex (σ x))).starProjection (u x)) := by
  have hκ := ((contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).differentiable
    (by simp) (σ x)).hasFDerivAt
  have h : HasFDerivAt
      (fun y ↦ (normalizedVortexKernelFrame hm (σ y)).orthogonalLeftInverse (u y)) _ x :=
    (hκ.comp x hσ.hasFDerivAt).clm_apply hu.hasFDerivAt
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  -- The kernel part of `u x` is `F_{σ x} (κ_{σ x} (u x))`, on which `∂κ` is `-A`.
  rw [← normalizedVortexKernelFrame_orthogonalLeftInverse_apply hm, map_sub,
    fderiv_orthogonalLeftInverse_apply_normalizedVortexKernelFrame]
  abel

variable {σ : ℂ → Fin m → ℂ} {u : ℂ → L²ℝ⁴} {w : ℂ}

/-- **The kernel component of the paired base coupling on an arbitrary family.** Let
`σ : ℂ → ℂᵐ` be a family of divisor coordinates and `u` a family of `L²` fields over the base
`w = s + i t`, real differentiable at `w`, with slow coordinates `γ w' = κ_{σ w'} (u w')`. The
kernel coordinates at `y_{σ w}` of `∂_s u + J ∂_t u` are `∇_s γ + i ∇_t γ`, for the covariant
derivative `∇_d γ = ∂_d γ + A_{σ w}(∂_d σ) γ` of the `L²` connection, minus
`(∂_{∂_s σ} κ + i ∂_{∂_t σ} κ)` applied to the fast part `u w - Π_{σ w} (u w)`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub
    (hσ : DifferentiableAt ℝ σ w) (hu : DifferentiableAt ℝ u w) :
    (normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
        (fderiv ℝ u w 1 + (Jℝ⁴).compLpL 2 volume (fderiv ℝ u w I)) =
      (fderiv ℝ (fun w' ↦
            (normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w 1 +
          normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1)
            ((normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) +
        I • (fderiv ℝ (fun w' ↦
              (normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w I +
          normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I)
            ((normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) -
        (fderiv ℝ (fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (σ w)
            (fderiv ℝ σ w 1)
            (u w - (weakGaugeFixedKernel (normalizedVortex (σ w))).starProjection (u w)) +
          I • fderiv ℝ (fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (σ w)
            (fderiv ℝ σ w I)
            (u w - (weakGaugeFixedKernel (normalizedVortex (σ w))).starProjection (u w))) := by
  rw [map_add, orthogonalLeftInverse_normalizedVortexKernelFrame_compLpL_apply hm,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_eq_add_sub hm hσ hu,
    orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_eq_add_sub hm hσ hu, smul_sub]
  abel

/-- **The motion of the divisor couples the slow equation to the fast part at the order of its
velocity.** Over a compact window `S` of divisor coordinates there is `C ≥ 0` such that, in the
setting of `TauCeti.Vortex.`
`orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub` with
`σ w ∈ S`, the kernel coordinates of `∂_s u + J ∂_t u` differ from `∇_s γ + i ∇_t γ` by at most
`C (|∂_s σ| + |∂_t σ|) ‖u w - Π_{σ w} (u w)‖`. -/
theorem exists_norm_orthogonalLeftInverse_fderiv_add_compLpL_fderiv_sub_le_mul_norm_sub
    {S : Set (Fin m → ℂ)} (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : ℂ → Fin m → ℂ) (u : ℂ → L²ℝ⁴) (w : ℂ), σ w ∈ S →
      DifferentiableAt ℝ σ w → DifferentiableAt ℝ u w →
      ‖(normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
          (fderiv ℝ u w 1 + (Jℝ⁴).compLpL 2 volume (fderiv ℝ u w I)) -
          ((fderiv ℝ (fun w' ↦
                (normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w 1 +
              normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w 1)
                ((normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))) +
            I • (fderiv ℝ (fun w' ↦
                (normalizedVortexKernelFrame hm (σ w')).orthogonalLeftInverse (u w')) w I +
              normalizedVortexKernelConnectionForm hm (σ w) (fderiv ℝ σ w I)
                ((normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse (u w))))‖ ≤
        C * (‖fderiv ℝ σ w 1‖ + ‖fderiv ℝ σ w I‖) *
          ‖u w - (weakGaugeFixedKernel (normalizedVortex (σ w))).starProjection (u w)‖ := by
  obtain ⟨C, hC⟩ := hS.exists_norm_fderiv_le (f := fun c ↦
    (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (n := ∞) (by simp) fun c _ ↦
    (contDiff_orthogonalLeftInverse_normalizedVortexKernelFrame hm).contDiffAt
  refine ⟨max C 0, le_max_right _ _, fun σ u w hw hσ hu ↦ ?_⟩
  set D := fderiv ℝ (fun c ↦ (normalizedVortexKernelFrame hm c).orthogonalLeftInverse) (σ w)
  set f := u w - (weakGaugeFixedKernel (normalizedVortex (σ w))).starProjection (u w)
  have hD : ‖D‖ ≤ max C 0 := (hC _ hw).trans (le_max_left _ _)
  have hb (a : Fin m → ℂ) : ‖D a f‖ ≤ max C 0 * ‖a‖ * ‖f‖ :=
    ((D a).le_opNorm f).trans (by gcongr; exact (D.le_opNorm a).trans (by gcongr))
  rw [orthogonalLeftInverse_normalizedVortexKernelFrame_fderiv_add_compLpL_fderiv_eq_add_sub hm hσ
    hu, sub_sub_cancel_left, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul, mul_add, add_mul]
  exact add_le_add (hb _) (hb _)

end Arbitrary

end TauCeti.Vortex
