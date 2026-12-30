/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.BigOperators.Finset.Transpose
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# The point-vortex system

Point vortices in the plane `ℂ`, indexed by a finite type `ι`, with circulations `Γ : ι → ℝ` and at
the positions `z : ι → ℂ`, move according to

`zⱼ' = (i / 2π) ∑_{l ≠ j} Γₗ / conj (zⱼ - zₗ)`,

each vortex being carried by the Biot–Savart velocity `∑ₗ Γₗ K(zⱼ - zₗ)` of the others. The system
lives on the open set of configurations with pairwise distinct positions; `1 / 0 = 0` lets the sum
run over all `l`, the term `l = j` being zero.

The vector field `TauCeti.PointVortex.velocity` is real-analytic on that set. It is equivariant
under the similarities of the plane, up to the time change that a dilation requires, and complex
conjugation reverses it. With `zⱼ = xⱼ + i yⱼ` the system has the Hamiltonian form
`Γⱼ xⱼ' = ∂H/∂yⱼ`, `Γⱼ yⱼ' = -∂H/∂xⱼ` for

`H(z) = -(1 / 2π) ∑_{j < l} Γⱼ Γₗ log |zⱼ - zₗ|`.

Along a solution on an interval `H` and the first moment `∑ⱼ Γⱼ zⱼ` of the vorticity are constant.
The circulations are arbitrary reals, of either sign and possibly zero.

## Main declarations

* `TauCeti.PointVortex.velocity`: the vector field, with the Biot–Savart form
  `TauCeti.PointVortex.velocity_eq_sum_biotSavartKernel`, the quarter-turn form
  `TauCeti.PointVortex.velocity_eq_I_mul_sum_smul`, and the real and imaginary parts
  `TauCeti.PointVortex.re_velocity`, `TauCeti.PointVortex.im_velocity`.
* `TauCeti.PointVortex.analyticOnNhd_velocity`: it is real-analytic on the configurations with
  pairwise distinct positions, which form an open set (`TauCeti.isOpen_setOf_injective`).
* `TauCeti.PointVortex.velocity_affine` and `TauCeti.PointVortex.hasDerivWithinAt_affine`:
  similarities and changes of circulation, for the vector field and for the equation of one vortex
  at one time, with collisions allowed.
* `TauCeti.PointVortex.IsSolutionOn`: solutions on a set of times.
* `TauCeti.PointVortex.IsSolutionOn.affine`, `TauCeti.PointVortex.IsSolutionOn.comp_add_const`,
  `TauCeti.PointVortex.IsSolutionOn.reflect`, `TauCeti.PointVortex.IsSolutionOn.comp_equiv`:
  similarities, changes of the time scale, time translations, reflection and relabelling map
  solutions to solutions.
* `TauCeti.PointVortex.hamiltonian`, with `TauCeti.PointVortex.hamiltonian_eq_sum_sum_Ioi`,
  `TauCeti.PointVortex.fderiv_hamiltonian_single_I` and
  `TauCeti.PointVortex.fderiv_hamiltonian_single_one`: the Hamiltonian form of the system.
* `TauCeti.PointVortex.IsSolutionOn.hamiltonian_eq` and
  `TauCeti.PointVortex.IsSolutionOn.firstMoment_eq`: the conservation laws. The second one does not
  need distinct positions, `TauCeti.PointVortex.firstMoment_eq`.

## References

* C. Marchioro and M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Applied Mathematical Sciences 96, Springer (1994), Chapter 4.
* P. K. Newton, *The N-Vortex Problem: Analytical Techniques*, Applied Mathematical Sciences 145,
  Springer (2001), Chapter 2.
-/

public section

noncomputable section

namespace TauCeti.PointVortex

open Complex Finset Function
open scoped ComplexConjugate Real RealInnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The vector field -/

/-- The velocity `(i / 2π) ∑ₗ Γₗ / conj (zⱼ - zₗ)` of vortex `j` in the field of the others. The
term `l = j` is `0`, because division by `0` gives `0`. -/
def velocity (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) : ℂ :=
  I / (2 * π) * ∑ l, Γ l / conj (z j - z l)

theorem velocity_apply (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    velocity Γ z j = I / (2 * π) * ∑ l, Γ l / conj (z j - z l) :=
  (rfl)

/-- The velocity of vortex `j` as a sum over the other vortices only. -/
theorem velocity_apply_eq_sum_erase [DecidableEq ι] (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    velocity Γ z j = I / (2 * π) * ∑ l ∈ univ.erase j, Γ l / conj (z j - z l) := by
  rw [velocity_apply, sum_erase _ (by simp)]

/-- Each vortex moves with the Biot–Savart velocity `∑ₗ Γₗ K(zⱼ - zₗ)` of the others. -/
theorem velocity_eq_sum_biotSavartKernel (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    velocity Γ z j = ∑ l, Γ l • Complex.orientation.biotSavartKernel (z j - z l) := by
  rw [velocity_apply, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Complex.biotSavartKernel_eq_mul_conj_inv, real_smul, map_inv₀]
  ring

/-- The velocity is the quarter turn of a real-weighted sum of the separations.
The weight of `z j - z l` is `Γ l / (2π ‖z j - z l‖²)`. -/
theorem velocity_eq_I_mul_sum_smul (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    velocity Γ z j = I * ∑ l, ((2 * π)⁻¹ * (Γ l / ‖z j - z l‖ ^ 2) : ℝ) • (z j - z l) := by
  rw [velocity_eq_sum_biotSavartKernel, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Orientation.biotSavartKernel_apply, Complex.rightAngleRotation, smul_smul, mul_smul_comm]
  congr 1
  rw [mul_inv]
  ring

/-- The horizontal velocity `-(1 / 2π) ∑ₗ Γₗ (yⱼ - yₗ) / |zⱼ - zₗ|²` of vortex `j`. -/
theorem re_velocity (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    (velocity Γ z j).re =
      -((2 * π)⁻¹ * ∑ l, Γ l * ((z j).im - (z l).im) / ‖z j - z l‖ ^ 2) := by
  rw [velocity_eq_I_mul_sum_smul, I_mul_re, im_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  rw [smul_im, sub_im, smul_eq_mul]
  ring

/-- The vertical velocity `(1 / 2π) ∑ₗ Γₗ (xⱼ - xₗ) / |zⱼ - zₗ|²` of vortex `j`. -/
theorem im_velocity (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    (velocity Γ z j).im =
      (2 * π)⁻¹ * ∑ l, Γ l * ((z j).re - (z l).re) / ‖z j - z l‖ ^ 2 := by
  rw [velocity_eq_I_mul_sum_smul, I_mul_im, re_sum, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [smul_re, sub_re, smul_eq_mul]
  ring

/-! ### Regularity -/

/-- The separation `zⱼ - zₗ` of two vortices, as a continuous linear map of the configuration. -/
private def separation (j l : ι) : (ι → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j - ContinuousLinearMap.proj l

omit [Fintype ι] in
private theorem separation_apply (j l : ι) (z : ι → ℂ) : separation j l z = z j - z l :=
  rfl

/-- **Analyticity of the point-vortex system.** The vector field is real-analytic on the open set
of configurations with pairwise distinct positions. -/
theorem analyticOnNhd_velocity (Γ : ι → ℝ) :
    AnalyticOnNhd ℝ (velocity Γ) {z : ι → ℂ | Injective z} := by
  intro z hz
  refine AnalyticAt.pi fun j ↦ ?_
  simp only [velocity_apply]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ ↦ ?_)
  rcases eq_or_ne j l with rfl | hjl
  · simpa using analyticAt_const
  have hc : AnalyticAt ℝ (fun w : ι → ℂ ↦ conj (w j - w l)) z :=
    ((conjCLE.toContinuousLinearMap.comp (separation j l)).analyticAt z).congr
      (.of_forall fun w ↦ by simp [separation_apply])
  exact analyticAt_const.div hc ((map_ne_zero _).2 (sub_ne_zero.2 (hz.ne hjl)))

/-! ### Symmetries of the vector field -/

/-- The velocities are those of the same vortices seen from any other origin. -/
@[simp]
theorem velocity_add_const (Γ : ι → ℝ) (z : ι → ℂ) (b : ℂ) :
    velocity Γ (fun j ↦ z j + b) = velocity Γ z := by
  ext j
  simp [velocity_apply]

/-- Multiplying the positions by `a` multiplies the velocities by `1 / conj a`, which for `a ≠ 0` is
`a / |a|²`. -/
theorem velocity_const_mul (Γ : ι → ℝ) (z : ι → ℂ) (a : ℂ) :
    velocity Γ (fun j ↦ a * z j) = fun j ↦ (conj a)⁻¹ * velocity Γ z j := by
  ext j
  simp only [velocity_apply, ← mul_sub, map_mul, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [div_eq_mul_inv, div_eq_mul_inv (Γ l : ℂ), mul_inv]
  ring

/-- Multiplying all circulations by `c` multiplies the velocities by `c`. -/
theorem velocity_smul_left (c : ℝ) (Γ : ι → ℝ) (z : ι → ℂ) :
    velocity (c • Γ) z = c • velocity Γ z := by
  ext j
  simp only [velocity_eq_sum_biotSavartKernel, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]

/-- Reversing all circulations reverses the velocities. -/
@[simp]
theorem velocity_neg_left (Γ : ι → ℝ) (z : ι → ℂ) : velocity (-Γ) z = -velocity Γ z := by
  simpa using velocity_smul_left (-1) Γ z

/-- Under a similarity `z ↦ a z + b` and a rescaling of the circulations by `c`, the velocity
rotates with the configuration and scales inversely with distance. The identity includes the
constant map `a = 0` and configurations with collisions. -/
theorem velocity_affine (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) (a b : ℂ) (c : ℝ) :
    velocity (c • Γ) (fun k ↦ a * z k + b) j = a * ((c / ‖a‖ ^ 2) • velocity Γ z j) := by
  rw [velocity_smul_left, Pi.smul_apply, velocity_add_const Γ (fun k ↦ a * z k), velocity_const_mul,
    Complex.inv_def (conj a), conj_conj, normSq_conj, normSq_eq_norm_sq, real_smul, real_smul,
    div_eq_mul_inv]
  push_cast
  ring

/-- Reflecting the configuration in the real axis reflects and reverses the velocities: a reflection
changes the sense of rotation. -/
theorem velocity_conj (Γ : ι → ℝ) (z : ι → ℂ) :
    velocity Γ (fun j ↦ conj (z j)) = fun j ↦ -conj (velocity Γ z j) := by
  ext j
  simp only [velocity_apply, map_mul, map_div₀, map_sum, conj_I, map_ofNat, conj_ofReal, map_sub,
    conj_conj]
  ring

/-- Relabelling the vortices relabels their velocities. -/
theorem velocity_comp_equiv (Γ : ι → ℝ) (z : ι → ℂ) (σ : κ ≃ ι) :
    velocity (Γ ∘ σ) (z ∘ σ) = velocity Γ z ∘ σ := by
  ext j
  simp only [velocity_apply, comp_apply]
  rw [σ.sum_comp fun l ↦ (Γ l : ℂ) / conj (z (σ j) - z l)]

/-! ### Solutions -/

/-- Similarities and changes of circulation transport the equation of a single vortex at a single
time. Neither `a ≠ 0` nor distinct positions are needed. Taking `c = 1` gives translations,
rotations and parabolic scaling; taking `a = 1` and `c = -1` gives time reversal. -/
theorem hasDerivWithinAt_affine {Γ : ι → ℝ} {z : ℝ → ι → ℂ} {s : Set ℝ} (a b : ℂ) (c t : ℝ) (j : ι)
    (hz : HasDerivWithinAt (fun r ↦ z r j) (velocity Γ (z (c / ‖a‖ ^ 2 * t)) j)
      s (c / ‖a‖ ^ 2 * t)) :
    HasDerivWithinAt (fun r ↦ a * z (c / ‖a‖ ^ 2 * r) j + b)
      (velocity (c • Γ) (fun k ↦ a * z (c / ‖a‖ ^ 2 * t) k + b) j)
      ((c / ‖a‖ ^ 2 * ·) ⁻¹' s) t := by
  rw [velocity_affine]
  have ht := hasDerivAt_const_mul (x := t) (c / ‖a‖ ^ 2)
  exact ((hz.scomp t ht.hasDerivWithinAt (Set.mapsTo_preimage _ _)).const_mul a).add_const b

/-- `z` is a solution of the point-vortex system with circulations `Γ` on the set of times `s`: at
every `t ∈ s` the positions `z t` are pairwise distinct (no collision), and `z` has derivative
`velocity Γ (z t)` within `s`. Values outside `s` play no role. -/
structure IsSolutionOn (Γ : ι → ℝ) (z : ℝ → ι → ℂ) (s : Set ℝ) : Prop where
  /-- No two vortices are at the same point at any time of `s`. -/
  injective : ∀ t ∈ s, Injective (z t)
  /-- The vortices move with the velocities they induce on one another. -/
  hasDerivWithinAt : ∀ t ∈ s, HasDerivWithinAt z (velocity Γ (z t)) s t

namespace IsSolutionOn

variable {Γ : ι → ℝ} {z w : ℝ → ι → ℂ} {s s' : Set ℝ}

/-- A solution on `s` is a solution on every subset of `s`. -/
theorem mono (h : IsSolutionOn Γ z s) (hs : s' ⊆ s) : IsSolutionOn Γ z s' where
  injective t ht := h.injective t (hs ht)
  hasDerivWithinAt t ht := (h.hasDerivWithinAt t (hs ht)).mono hs

/-- A curve which agrees with a solution on `s` is a solution on `s`. -/
theorem congr (h : IsSolutionOn Γ z s) (hw : Set.EqOn w z s) : IsSolutionOn Γ w s where
  injective t ht := by
    rw [hw ht]
    exact h.injective t ht
  hasDerivWithinAt t ht := by
    rw [hw ht]
    exact (h.hasDerivWithinAt t ht).congr hw (hw ht)

/-- **Time translation.** The system is autonomous: if `z` is a solution on `s`, then
`t ↦ z (t + τ)` is a solution at the times `t` with `t + τ ∈ s`. -/
theorem comp_add_const (h : IsSolutionOn Γ z s) (τ : ℝ) :
    IsSolutionOn Γ (fun t ↦ z (t + τ)) ((· + τ) ⁻¹' s) where
  injective t ht := h.injective _ ht
  hasDerivWithinAt t ht := by
    simpa [Function.comp_def] using (h.hasDerivWithinAt (t + τ) ht).scomp t
      ((hasDerivAt_id t).add_const τ).hasDerivWithinAt (Set.mapsTo_preimage _ _)

/-- **Similarities and changes of the time scale.** If `z` solves the system with circulations `Γ`
on `s`, then for `a ≠ 0` the curve `t ↦ a z(c t) + b` solves the system with circulations
`c |a|² Γ` at the times `t` with `c t ∈ s`. For `c = 1 / |a|²` the circulations are unchanged. -/
theorem affine (h : IsSolutionOn Γ z s) {a : ℂ} (ha : a ≠ 0) (b : ℂ) (c : ℝ) :
    IsSolutionOn ((c * ‖a‖ ^ 2) • Γ) (fun t j ↦ a * z (c * t) j + b) ((c * ·) ⁻¹' s) where
  injective t ht i j hij := h.injective _ ht (mul_left_cancel₀ ha (add_right_cancel hij))
  hasDerivWithinAt t ht := by
    refine hasDerivWithinAt_pi.2 fun j ↦ ?_
    have hc : c * ‖a‖ ^ 2 / ‖a‖ ^ 2 = c :=
      mul_div_cancel_right₀ c (pow_ne_zero 2 (norm_ne_zero_iff.2 ha))
    have hz := hasDerivWithinAt_affine (Γ := Γ) (z := z) (s := s) a b (c * ‖a‖ ^ 2) t j
    simp only [hc] at hz
    exact hz (hasDerivWithinAt_pi.1 (h.hasDerivWithinAt (c * t) ht) j)

/-- **Reflection.** The mirror image of a solution in the real axis is a solution with the opposite
circulations. -/
theorem reflect (h : IsSolutionOn Γ z s) : IsSolutionOn (-Γ) (fun t j ↦ conj (z t j)) s where
  injective t ht := (starRingEnd ℂ).injective.comp (h.injective t ht)
  hasDerivWithinAt t ht := by
    refine hasDerivWithinAt_pi.2 fun j ↦ ?_
    rw [velocity_neg_left, velocity_conj, Pi.neg_apply, neg_neg]
    simpa only [star_def] using (hasDerivWithinAt_pi.1 (h.hasDerivWithinAt t ht) j).star

/-- **Relabelling.** Relabelling the vortices of a solution, together with their circulations, gives
a solution. -/
theorem comp_equiv (h : IsSolutionOn Γ z s) (σ : κ ≃ ι) :
    IsSolutionOn (Γ ∘ σ) (fun t ↦ z t ∘ σ) s where
  injective t ht := (h.injective t ht).comp σ.injective
  hasDerivWithinAt t ht := by
    rw [velocity_comp_equiv]
    exact hasDerivWithinAt_pi.2 fun j ↦ hasDerivWithinAt_pi.1 (h.hasDerivWithinAt t ht) (σ j)

end IsSolutionOn

/-! ### The Hamiltonian -/

/-- The Hamiltonian `H(z) = -(1 / 4π) ∑ⱼ ∑ₗ Γⱼ Γₗ log |zⱼ - zₗ|` of the point-vortex system, half a
sum over all ordered pairs; the diagonal terms vanish because `log 0 = 0`. For linearly ordered
vortices it is the sum over the pairs `j < l` of
`TauCeti.PointVortex.hamiltonian_eq_sum_sum_Ioi`. -/
def hamiltonian (Γ : ι → ℝ) (z : ι → ℂ) : ℝ :=
  -((4 * π)⁻¹ * ∑ j, ∑ l, Γ j * Γ l * Real.log ‖z j - z l‖)

theorem hamiltonian_def (Γ : ι → ℝ) (z : ι → ℂ) :
    hamiltonian Γ z = -((4 * π)⁻¹ * ∑ j, ∑ l, Γ j * Γ l * Real.log ‖z j - z l‖) :=
  (rfl)

/-- The Hamiltonian as the sum `-(1 / 2π) ∑_{j < l} Γⱼ Γₗ log |zⱼ - zₗ|` over unordered pairs. -/
theorem hamiltonian_eq_sum_sum_Ioi [LinearOrder ι] [LocallyFiniteOrderTop ι] (Γ : ι → ℝ)
    (z : ι → ℂ) :
    hamiltonian Γ z =
      -((2 * π)⁻¹ * ∑ j, ∑ l ∈ Ioi j, Γ j * Γ l * Real.log ‖z j - z l‖) := by
  let _ : LocallyFiniteOrderBot ι :=
    LocallyFiniteOrderBot.ofIic ι (fun i ↦ univ.filter (· ≤ i)) fun _ _ ↦ by simp
  have h : ∑ j, ∑ l, Γ j * Γ l * Real.log ‖z j - z l‖ =
      2 • ∑ j, ∑ l ∈ Ioi j, Γ j * Γ l * Real.log ‖z j - z l‖ := by
    rw [← sum_sum_erase_univ_eq_two_nsmul_sum_sum_Ioi _ fun i j ↦ by
      rw [norm_sub_rev, mul_comm (Γ i)]]
    exact sum_congr rfl fun j _ ↦ (sum_erase _ (by simp)).symm
  rw [hamiltonian_def, h, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- The sum over ordered pairs that differentiating the Hamiltonian produces, folded onto the
velocities. -/
private theorem sum_sum_inner_eq (Γ : ι → ℝ) (z v : ι → ℂ) :
    -((4 * π)⁻¹ * ∑ j, ∑ l, Γ j * Γ l * ((‖z j - z l‖ ^ 2)⁻¹ * ⟪z j - z l, v j - v l⟫)) =
      ∑ j, Γ j * ((velocity Γ z j).re * (v j).im - (velocity Γ z j).im * (v j).re) := by
  have hanti : ∑ j, ∑ l, Γ j * Γ l * ((‖z j - z l‖ ^ 2)⁻¹ * ⟪z j - z l, v l⟫) =
      -∑ j, ∑ l, Γ j * Γ l * ((‖z j - z l‖ ^ 2)⁻¹ * ⟪z j - z l, v j⟫) := by
    refine eq_neg_of_add_eq_zero_left (sum_sum_add_sum_sum_eq_zero univ univ
      (fun l j ↦ Γ j * Γ l * ((‖z j - z l‖ ^ 2)⁻¹ * ⟪z j - z l, v l⟫))
      (fun j l ↦ Γ j * Γ l * ((‖z j - z l‖ ^ 2)⁻¹ * ⟪z j - z l, v j⟫)) fun j _ l _ ↦ ?_)
    rw [norm_sub_rev, ← neg_sub (z j) (z l), inner_neg_left]
    ring
  have hvel (j : ι) : Γ j * ((velocity Γ z j).re * (v j).im - (velocity Γ z j).im * (v j).re) =
      -((2 * π)⁻¹ * ∑ l, Γ j * Γ l * ((‖z j - z l‖ ^ 2)⁻¹ * ⟪z j - z l, v j⟫)) := by
    simp only [re_velocity, im_velocity, mul_sum, sum_mul, ← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Complex.inner, mul_re, conj_re, conj_im, sub_re, sub_im]
    ring
  simp only [inner_sub_right, mul_sub, sum_sub_distrib, hanti, hvel, sum_neg_distrib, ← mul_sum]
  ring

/-- The derivative of the Hamiltonian at a configuration without collisions, in the direction `v`:
`dH(v) = ∑ⱼ Γⱼ (xⱼ' Im vⱼ - yⱼ' Re vⱼ)`, where `xⱼ' + i yⱼ'` is the velocity of vortex `j`. -/
theorem hasFDerivAt_hamiltonian (Γ : ι → ℝ) {z : ι → ℂ} (hz : Injective z) :
    HasFDerivAt (hamiltonian Γ)
      (∑ j, Γ j • ((velocity Γ z j).re • imCLM - (velocity Γ z j).im • reCLM).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j)) z := by
  have hterm (j l : ι) : HasFDerivAt (fun w : ι → ℂ ↦ Real.log ‖w j - w l‖)
      (((‖z j - z l‖ ^ 2)⁻¹ • innerSL ℝ (z j - z l)).comp (separation j l)) z := by
    rcases eq_or_ne j l with rfl | hjl
    · simpa using hasFDerivAt_const (0 : ℝ) z
    exact (hasFDerivAt_log_norm_of_ne (sub_ne_zero.2 (hz.ne hjl))).comp z
      (separation j l).hasFDerivAt
  have hsum := ((HasFDerivAt.fun_sum fun j (_ : j ∈ univ) ↦ HasFDerivAt.fun_sum
    fun l (_ : l ∈ univ) ↦ (hterm j l).const_mul (Γ j * Γ l)).const_mul (4 * π)⁻¹).neg
  rw [funext (hamiltonian_def Γ)]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [neg_apply, smul_apply, _root_.sum_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
    separation_apply, imCLM_apply, reCLM_apply, smul_eq_mul]
  exact sum_sum_inner_eq Γ z v

/-- **Hamilton's equation** `Γⱼ xⱼ' = ∂H/∂yⱼ`. -/
theorem fderiv_hamiltonian_single_I [DecidableEq ι] (Γ : ι → ℝ) {z : ι → ℂ} (hz : Injective z)
    (j : ι) : fderiv ℝ (hamiltonian Γ) z (Pi.single j I) = Γ j * (velocity Γ z j).re := by
  rw [(hasFDerivAt_hamiltonian Γ hz).fderiv]
  simp [Pi.single_apply, apply_ite]

/-- **Hamilton's equation** `Γⱼ yⱼ' = -∂H/∂xⱼ`. -/
theorem fderiv_hamiltonian_single_one [DecidableEq ι] (Γ : ι → ℝ) {z : ι → ℂ} (hz : Injective z)
    (j : ι) : fderiv ℝ (hamiltonian Γ) z (Pi.single j 1) = -(Γ j * (velocity Γ z j).im) := by
  rw [(hasFDerivAt_hamiltonian Γ hz).fderiv]
  simp [Pi.single_apply, apply_ite]

/-! ### Conservation laws -/

/-- The first moment `∑ⱼ Γⱼ zⱼ` of the vorticity. When the total circulation `∑ⱼ Γⱼ` is nonzero,
dividing by it gives the centre of vorticity. -/
def firstMoment (Γ : ι → ℝ) (z : ι → ℂ) : ℂ :=
  ∑ j, Γ j * z j

theorem firstMoment_def (Γ : ι → ℝ) (z : ι → ℂ) : firstMoment Γ z = ∑ j, Γ j * z j :=
  (rfl)

/-- The velocities have zero first moment, `∑ⱼ Γⱼ velocity Γ z j = 0`. This is why the first moment
is conserved, `TauCeti.PointVortex.IsSolutionOn.firstMoment_eq`. -/
@[simp]
theorem firstMoment_velocity (Γ : ι → ℝ) (z : ι → ℂ) : firstMoment Γ (velocity Γ z) = 0 := by
  have h : ∑ j, ∑ l, (Γ j : ℂ) * (Γ l / conj (z j - z l)) = 0 := by
    -- The summand is antisymmetric in `(j, l)`.
    refine sum_sum_eq_zero_of_diag univ (fun j _ ↦ by simp) fun j _ l _ _ ↦ ?_
    rw [← neg_sub (z j) (z l), map_neg, div_neg]
    ring
  calc firstMoment Γ (velocity Γ z)
      = I / (2 * π) * ∑ j, ∑ l, (Γ j : ℂ) * (Γ l / conj (z j - z l)) := by
        simp only [firstMoment_def, velocity_apply, mul_sum]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by ring
    _ = 0 := by rw [h, mul_zero]

/-- The first moment `∑ⱼ Γⱼ zⱼ` is constant along a curve that satisfies the point-vortex equations
on an interval, including at its endpoints. The positions need not be distinct. -/
theorem firstMoment_eq (Γ : ι → ℝ) {z : ℝ → ι → ℂ} {s : Set ℝ} (hs : s.OrdConnected)
    (hz : ∀ t ∈ s, HasDerivWithinAt z (velocity Γ (z t)) s t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : firstMoment Γ (z t) = firstMoment Γ (z t₀) := by
  refine hs.isPreconnected.eq_of_hasDerivWithinAt_zero (f := fun τ ↦ firstMoment Γ (z τ))
    (fun τ hτ ↦ ?_) ht ht₀
  rw [← firstMoment_velocity Γ (z τ)]
  simp only [firstMoment_def]
  exact HasDerivWithinAt.fun_sum fun j _ ↦ (hasDerivWithinAt_pi.1 (hz τ hτ) j).const_mul _

namespace IsSolutionOn

variable {Γ : ι → ℝ} {z : ℝ → ι → ℂ} {s : Set ℝ} {t₀ t : ℝ}

/-- **Conservation of energy.** The Hamiltonian is constant along a solution on an interval. -/
theorem hamiltonian_eq (h : IsSolutionOn Γ z s) (hs : s.OrdConnected) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : hamiltonian Γ (z t) = hamiltonian Γ (z t₀) := by
  refine hs.isPreconnected.eq_of_hasDerivWithinAt_zero (f := fun τ ↦ hamiltonian Γ (z τ))
    (fun τ hτ ↦ ?_) ht ht₀
  have hd := (hasFDerivAt_hamiltonian Γ (h.injective τ hτ)).comp_hasDerivWithinAt τ
    (h.hasDerivWithinAt τ hτ)
  refine hd.congr_deriv ?_
  -- In each summand of `dH(velocity)` the products of the two components cancel.
  simp only [_root_.sum_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, imCLM_apply, reCLM_apply,
    smul_eq_mul]
  exact sum_eq_zero fun j _ ↦ by ring

/-- **Conservation of the first moment.** The first moment `∑ⱼ Γⱼ zⱼ`, hence the centre of vorticity
when the total circulation is nonzero, is constant along a solution on an interval. -/
theorem firstMoment_eq (h : IsSolutionOn Γ z s) (hs : s.OrdConnected) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : firstMoment Γ (z t) = firstMoment Γ (z t₀) :=
  PointVortex.firstMoment_eq Γ hs h.hasDerivWithinAt ht₀ ht

end IsSolutionOn

end TauCeti.PointVortex
