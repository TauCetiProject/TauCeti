/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.ODE.TrajectoryOperator.HalfLine
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.InnerProductSpace.PointSpectrum.Kernel
import TauCeti.LinearAlgebra.Eigenspace.Isolated
import TauCeti.MeasureTheory.Integral.Asymptotics

/-!
# Decay rates of the solutions of a linear equation with a limit

Let `A` be a continuous family of operators on a finite-dimensional real inner product space `E`,
with a limit `A⁺` at `+∞`. This file compares two conditions on a solution of `v' + A v = 0` at
`+∞`, boundedness and square integrability, and finds the rates at which bounded solutions decay.
Solutions are written `Φ x` for the propagator `Φ` of the equation and the initial
value `x`, and `TauCeti.squareIntegrableSolutionsOn A (Ioi 0)` is the space of initial values of the
solutions square integrable on `(0, ∞)`.

* **Hyperbolic limit.** Let `A⁺` have a Lyapunov form (`ContinuousLinearMap.HasLyapunovForm`), as an
  invertible symmetric operator does. Every bounded solution is `O(exp (-δ s))`, with the same
  `δ > 0` for all solutions (`TauCeti.exists_pos_forall_isBigO_exp_of_isBigO_one_atTop`). So the
  square-integrable solutions are the bounded ones
  (`TauCeti.mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one`).
  The same holds at `-∞`.
* **Symmetric limit with a one-dimensional kernel.** A solution of the limiting equation in the
  direction of the kernel is constant, and whether the corresponding solutions of `v' + A v = 0`
  decay depends on `A` and not only on `A⁺`. Suppose that one solution `v₀` is square integrable
  without decaying exponentially, as the velocity of a gradient trajectory does at a fold point,
  where it is of order `s⁻²`. Then every bounded solution is a multiple of `v₀` up to
  an exponentially decaying one (`TauCeti.exists_pos_forall_exists_isBigO_exp_sub_smul`), the
  square-integrable solutions are again the bounded ones
  (`TauCeti.mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_not_isBigO_exp`), and they form a
  space of dimension `n⁺(A⁺) + 1`, where `n⁺` counts positive eigenvalues with multiplicity
  (`TauCeti.finrank_squareIntegrableSolutionsOn_Ioi_of_not_isBigO_exp`).

## Proofs

If `v` solves `v' + A v = 0`, then `exp (δ s) v` solves the equation of the shifted family `A - δ`.
So square integrability for `A - δ` is square integrability against the weight `exp (δ s)`
(`TauCeti.mem_squareIntegrableSolutionsOn_sub_smul_id_iff`), and since a square-integrable solution
tends to zero (`TauCeti.tendsto_dysonSeriesLeft_of_mem_squareIntegrableSolutionsOn`), it gives the
rate `O(exp (-δ s))`. When `δ` is not an eigenvalue of `A⁺`, the limit `A⁺ - δ` of the shifted
family is invertible, and the number of these solutions is the number of eigenvalues of `A⁺` above
`δ` (`TauCeti.finrank_squareIntegrableSolutionsOn_sub_smul_id_Ioi`). For small `ε > 0`, the
solutions decaying like `exp (-ε s)` thus have dimension `n⁺(A⁺)`, and those growing slower than
`exp (ε s)`, among them all bounded solutions, have dimension `n⁺(A⁺) + dim ker A⁺`. For a
one-dimensional kernel `v₀` spans a complement of the first in the second. For a limit with a
Lyapunov form `S`, not necessarily symmetric, `S` is also a Lyapunov form of the limits `A⁺ ∓ ε` of
both shifted families, so the two spaces have the same dimension `dim E - n⁻(S)` and agree.

## Main results

* `TauCeti.exists_pos_forall_isBigO_exp_of_isBigO_one_atTop`,
  `TauCeti.exists_pos_forall_isBigO_exp_of_isBigO_one_atBot`: exponential decay of bounded solutions
  at a limit with a Lyapunov form.
* `TauCeti.mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one`,
  `TauCeti.mem_squareIntegrableSolutionsOn_Iio_iff_isBigO_one`: square-integrable solutions are the
  bounded ones at a limit with a Lyapunov form.
* `TauCeti.isBigO_deriv_dysonSeriesLeft_neg`,
  `TauCeti.exists_pos_forall_isBigO_exp_of_mem_squareIntegrableSolutionsOn_Iio`: where the
  coefficient is bounded, the derivative of a solution decays like the solution, so at a limit with
  a Lyapunov form at `-∞` square-integrable solutions decay exponentially with their derivatives.
* `TauCeti.finrank_squareIntegrableSolutionsOn_Ioi_of_not_isBigO_exp`,
  `TauCeti.exists_pos_forall_exists_isBigO_exp_sub_smul`,
  `TauCeti.mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_not_isBigO_exp`: the dimension, the
  decay and the characterization of the square-integrable solutions at a limit with a kernel of
  dimension at most one.
* `TauCeti.mem_squareIntegrableSolutionsOn_Ioi_and_not_isBigO_exp_of_isTheta`,
  `TauCeti.isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Ioi_of_isTheta`: at a fold point, a
  solution `v` of order `τ⁻²` is square integrable without decaying exponentially, and every
  square-integrable solution is `O(τ⁻²)` with derivative `O(τ⁻³)`, like `v`.
* `TauCeti.mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_isTheta`,
  `TauCeti.finrank_squareIntegrableSolutionsOn_Ioi_of_isTheta`: at a fold point the
  square-integrable solutions are the bounded ones, and form a space of dimension `n⁺(A⁺) + 1`. At a
  fold point at `-∞` their space has dimension `n⁻(A⁻) + 1`
  (`TauCeti.finrank_squareIntegrableSolutionsOn_Iio_of_isTheta`).

## References

* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Mathematics **629**, Springer,
  1978 (exponential dichotomies and shifts of a linear equation).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti

section Shift

/-- A shift of a continuous family of operators by a multiple of the identity is continuous. -/
private theorem continuous_sub_smul_id {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → F →L[ℝ] F} (hA : Continuous A) (δ : ℝ) :
    Continuous fun τ ↦ A τ - δ • ContinuousLinearMap.id ℝ F :=
  hA.sub continuous_const

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {A : ℝ → F →L[ℝ] F} {s : Set ℝ} {x : F}

/-- The propagator of `v' + (A - δ) v = 0` is `exp (δ τ)` times that of `v' + A v = 0`. -/
theorem dysonSeriesLeft_neg_sub_smul_id_apply (hA : Continuous A) (δ τ : ℝ) (x : F) :
    dysonSeriesLeft (-fun τ ↦ A τ - δ • ContinuousLinearMap.id ℝ F) τ x =
      Real.exp (δ * τ) • dysonSeriesLeft (-A) τ x := by
  have hd (τ : ℝ) : HasDerivAt (fun τ ↦ Real.exp (δ * τ) • dysonSeriesLeft (-A) τ x)
      ((-fun τ ↦ A τ - δ • ContinuousLinearMap.id ℝ F) τ
        (Real.exp (δ * τ) • dysonSeriesLeft (-A) τ x)) τ :=
    hasDerivAt_exp_smul_sub_smul_id (w := fun τ ↦ δ * τ)
      (by simpa using (hasDerivAt_id τ).const_mul δ)
      (by simpa using hasDerivAt_dysonSeriesLeft_apply hA.neg x τ)
  have h := eq_dysonSeriesLeft_apply (continuous_sub_smul_id hA δ).neg hd τ
  rw [h]
  simp

/-- The solutions of `v' + (A - δ) v = 0` square integrable on `s` are the solutions of
`v' + A v = 0` for which `exp (δ τ) v` is square integrable on `s`. -/
theorem mem_squareIntegrableSolutionsOn_sub_smul_id_iff (hA : Continuous A) (δ : ℝ) :
    x ∈ squareIntegrableSolutionsOn (fun τ ↦ A τ - δ • ContinuousLinearMap.id ℝ F) s ↔
      MemLp (fun τ ↦ Real.exp (δ * τ) • dysonSeriesLeft (-A) τ x) 2 (volume.restrict s) := by
  rw [mem_squareIntegrableSolutionsOn_iff_dysonSeriesLeft (continuous_sub_smul_id hA δ)]
  simp only [dysonSeriesLeft_neg_sub_smul_id_apply hA]

/-- A solution of `v' + A v = 0` that is `O(exp (-δ τ))` at `+∞` is square integrable on `(0, ∞)`
against every weight `exp (δ' τ)` with `δ' < δ`. -/
theorem mem_squareIntegrableSolutionsOn_sub_smul_id_of_isBigO (hA : Continuous A) {δ δ' : ℝ}
    (hδ : δ' < δ)
    (hx : (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] fun τ ↦ Real.exp (-δ * τ)) :
    x ∈ squareIntegrableSolutionsOn (fun τ ↦ A τ - δ' • ContinuousLinearMap.id ℝ F) (Ioi 0) := by
  rw [mem_squareIntegrableSolutionsOn_sub_smul_id_iff hA]
  have hc : Continuous fun τ ↦ Real.exp (δ' * τ) • dysonSeriesLeft (-A) τ x :=
    (by fun_prop : Continuous fun τ ↦ Real.exp (δ' * τ)).smul
      ((continuous_dysonSeriesLeft hA.neg).clm_apply continuous_const)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine integrable_of_isBigO_exp_neg (b := 2 * (δ - δ')) (by linarith)
    (hc.norm.pow 2).continuousOn ?_
  have h := (((isBigO_refl (fun τ ↦ Real.exp (δ' * τ)) atTop).smul hx).norm_left).pow 2
  refine h.congr_right fun τ ↦ ?_
  rw [smul_eq_mul, ← Real.exp_add, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Square integrability on `(0, ∞)` against `exp (δ τ)` is a stronger condition for larger
`δ`. -/
theorem squareIntegrableSolutionsOn_sub_smul_id_Ioi_antitone (hA : Continuous A) :
    Antitone fun δ : ℝ ↦
      squareIntegrableSolutionsOn (fun τ ↦ A τ - δ • ContinuousLinearMap.id ℝ F) (Ioi 0) := by
  intro δ δ' hδ x hx
  rw [mem_squareIntegrableSolutionsOn_sub_smul_id_iff hA] at hx ⊢
  refine hx.of_le ((by fun_prop : Continuous fun τ ↦ Real.exp (δ * τ)).smul
    ((continuous_dysonSeriesLeft hA.neg).clm_apply continuous_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun τ (hτ : 0 < τ) ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr

/-- **The derivative of a solution decays like the solution.** Along a filter where the coefficient
`A` is bounded, a solution of `v' + A v = 0` that is `O(g)` has derivative `O(g)`. -/
theorem isBigO_deriv_dysonSeriesLeft_neg {G : Type*} [Norm G] {l : Filter ℝ} (hA : Continuous A)
    (hbdd : A =O[l] fun _ ↦ (1 : ℝ)) {g : ℝ → G}
    (hx : (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[l] g) :
    deriv (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[l] g := by
  obtain ⟨K, hK⟩ := hbdd.bound
  refine (deriv_isBigO_of_apply_eq_neg_deriv (K := K) (hK.mono fun τ hτ ↦ by simpa using hτ)
    (.of_forall fun τ ↦ ?_)).trans hx
  simp [(hasDerivAt_dysonSeriesLeft_apply hA.neg x τ).deriv]

/-- **A solution of order `τ⁻²`.** Let `v` be differentiable with `v' + A v = 0` and
`‖v‖ = Θ(τ⁻²)` at `+∞`, as the velocity of a gradient trajectory at a fold point. Then `v` is the
solution with initial value `v 0`, which is square integrable on `(0, ∞)` but does not decay
exponentially. -/
theorem mem_squareIntegrableSolutionsOn_Ioi_and_not_isBigO_exp_of_isTheta (hA : Continuous A)
    {v : ℝ → F} (hv : Differentiable ℝ v) (hAv : ∀ τ, A τ (v τ) = -deriv v τ)
    (hfold : (fun τ ↦ ‖v τ‖) =Θ[atTop] fun τ : ℝ ↦ (τ ^ 2)⁻¹) :
    (∀ τ, v τ = dysonSeriesLeft (-A) τ (v 0)) ∧ v 0 ∈ squareIntegrableSolutionsOn A (Ioi 0) ∧
      ∀ δ > 0, ¬(fun τ ↦ dysonSeriesLeft (-A) τ (v 0)) =O[atTop] fun τ ↦ Real.exp (-δ * τ) := by
  have hsol : ∀ τ, v τ = dysonSeriesLeft (-A) τ (v 0) :=
    eq_dysonSeriesLeft_apply hA.neg fun τ ↦ by simpa [hAv] using (hv τ).hasDerivAt
  refine ⟨hsol, ?_, fun δ hδ h ↦ ?_⟩
  · rw [mem_squareIntegrableSolutionsOn_iff_dysonSeriesLeft hA]
    simp only [← hsol]
    refine hv.continuous.continuousOn.memLp_Ioi_of_isBigO_rpow (r := -2)
      (hfold.1.of_norm_left.trans_eventuallyEq ?_) (by norm_num)
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    rw [Real.rpow_neg hτ, Real.rpow_two]
  · simp only [← hsol] at h
    refine isLittleO_irrefl (Eventually.frequently ?_)
      (hfold.2.trans_isLittleO (h.norm_left.trans_isLittleO
        (isLittleO_exp_neg_mul_inv_pow_atTop hδ 2)))
    filter_upwards [eventually_gt_atTop 0] with τ hτ
    exact inv_ne_zero (pow_ne_zero 2 hτ.ne')

end Shift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : ℝ → E →L[ℝ] E}
  {Aplus Aminus : E →L[ℝ] E} {x : E}

section Decay

variable [CompleteSpace E]

/-- When the coefficient is bounded at `+∞`, a solution of `v' + A v = 0` that is square integrable
on `(0, ∞)` tends to zero at `+∞`. -/
theorem tendsto_dysonSeriesLeft_of_mem_squareIntegrableSolutionsOn (hA : Continuous A)
    (hbdd : A =O[atTop] fun _ ↦ (1 : ℝ)) (hx : x ∈ squareIntegrableSolutionsOn A (Ioi 0)) :
    Tendsto (fun τ ↦ dysonSeriesLeft (-A) τ x) atTop (𝓝 0) := by
  set v : ℝ → E := fun τ ↦ dysonSeriesLeft (-A) τ x
  have hv (τ : ℝ) : HasDerivAt v (-A τ (v τ)) τ := by
    simpa using hasDerivAt_dysonSeriesLeft_apply hA.neg x τ
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun τ ↦ (hv τ).continuousAt
  have hint : IntegrableOn (fun τ ↦ ‖v τ‖ ^ 2) (Ioi 0) :=
    (memLp_two_iff_integrable_sq_norm hvc.aestronglyMeasurable).1
      ((mem_squareIntegrableSolutionsOn_iff_dysonSeriesLeft hA).1 hx)
  -- the derivative of `‖v‖²` is `O(‖v‖²)`, hence integrable
  have hbd : (fun τ ↦ 2 * ⟪v τ, -A τ (v τ)⟫_ℝ) =O[atTop] fun τ ↦ ‖v τ‖ ^ 2 := by
    obtain ⟨K, hK⟩ := hbdd.bound
    refine IsBigO.of_bound (2 * K) ?_
    filter_upwards [hK] with τ hτ
    rw [norm_one, mul_one] at hτ
    rw [norm_mul, Real.norm_two, norm_pow, norm_norm, mul_assoc]
    gcongr
    calc ‖⟪v τ, -A τ (v τ)⟫_ℝ‖ ≤ ‖v τ‖ * ‖-A τ (v τ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v τ‖ * (K * ‖v τ‖) := by
          rw [norm_neg]
          gcongr
          exact (A τ).le_of_opNorm_le hτ _
      _ = K * ‖v τ‖ ^ 2 := by ring
  have hdc : Continuous fun τ ↦ 2 * ⟪v τ, -A τ (v τ)⟫_ℝ :=
    continuous_const.mul (hvc.inner (hA.clm_apply hvc).neg)
  have hint' : IntegrableOn (fun τ ↦ 2 * ⟪v τ, -A τ (v τ)⟫_ℝ) (Ioi 0) :=
    (LocallyIntegrableOn.integrableOn_of_isBigO_atTop (a := 0)
      (hdc.locallyIntegrable.locallyIntegrableOn _) hbd
      ⟨Ioi 0, Ioi_mem_atTop 0, hint⟩).mono_set Ioi_subset_Ici_self
  have h := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun τ _ ↦ (hv τ).norm_sq) hint' hint
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using h.sqrt

/-- When the coefficient is bounded at `+∞`, a solution `v` of `v' + A v = 0` for which
`exp (δ τ) v` is square integrable on `(0, ∞)` is `O(exp (-δ τ))` at `+∞`. -/
theorem isBigO_exp_of_mem_squareIntegrableSolutionsOn_sub_smul_id (hA : Continuous A)
    (hbdd : A =O[atTop] fun _ ↦ (1 : ℝ)) {δ : ℝ}
    (hx : x ∈ squareIntegrableSolutionsOn (fun τ ↦ A τ - δ • ContinuousLinearMap.id ℝ E) (Ioi 0)) :
    (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] fun τ ↦ Real.exp (-δ * τ) := by
  have h := (tendsto_dysonSeriesLeft_of_mem_squareIntegrableSolutionsOn
    (continuous_sub_smul_id hA δ)
    (hbdd.sub (isBigO_const_const _ one_ne_zero _)) hx).isBigO_one ℝ
  simp only [dysonSeriesLeft_neg_sub_smul_id_apply hA] at h
  refine ((isBigO_refl (fun τ ↦ Real.exp (-δ * τ)) atTop).smul h).congr (fun τ ↦ ?_) fun τ ↦ ?_
  · rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
  · simp

end Decay

variable [FiniteDimensional ℝ E]

/-- **The number of solutions of a given decay rate.** Let `A` be a continuous family of operators
on a finite-dimensional real inner product space with a symmetric limit `A⁺` at `+∞`, and let `δ`
not be an eigenvalue of `A⁺`. The solutions `v` of `v' + A v = 0` for which `exp (δ τ) v` is square
integrable on `(0, ∞)` form a space whose dimension is the number of eigenvalues of `A⁺` above
`δ`, counted with multiplicity. -/
theorem finrank_squareIntegrableSolutionsOn_sub_smul_id_Ioi (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) (htop : Tendsto A atTop (𝓝 Aplus)) {δ : ℝ}
    (hδ : ¬Module.End.HasEigenvalue (Aplus : E →ₗ[ℝ] E) δ) :
    Module.finrank ℝ
        (squareIntegrableSolutionsOn (fun τ ↦ A τ - δ • ContinuousLinearMap.id ℝ E) (Ioi 0)) =
      Module.finrank ℝ (Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) (Ioi δ)) := by
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _
    (ContinuousLinearMap.ker_sub_smul_id_eq_bot_of_not_hasEigenvalue hδ)
  obtain ⟨α, hα, h⟩ := antilipschitzWith_iff_exists_mul_le_norm.1 ⟨K, hK⟩
  rw [finrank_squareIntegrableSolutionsOn_Ioi (continuous_sub_smul_id hA δ)
    (ContinuousLinearMap.isSymmetric_sub_smul_id hsym (conj_trivial δ)) hα h (htop.sub_const _)]
  have hshift : Module.End.pointSpectralSubspace
      ((Aplus - δ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) (Ioi 0) =
        Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) (Ioi δ) := by
    simpa using Module.End.pointSpectralSubspace_sub_smul_id (A := (Aplus : E →ₗ[ℝ] E))
      (Ω := Ioi 0) δ
  rw [hshift]

/-! ### Bounded solutions -/

/-- **The two shifts by less than the spectral gap.** For a small `ε > 0`, the solutions of
`v' + A v = 0` decaying faster than `exp (-ε τ)` and those growing slower than `exp (ε τ)`, in the
sense of square integrability, are counted by the positive and by the nonnegative eigenvalues of
the limit. -/
private theorem exists_pos_finrank_squareIntegrableSolutionsOn (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) (htop : Tendsto A atTop (𝓝 Aplus)) :
    ∃ ε : ℝ, 0 < ε ∧ Module.finrank ℝ
        (squareIntegrableSolutionsOn (fun τ ↦ A τ - ε • ContinuousLinearMap.id ℝ E) (Ioi 0)) =
          Module.finrank ℝ (Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) (Ioi 0)) ∧
      Module.finrank ℝ (squareIntegrableSolutionsOn
          (fun τ ↦ A τ - (-ε) • ContinuousLinearMap.id ℝ E) (Ioi 0)) =
        Module.finrank ℝ (Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) (Ioi 0)) +
          Module.finrank ℝ (LinearMap.ker (Aplus : E →ₗ[ℝ] E)) := by
  -- `[-ε, ε]` contains no nonzero eigenvalue of the limit
  obtain ⟨r, hr, hr'⟩ := Module.End.exists_pos_forall_le_norm_of_hasEigenvalue (Aplus : E →ₗ[ℝ] E)
  have hgap (μ : ℝ) (hμ : |μ| ≤ r / 2) (hμ0 : μ ≠ 0) :
      ¬Module.End.HasEigenvalue (Aplus : E →ₗ[ℝ] E) μ := fun h ↦ by
    have := hr' μ h hμ0
    rw [Real.norm_eq_abs] at this
    linarith
  -- so two sets of values differing only within `[-ε, ε] \ {0}` select the same subspace
  have hsel {Ω Ω' : Set ℝ} (hΩ : Ω' ⊆ Ω) (h : ∀ μ ∈ Ω, μ ∉ Ω' → |μ| ≤ r / 2 ∧ μ ≠ 0) :
      Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) Ω =
        Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) Ω' := by
    refine le_antisymm (Module.End.pointSpectralSubspace_le_iff.2 fun μ hμ ↦ ?_)
      (Module.End.pointSpectralSubspace_mono hΩ)
    by_cases hμ' : μ ∈ Ω'
    · exact Module.End.eigenspace_le_pointSpectralSubspace hμ'
    · obtain ⟨h₁, h₂⟩ := h μ hμ hμ'
      exact (not_not.1 (Module.End.hasEigenvalue_iff.not.1 (hgap μ h₁ h₂))).le.trans bot_le
  refine ⟨r / 2, half_pos hr, ?_, ?_⟩
  · rw [finrank_squareIntegrableSolutionsOn_sub_smul_id_Ioi hA hsym htop
      (hgap _ (abs_of_pos (half_pos hr)).le (half_pos hr).ne'),
      ← hsel (Ioi_subset_Ioi (half_pos hr).le) fun μ (hμ : 0 < μ) hμ' ↦
        ⟨(abs_of_pos hμ).trans_le (not_lt.1 hμ'), hμ.ne'⟩]
  · rw [finrank_squareIntegrableSolutionsOn_sub_smul_id_Ioi hA hsym htop
      (hgap _ (by rw [abs_neg, abs_of_pos (half_pos hr)]) (neg_ne_zero.2 (half_pos hr).ne')),
      hsel (Ω' := insert 0 (Ioi 0))
        (insert_subset_iff.2 ⟨neg_lt_zero.2 (half_pos hr),
          Ioi_subset_Ioi (neg_nonpos.2 (half_pos hr).le)⟩)
        fun μ (hμ : -(r / 2) < μ) hμ' ↦ ?_,
      Module.End.finrank_pointSpectralSubspace_insert_zero (lt_irrefl 0)]
    rw [mem_insert_iff, mem_Ioi, not_or] at hμ'
    have hμ0 : μ < 0 := lt_of_le_of_ne (not_lt.1 hμ'.2) hμ'.1
    exact ⟨(abs_of_neg hμ0).trans_le (by linarith), hμ'.1⟩

/-- **The two shifts at a hyperbolic limit.** When the limit has a Lyapunov form, for a small
`ε > 0` the solutions of `v' + A v = 0` decaying faster than `exp (-ε τ)` and those growing
slower than `exp (ε τ)`, in the sense of square integrability, are the same: one Lyapunov form
serves both shifted limits, and it determines the two dimensions. -/
private theorem exists_pos_squareIntegrableSolutionsOn_eq (hA : Continuous A)
    (hplus : Aplus.HasLyapunovForm) (htop : Tendsto A atTop (𝓝 Aplus)) :
    ∃ ε : ℝ, 0 < ε ∧
      squareIntegrableSolutionsOn (fun τ ↦ A τ - ε • ContinuousLinearMap.id ℝ E) (Ioi 0) =
        squareIntegrableSolutionsOn (fun τ ↦ A τ - (-ε) • ContinuousLinearMap.id ℝ E) (Ioi 0) := by
  obtain ⟨S, hS, c, hc, hev⟩ := hplus.exists_eventually_nhds
  have hlim : Tendsto (fun δ : ℝ ↦ Aplus - δ • ContinuousLinearMap.id ℝ E) (𝓝 0) (𝓝 Aplus) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually hev)
  have hdim {δ : ℝ} (hδ : |δ| < r) :=
    finrank_squareIntegrableSolutionsOn_Ioi_add_finrank_pointSpectralSubspace
      (continuous_sub_smul_id hA δ) hS hc (hball (by rwa [Real.dist_0_eq_abs]))
      (htop.sub_const _)
  have h₁ := hdim (δ := r / 2) (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  have h₂ := hdim (δ := -(r / 2)) (by
    rw [abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  exact ⟨r / 2, half_pos hr, Submodule.eq_of_le_of_finrank_eq
    (squareIntegrableSolutionsOn_sub_smul_id_Ioi_antitone hA (neg_le_self (half_pos hr).le))
    (by omega)⟩

/-- **Bounded solutions decay exponentially when the limit is hyperbolic.** Let `A` be a continuous
family of operators on a finite-dimensional real inner product space whose limit at `+∞` has a
Lyapunov form, such as an injective symmetric limit
(`ContinuousLinearMap.hasLyapunovForm_of_isSymmetric_of_injective`). Then there is `δ > 0` such that
every solution of `v' + A v = 0` that is bounded at `+∞` is `O(exp (-δ τ))` there. -/
theorem exists_pos_forall_isBigO_exp_of_isBigO_one_atTop (hA : Continuous A)
    (hplus : Aplus.HasLyapunovForm) (htop : Tendsto A atTop (𝓝 Aplus)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] (fun _ ↦ (1 : ℝ)) →
      (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] fun τ ↦ Real.exp (-δ * τ) := by
  obtain ⟨ε, hε, heq⟩ := exists_pos_squareIntegrableSolutionsOn_eq hA hplus htop
  refine ⟨ε, hε, fun x hx ↦
    isBigO_exp_of_mem_squareIntegrableSolutionsOn_sub_smul_id hA (htop.isBigO_one ℝ) (heq.ge ?_)⟩
  exact mem_squareIntegrableSolutionsOn_sub_smul_id_of_isBigO hA (neg_lt_zero.2 hε)
    (by simpa using hx)

/-- **Square-integrable solutions are the bounded ones when the limit is hyperbolic.** For a
continuous family `A` of operators on a finite-dimensional real inner product space whose limit at
`+∞` has a Lyapunov form, a solution of `v' + A v = 0` is square integrable on `(0, ∞)` exactly when
it is bounded at `+∞`. -/
theorem mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one (hA : Continuous A)
    (hplus : Aplus.HasLyapunovForm) (htop : Tendsto A atTop (𝓝 Aplus)) :
    x ∈ squareIntegrableSolutionsOn A (Ioi 0) ↔
      (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] fun _ ↦ (1 : ℝ) := by
  refine ⟨fun hx ↦
    (tendsto_dysonSeriesLeft_of_mem_squareIntegrableSolutionsOn hA (htop.isBigO_one ℝ)
      hx).isBigO_one ℝ,
    fun hx ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_isBigO_exp_of_isBigO_one_atTop hA hplus htop
  simpa using mem_squareIntegrableSolutionsOn_sub_smul_id_of_isBigO hA hδ (h x hx)

/-- The propagator of the time-reversed equation `w' - A(-τ) w = 0` is the reflected propagator of
`v' + A v = 0`. -/
private theorem dysonSeriesLeft_neg_reflect (hA : Continuous A) (τ : ℝ) :
    dysonSeriesLeft (-fun τ ↦ -A (-τ)) τ = dysonSeriesLeft (-A) (-τ) := by
  have h : (-fun τ ↦ -A (-τ)) = fun τ ↦ -(-A) (-τ) := by
    ext1 τ
    simp only [Pi.neg_apply]
  rw [h, dysonSeriesLeft_neg_comp_neg hA.neg]

/-- Time-reversed form of `TauCeti.mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one`: when the
limit at `-∞` has a Lyapunov form, a solution of `v' + A v = 0` is square integrable on
`(-∞, 0)` exactly when it is bounded at `-∞`. -/
theorem mem_squareIntegrableSolutionsOn_Iio_iff_isBigO_one (hA : Continuous A)
    (hminus : Aminus.HasLyapunovForm) (hbot : Tendsto A atBot (𝓝 Aminus)) :
    x ∈ squareIntegrableSolutionsOn A (Iio 0) ↔
      (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atBot] fun _ ↦ (1 : ℝ) := by
  rw [squareIntegrableSolutionsOn_Iio_eq_Ioi,
    mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one (A := fun τ ↦ -A (-τ)) (Aplus := -Aminus)
      (hA.comp continuous_neg).neg hminus.neg (hbot.comp tendsto_neg_atTop_atBot).neg]
  simp only [dysonSeriesLeft_neg_reflect hA]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_tendsto tendsto_neg_atTop_atBot⟩
  simpa [Function.comp_def] using h.comp_tendsto tendsto_neg_atBot_atTop

/-- Time-reversed form of `TauCeti.exists_pos_forall_isBigO_exp_of_isBigO_one_atTop`: when the
limit at `-∞` has a Lyapunov form, there is `δ > 0` such that every solution of `v' + A v = 0`
that is bounded at `-∞` is `O(exp (δ τ))` there. -/
theorem exists_pos_forall_isBigO_exp_of_isBigO_one_atBot (hA : Continuous A)
    (hminus : Aminus.HasLyapunovForm) (hbot : Tendsto A atBot (𝓝 Aminus)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atBot] (fun _ ↦ (1 : ℝ)) →
      (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atBot] fun τ ↦ Real.exp (δ * τ) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_isBigO_exp_of_isBigO_one_atTop
    (A := fun τ ↦ -A (-τ)) (Aplus := -Aminus) (hA.comp continuous_neg).neg hminus.neg
    (hbot.comp tendsto_neg_atTop_atBot).neg
  simp only [dysonSeriesLeft_neg_reflect hA] at h
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  simpa [Function.comp_def] using
    (h x (hx.comp_tendsto tendsto_neg_atTop_atBot)).comp_tendsto tendsto_neg_atBot_atTop

/-- **Square-integrable solutions decay exponentially at `-∞` when the limit is hyperbolic, with
their derivatives.** When the limit at `-∞` has a Lyapunov form, there is `δ > 0` such that every
solution of `v' + A v = 0` that is square integrable on `(-∞, 0)` is `O(exp (δ τ))` at `-∞`, and so
is its derivative. -/
theorem exists_pos_forall_isBigO_exp_of_mem_squareIntegrableSolutionsOn_Iio (hA : Continuous A)
    (hminus : Aminus.HasLyapunovForm) (hbot : Tendsto A atBot (𝓝 Aminus)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ squareIntegrableSolutionsOn A (Iio 0),
      (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atBot] (fun τ ↦ Real.exp (δ * τ)) ∧
        deriv (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atBot] fun τ ↦ Real.exp (δ * τ) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_isBigO_exp_of_isBigO_one_atBot hA hminus hbot
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hO := h x ((mem_squareIntegrableSolutionsOn_Iio_iff_isBigO_one hA hminus hbot).1 hx)
  exact ⟨hO, isBigO_deriv_dysonSeriesLeft_neg hA (hbot.isBigO_one ℝ) hO⟩

section Kernel

variable {x₀ : E}

/-- The solutions decaying exponentially, together with one square-integrable solution that does
not, are all the solutions growing slower than a small exponential, when the kernel of the limit is
at most one-dimensional. -/
private theorem exists_pos_sup_span_eq (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) (htop : Tendsto A atTop (𝓝 Aplus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aplus : E →ₗ[ℝ] E)) ≤ 1)
    (hx₀ : x₀ ∈ squareIntegrableSolutionsOn A (Ioi 0))
    (hexp : ∀ δ > 0, ¬(fun τ ↦ dysonSeriesLeft (-A) τ x₀) =O[atTop] fun τ ↦ Real.exp (-δ * τ)) :
    ∃ ε : ℝ, 0 < ε ∧
      squareIntegrableSolutionsOn (fun τ ↦ A τ - ε • ContinuousLinearMap.id ℝ E) (Ioi 0) ⊔ ℝ ∙ x₀ =
        squareIntegrableSolutionsOn A (Ioi 0) ∧
      squareIntegrableSolutionsOn (fun τ ↦ A τ - (-ε) • ContinuousLinearMap.id ℝ E) (Ioi 0) =
        squareIntegrableSolutionsOn A (Ioi 0) ∧
      Module.finrank ℝ (squareIntegrableSolutionsOn A (Ioi 0)) =
        Module.finrank ℝ (Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) (Ioi 0)) + 1 := by
  obtain ⟨ε, hε, h₁, h₂⟩ := exists_pos_finrank_squareIntegrableSolutionsOn hA hsym htop
  have hanti := squareIntegrableSolutionsOn_sub_smul_id_Ioi_antitone hA
  have hzero : (fun τ ↦ A τ - (0 : ℝ) • ContinuousLinearMap.id ℝ E) = A := by simp
  have hle₁ := hanti hε.le
  have hle₂ := hanti (neg_nonpos.2 hε.le)
  simp only [hzero] at hle₁ hle₂
  set S := squareIntegrableSolutionsOn A (Ioi 0)
  set S₁ := squareIntegrableSolutionsOn (fun τ ↦ A τ - ε • ContinuousLinearMap.id ℝ E) (Ioi 0)
  have hx₁ : x₀ ∉ S₁ := fun h ↦
    hexp ε hε (isBigO_exp_of_mem_squareIntegrableSolutionsOn_sub_smul_id hA (htop.isBigO_one ℝ) h)
  have hsup : S₁ ⊔ ℝ ∙ x₀ ≤ S :=
    sup_le hle₁ ((Submodule.span_singleton_le_iff_mem _ _).2 hx₀)
  have hlt : Module.finrank ℝ S₁ < Module.finrank ℝ (S₁ ⊔ ℝ ∙ x₀ : Submodule ℝ E) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun h ↦
      hx₁ (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀)))
  have h₃ := Submodule.finrank_mono hsup
  have h₄ := Submodule.finrank_mono hle₂
  have heq : S₁ ⊔ ℝ ∙ x₀ = S := Submodule.eq_of_le_of_finrank_eq hsup (by omega)
  exact ⟨ε, hε, heq,
    (Submodule.eq_of_le_of_finrank_eq hle₂ (by omega)).symm, by omega⟩

/-- **The dimension of the square-integrable solutions at a degenerate limit.** Let `A` be a
continuous family of operators on a finite-dimensional real inner product space whose symmetric
limit `A⁺` at `+∞` has a kernel of dimension at most one. If some solution of `v' + A v = 0` is
square integrable on `(0, ∞)` but does not decay exponentially, then the solutions square integrable
on `(0, ∞)` form a space of dimension one more than the number of positive eigenvalues of `A⁺`,
counted with multiplicity. -/
theorem finrank_squareIntegrableSolutionsOn_Ioi_of_not_isBigO_exp (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) (htop : Tendsto A atTop (𝓝 Aplus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aplus : E →ₗ[ℝ] E)) ≤ 1)
    (hx₀ : x₀ ∈ squareIntegrableSolutionsOn A (Ioi 0))
    (hexp : ∀ δ > 0, ¬(fun τ ↦ dysonSeriesLeft (-A) τ x₀) =O[atTop] fun τ ↦ Real.exp (-δ * τ)) :
    Module.finrank ℝ (squareIntegrableSolutionsOn A (Ioi 0)) =
      Module.finrank ℝ (Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) (Ioi 0)) + 1 :=
  have ⟨_, _, _, _, h⟩ := exists_pos_sup_span_eq hA hsym htop hker hx₀ hexp
  h

/-- **Bounded solutions at a degenerate limit.** Let `A` be a continuous family of operators on a
finite-dimensional real inner product space whose symmetric limit at `+∞` has a kernel of dimension
at most one, and let `v₀` be a solution of `v' + A v = 0` that is square integrable on `(0, ∞)` but
does not decay exponentially. Then there is `δ > 0` such that every solution bounded at `+∞` is a
multiple of `v₀` up to a solution that is `O(exp (-δ τ))`. -/
theorem exists_pos_forall_exists_isBigO_exp_sub_smul (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) (htop : Tendsto A atTop (𝓝 Aplus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aplus : E →ₗ[ℝ] E)) ≤ 1)
    (hx₀ : x₀ ∈ squareIntegrableSolutionsOn A (Ioi 0))
    (hexp : ∀ δ > 0, ¬(fun τ ↦ dysonSeriesLeft (-A) τ x₀) =O[atTop] fun τ ↦ Real.exp (-δ * τ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] (fun _ ↦ (1 : ℝ)) →
      ∃ c : ℝ, (fun τ ↦ dysonSeriesLeft (-A) τ (x - c • x₀)) =O[atTop]
        fun τ ↦ Real.exp (-δ * τ) := by
  obtain ⟨ε, hε, h₁, h₂, -⟩ := exists_pos_sup_span_eq hA hsym htop hker hx₀ hexp
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  have hmem := mem_squareIntegrableSolutionsOn_sub_smul_id_of_isBigO hA (neg_lt_zero.2 hε)
    (x := x) (by simpa using hx)
  rw [h₂, ← h₁, Submodule.mem_sup] at hmem
  obtain ⟨y, hy, z, hz, rfl⟩ := hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨c, by simpa using
    isBigO_exp_of_mem_squareIntegrableSolutionsOn_sub_smul_id hA (htop.isBigO_one ℝ) hy⟩

/-- **Square-integrable solutions are the bounded ones at a degenerate limit.** Under the hypotheses
of `TauCeti.exists_pos_forall_exists_isBigO_exp_sub_smul`, a solution of `v' + A v = 0` is square
integrable on `(0, ∞)` exactly when it is bounded at `+∞`. -/
theorem mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_not_isBigO_exp (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) (htop : Tendsto A atTop (𝓝 Aplus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aplus : E →ₗ[ℝ] E)) ≤ 1)
    (hx₀ : x₀ ∈ squareIntegrableSolutionsOn A (Ioi 0))
    (hexp : ∀ δ > 0, ¬(fun τ ↦ dysonSeriesLeft (-A) τ x₀) =O[atTop] fun τ ↦ Real.exp (-δ * τ)) :
    x ∈ squareIntegrableSolutionsOn A (Ioi 0) ↔
      (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] fun _ ↦ (1 : ℝ) := by
  refine ⟨fun hx ↦
    (tendsto_dysonSeriesLeft_of_mem_squareIntegrableSolutionsOn hA (htop.isBigO_one ℝ)
      hx).isBigO_one ℝ,
    fun hx ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_exists_isBigO_exp_sub_smul hA hsym htop hker hx₀ hexp
  obtain ⟨c, hc⟩ := h x hx
  have := mem_squareIntegrableSolutionsOn_sub_smul_id_of_isBigO hA hδ hc
  simp only [zero_smul, sub_zero] at this
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ c hx₀)).1 this

/-- **Solutions at a fold point.** Let the symmetric limit of `A` at `+∞` have a kernel of dimension
at most one, and let `v` be differentiable with `v' + A v = 0`, `‖v‖ = Θ(τ⁻²)` and `v' = O(τ⁻³)` at
`+∞`, as the velocity of a gradient trajectory at a fold point. Then every solution of
`v' + A v = 0` that is square integrable on `(0, ∞)` is `O(τ⁻²)` at `+∞`, with derivative
`O(τ⁻³)`, like `v`. -/
theorem isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Ioi_of_isTheta (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) {v : ℝ → E}
    (hv : Differentiable ℝ v) (hAv : ∀ τ, A τ (v τ) = -deriv v τ)
    (hfold : (fun τ ↦ ‖v τ‖) =Θ[atTop] fun τ : ℝ ↦ (τ ^ 2)⁻¹)
    (hfold' : deriv v =O[atTop] fun τ : ℝ ↦ (τ ^ 3)⁻¹) (htop : Tendsto A atTop (𝓝 Aplus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aplus : E →ₗ[ℝ] E)) ≤ 1)
    (hx : x ∈ squareIntegrableSolutionsOn A (Ioi 0)) :
    (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] (fun τ : ℝ ↦ (τ ^ 2)⁻¹) ∧
      deriv (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] fun τ : ℝ ↦ (τ ^ 3)⁻¹ := by
  obtain ⟨hsol, hv0, hexp⟩ :=
    mem_squareIntegrableSolutionsOn_Ioi_and_not_isBigO_exp_of_isTheta hA hv hAv hfold
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_exists_isBigO_exp_sub_smul hA hsym htop hker hv0 hexp
  obtain ⟨r, hr⟩ := h x
    ((tendsto_dysonSeriesLeft_of_mem_squareIntegrableSolutionsOn hA (htop.isBigO_one ℝ)
      hx).isBigO_one ℝ)
  -- the solution is a multiple of `v` up to an exponentially decaying one
  have heq : (fun τ ↦ dysonSeriesLeft (-A) τ x) =
      fun τ ↦ r • v τ + dysonSeriesLeft (-A) τ (x - r • v 0) := funext fun τ ↦ by
    rw [map_sub, map_smul, ← hsol, add_sub_cancel]
  have hd (τ : ℝ) : deriv (fun τ ↦ r • v τ + dysonSeriesLeft (-A) τ (x - r • v 0)) τ =
      r • deriv v τ + deriv (fun τ ↦ dysonSeriesLeft (-A) τ (x - r • v 0)) τ :=
    (((hv τ).hasDerivAt.const_smul r).add
      (hasDerivAt_dysonSeriesLeft_apply hA.neg _ τ).differentiableAt.hasDerivAt).deriv
  rw [heq]
  refine ⟨(hfold.1.of_norm_left.const_smul_left r).add
    (hr.trans (isLittleO_exp_neg_mul_inv_pow_atTop hδ 2).isBigO), ?_⟩
  rw [funext hd]
  exact (hfold'.const_smul_left r).add (isBigO_deriv_dysonSeriesLeft_neg hA
    (htop.isBigO_one ℝ)
    (hr.trans (isLittleO_exp_neg_mul_inv_pow_atTop hδ 3).isBigO))

/-- **Square-integrable solutions are the bounded ones at a fold point.** Let the symmetric limit of
`A` at `+∞` have a kernel of dimension at most one, and let `v` be differentiable with
`v' + A v = 0` and `‖v‖ = Θ(τ⁻²)` at `+∞`, as the velocity of a gradient trajectory at a fold point.
Then a solution of `v' + A v = 0` is square integrable on `(0, ∞)` exactly when it is bounded at
`+∞`. -/
theorem mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_isTheta (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) {v : ℝ → E}
    (hv : Differentiable ℝ v) (hAv : ∀ τ, A τ (v τ) = -deriv v τ)
    (hfold : (fun τ ↦ ‖v τ‖) =Θ[atTop] fun τ : ℝ ↦ (τ ^ 2)⁻¹) (htop : Tendsto A atTop (𝓝 Aplus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aplus : E →ₗ[ℝ] E)) ≤ 1) :
    x ∈ squareIntegrableSolutionsOn A (Ioi 0) ↔
      (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atTop] fun _ ↦ (1 : ℝ) :=
  have ⟨_, hv0, hexp⟩ :=
    mem_squareIntegrableSolutionsOn_Ioi_and_not_isBigO_exp_of_isTheta hA hv hAv hfold
  mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_not_isBigO_exp hA hsym htop hker hv0 hexp

/-- **The dimension of the square-integrable solutions at a fold point.** Under the hypotheses of
`TauCeti.mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_isTheta`, the solutions square
integrable on `(0, ∞)` form a space of dimension one more than the number of positive eigenvalues
of the limit at `+∞`, counted with multiplicity. -/
theorem finrank_squareIntegrableSolutionsOn_Ioi_of_isTheta (hA : Continuous A)
    (hsym : (Aplus : E →ₗ[ℝ] E).IsSymmetric) {v : ℝ → E}
    (hv : Differentiable ℝ v) (hAv : ∀ τ, A τ (v τ) = -deriv v τ)
    (hfold : (fun τ ↦ ‖v τ‖) =Θ[atTop] fun τ : ℝ ↦ (τ ^ 2)⁻¹) (htop : Tendsto A atTop (𝓝 Aplus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aplus : E →ₗ[ℝ] E)) ≤ 1) :
    Module.finrank ℝ (squareIntegrableSolutionsOn A (Ioi 0)) =
      Module.finrank ℝ (Module.End.pointSpectralSubspace (Aplus : E →ₗ[ℝ] E) (Ioi 0)) + 1 :=
  have ⟨_, hv0, hexp⟩ :=
    mem_squareIntegrableSolutionsOn_Ioi_and_not_isBigO_exp_of_isTheta hA hv hAv hfold
  finrank_squareIntegrableSolutionsOn_Ioi_of_not_isBigO_exp hA hsym htop hker hv0 hexp

omit [FiniteDimensional ℝ E] in
/-- A fold point at `-∞` in the reversed coordinate: `τ ↦ v (-τ)` solves the equation of the family
`τ ↦ -A (-τ)`, whose limit at `+∞` is `-A⁻`. -/
private theorem reflect_fold (hA : Continuous A) (hsym : (Aminus : E →ₗ[ℝ] E).IsSymmetric)
    {v : ℝ → E} (hv : Differentiable ℝ v) (hAv : ∀ τ, A τ (v τ) = -deriv v τ)
    (hfold : (fun τ ↦ ‖v τ‖) =Θ[atBot] fun τ : ℝ ↦ (τ ^ 2)⁻¹) (hbot : Tendsto A atBot (𝓝 Aminus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aminus : E →ₗ[ℝ] E)) ≤ 1) :
    Continuous (fun τ ↦ -A (-τ)) ∧ ((-Aminus : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric ∧
      Differentiable ℝ (fun τ ↦ v (-τ)) ∧
      (∀ τ, (-A (-τ)) (v (-τ)) = -deriv (fun τ ↦ v (-τ)) τ) ∧
      ((fun τ ↦ ‖v (-τ)‖) =Θ[atTop] fun τ : ℝ ↦ (τ ^ 2)⁻¹) ∧
      Tendsto (fun τ ↦ -A (-τ)) atTop (𝓝 (-Aminus)) ∧
      Module.finrank ℝ (LinearMap.ker ((-Aminus : E →L[ℝ] E) : E →ₗ[ℝ] E)) ≤ 1 :=
  ⟨(hA.comp continuous_neg).neg, hsym.neg, hv.comp differentiable_neg,
    fun τ ↦ apply_eq_neg_deriv_comp_neg (hAv (-τ)),
    by simpa [Function.comp_def] using hfold.comp_tendsto tendsto_neg_atTop_atBot,
    (hbot.comp tendsto_neg_atTop_atBot).neg, by
      rwa [ContinuousLinearMap.toLinearMap_neg, LinearMap.ker_neg]⟩

/-- Time-reversed form of `TauCeti.mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_isTheta`:
at a fold point at `-∞`, a solution of `v' + A v = 0` is square integrable on `(-∞, 0)` exactly when
it is bounded at `-∞`. -/
theorem mem_squareIntegrableSolutionsOn_Iio_iff_isBigO_one_of_isTheta (hA : Continuous A)
    (hsym : (Aminus : E →ₗ[ℝ] E).IsSymmetric) {v : ℝ → E}
    (hv : Differentiable ℝ v) (hAv : ∀ τ, A τ (v τ) = -deriv v τ)
    (hfold : (fun τ ↦ ‖v τ‖) =Θ[atBot] fun τ : ℝ ↦ (τ ^ 2)⁻¹) (hbot : Tendsto A atBot (𝓝 Aminus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aminus : E →ₗ[ℝ] E)) ≤ 1) :
    x ∈ squareIntegrableSolutionsOn A (Iio 0) ↔
      (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atBot] fun _ ↦ (1 : ℝ) := by
  obtain ⟨hA', hsym', hv', hAv', hfold₁, htop, hker'⟩ := reflect_fold hA hsym hv hAv hfold hbot hker
  rw [squareIntegrableSolutionsOn_Iio_eq_Ioi,
    mem_squareIntegrableSolutionsOn_Ioi_iff_isBigO_one_of_isTheta hA' hsym' hv' hAv' hfold₁ htop
      hker']
  simp only [dysonSeriesLeft_neg_reflect hA]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_tendsto tendsto_neg_atTop_atBot⟩
  simpa [Function.comp_def] using h.comp_tendsto tendsto_neg_atBot_atTop

/-- Time-reversed form of `TauCeti.finrank_squareIntegrableSolutionsOn_Ioi_of_isTheta`: at a fold
point at `-∞`, the solutions of `v' + A v = 0` square integrable on `(-∞, 0)` form a space of
dimension one more than the number of negative eigenvalues of the limit at `-∞`, counted with
multiplicity. -/
theorem finrank_squareIntegrableSolutionsOn_Iio_of_isTheta (hA : Continuous A)
    (hsym : (Aminus : E →ₗ[ℝ] E).IsSymmetric) {v : ℝ → E}
    (hv : Differentiable ℝ v) (hAv : ∀ τ, A τ (v τ) = -deriv v τ)
    (hfold : (fun τ ↦ ‖v τ‖) =Θ[atBot] fun τ : ℝ ↦ (τ ^ 2)⁻¹) (hbot : Tendsto A atBot (𝓝 Aminus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aminus : E →ₗ[ℝ] E)) ≤ 1) :
    Module.finrank ℝ (squareIntegrableSolutionsOn A (Iio 0)) =
      Module.finrank ℝ (Module.End.pointSpectralSubspace (Aminus : E →ₗ[ℝ] E) (Iio 0)) + 1 := by
  obtain ⟨hA', hsym', hv', hAv', hfold₁, htop, hker'⟩ := reflect_fold hA hsym hv hAv hfold hbot hker
  rw [squareIntegrableSolutionsOn_Iio_eq_Ioi,
    finrank_squareIntegrableSolutionsOn_Ioi_of_isTheta hA' hsym' hv' hAv' hfold₁ htop hker',
    ContinuousLinearMap.toLinearMap_neg, Module.End.pointSpectralSubspace_neg, neg_Ioi, neg_zero]

/-- Time-reversed form of
`TauCeti.isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Ioi_of_isTheta`: at a fold point at `-∞`,
where moreover `v' = O(τ⁻³)`, every solution of `v' + A v = 0` that is square integrable on
`(-∞, 0)` is `O(τ⁻²)` at `-∞`, with derivative `O(τ⁻³)`, like `v`. -/
theorem isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Iio_of_isTheta (hA : Continuous A)
    (hsym : (Aminus : E →ₗ[ℝ] E).IsSymmetric) {v : ℝ → E}
    (hv : Differentiable ℝ v) (hAv : ∀ τ, A τ (v τ) = -deriv v τ)
    (hfold : (fun τ ↦ ‖v τ‖) =Θ[atBot] fun τ : ℝ ↦ (τ ^ 2)⁻¹)
    (hfold' : deriv v =O[atBot] fun τ : ℝ ↦ (τ ^ 3)⁻¹) (hbot : Tendsto A atBot (𝓝 Aminus))
    (hker : Module.finrank ℝ (LinearMap.ker (Aminus : E →ₗ[ℝ] E)) ≤ 1)
    (hx : x ∈ squareIntegrableSolutionsOn A (Iio 0)) :
    (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atBot] (fun τ : ℝ ↦ (τ ^ 2)⁻¹) ∧
      deriv (fun τ ↦ dysonSeriesLeft (-A) τ x) =O[atBot] fun τ : ℝ ↦ (τ ^ 3)⁻¹ := by
  obtain ⟨hA', hsym', hv', hAv', hfold₁, htop, hker'⟩ := reflect_fold hA hsym hv hAv hfold hbot hker
  have hd (f : ℝ → E) : deriv (fun τ ↦ f (-τ)) = fun τ ↦ -deriv f (-τ) :=
    funext fun τ ↦ deriv_comp_neg (f := f) (x := τ)
  have hodd : (fun τ : ℝ ↦ ((-τ) ^ 3)⁻¹) = fun τ ↦ -(τ ^ 3)⁻¹ := funext fun τ ↦ by
    rw [Odd.neg_pow (by decide), inv_neg]
  have hfold₁' : deriv (fun τ ↦ v (-τ)) =O[atTop] fun τ : ℝ ↦ (τ ^ 3)⁻¹ := by
    have h := hfold'.comp_tendsto tendsto_neg_atTop_atBot
    simp only [Function.comp_def, hodd, isBigO_neg_right] at h
    rw [hd]
    exact h.neg_left
  obtain ⟨h₁, h₂⟩ := isBigO_inv_sq_of_mem_squareIntegrableSolutionsOn_Ioi_of_isTheta hA' hsym' hv'
    hAv' hfold₁ hfold₁' htop hker' (squareIntegrableSolutionsOn_Iio_eq_Ioi A ▸ hx)
  simp only [dysonSeriesLeft_neg_reflect hA] at h₁ h₂
  rw [hd fun τ ↦ dysonSeriesLeft (-A) τ x] at h₂
  refine ⟨by simpa [Function.comp_def] using h₁.comp_tendsto tendsto_neg_atBot_atTop, ?_⟩
  have h := h₂.comp_tendsto tendsto_neg_atBot_atTop
  simp only [Function.comp_def, hodd, isBigO_neg_right, neg_neg] at h
  exact h.neg_left.congr_left fun τ ↦ neg_neg _

end Kernel

end TauCeti
