/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Holomorphy of the solution of an affine parametric coercive problem

An operator `T` on a complex Hilbert space `V` whose real part is coercive,
`r ‖v‖² ≤ re ⟪v, T v⟫` for some `r > 0`, is invertible, and the solution `T⁻¹ f` of `T u = f`
depends holomorphically on `T`: the operators with coercive real part form an open set on which
`T ↦ T⁻¹ f` is complex differentiable.

The affine family `T(z) = A₀ + ∑ⱼ zⱼ Ψⱼ`, indexed by sequences `z : ℕ → ℂ`, is the abstract form
of a diffusion problem whose coefficient is expanded in a fixed sequence of functions. When
`∑ⱼ ‖Ψⱼ‖ < ∞` and the real part of `T(z)` is coercive with constant `r` on the closed unit
polydisc, the solution `u(z) = T(z)⁻¹ f` is defined there, bounded by `‖f‖ / r`, and holomorphic
in each variable `zⱼ` on a disc of radius larger than `1`. This holomorphy is what drives the
summability of the Taylor coefficients of `u` and hence the rates of sparse polynomial
approximation of parametric solutions.

## Main definitions

* `TauCeti.affineFamily A₀ Ψ z`: the operator `A₀ + ∑ⱼ zⱼ Ψⱼ`.
* `TauCeti.paramSolution A₀ Ψ f z`: the solution `T(z)⁻¹ f`, written with `Ring.inverse`.

## Main results

* `TauCeti.differentiableOn_inverse_apply`: the operators with coercive real part form an open
  set, on which `T ↦ T⁻¹ f` is complex differentiable.
* `TauCeti.affineFamily_apply_paramSolution`, `TauCeti.paramSolution_eq_iff`: where `T(z)` is
  invertible, `u(z)` is the unique solution of `T(z) u = f`.
* `TauCeti.affineFamily_update`: changing one variable changes `T(z)` by a multiple of the
  corresponding `Ψⱼ`.
* `TauCeti.paramSolution_polydisc`: on the closed unit polydisc `T(z)` is invertible,
  `‖u(z)‖ ≤ ‖f‖ / r`, and `u` is holomorphic in each variable on a disc of radius `ρ > 1`.

## References

* A. Cohen and R. DeVore, *Approximation of high-dimensional parametric PDEs*, Acta Numerica 24
  (2015), 1–159: (1.5)–(1.9), (2.17)–(2.21), (2.84)–(2.96) and Theorem 2.8.
-/

public section

noncomputable section

open Function Metric Set
open scoped InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The operators whose real part is coercive, `r ‖v‖² ≤ re ⟪v, T v⟫` for some `r > 0`, form an
open set, on which the solution map `T ↦ T⁻¹ f` is complex differentiable. -/
theorem differentiableOn_inverse_apply [CompleteSpace V] (f : V) :
    IsOpen {T : V →L[ℂ] V | ∃ r > 0, ∀ v, r * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, T v⟫_ℂ} ∧
      DifferentiableOn ℂ (fun T : V →L[ℂ] V => Ring.inverse T f)
        {T : V →L[ℂ] V | ∃ r > 0, ∀ v, r * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, T v⟫_ℂ} := by
  have hsymm (T : V →L[ℂ] V) (v : V) : RCLike.re ⟪v, T v⟫_ℂ = RCLike.re ⟪T v, v⟫_ℂ :=
    inner_re_symm _ _
  simp only [hsymm]
  refine ⟨ContinuousLinearMap.isOpen_setOf_coercive, fun T ⟨r, hr, hT⟩ => ?_⟩
  exact ((ContinuousLinearMap.apply ℂ V f).differentiableAt.comp T
    (differentiableAt_inverse (T.isUnit_of_coercive hr hT))).differentiableWithinAt

/-- The affine operator family `T(z) = A₀ + ∑ⱼ zⱼ Ψⱼ`. The sum is meaningful when
`j ↦ zⱼ Ψⱼ` is summable, for instance for bounded `z` and `∑ⱼ ‖Ψⱼ‖ < ∞`. -/
def affineFamily (A₀ : V →L[ℂ] V) (Ψ : ℕ → V →L[ℂ] V) (z : ℕ → ℂ) : V →L[ℂ] V :=
  A₀ + ∑' j, z j • Ψ j

/-- Unfolding lemma for `affineFamily`. -/
theorem affineFamily_def (A₀ : V →L[ℂ] V) (Ψ : ℕ → V →L[ℂ] V) (z : ℕ → ℂ) :
    affineFamily A₀ Ψ z = A₀ + ∑' j, z j • Ψ j :=
  (rfl)

/-- The parametric solution `u(z) = T(z)⁻¹ f` of `T(z) u = f`, where `T(z)` is
`affineFamily A₀ Ψ z`. It is the genuine solution where `T(z)` is invertible. -/
def paramSolution (A₀ : V →L[ℂ] V) (Ψ : ℕ → V →L[ℂ] V) (f : V) (z : ℕ → ℂ) : V :=
  Ring.inverse (affineFamily A₀ Ψ z) f

/-- Unfolding lemma for `paramSolution`. -/
theorem paramSolution_def (A₀ : V →L[ℂ] V) (Ψ : ℕ → V →L[ℂ] V) (f : V) (z : ℕ → ℂ) :
    paramSolution A₀ Ψ f z = Ring.inverse (affineFamily A₀ Ψ z) f :=
  (rfl)

/-- Where `T(z)` is invertible, `u(z)` solves `T(z) u(z) = f`. -/
theorem affineFamily_apply_paramSolution {A₀ : V →L[ℂ] V} {Ψ : ℕ → V →L[ℂ] V} (f : V)
    {z : ℕ → ℂ} (h : IsUnit (affineFamily A₀ Ψ z)) :
    affineFamily A₀ Ψ z (paramSolution A₀ Ψ f z) = f := by
  rw [paramSolution_def, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ h,
    one_apply_eq_self]

/-- Where `T(z)` is invertible, `u(z)` is the unique solution of `T(z) u = f`. -/
theorem paramSolution_eq_iff {A₀ : V →L[ℂ] V} {Ψ : ℕ → V →L[ℂ] V} {f : V} {z : ℕ → ℂ}
    (h : IsUnit (affineFamily A₀ Ψ z)) {u : V} :
    paramSolution A₀ Ψ f z = u ↔ affineFamily A₀ Ψ z u = f := by
  refine ⟨fun hu => hu ▸ affineFamily_apply_paramSolution f h, fun hu => ?_⟩
  rw [paramSolution_def, ← hu, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ h,
    one_apply_eq_self]

/-- Changing the variable `zⱼ` to `ζ` changes `T(z)` by `(ζ - zⱼ) Ψⱼ`, when `k ↦ z_k Ψ_k` is
summable. -/
theorem affineFamily_update (A₀ : V →L[ℂ] V) {Ψ : ℕ → V →L[ℂ] V} {z : ℕ → ℂ}
    (hz : Summable fun k => z k • Ψ k) (j : ℕ) (ζ : ℂ) :
    affineFamily A₀ Ψ (update z j ζ) = affineFamily A₀ Ψ z + (ζ - z j) • Ψ j := by
  have h : (fun k => update z j ζ k • Ψ k) = update (fun k => z k • Ψ k) j (ζ • Ψ j) := by
    ext1 k
    rcases eq_or_ne k j with rfl | hk <;> simp [*]
  rw [affineFamily_def, affineFamily_def, h, (hz.hasSum.update j (ζ • Ψ j)).tsum_eq, sub_smul]
  abel

/-- **Holomorphy on a polydisc.** Let `∑ⱼ ‖Ψⱼ‖ < ∞`, and let the real part of
`T(z) = A₀ + ∑ⱼ zⱼ Ψⱼ` be coercive with constant `r > 0` at every `z` of the closed unit polydisc.
Then at every such `z`, `T(z)` is invertible, the solution `u(z) = T(z)⁻¹ f` has
`‖u(z)‖ ≤ ‖f‖ / r`, and for each `j` the map `ζ ↦ u(z₀, …, ζ, …)`, varying the `j`-th
variable alone, is complex differentiable on a disc of radius `ρ > 1` about `0`
(Cohen–DeVore, Theorem 2.8). -/
theorem paramSolution_polydisc [CompleteSpace V] (A₀ : V →L[ℂ] V) (Ψ : ℕ → V →L[ℂ] V) (f : V)
    {r : ℝ} (hr : 0 < r) (hΨ : Summable fun j => ‖Ψ j‖)
    (huea : ∀ z : ℕ → ℂ, (∀ j, ‖z j‖ ≤ 1) →
      ∀ v, r * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, affineFamily A₀ Ψ z v⟫_ℂ)
    (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    IsUnit (affineFamily A₀ Ψ z) ∧ ‖paramSolution A₀ Ψ f z‖ ≤ ‖f‖ / r ∧
      ∀ j, ∃ ρ > 1, DifferentiableOn ℂ
        (fun ζ : ℂ => paramSolution A₀ Ψ f (Function.update z j ζ)) (ball 0 ρ) := by
  have hcoer : ∀ v, r * ‖v‖ ^ 2 ≤ RCLike.re ⟪affineFamily A₀ Ψ z v, v⟫_ℂ := fun v =>
    (huea z hz v).trans_eq (inner_re_symm _ _)
  refine ⟨(affineFamily A₀ Ψ z).isUnit_of_coercive hr hcoer,
    (affineFamily A₀ Ψ z).norm_ringInverse_apply_le_of_coercive hr hcoer f, fun j => ?_⟩
  -- Along the `j`-th variable, `T` is the affine map `F ζ = T(z) + (ζ - zⱼ) Ψⱼ`.
  have hsum : Summable fun k => z k • Ψ k := hΨ.of_norm_bounded fun k => by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hz k)
  set F : ℂ → V →L[ℂ] V := fun ζ => affineFamily A₀ Ψ z + (ζ - z j) • Ψ j with hF
  have hupd (ζ : ℂ) : affineFamily A₀ Ψ (update z j ζ) = F ζ := affineFamily_update A₀ hsum j ζ
  have hFd : Differentiable ℂ F := by fun_prop
  obtain ⟨hopen, hdiff⟩ := differentiableOn_inverse_apply f
  -- `F` maps the closed unit disc into the open set of coercive operators, hence also a
  -- neighbourhood `ball 0 ρ` of it, by compactness.
  have hsub : closedBall (0 : ℂ) 1 ⊆
      F ⁻¹' {T : V →L[ℂ] V | ∃ r > 0, ∀ v, r * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, T v⟫_ℂ} :=
    fun ζ hζ => ⟨r, hr, fun v => by
      rw [mem_closedBall_zero_iff] at hζ
      rw [← hupd]
      refine huea _ (fun k => ?_) v
      rcases eq_or_ne k j with rfl | hk
      · rwa [update_self]
      · rw [update_of_ne hk]
        exact hz k⟩
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (hopen.preimage hFd.continuous) hsub
  rw [thickening_closedBall hδ zero_le_one] at hthick
  refine ⟨δ + 1, by linarith, ?_⟩
  simp_rw [paramSolution_def, hupd]
  exact hdiff.comp hFd.differentiableOn fun ζ hζ => hthick hζ

end TauCeti
