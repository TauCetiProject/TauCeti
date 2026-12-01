/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.HeatEquation
import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.LowOrder
import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.SpaceIndependent

/-!
# How the constants of the whole-space parabolic theory depend on the horizon

On the slab `[0, T] × ℝⁿ` let `P u = ∂ₜu - aⁱʲ ∂ᵢ∂ⱼu - bⁱ ∂ᵢu - c u`. The classical whole-space
theory gives two estimates whose constants depend on the horizon `T`. This file shows, with two
explicit solutions, that this dependence is necessary.

* **The comparison bound.** A bounded classical solution of `P u ≤ F` with `c ≤ γ`, `0 ≤ γ`, and
  `u(·, 0) ≤ M` satisfies `u ≤ exp (γ t) (M + t F)`
  (`TauCeti.PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`).
  The function `u = M exp (γ t)` solves `∂ₜu - Δu - γ u = 0` with `u(·, 0) = M`, and for `0 ≤ γ`
  it attains the bound `M exp (γ t)`. So the exponent `γ = sup c` cannot be lowered: for every
  `γ' < γ` the bound `exp (γ' T) M` fails at time `T` (`exists_lt_exp_mul_of_lt`). For `γ = 1`
  this is the solution `u = e^t` of `∂ₜu - Δu - u = 0`.
* **The Schauder estimate.** In the bounded parabolic Hölder space `C_b^{2+α,1+α/2}` on
  `[0, T] × ℝⁿ`, every `u` satisfies `‖u‖ ≤ K (‖P u‖_{α,par} + ‖u(·, 0)‖_{2,α})`, with `K` uniform
  in the horizon `T ≤ T₀`
  (`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL`).
  The map `u = t` has `P u = 1` for every operator without zeroth-order term, and vanishes at
  `t = 0`, while its supremum is `T`. So every such constant satisfies `K ≥ T`
  (`le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTrace`). In
  particular the solution operator of the heat equation on `[0, T] × ℝⁿ` has norm at least `T`
  (`le_norm_heatSolutionL`), and no single constant serves every horizon
  (`not_exists_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTrace`).

## Main declarations

All declarations are in the namespace `TauCeti.Examples.ParabolicHorizon`.

* `exists_lt_exp_mul_of_lt`: the exponent of the comparison bound cannot be lowered.
* `le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTrace`: a Schauder
  constant on `[0, T] × ℝⁿ` is at least `T`.
* `le_norm_heatSolutionL`: the heat solution operator on `[0, T] × ℝⁿ` has norm at least `T`.
* `not_exists_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTrace`: no
  Schauder constant for the heat equation is uniform in the horizon.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004,
  Corollary 4.2.10 (the Schauder estimate on a finite time slab).
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter 2 (the comparison principle with the factor `exp (γ t)`).
-/

public section

noncomputable section

namespace TauCeti.Examples.ParabolicHorizon

open Set ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-! ### The comparison bound -/

variable [DecidableEq ι] in
/-- **The exponent of the comparison bound is sharp.** Let `γ' < γ`, `M > 0` and `T > 0`, and let
`a`, `b` be any coefficient fields. The function `u(t, x) = M exp (γ t)` is a bounded classical
solution of

`∂ₜu = aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + γ u`, `u(·, 0) = M`,

but `u(T, x) > exp (γ' T) M`. When `0 ≤ γ` and `a`, `b` satisfy the growth conditions of the
comparison bound
`TauCeti.PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`,
for instance `a = 1` and `b = 0`, `u` satisfies all its hypotheses with `c ≡ γ` and `F = 0`, and
the bound `u ≤ exp (γ t) M` that it gives is an equality. -/
theorem exists_lt_exp_mul_of_lt (a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {T M γ γ' : ℝ} (hT : 0 < T) (hM : 0 < M)
    (hγ : γ' < γ) :
    ∃ u : ℝ → EuclideanSpace ℝ ι → ℝ,
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ) ∧
      (∀ t x, ContDiffAt ℝ 2 (u t) x) ∧
      (∀ t x, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ t x, deriv (fun s ↦ u s x) t =
        ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (u t)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ (u t) x (b t x) + γ * u t x) ∧
      (∀ x, u 0 x = M) ∧
      ∀ x, Real.exp (γ' * T) * M < u T x := by
  refine ⟨fun t _ ↦ M * Real.exp (γ * t), ?_, ?_, fun _ _ ↦ contDiffAt_const,
    fun _ _ ↦ by fun_prop, fun t x ↦ ?_, fun _ ↦ by simp, fun _ ↦ ?_⟩
  · exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦
      M * Real.exp (γ * p.1)).continuousOn
  · -- On `[0, T]` the exponent `γ t` is at most `|γ| T`.
    refine ⟨M * Real.exp (|γ| * T), ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [le_abs_self γ, abs_nonneg γ, ht.1, ht.2])) hM.le
  · -- The solution is constant in space, so only the time derivative and `γ u` remain.
    have hd : HasDerivAt (fun s ↦ M * Real.exp (γ * s)) (M * (Real.exp (γ * t) * (γ * 1))) t :=
      (((hasDerivAt_id t).const_mul γ).exp).const_mul M
    simp [hd.deriv]
    ring
  · rw [mul_comm]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hγ hT)) hM

/-! ### The Schauder estimate -/

variable {α T : ℝ≥0} {hT : (0 : ℝ) < T}

/-- The map `(x, t) ↦ t` on the slab `[0, T] × ℝⁿ`, as an element of `C_b^{2+α,1+α/2}`. -/
private theorem exists_eq_time (hα : α ≤ 1) :
    ∃ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      ∀ p, u p = (p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time :=
  ⟨ParabolicCkHolderSpace.equivParabolicC2HolderSpace
      (ParabolicCkHolderSpace.compSlabTime (k := 2) hα (g := id) contDiff_id),
    fun p ↦ by
      rw [ParabolicCkHolderSpace.equivParabolicC2HolderSpace_apply,
        ParabolicCkHolderSpace.compSlabTime_apply, id]⟩

variable [DecidableEq ι] in
/-- **A Schauder constant on `[0, T] × ℝⁿ` is at least `T`.** Let
`P u = ∂ₜu - aⁱʲ ∂ᵢ∂ⱼu - bⁱ ∂ᵢu` have no zeroth-order term. If
`‖u‖ ≤ C (‖P u‖_{α,par} + ‖u(·, 0)‖_{2,α})` for every `u ∈ C_b^{2+α,1+α/2}` on `[0, T] × ℝⁿ`, then
`T ≤ C`: the map `u = t` has `P u = 1`, vanishes at `t = 0` and has supremum `T`. No ellipticity
of `a` is used. -/
theorem le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTrace
    (hα : α ≤ 1) (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {C : ℝ}
    (hC : ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα a b 0 u‖ +
        ‖u.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩‖)) :
    (T : ℝ) ≤ C := by
  obtain ⟨u, hu⟩ := exists_eq_time (ι := ι) (hT := hT) hα
  -- `u` is constant in space, and its time derivative is `1`.
  have hx : ∀ (t : Icc (0 : ℝ) T) x, spatialFDerivL u (slabMk x t) = 0 := fun t x ↦ by
    rw [← u.fderiv_eq]
    simp [hu, time_slabMk]
  have hxx : ∀ (t : Icc (0 : ℝ) T) x, spatialSecondFDerivL u (slabMk x t) = 0 := fun t x ↦ by
    rw [← u.fderiv_spatialFDeriv_eq]
    simp [hx]
  have ht : ∀ (t : Icc (0 : ℝ) T) x, timeDerivL u (slabMk x t) = 1 := fun t x ↦ by
    -- On `[0, T]` the time extension of `u` is the identity.
    have heq : EqOn (timeExtension hT.le u x) id (Icc 0 T) := fun s hs ↦
      (timeExtension_of_mem hT.le u x ⟨s, hs⟩).trans (by rw [hu, time_slabMk]; rfl)
    rw [← u.derivWithin_eq, derivWithin_congr heq (heq t.property),
      derivWithin_id _ _ ((uniqueDiffOn_Icc hT) t t.property)]
  have hP : euclideanParabolicOperatorL hα a b 0 u = HolderSpace.const 1 :=
    HolderSpace.ext fun p ↦ by
      obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
      simp [hx, hxx, ht, HolderSpace.zero_apply]
  have h0 : u.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ = 0 :=
    CkHolderSpace.ext fun x ↦ by simp [spatialTrace_apply, hu, time_slabMk]
  -- The supremum of `u` is at least its value `T` at time `T`.
  have hTu : (T : ℝ) ≤ ‖u‖ := by
    have h := (valueL u).norm_coe_le_norm (slabMk 0 ⟨T, right_mem_Icc.2 hT.le⟩)
    rw [valueL_apply, hu, time_slabMk, Real.norm_of_nonneg T.coe_nonneg] at h
    exact h.trans (norm_valueL_le u)
  have hle := hTu.trans (hC u)
  rw [hP, h0, norm_zero, add_zero] at hle
  have h1 : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ ι) 0 T) (1 : ℝ)‖ ≤ 1 :=
    (HolderSpace.norm_const_le _).trans_eq norm_one
  -- Since `T > 0`, the constant `C` is positive, and `‖P u‖ ≤ 1` gives `T ≤ C`.
  rcases le_or_gt 0 C with hC0 | hC0
  · exact hle.trans (mul_le_of_le_one_right hC0 h1)
  · nlinarith [norm_nonneg (HolderSpace.const (α := α)
      (X := slab (E := EuclideanSpace ℝ ι) 0 T) (1 : ℝ))]

/-- **The heat solution operator on `[0, T] × ℝⁿ` has norm at least `T`.** The solution operator
`(f, g) ↦ u` of `∂ₜu - Δu = f`, `u(·, 0) = g`, from `C_b^{α,α/2} × C_b^{2,α}` to
`C_b^{2+α,1+α/2}`, maps `(1, 0)` to `u = t`, whose supremum is `T`. -/
theorem le_norm_heatSolutionL (hα₀ : 0 < α) (hα₁ : α < 1) :
    (T : ℝ) ≤ ‖heatSolutionL (E := EuclideanSpace ℝ ι) (F := ℝ) hα₀ hα₁ hT‖ := by
  classical
  refine le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTrace
    (hT := hT) hα₁.le
    (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 fun u ↦ ?_
  -- `u` is the heat solution of its own data, whose norm is at most the sum of the two parts.
  set S := heatSolutionL (E := EuclideanSpace ℝ ι) (F := ℝ) hα₀ hα₁ hT
  set L := heatInitialDataL (E := EuclideanSpace ℝ ι) (F := ℝ) hα₁.le hT
  have hL : ‖L u‖ ≤ ‖(L u).1‖ + ‖(L u).2‖ := by
    rw [Prod.norm_def]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have h := S.le_opNorm (L u)
  rw [heatSolutionL_heatInitialDataL] at h
  refine h.trans ?_
  rw [← heatInitialDataL_fst_eq_euclideanParabolicOperatorL, ← heatInitialDataL_snd hα₁.le]
  gcongr

variable [DecidableEq ι] in
/-- **No Schauder constant for the heat equation is uniform in the horizon.** There is no `C` such
that `‖u‖ ≤ C (‖∂ₜu - Δu‖_{α,par} + ‖u(·, 0)‖_{2,α})` for every `u ∈ C_b^{2+α,1+α/2}` on
`[0, T] × ℝⁿ` and every `T > 0`. The Schauder estimate
`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL` is uniform only over
bounded horizons `T ≤ T₀`. -/
theorem not_exists_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTrace
    (hα : α ≤ 1) :
    ¬ ∃ C : ℝ, ∀ (T : ℝ≥0) (hT : (0 : ℝ) < T)
      (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT),
      ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα
          (fun i j ↦ HolderSpace.const ((1 : Matrix ι ι ℝ) i j)) 0 0 u‖ +
        ‖u.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩‖) := by
  rintro ⟨C, hC⟩
  -- The horizon `T = |C| + 1` exceeds `C`.
  obtain ⟨T, hTC⟩ : ∃ T : ℝ≥0, (T : ℝ) = |C| + 1 := ⟨⟨|C| + 1, by positivity⟩, rfl⟩
  have hT : (0 : ℝ) < T := by
    rw [hTC]
    positivity
  have h := le_of_forall_norm_le_mul_norm_euclideanParabolicOperatorL_add_norm_spatialTrace hα
    _ _ (hC T hT)
  linarith [le_abs_self C]

end TauCeti.Examples.ParabolicHorizon
