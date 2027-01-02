/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.Sobolev.Strip.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

/-!
# Pre-gluing Floer cylinders broken at an orbit

Let `(V, ω)` be a symplectic vector space, `H_t` a Hamiltonian and `J_t(y)` a family of
endomorphisms, and consider the Floer operator of the cylindrical datum `K = H_t dt`,

`F(w) = ∂s w + J_t(w) (∂t w - X_{H_t}(w))`

(`TauCeti.SymplecticForm.floerOperator`). A broken Floer trajectory consists of a solution `u`
whose loops converge to an orbit `x` as `s → +∞` and a solution `v` whose loops converge to the
same orbit as `s → -∞`. The first step of gluing such a pair is the *pre-glued map*

`w_R(s, t) = x(t) + ρ(s) (u(s + R, t) - x(t)) + ρ(-s) (v(s - R, t) - x(t))`

(`TauCeti.Floer.preglue`), where `ρ` is a fixed smooth cutoff equal to `1` on `(-∞, -1]` and to `0`
on `[1, ∞)` (`TauCeti.Floer.pregluingCutoff`). It agrees with the translate `u(· + R, ·)` for
`s ≤ -1` and with `v(· - R, ·)` for `s ≥ 1`, and interpolates between them through the orbit on the
neck `|s| ≤ 1`. The gluing theorem corrects `w_R` to an actual solution by a Newton iteration,
which needs the error `F(w_R)` to be small. This file proves that it is.

* **The Floer operator near a stationary cylinder.** For any map `w`, writing `ξ = w - x` and
  `Dξ = dw - (σ, τ) ↦ τ X_{H_t}(x(t))` for the derivative of `ξ` when `x` is an orbit,
  `‖F(w)‖ ≤ (1 + M) ‖Dξ‖ + M L ‖ξ‖` whenever `‖J_t(w)‖ ≤ M` and
  `‖X_{H_t}(w) - X_{H_t}(x)‖ ≤ L ‖ξ‖` (`TauCeti.SymplecticForm.norm_floerOperator_le`). So a map
  `C¹`-close to the stationary cylinder over `x` is an approximate solution.
* **The pre-glued map.** It is `Cⁿ` where `x`, `u` and `v` are
  (`TauCeti.Floer.contDiffAt_preglue`), differentiable where they are
  (`TauCeti.Floer.differentiableAt_preglue`), jointly continuous in the gluing parameter and the
  point when they are continuous (`TauCeti.Floer.continuous_uncurry_preglue`), and of period one in
  `t` when they are (`TauCeti.Floer.periodic_preglue`). Its loops converge uniformly at the two ends
  when those of `u` do as `s → -∞` and those of `v` as `s → ∞`, to the same limits
  (`TauCeti.Floer.tendstoUniformly_preglue_atBot`,
  `TauCeti.Floer.tendstoUniformly_preglue_atTop`). The difference of the pre-glued maps for
  two gluing parameters does not depend on `x` (`TauCeti.Floer.preglue_sub_preglue`), so it is `Cⁿ`
  and of period one in `t` when `u` and `v` are (`TauCeti.Floer.contDiff_preglue_sub_preglue`,
  `TauCeti.Floer.periodic_preglue_sub_preglue`). The pre-glued map takes values in a subspace
  wherever `x`, `u` and `v` do at the points it reads (`TauCeti.Floer.preglue_mem`), so
  it keeps the linear boundary conditions of strips. Its distance from `x` and the distance of its
  derivative from that of the stationary cylinder are controlled by those of `u` and `v`
  (`TauCeti.Floer.norm_preglue_sub_le`, `TauCeti.Floer.norm_fderiv_preglue_sub_le`). So the
  pre-glued maps converge to the stationary cylinder over `x` as `R → ∞`, uniformly on the neck
  (`TauCeti.Floer.tendstoUniformlyOn_preglue_setOf_abs_fst_le`), and the neck eventually lies in
  any open set containing the orbit (`TauCeti.Floer.eventually_preglue_mem_of_isOpen`). The
  estimate for the derivative
  bounds the derivative of `w_R` (`TauCeti.Floer.norm_fderiv_preglue_le`), so that it is bounded
  when those of `u` and `v` are and `w_R` is `C¹` and of period one in `t`
  (`TauCeti.Floer.exists_forall_norm_fderiv_preglue_le`); for the
  `t`-derivative no derivative of the cutoff enters
  (`TauCeti.Floer.norm_fderiv_preglue_apply_sub_le`), so bounds on the `t`-derivatives of `x`, `u`
  and `v` bound that of `w_R` uniformly in `R` (`TauCeti.Floer.norm_fderiv_preglue_apply_le`); in
  particular it is bounded independently of `R` when the `t`-derivatives of `u` and `v` are bounded
  and `x` is a periodic orbit (`TauCeti.SymplecticForm.exists_forall_norm_fderiv_preglue_apply_le`).
* **Reflection.** The point reflection `z ↦ -z` exchanges the two pieces: it turns the pre-glued map
  of `u` and `v` over `x` into that of `v(-z)` and `u(-z)` over `x(-t)`
  (`TauCeti.Floer.preglue_neg`).
* **Locality.** For `s < -1` the Floer operator of `w_R` is that of `u` at `(s + R, t)`, and for
  `s > 1` that of `v` at `(s - R, t)`
  (`TauCeti.SymplecticForm.floerOperator_preglue_of_lt_neg_one`,
  `TauCeti.SymplecticForm.floerOperator_preglue_of_one_lt`). If `u` and `v` are solutions, the
  error is supported in the neck (`TauCeti.SymplecticForm.floerOperator_preglue_eq_zero`), so a
  bound on the neck bounds it everywhere
  (`TauCeti.SymplecticForm.norm_floerOperator_preglue_le_of_floerOperator_eq_zero`).
* **The error on the neck.** On the neck, `‖F(w_R)‖` is bounded by a constant times the
  `C¹` distances of `u` from `x` at `s + R` and of `v` from `x` at `s - R`
  (`TauCeti.SymplecticForm.norm_floerOperator_preglue_le`).
* **Exponential smallness.** If `u` and `v` converge to `x` exponentially in `C¹`, at the rate `κ`,
  as finite-energy solutions at a nondegenerate orbit do, then the error on the neck is
  `O(e^{-κ R})` uniformly
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le`); the endomorphisms
  `J_t` need only be defined and continuous near the orbit (`TauCeti.SymplecticForm.`
  `exists_eventually_norm_floerOperator_preglue_le_of_continuousOn`). Where `u` and `v`
  solve the Floer equation the error vanishes off the neck, so the bound extends to every point
  at which `w_R` is a translate of a solution
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le_of_eqOn`), such as the
  points of a half-cylinder on which `u` is a solution; for solutions `u` and `v` on the whole
  cylinder it bounds the error on all of `ℝ × [0, 1]` (`TauCeti.SymplecticForm.`
  `exists_eventually_norm_floerOperator_preglue_le_of_floerOperator_eq_zero`). The same rates give
  the uniform convergence in `t` of `u`, `v` and their derivatives at the ends
  (`TauCeti.tendstoUniformly_ends_of_exp`), the form of the end hypotheses of the linear
  gluing estimates.
* **The error in `Lᵖ`.** Since the error of two solutions is supported in the neck, which has
  area `2`, its `Lᵖ` norm on `ℝ × [0, 1]` is also `O(e^{-κ R})`, uniformly in `1 ≤ p ≤ ∞`
  (`TauCeti.SymplecticForm.`
  `exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`); in particular
  the error lies in `Lᵖ` (`TauCeti.SymplecticForm.`
  `exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`, by
  `TauCeti.exists_eventually_memLp_and_toReal_eLpNorm_le`). This is the form of the error that
  the Newton iteration in `W^{1,p}` consumes. Both rest on the
  bound of the error on the neck in `Lᵖ` (`TauCeti.SymplecticForm.`
  `eLpNorm_indicator_floerOperator_preglue_le`), which also serves data that are
  cylindrical only near the neck. The error is measurable because the Floer operator of a
  continuous map is (`TauCeti.SymplecticForm.aestronglyMeasurable_floerOperator`).

Estimates are stated on the fundamental domain `t ∈ [0, 1]` of the cylinder, so they assume no
periodicity. The construction is local in the cylindrical coordinates, so it applies equally at a
cylindrical end of a pair of pants, where the perturbation is `H_t dt`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing`). The Sobolev setting, the right
inverse of the linearized operator and the Newton iteration are not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Chapter 10, on the
  pre-gluing construction for pseudoholomorphic curves and its error estimate.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The Floer operator near a stationary cylinder -/

namespace SymplecticForm

variable [FiniteDimensional ℝ V]

/-- The Floer operator of the cylindrical datum `K = H_t dt`, written in terms of `ξ = w - x` and
`Dξ = dw - (σ, τ) ↦ τ X_{H_t}(x(t))`. -/
private theorem floerOperator_eq_sub (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (x : ℝ → V) (w : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerOperator J (fun _ _ ↦ 0) (fun p ↦ H p.2) w z =
      (fderiv ℝ w z - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))) (1, 0) +
        J z (w z) ((fderiv ℝ w z -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))) (0, 1) -
          (ω.hamiltonianVectorField (H z.2) (w z) - ω.hamiltonianVectorField (H z.2) (x z.2))) := by
  simp only [floerOperator_def, hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq, _root_.sub_apply, smulRight_apply,
    coe_snd', zero_smul, one_smul]
  congr 2
  abel

/-- **The Floer operator near a stationary cylinder.** For the cylindrical datum `K = H_t dt`, let
`w` be any map and `x` any loop, and put `ξ = w - x` and `Dξ = dw - (σ, τ) ↦ τ X_{H_t}(x(t))`, the
derivative of `ξ` when `x` is an orbit. If `‖J_z(w z)‖ ≤ M` and
`‖X_{H_t}(w z) - X_{H_t}(x t)‖ ≤ L ‖ξ z‖` at `z = (s, t)`, then
`‖F(w)(z)‖ ≤ (1 + M) ‖Dξ(z)‖ + M L ‖ξ(z)‖`. -/
theorem norm_floerOperator_le (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {H : ℝ → V → ℝ} {x : ℝ → V} {w : ℝ × ℝ → V} {z : ℝ × ℝ} {M L : ℝ}
    (hJ : ‖J z (w z)‖ ≤ M)
    (hX : ‖ω.hamiltonianVectorField (H z.2) (w z) - ω.hamiltonianVectorField (H z.2) (x z.2)‖ ≤
      L * ‖w z - x z.2‖) :
    ‖ω.floerOperator J (fun _ _ ↦ 0) (fun p ↦ H p.2) w z‖ ≤
      (1 + M) *
          ‖fderiv ℝ w z - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖ +
        M * (L * ‖w z - x z.2‖) := by
  set D := fderiv ℝ w z - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))
  have hM : 0 ≤ M := (norm_nonneg _).trans hJ
  have h10 : ‖D (1, 0)‖ ≤ ‖D‖ := by simpa using D.le_opNorm (1, 0)
  have h01 : ‖D (0, 1)‖ ≤ ‖D‖ := by simpa using D.le_opNorm (0, 1)
  rw [floerOperator_eq_sub]
  calc _ ≤ ‖D (1, 0)‖ + M * (‖D (0, 1)‖ + L * ‖w z - x z.2‖) :=
        norm_add_le_of_le le_rfl (((J z (w z)).le_opNorm _).trans
          (mul_le_mul hJ (norm_sub_le_of_le le_rfl hX) (norm_nonneg _) hM))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h01 hM]

end SymplecticForm

/-! ### The pre-glued map -/

namespace Floer

/-- The cutoff function of pre-gluing: smooth, with values in `[0, 1]`, equal to `1` on `(-∞, -1]`
and to `0` on `[1, ∞)`. -/
noncomputable def pregluingCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition ((1 - s) / 2)

/-- The cutoff is `1` on `(-∞, -1]`. -/
theorem pregluingCutoff_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : pregluingCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cutoff is `0` on `[1, ∞)`. -/
theorem pregluingCutoff_of_one_le {s : ℝ} (hs : 1 ≤ s) : pregluingCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cutoff is nonnegative. -/
theorem pregluingCutoff_nonneg (s : ℝ) : 0 ≤ pregluingCutoff s :=
  Real.smoothTransition.nonneg _

/-- The cutoff is at most `1`. -/
theorem pregluingCutoff_le_one (s : ℝ) : pregluingCutoff s ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cutoff is smooth. -/
theorem contDiff_pregluingCutoff {n : ℕ∞} : ContDiff ℝ n pregluingCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The cutoff is locally constant, so has zero derivative, off `[-1, 1]`. -/
theorem deriv_pregluingCutoff_of_one_lt_abs {s : ℝ} (hs : 1 < |s|) :
    deriv pregluingCutoff s = 0 := by
  rcases lt_abs.1 hs with hs | hs
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ 0), deriv_const]
    exact (eventually_gt_nhds hs).mono fun _ h ↦ pregluingCutoff_of_one_le h.le
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ ↦ 1), deriv_const]
    exact (eventually_lt_nhds (by linarith : s < -1)).mono fun _ h ↦
      pregluingCutoff_of_le_neg_one h.le

/-- The derivative of the cutoff is bounded. -/
theorem exists_abs_deriv_pregluingCutoff_le : ∃ B, ∀ s, |deriv pregluingCutoff s| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_pregluingCutoff (n := 1)).continuous_deriv_one.continuousOn
  refine ⟨B, fun s ↦ ?_⟩
  by_cases hs : 1 < |s|
  · rw [deriv_pregluingCutoff_of_one_lt_abs hs, abs_zero]
    exact (norm_nonneg _).trans (hB 0 ⟨by norm_num, by norm_num⟩)
  · simpa using hB s (abs_le.1 (not_lt.1 hs))

/-- **The pre-glued map** of a map `u`, asymptotic to the loop `x` as `s → +∞`, and a map `v`,
asymptotic to `x` as `s → -∞`, with gluing parameter `R`:
`w_R(s, t) = x(t) + ρ(s) (u(s + R, t) - x(t)) + ρ(-s) (v(s - R, t) - x(t))` for the cutoff
`ρ = pregluingCutoff`. It is `u(s + R, t)` for `s ≤ -1` and `v(s - R, t)` for `s ≥ 1`. -/
noncomputable def preglue (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) (z : ℝ × ℝ) : V :=
  x z.2 + pregluingCutoff z.1 • (u (z + (R, 0)) - x z.2) +
    pregluingCutoff (-z.1) • (v (z - (R, 0)) - x z.2)

variable {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} {z : ℝ × ℝ}

/-- The pre-glued map minus the stationary cylinder over `x` is the cut-off sum of `u - x` and
`v - x`, translated by `∓R`. -/
theorem preglue_sub (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) (z : ℝ × ℝ) :
    preglue x u v R z - x z.2 = pregluingCutoff z.1 • (u (z + (R, 0)) - x z.2) +
      pregluingCutoff (-z.1) • (v (z - (R, 0)) - x z.2) := by
  rw [preglue]
  abel

/-- **The difference of two pre-glued maps** of the same maps does not see the orbit `x`: it is the
cut-off sum of the differences of the translates of `u` and `v`. -/
theorem preglue_sub_preglue (x : ℝ → V) (u v : ℝ × ℝ → V) (R R' : ℝ) (z : ℝ × ℝ) :
    preglue x u v R z - preglue x u v R' z =
      pregluingCutoff z.1 • (u (z + (R, 0)) - u (z + (R', 0))) +
        pregluingCutoff (-z.1) • (v (z - (R, 0)) - v (z - (R', 0))) := by
  rw [← sub_sub_sub_cancel_right _ _ (x z.2), preglue_sub, preglue_sub]
  simp only [smul_sub]
  abel

/-- The pre-glued map of the constant maps `0` through the constant loop `0` is `0`. -/
@[simp]
theorem preglue_zero (R : ℝ) :
    preglue (fun _ ↦ (0 : V)) (fun _ ↦ 0) (fun _ ↦ 0) R = fun _ ↦ 0 := by
  funext z
  simp [preglue]

/-- Two pre-glued cylinders through the same loop agree at `z` when their first maps agree at the
point `z + (R, 0)` that the pre-gluing reads. -/
theorem preglue_congr_left {u' : ℝ × ℝ → V} (h : u (z + (R, 0)) = u' (z + (R, 0))) :
    preglue x u v R z = preglue x u' v R z := by
  rw [preglue, preglue, h]

/-- Where both translated pieces are the stationary cylinder over `x`, so is the pre-glued map:
if `u(s + R, t) = x(t)` and `v(s - R, t) = x(t)`, then `w_R(s, t) = x(t)`. -/
theorem preglue_eq_of_eq (hu : u (z + (R, 0)) = x z.2) (hv : v (z - (R, 0)) = x z.2) :
    preglue x u v R z = x z.2 := by
  rw [← sub_eq_zero, preglue_sub, hu, hv]
  simp

/-- **The pre-glued map preserves a linear boundary condition.** If `x(t)`, `u(s + R, t)` and
`v(s - R, t)` lie in a subspace `F`, so does `w_R(s, t)`, a linear combination of them. So strips
broken at a chord with boundary values in two subspaces pre-glue to a strip with the same boundary
values. -/
theorem preglue_mem {F : Submodule ℝ V} (hx : x z.2 ∈ F) (hu : u (z + (R, 0)) ∈ F)
    (hv : v (z - (R, 0)) ∈ F) : preglue x u v R z ∈ F :=
  F.add_mem (F.add_mem hx (F.smul_mem _ (F.sub_mem hu hx))) (F.smul_mem _ (F.sub_mem hv hx))

/-- For `s ≤ -1` the pre-glued map is the translate `u(s + R, t)`. -/
theorem preglue_of_le_neg_one (hz : z.1 ≤ -1) : preglue x u v R z = u (z + (R, 0)) := by
  rw [preglue, pregluingCutoff_of_le_neg_one hz, pregluingCutoff_of_one_le (by linarith)]
  simp

/-- For `s ≥ 1` the pre-glued map is the translate `v(s - R, t)`. -/
theorem preglue_of_one_le (hz : 1 ≤ z.1) : preglue x u v R z = v (z - (R, 0)) := by
  rw [preglue, pregluingCutoff_of_one_le hz, pregluingCutoff_of_le_neg_one (by linarith)]
  simp

/-- **Pre-gluing and the point reflection.** The reflection `z ↦ -z` exchanges the two pieces of a
pre-glued map: `w_R(-z)` is the pre-glued map of the reflected pieces `v(-z)` and `u(-z)`, in this
order, over the reversed loop `x(-t)`. -/
theorem preglue_neg (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) (z : ℝ × ℝ) :
    preglue x u v R (-z) =
      preglue (fun t ↦ x (-t)) (fun z ↦ v (-z)) (fun z ↦ u (-z)) R z := by
  have h₁ : -(z + (R, 0)) = -z - (R, 0) := neg_add' _ _
  have h₂ : -(z - (R, 0)) = -z + (R, 0) := by rw [neg_sub', sub_neg_eq_add]
  simp only [preglue, h₁, h₂, Prod.fst_neg, Prod.snd_neg, neg_neg]
  abel

/-- The pre-glued map of an orbit `x` and of maps `u` and `v` of period one in `t` has period one
in `t`. -/
theorem periodic_preglue (hx : Periodic x 1) (hu : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (s : ℝ) :
    Periodic (fun t ↦ preglue x u v R (s, t)) 1 := fun t ↦ by
  simp only [preglue, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, hx t, hu (s + R) t,
    hv (s - R) t]

/-- The difference of the pre-glued maps for two gluing parameters has period one in `t` when `u`
and `v` have, whatever the loop `x`. -/
theorem periodic_preglue_sub_preglue (x : ℝ → V) (hu : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (R R' s : ℝ) :
    Periodic (fun t ↦ preglue x u v R (s, t) - preglue x u v R' (s, t)) 1 := fun t ↦ by
  simp only [preglue_sub_preglue, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, hu _ t,
    hv _ t]

/-- Near a point with `s < -1` the pre-glued map agrees with the translate of `u`. -/
theorem preglue_eventuallyEq_of_lt_neg_one (hz : z.1 < -1) :
    preglue x u v R =ᶠ[𝓝 z] fun p ↦ u (p + (R, 0)) :=
  (continuous_fst.continuousAt.eventually_lt continuousAt_const hz).mono fun _ hp ↦
    preglue_of_le_neg_one (le_of_lt hp)

/-- Near a point with `s > 1` the pre-glued map agrees with the translate of `v`. -/
theorem preglue_eventuallyEq_of_one_lt (hz : 1 < z.1) :
    preglue x u v R =ᶠ[𝓝 z] fun p ↦ v (p - (R, 0)) :=
  (continuousAt_const.eventually_lt continuous_fst.continuousAt hz).mono fun _ hp ↦
    preglue_of_one_le (le_of_lt hp)

/-- For `s < -1` the derivative of the pre-glued map is that of `u` at `(s + R, t)`. -/
theorem fderiv_preglue_of_lt_neg_one (hz : z.1 < -1) :
    fderiv ℝ (preglue x u v R) z = fderiv ℝ u (z + (R, 0)) := by
  rw [(preglue_eventuallyEq_of_lt_neg_one hz).fderiv_eq, fderiv_comp_add_right]

/-- For `s > 1` the derivative of the pre-glued map is that of `v` at `(s - R, t)`. -/
theorem fderiv_preglue_of_one_lt (hz : 1 < z.1) :
    fderiv ℝ (preglue x u v R) z = fderiv ℝ v (z - (R, 0)) := by
  rw [(preglue_eventuallyEq_of_one_lt hz).fderiv_eq, fderiv_comp_sub]

/-- The pre-glued map is `Cⁿ` in the gluing parameter `R` and the point `z = (s, t)` together, when
`x` is `Cⁿ` at `t`, `u` at `z + (R, 0)` and `v` at `z - (R, 0)`. -/
theorem contDiffAt_uncurry_preglue {n : ℕ∞} {p : ℝ × (ℝ × ℝ)} (hx : ContDiffAt ℝ n x p.2.2)
    (hu : ContDiffAt ℝ n u (p.2 + (p.1, 0))) (hv : ContDiffAt ℝ n v (p.2 - (p.1, 0))) :
    ContDiffAt ℝ n (uncurry (preglue x u v)) p := by
  have hs : ContDiff ℝ n fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 := contDiff_fst.comp contDiff_snd
  have hR : ContDiff ℝ n fun p : ℝ × (ℝ × ℝ) ↦ (p.1, (0 : ℝ)) := contDiff_fst.prodMk contDiff_const
  have hx' : ContDiffAt ℝ n (fun p : ℝ × (ℝ × ℝ) ↦ x p.2.2) p :=
    hx.comp p (contDiff_snd.comp contDiff_snd).contDiffAt
  exact (hx'.add ((contDiff_pregluingCutoff.comp hs).contDiffAt.smul
    ((hu.comp p (contDiff_snd.add hR).contDiffAt).sub hx'))).add
    ((contDiff_pregluingCutoff.comp hs.neg).contDiffAt.smul
      ((hv.comp p (contDiff_snd.sub hR).contDiffAt).sub hx'))

/-- The pre-glued map is `Cⁿ` at `z = (s, t)` when `x` is `Cⁿ` at `t`, `u` at `z + (R, 0)` and
`v` at `z - (R, 0)`. -/
theorem contDiffAt_preglue {n : ℕ∞} (hx : ContDiffAt ℝ n x z.2)
    (hu : ContDiffAt ℝ n u (z + (R, 0))) (hv : ContDiffAt ℝ n v (z - (R, 0))) :
    ContDiffAt ℝ n (preglue x u v R) z :=
  (contDiffAt_uncurry_preglue (p := (R, z)) hx hu hv).comp z
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The pre-glued map of `Cⁿ` maps is `Cⁿ`. -/
theorem contDiff_preglue {n : ℕ∞} (hx : ContDiff ℝ n x) (hu : ContDiff ℝ n u)
    (hv : ContDiff ℝ n v) : ContDiff ℝ n (preglue x u v R) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_preglue hx.contDiffAt hu.contDiffAt hv.contDiffAt

/-- The difference of the pre-glued maps of `Cⁿ` maps `u` and `v` for two gluing parameters is
`Cⁿ`, whatever the loop `x`. -/
theorem contDiff_preglue_sub_preglue {n : ℕ∞} (x : ℝ → V) (hu : ContDiff ℝ n u)
    (hv : ContDiff ℝ n v) (R R' : ℝ) :
    ContDiff ℝ n fun z ↦ preglue x u v R z - preglue x u v R' z := by
  -- The difference does not see the loop, so it is that of the pre-glued maps through `0`.
  convert (contDiff_preglue (x := fun _ ↦ (0 : V)) (R := R) contDiff_const hu hv).sub
    (contDiff_preglue (x := fun _ ↦ (0 : V)) (R := R') contDiff_const hu hv) using 1
  funext z
  rw [preglue_sub_preglue, preglue_sub_preglue]

/-- The pre-glued map is differentiable at `z = (s, t)` when `x` is differentiable at `t`, `u` at
`z + (R, 0)` and `v` at `z - (R, 0)`. -/
theorem differentiableAt_preglue (hx : DifferentiableAt ℝ x z.2)
    (hu : DifferentiableAt ℝ u (z + (R, 0))) (hv : DifferentiableAt ℝ v (z - (R, 0))) :
    DifferentiableAt ℝ (preglue x u v R) z := by
  have hρ : Differentiable ℝ pregluingCutoff :=
    (contDiff_pregluingCutoff (n := 1)).differentiable one_ne_zero
  have hx' : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ x p.2) z := hx.comp z differentiableAt_snd
  exact (hx'.add ((hρ.comp differentiable_fst).differentiableAt.smul
    ((hu.comp z (differentiableAt_id.add_const _)).sub hx'))).add
    ((hρ.comp differentiable_fst.neg).differentiableAt.smul
      ((hv.comp z (differentiableAt_id.sub_const _)).sub hx'))

/-- The pre-glued map of differentiable maps is differentiable. -/
theorem differentiable_preglue (hx : Differentiable ℝ x) (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) : Differentiable ℝ (preglue x u v R) := fun _ ↦
  differentiableAt_preglue (hx _) (hu _) (hv _)

/-- The pre-glued map is continuous in the gluing parameter and the point together. -/
theorem continuous_uncurry_preglue (hx : Continuous x) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun p : ℝ × (ℝ × ℝ) ↦ preglue x u v p.1 p.2 := by
  have h (p : ℝ × (ℝ × ℝ)) := (sub_eq_iff_eq_add.1 (preglue_sub x u v p.1 p.2))
  have hρ : Continuous pregluingCutoff := (contDiff_pregluingCutoff (n := 0)).continuous
  simp only [h]
  fun_prop

/-- The pre-glued map has the same limit as `u` at the negative end. -/
theorem tendstoUniformly_preglue_atBot {x₀ : ℝ → V}
    (hu : TendstoUniformly (fun s t ↦ u (s, t)) x₀ atBot) :
    TendstoUniformly (fun s t ↦ preglue x u v R (s, t)) x₀ atBot := by
  rw [← tendstoUniformlyOn_univ] at hu ⊢
  refine ((tendstoUniformlyOn_atBot_comp_add_const_iff R).2 hu).congr ?_
  filter_upwards [eventually_le_atBot (-1)] with s hs t _
  simp [preglue_of_le_neg_one (z := (s, t)) hs]

/-- The pre-glued map has the same limit as `v` at the positive end. -/
theorem tendstoUniformly_preglue_atTop {x₁ : ℝ → V}
    (hv : TendstoUniformly (fun s t ↦ v (s, t)) x₁ atTop) :
    TendstoUniformly (fun s t ↦ preglue x u v R (s, t)) x₁ atTop := by
  rw [← tendstoUniformlyOn_univ] at hv ⊢
  refine ((tendstoUniformlyOn_atTop_comp_add_const_iff (-R)).2 hv).congr ?_
  filter_upwards [eventually_ge_atTop 1] with s hs t _
  simp [preglue_of_one_le (z := (s, t)) hs, sub_eq_add_neg]

/-- Scaling by a value of the cutoff does not increase norms. -/
private theorem norm_pregluingCutoff_smul_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (s : ℝ) (y : E) : ‖pregluingCutoff s • y‖ ≤ ‖y‖ := by
  rw [norm_smul, Real.norm_of_nonneg (pregluingCutoff_nonneg s)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pregluingCutoff_le_one s)

/-- The pre-glued map is within `‖u(s + R, t) - x(t)‖ + ‖v(s - R, t) - x(t)‖` of the loop `x`. -/
theorem norm_preglue_sub_le :
    ‖preglue x u v R z - x z.2‖ ≤ ‖u (z + (R, 0)) - x z.2‖ + ‖v (z - (R, 0)) - x z.2‖ := by
  rw [preglue_sub]
  exact norm_add_le_of_le (norm_pregluingCutoff_smul_le _ _) (norm_pregluingCutoff_smul_le _ _)

/-- **On the neck the pre-glued maps converge to the stationary cylinder over `x`, for the times in
a set.** If the loops of `u` converge to `x` as `s → ∞` and those of `v` as `s → -∞`, uniformly for
the times in `T`, then the pre-glued maps converge to `(s, t) ↦ x(t)` as `R → ∞`, uniformly on
`[-c, c] × T` for every `c`. -/
theorem tendstoUniformlyOn_preglue_Icc_prod {T : Set ℝ}
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop T)
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot T) (c : ℝ) :
    TendstoUniformlyOn (fun R ↦ preglue x u v R) (fun z ↦ x z.2) atTop (Icc (-c) c ×ˢ T) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨s₁, hs₁⟩ :=
    eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hux (ε / 2) (half_pos hε))
  obtain ⟨s₂, hs₂⟩ :=
    eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hvx (ε / 2) (half_pos hε))
  filter_upwards [eventually_ge_atTop (s₁ + c), eventually_ge_atTop (c - s₂)] with R hR₁ hR₂ z hz
  obtain ⟨⟨hz₁, hz₂⟩, hzT⟩ := hz
  have hu := hs₁ (z.1 + R) (by linarith) z.2 hzT
  have hv := hs₂ (z.1 - R) (by linarith) z.2 hzT
  rw [dist_eq_norm'] at hu hv ⊢
  refine norm_preglue_sub_le.trans_lt ?_
  rw [show z + (R, 0) = (z.1 + R, z.2) by ext <;> simp,
    show z - (R, 0) = (z.1 - R, z.2) by ext <;> simp]
  linarith

/-- **On the neck the pre-glued maps converge to the stationary cylinder over `x`.** If the loops of
`u` converge uniformly to `x` as `s → ∞` and those of `v` as `s → -∞`, then the pre-glued maps
converge to `(s, t) ↦ x(t)` as `R → ∞`, uniformly on `|s| ≤ c` for every `c`. -/
theorem tendstoUniformlyOn_preglue_setOf_abs_fst_le
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot) (c : ℝ) :
    TendstoUniformlyOn (fun R ↦ preglue x u v R) (fun z ↦ x z.2) atTop {z | |z.1| ≤ c} :=
  (tendstoUniformlyOn_preglue_Icc_prod (tendstoUniformlyOn_univ.2 hux)
    (tendstoUniformlyOn_univ.2 hvx) c).mono fun z hz ↦ ⟨abs_le.1 hz, mem_univ z.2⟩

/-- **The neck stays near the orbit.** Let `x` be a loop whose values at the times in `T` form a
compact subset of an open set `O`, and let the loops of `u` converge to `x` as `s → ∞` and those of
`v` as `s → -∞`, uniformly for the times in `T`. Then for every large gluing parameter `R` the
pre-glued map takes values in `O` on `[-c, c] × T`. -/
theorem eventually_preglue_mem_of_isOpen {T : Set ℝ} {O : Set V} (hO : IsOpen O)
    (hT : IsCompact (x '' T)) (hxO : ∀ t ∈ T, x t ∈ O)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop T)
    (hvx : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot T) (c : ℝ) :
    ∀ᶠ R in atTop, ∀ z ∈ Icc (-c) c ×ˢ T, preglue x u v R z ∈ O := by
  obtain ⟨δ, hδ, hδO⟩ := hT.exists_thickening_subset_open hO (image_subset_iff.2 hxO)
  refine (Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_preglue_Icc_prod hux hvx c) δ
    hδ).mono fun R hR z hz ↦ hδO (Metric.mem_thickening_iff.2 ⟨x z.2, mem_image_of_mem x hz.2, ?_⟩)
  rw [dist_comm]
  exact hR z hz

/-- The derivative of `p ↦ f(p + (c, 0)) - x(p.2)` at `z`, for `f` differentiable at `z + (c, 0)`
and `x` with derivative `x'` at `z.2`. -/
private theorem hasFDerivAt_comp_add_sub {f : ℝ × ℝ → V} {x' : V} {c : ℝ}
    (hx : HasDerivAt x x' z.2) (hf : DifferentiableAt ℝ f (z + (c, 0))) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f (p + (c, 0)) - x p.2)
      (fderiv ℝ f (z + (c, 0)) - (snd ℝ ℝ ℝ).smulRight x') z :=
  ((hasFDerivAt_comp_add_right (c, 0)).2 hf.hasFDerivAt).sub hx.hasFDerivAt_comp_snd

/-- The derivative of `p ↦ ρ(a p.1)` at `z`, for the cutoff `ρ` and a real `a`. -/
private theorem hasFDerivAt_pregluingCutoff_comp (a : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ pregluingCutoff (a * p.1))
      ((a * deriv pregluingCutoff (a * z.1)) • fst ℝ ℝ ℝ) z := by
  have hρ : HasDerivAt pregluingCutoff (deriv pregluingCutoff (a * z.1)) (a * z.1) :=
    (contDiff_pregluingCutoff (n := 1).differentiable one_ne_zero _).hasDerivAt
  refine (hρ.hasFDerivAt.comp z ((hasFDerivAt_fst (p := z)).const_mul a)).congr_fderiv ?_
  ext <;> simp [mul_comm]

/-- The derivative of the pre-glued map at `z = (s, t)`, for `x` with derivative `x'` at `t`,
`u` differentiable at `z + (R, 0)` and `v` at `z - (R, 0)`. -/
private theorem hasFDerivAt_preglue {x' : V} (hx : HasDerivAt x x' z.2)
    (hu : DifferentiableAt ℝ u (z + (R, 0))) (hv : DifferentiableAt ℝ v (z - (R, 0))) :
    HasFDerivAt (preglue x u v R) ((snd ℝ ℝ ℝ).smulRight x' +
      (pregluingCutoff z.1 • (fderiv ℝ u (z + (R, 0)) - (snd ℝ ℝ ℝ).smulRight x') +
        (deriv pregluingCutoff z.1 • fst ℝ ℝ ℝ).smulRight (u (z + (R, 0)) - x z.2)) +
      (pregluingCutoff (-z.1) • (fderiv ℝ v (z - (R, 0)) - (snd ℝ ℝ ℝ).smulRight x') +
        (-deriv pregluingCutoff (-z.1) • fst ℝ ℝ ℝ).smulRight (v (z - (R, 0)) - x z.2))) z := by
  have hzR : z + (-R, 0) = z - (R, 0) := by ext <;> simp [sub_eq_add_neg]
  have hw := (hx.hasFDerivAt_comp_snd.add ((hasFDerivAt_pregluingCutoff_comp 1).smul
    (hasFDerivAt_comp_add_sub (c := R) hx hu))).add
    ((hasFDerivAt_pregluingCutoff_comp (-1)).smul
      (hasFDerivAt_comp_add_sub (c := -R) hx (hzR ▸ hv)))
  have hpre : preglue x u v R = (fun p : ℝ × ℝ ↦ x p.2) +
      (fun p : ℝ × ℝ ↦ pregluingCutoff (1 * p.1)) • (fun p : ℝ × ℝ ↦ u (p + (R, 0)) - x p.2) +
      (fun p : ℝ × ℝ ↦ pregluingCutoff (-1 * p.1)) •
        (fun p : ℝ × ℝ ↦ v (p + (-R, 0)) - x p.2) := by
    funext p
    simp [preglue, sub_eq_add_neg]
  rw [hpre]
  refine hw.congr_fderiv ?_
  simp [hzR]

/-- **The derivative of the pre-glued map.** Measured against the derivative
`(σ, τ) ↦ τ x'(t)` of the stationary cylinder over `x`, the derivative of the pre-glued map is
bounded by the corresponding distances of `u` at `(s + R, t)` and of `v` at `(s - R, t)`, the
cutoff derivatives weighting the distances `‖u - x‖` and `‖v - x‖`. -/
theorem norm_fderiv_preglue_sub_le {x' : V} (hx : HasDerivAt x x' z.2)
    (hu : DifferentiableAt ℝ u (z + (R, 0))) (hv : DifferentiableAt ℝ v (z - (R, 0))) :
    ‖fderiv ℝ (preglue x u v R) z - (snd ℝ ℝ ℝ).smulRight x'‖ ≤
      |deriv pregluingCutoff z.1| * ‖u (z + (R, 0)) - x z.2‖ +
        ‖fderiv ℝ u (z + (R, 0)) - (snd ℝ ℝ ℝ).smulRight x'‖ +
      (|deriv pregluingCutoff (-z.1)| * ‖v (z - (R, 0)) - x z.2‖ +
        ‖fderiv ℝ v (z - (R, 0)) - (snd ℝ ℝ ℝ).smulRight x'‖) := by
  have hfst (c : ℝ) (y : V) : ‖(c • fst ℝ ℝ ℝ).smulRight y‖ ≤ |c| * ‖y‖ := by
    rw [norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (norm_fst_le ℝ ℝ ℝ))
      (norm_nonneg _)
  have hρ := norm_pregluingCutoff_smul_le (E := ℝ × ℝ →L[ℝ] V)
  rw [(hasFDerivAt_preglue hx hu hv).fderiv, add_assoc, add_sub_cancel_left]
  refine (norm_add_le_of_le (norm_add_le_of_le (hρ _ _) (hfst _ _))
    (norm_add_le_of_le (hρ _ _) (hfst _ _))).trans_eq ?_
  simp only [abs_neg]
  ring

/-- **A bound on the derivative of the pre-glued map.** If the derivative `(σ, τ) ↦ τ x'` of the
stationary cylinder is at most `D`, the derivatives of `u` at `(s + R, t)` and of `v` at
`(s - R, t)` are at most `Bu` and `Bv`, and the cutoff terms of `norm_fderiv_preglue_sub_le` are at
most `E₁` and `E₂`, then the derivative of the pre-glued map at `(s, t)` is at most
`D + (E₁ + (Bu + D)) + (E₂ + (Bv + D))`. -/
theorem norm_fderiv_preglue_le {x' : V} (hx : HasDerivAt x x' z.2)
    (hu : DifferentiableAt ℝ u (z + (R, 0))) (hv : DifferentiableAt ℝ v (z - (R, 0)))
    {D Bu Bv E₁ E₂ : ℝ} (hD : ‖(snd ℝ ℝ ℝ).smulRight x'‖ ≤ D)
    (hBu : ‖fderiv ℝ u (z + (R, 0))‖ ≤ Bu) (hBv : ‖fderiv ℝ v (z - (R, 0))‖ ≤ Bv)
    (hE₁ : |deriv pregluingCutoff z.1| * ‖u (z + (R, 0)) - x z.2‖ ≤ E₁)
    (hE₂ : |deriv pregluingCutoff (-z.1)| * ‖v (z - (R, 0)) - x z.2‖ ≤ E₂) :
    ‖fderiv ℝ (preglue x u v R) z‖ ≤ D + (E₁ + (Bu + D)) + (E₂ + (Bv + D)) := by
  have h := norm_fderiv_preglue_sub_le hx hu hv
  calc ‖fderiv ℝ (preglue x u v R) z‖ ≤ ‖(snd ℝ ℝ ℝ).smulRight x'‖ +
        ‖fderiv ℝ (preglue x u v R) z - (snd ℝ ℝ ℝ).smulRight x'‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ D + (E₁ + (Bu + D) + (E₂ + (Bv + D))) := by
        gcongr
        exact h.trans (add_le_add (add_le_add hE₁ ((norm_sub_le _ _).trans (add_le_add hBu hD)))
          (add_le_add hE₂ ((norm_sub_le _ _).trans (add_le_add hBv hD))))
    _ = D + (E₁ + (Bu + D)) + (E₂ + (Bv + D)) := by ring

/-- **The `t`-derivative of the pre-glued map.** Measured against the derivative `x'(t)` of the
loop, the `t`-derivative of the pre-glued map is bounded by the corresponding distances of the
`t`-derivatives of `u` at `(s + R, t)` and of `v` at `(s - R, t)`. Unlike the full derivative
(`norm_fderiv_preglue_sub_le`), it involves no derivative of the cutoff, which depends on `s`
alone. -/
theorem norm_fderiv_preglue_apply_sub_le {x' : V} (hx : HasDerivAt x x' z.2)
    (hu : DifferentiableAt ℝ u (z + (R, 0))) (hv : DifferentiableAt ℝ v (z - (R, 0))) :
    ‖fderiv ℝ (preglue x u v R) z stdComplexLineImag - x'‖ ≤
      ‖fderiv ℝ u (z + (R, 0)) stdComplexLineImag - x'‖ +
        ‖fderiv ℝ v (z - (R, 0)) stdComplexLineImag - x'‖ := by
  rw [(hasFDerivAt_preglue hx hu hv).fderiv]
  simp only [add_apply, smul_apply, smulRight_apply, sub_apply, coe_snd', coe_fst',
    stdComplexLineImag_fst, stdComplexLineImag_snd, one_smul, smul_zero, zero_smul, add_zero]
  rw [add_assoc, add_sub_cancel_left]
  exact norm_add_le_of_le (norm_pregluingCutoff_smul_le _ _) (norm_pregluingCutoff_smul_le _ _)

/-- **A bound on the `t`-derivative of the pre-glued map.** If the derivative `x'(t)` of the loop
is at most `Bx` and the `t`-derivatives of `u` at `(s + R, t)` and of `v` at `(s - R, t)` are at
most `B`, then the `t`-derivative of the pre-glued map at `(s, t)` is at most `2 B + 3 Bx`, for
every gluing parameter `R`. -/
theorem norm_fderiv_preglue_apply_le {x' : V} {B Bx : ℝ} (hx : HasDerivAt x x' z.2)
    (hu : DifferentiableAt ℝ u (z + (R, 0))) (hv : DifferentiableAt ℝ v (z - (R, 0)))
    (hx' : ‖x'‖ ≤ Bx) (huB : ‖fderiv ℝ u (z + (R, 0)) (0, 1)‖ ≤ B)
    (hvB : ‖fderiv ℝ v (z - (R, 0)) (0, 1)‖ ≤ B) :
    ‖fderiv ℝ (preglue x u v R) z (0, 1)‖ ≤ 2 * B + 3 * Bx := by
  have h := norm_fderiv_preglue_apply_sub_le hx hu hv
  rw [stdComplexLineImag_eq] at h
  have h₁ := norm_sub_norm_le (fderiv ℝ (preglue x u v R) z (0, 1)) x'
  have h₂ := norm_sub_le (fderiv ℝ u (z + (R, 0)) (0, 1)) x'
  have h₃ := norm_sub_le (fderiv ℝ v (z - (R, 0)) (0, 1)) x'
  linarith

/-- **The derivative of the pre-glued map beyond `-1`, uniformly in `R`.** Let `u` be
differentiable on the half-cylinder `s > 0` with derivative at most `Bu` there, and `v`
differentiable with derivative at most `Bv`, and let `x` be a loop with derivative `X`. Suppose
that `u` converges to `x` in `C¹` as `s → ∞`, and `v` to `x` in `C⁰` as `s → -∞`, at an exponential
rate, uniformly for `t ∈ [0, 1]`. Then for every large `R` the derivative of the pre-glued map
`preglue x u v R` at `ζ - (R, 0)` is bounded independently of `R`, for every `ζ` with
`ζ.1 ≥ R - 1` and `ζ.2 ∈ [0, 1]`: at such points the pre-glued map only reads `u` on `s ≥ R - 1`,
where its derivative is bounded, and the cutoff derivative only meets `u` and `v` on the neck,
where they are near `x`. -/
theorem exists_eventually_forall_norm_fderiv_preglue_le {X : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t) t) (hu : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → DifferentiableAt ℝ u ζ)
    (hv : Differentiable ℝ v) {Bu Bv C κ : ℝ} (hκ : 0 ≤ κ)
    (huB : ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ‖fderiv ℝ u ζ‖ ≤ Bu) (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ Bv)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s)) :
    ∃ D', ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ (preglue x u v R) (ζ - (R, 0))‖ ≤ D' := by
  obtain ⟨Bc, hBc⟩ := exists_abs_deriv_pregluingCutoff_le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hux.and (hdux.and (eventually_ge_atTop 1)))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 hvx
  -- The exponential bounds are at most `|C|` where their exponent is nonpositive.
  have hCe {a : ℝ} (ha : a ≤ 0) : C * Real.exp a ≤ |C| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos a).le).trans
      (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ha))
  -- The derivative `X` of the loop is bounded on `[0, 1]`, by the convergence of `u` at the
  -- height `s₁`.
  set D := Bu + |C|
  have hs₁1 : 1 ≤ s₁ := (hs₁ s₁ le_rfl).2.2
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ D := by
    obtain ⟨-, hd, -⟩ := hs₁ s₁ le_rfl
    calc ‖(snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ ‖fderiv ℝ u (s₁, t)‖ +
          ‖fderiv ℝ u (s₁, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ :=
          norm_le_norm_add_norm_sub _ _
      _ ≤ D := add_le_add (huB (s₁, t) (by simp only; linarith))
          ((hd t ht).trans (hCe (by nlinarith)))
  set Bc' := max Bc 0
  refine ⟨D + (Bc' * |C| + (Bu + D)) + (Bc' * |C| + (Bv + D)), ?_⟩
  filter_upwards [eventually_ge_atTop (s₁ + 1), eventually_ge_atTop (1 - s₂)]
    with R hRs₁ hRs₂ ζ hζ₁ hζ₂
  set z' := ζ - ((R, 0) : ℝ × ℝ)
  have hz'u : z' + (R, 0) = ζ := sub_add_cancel _ _
  have hz'v : z' - (R, 0) = (ζ.1 - 2 * R, ζ.2) := by
    ext
    · simp only [z', Prod.fst_sub]
      ring
    · simp [z']
  have hz'2 : z'.2 = ζ.2 := by simp [z']
  have hζ0 : 0 < ζ.1 := by linarith
  refine norm_fderiv_preglue_le (hx z'.2) (by rw [hz'u]; exact hu ζ hζ0) (hv _)
    (by rw [hz'2]; exact hX ζ.2 hζ₂) (by rw [hz'u]; exact huB ζ hζ0) (hvB _) ?_ ?_
  -- The cutoff terms are bounded: beyond the height `R - 1` the map `u` is near `x`, and `v` is
  -- near `x` on the neck, off which the cutoff is constant.
  · rw [hz'u, hz'2]
    exact mul_le_mul ((hBc _).trans (le_max_left _ _)) (((hs₁ ζ.1 (by linarith)).1 ζ.2 hζ₂).trans
      (hCe (by nlinarith [(hs₁ ζ.1 (by linarith)).2.2]))) (norm_nonneg _)
      (le_max_right _ _)
  · rw [hz'v, hz'2]
    by_cases hn : 1 < |-z'.1|
    · rw [deriv_pregluingCutoff_of_one_lt_abs hn, abs_zero, zero_mul]
      positivity
    · have hle : ζ.1 ≤ R + 1 := by
        have := (abs_le.1 (not_lt.1 hn)).1
        simp only [z', Prod.fst_sub] at this
        linarith
      exact mul_le_mul ((hBc _).trans (le_max_left _ _))
        ((hs₂ (ζ.1 - 2 * R) (by linarith) ζ.2 hζ₂).trans (hCe (by nlinarith)))
        (norm_nonneg _) (le_max_right _ _)

/-- **The derivative of a pre-glued map is bounded.** If the pre-glued map `preglue x u v R` is
`C¹` and of period one in `t`, and the derivatives of `u` and `v` are bounded, then so is its
derivative: off the neck it is a translate of `u` or of `v`, and on the neck it is bounded by
compactness and periodicity. -/
theorem exists_forall_norm_fderiv_preglue_le {Bu Bv : ℝ} (hw : ContDiff ℝ 1 (preglue x u v R))
    (hper : ∀ s, Periodic (fun t ↦ preglue x u v R (s, t)) 1)
    (hu : ∀ z, ‖fderiv ℝ u z‖ ≤ Bu) (hv : ∀ z, ‖fderiv ℝ v z‖ ≤ Bv) :
    ∃ M, ∀ z, ‖fderiv ℝ (preglue x u v R) z‖ ≤ M := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (hw.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max B (max Bu Bv), fun z ↦ ?_⟩
  rcases lt_or_ge z.1 (-1) with hz | hz
  · rw [fderiv_preglue_of_lt_neg_one hz]
    exact (hu _).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases lt_or_ge 1 z.1 with hz' | hz'
  · rw [fderiv_preglue_of_one_lt hz']
    exact (hv _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- On the neck the derivative is bounded by compactness, as it is periodic in `t`.
  have hper' : Periodic (fun t ↦ fderiv ℝ (preglue x u v R) (z.1, t)) 1 := fun t ↦
    fderiv_add_snd_of_periodic_snd hper _ t
  obtain ⟨t, ht, heq⟩ := hper'.exists_mem_Ico₀ one_pos z.2
  have heq' : fderiv ℝ (preglue x u v R) z = fderiv ℝ (preglue x u v R) (z.1, t) := by
    simpa only [Prod.mk.eta] using heq
  rw [heq']
  exact (hB (z.1, t) ⟨⟨hz, hz'⟩, Ico_subset_Icc_self ht⟩).trans (le_max_left _ _)

end Floer

/-! ### The error of the pre-glued map -/

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- **The `t`-derivative of the pre-glued map is bounded independently of the gluing parameter**
when those of `u` and `v` are bounded and `x` is a periodic orbit: in the `t`-direction the
pre-gluing cutoff is constant (`TauCeti.Floer.norm_fderiv_preglue_apply_sub_le`). -/
theorem exists_forall_norm_fderiv_preglue_apply_le (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} (hH : ContDiff ℝ 1 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) {B : ℝ}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B) :
    ∃ B', ∀ R z, ‖fderiv ℝ (preglue x u v R) z (0, 1)‖ ≤ B' := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hX : Continuous fun t ↦ ω.hamiltonianVectorField (H t) (x t) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 0) hH).continuous.comp
      (continuous_id.prodMk hxc)
  -- `t ↦ X_{H_t}(x t)` is `1`-periodic, being the derivative of the `1`-periodic `x`.
  have hXp : Periodic (fun t ↦ ω.hamiltonianVectorField (H t) (x t)) 1 := fun t ↦
    ((hx (t + 1)).comp_add_const t 1).congr_of_eventuallyEq
      (.of_forall fun s ↦ (hxp s).symm) |>.unique (hx t)
  obtain ⟨D, hD⟩ := (Periodic.isBounded_of_continuous hXp one_ne_zero hX).exists_norm_le
  refine ⟨D + (B + D) + (B + D), fun R z ↦ ?_⟩
  have hxz := hD _ (mem_range_self z.2)
  have h := norm_fderiv_preglue_apply_sub_le (R := R) (hx z.2) (hu _) (hv _)
  rw [← stdComplexLineImag_eq] at huB hvB ⊢
  calc _ ≤ ‖ω.hamiltonianVectorField (H z.2) (x z.2)‖ + (‖fderiv ℝ u (z + (R, 0))
        stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (x z.2)‖ + ‖fderiv ℝ v (z - (R, 0))
        stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (x z.2)‖) :=
        (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl h)
    _ ≤ D + (B + D) + (B + D) := by
      rw [← add_assoc]
      gcongr
      · exact (norm_sub_le _ _).trans (add_le_add (huB _) hxz)
      · exact (norm_sub_le _ _).trans (add_le_add (hvB _) hxz)

/-- **Locality of the pre-gluing error, left part.** For `s < -1` the Floer operator of the
pre-glued map at `(s, t)` is the Floer operator of `u` at `(s + R, t)`. -/
theorem floerOperator_preglue_of_lt_neg_one (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) {z : ℝ × ℝ} (hz : z.1 < -1) :
    ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z =
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u (z + (R, 0)) := by
  simp only [floerOperator_def, fderiv_preglue_of_lt_neg_one hz, preglue_of_le_neg_one hz.le,
    Prod.snd_add, add_zero]

/-- **Locality of the pre-gluing error, right part.** For `s > 1` the Floer operator of the
pre-glued map at `(s, t)` is the Floer operator of `v` at `(s - R, t)`. -/
theorem floerOperator_preglue_of_one_lt (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) {z : ℝ × ℝ} (hz : 1 < z.1) :
    ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z =
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v (z - (R, 0)) := by
  simp only [floerOperator_def, fderiv_preglue_of_one_lt hz, preglue_of_one_le hz.le,
    Prod.snd_sub, sub_zero]

/-- **The pre-gluing error vanishes off the neck.** Let `z = (s, t)` with `s ∉ [-1, 1]`. If `u`
solves the Floer equation at `(s + R, t)` when `s < -1`, and `v` solves it at `(s - R, t)` when
`s > 1`, then the Floer operator of the pre-glued map vanishes at `z`. -/
theorem floerOperator_preglue_eq_zero (ω : SymplecticForm V) (J : ℝ → V → V →L[ℝ] V)
    (H : ℝ → V → ℝ) (x : ℝ → V) {u v : ℝ × ℝ → V} (R : ℝ) {z : ℝ × ℝ}
    (huF : z.1 < -1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u (z + (R, 0)) = 0)
    (hvF : 1 < z.1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v (z - (R, 0)) = 0)
    (hzN : z.1 ∉ Icc (-1 : ℝ) 1) :
    ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z = 0 := by
  rcases lt_or_ge z.1 (-1) with h₁ | h₁
  · rw [ω.floerOperator_preglue_of_lt_neg_one J H x u v R h₁, huF h₁]
  rcases lt_or_ge 1 z.1 with h₂ | h₂
  · rw [ω.floerOperator_preglue_of_one_lt J H x u v R h₂, hvF h₂]
  exact absurd ⟨h₁, h₂⟩ hzN

/-- **The pointwise pre-gluing error.** Let `x` be an orbit of `X_{H_t}` at `t = z.2`, and write
`Du = du - (σ, τ) ↦ τ X_{H_t}(x(t))`, and similarly `Dv`. If `‖J_z(w_R z)‖ ≤ M`, `X_{H_t}` is
`L`-Lipschitz between `x(t)` and `w_R(z)`, and the cutoff derivatives at `±s` are at most `B`, then
the Floer operator of the pre-glued map `w_R` at `z = (s, t)` is at most
`(1 + M)(1 + B) + M L` times the sum of `‖u - x‖` and `‖Du‖` at `(s + R, t)` and of `‖v - x‖` and
`‖Dv‖` at `(s - R, t)`. -/
theorem norm_floerOperator_preglue_le (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V}
    {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} {z : ℝ × ℝ} {M L B : ℝ}
    (hx : HasDerivAt x (ω.hamiltonianVectorField (H z.2) (x z.2)) z.2)
    (hu : DifferentiableAt ℝ u (z + (R, 0))) (hv : DifferentiableAt ℝ v (z - (R, 0)))
    (hJ : ‖J z (preglue x u v R z)‖ ≤ M) (hL : 0 ≤ L)
    (hX : ‖ω.hamiltonianVectorField (H z.2) (preglue x u v R z) -
      ω.hamiltonianVectorField (H z.2) (x z.2)‖ ≤ L * ‖preglue x u v R z - x z.2‖)
    (hB₁ : |deriv pregluingCutoff z.1| ≤ B) (hB₂ : |deriv pregluingCutoff (-z.1)| ≤ B) :
    ‖ω.floerOperator J (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z‖ ≤
      ((1 + M) * (1 + B) + M * L) *
        (‖u (z + (R, 0)) - x z.2‖ + ‖fderiv ℝ u (z + (R, 0)) -
            (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖ +
          (‖v (z - (R, 0)) - x z.2‖ + ‖fderiv ℝ v (z - (R, 0)) -
            (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖)) := by
  set a := ‖u (z + (R, 0)) - x z.2‖
  set b := ‖fderiv ℝ u (z + (R, 0)) -
    (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖
  set c := ‖v (z - (R, 0)) - x z.2‖
  set d := ‖fderiv ℝ v (z - (R, 0)) -
    (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖
  have hM : 0 ≤ M := (norm_nonneg _).trans hJ
  have hB : 0 ≤ B := (abs_nonneg _).trans hB₁
  have ha : 0 ≤ a := norm_nonneg _
  have _ : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have _ : 0 ≤ d := norm_nonneg _
  have hD := norm_fderiv_preglue_sub_le hx hu hv
  have hD' : ‖fderiv ℝ (preglue x u v R) z -
      (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖ ≤
      B * a + b + (B * c + d) :=
    hD.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hB₁ ha) le_rfl)
      (add_le_add (mul_le_mul_of_nonneg_right hB₂ hc) le_rfl))
  have hξ : ‖preglue x u v R z - x z.2‖ ≤ a + c := norm_preglue_sub_le
  have hM1 : 0 ≤ 1 + M := by linarith
  -- The excess of the claimed bound over the two terms of `norm_floerOperator_le` is nonnegative.
  have _ : ((1 + M) * (1 + B) + M * L) * (a + b + (c + d)) -
      ((1 + M) * (B * a + b + (B * c + d)) + M * (L * (a + c))) =
        (1 + M) * (a + c + B * b + B * d) + M * L * (b + d) := by ring
  have hpos : 0 ≤ (1 + M) * (a + c + B * b + B * d) + M * L * (b + d) := by positivity
  calc _ ≤ (1 + M) * (B * a + b + (B * c + d)) + M * (L * (a + c)) :=
        (ω.norm_floerOperator_le hJ hX).trans (add_le_add (mul_le_mul_of_nonneg_left hD' hM1)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ hL) hM))
    _ ≤ _ := by linarith

/-- **Uniform bounds near an orbit.** Let `x` be a continuous curve, `H` a `C²` Hamiltonian, and
`J_t(y)` a family of endomorphisms continuous for `t ∈ [0, 1]` and `y` in an open set `O` containing
`x(t)` for `t ∈ [0, 1]`. Then on a tube `‖y - x(t)‖ ≤ δ` around `x`, for `t ∈ [0, 1]`, the
endomorphisms are bounded and `X_{H_t}` is Lipschitz at `x(t)`, uniformly in `t`. -/
private theorem exists_pos_forall_norm_le_and_norm_sub_le (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} (hH : ContDiff ℝ 2 (uncurry H))
    {O : Set V} (hO : IsOpen O) (hxO : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ O)
    (hJ : ContinuousOn (uncurry J) (Icc (0 : ℝ) 1 ×ˢ O)) (hxc : Continuous x) :
    ∃ δ > 0, ∃ L M, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖y - x t‖ ≤ δ → ‖J t y‖ ≤ M ∧
      ‖ω.hamiltonianVectorField (H t) y - ω.hamiltonianVectorField (H t) (x t)‖ ≤
        L * ‖y - x t‖ := by
  have hXc : ContDiff ℝ 1 (uncurry fun t ↦ ω.hamiltonianVectorField (H t)) :=
    ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH
  obtain ⟨δ₀, hδ₀, L₀, hL₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_pos_forall_norm_sub_le_mul
      (fun _ _ ↦ hXc.contDiffAt) hxc.continuousOn
  -- A closed tube around the orbit lies in `O`, where `J_t` is continuous.
  obtain ⟨δ', hδ', hδO⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    hxc).exists_cthickening_subset_open hO (image_subset_iff.2 hxO)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : V) δ')).exists_bound_of_continuousOn
    (f := fun p : ℝ × V ↦ J p.1 (x p.1 + p.2))
    (hJ.comp (continuous_fst.prodMk
      ((hxc.comp continuous_fst).add continuous_snd)).continuousOn fun p hp ↦ ⟨hp.1, hδO
        (Metric.mem_cthickening_of_dist_le _ (x p.1) _ _ (mem_image_of_mem x hp.1)
          (by simpa using mem_closedBall_zero_iff.1 hp.2))⟩)
  refine ⟨min δ₀ δ', lt_min hδ₀ hδ', max L₀ 0, M, le_max_right _ _, fun t ht y hy ↦ ⟨?_, ?_⟩⟩
  · simpa using hM (t, y - x t) ⟨ht, mem_closedBall_zero_iff.2 (hy.trans (min_le_right _ _))⟩
  · exact (hL₀ t ht _ (hy.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **The pre-gluing error is exponentially small, for a family of endomorphisms defined near the
orbit.** Let `H` be a `C²` Hamiltonian, `x` an orbit of `X_{H_t}`, and `J_t(y)` a family of
endomorphisms which is continuous in `t ∈ [0, 1]` and in `y` in an open set `O` containing `x(t)`
for `t ∈ [0, 1]`, such as an almost complex structure of a manifold read in a chart with target `O`.
Suppose that `u` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → +∞`, and `v` as
`s → -∞`: on `t ∈ [0, 1]`, eventually `‖u(s, t) - x(t)‖` and
`‖du(s, t) - (σ, τ) ↦ τ X_{H_t}(x(t))‖` are at most `C e^{-κ s}`, and the same quantities for `v`
are at most `C e^{κ s}`. Then for every large gluing parameter `R`, the Floer operator of the
pre-glued map `w_R` is at most `C' e^{-κ R}` on the neck `[-1, 1] × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglue_le_of_continuousOn (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) {O : Set V} (hO : IsOpen O)
    (hxO : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ O) (hJ : ContinuousOn (uncurry J) (Icc (0 : ℝ) 1 ×ˢ O))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z‖ ≤
        C' * Real.exp (-(κ * R)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  obtain ⟨δ₁, hδ₁, L, M, hL, hbd⟩ := ω.exists_pos_forall_norm_le_and_norm_sub_le hH hO hxO hJ hxc
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  set C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  set K := (1 + M) * (1 + B) + M * L
  refine ⟨K * (4 * (C₀ * Real.exp κ)), ?_⟩
  -- Eventually `2 C₀ e^κ e^{-κ R} ≤ δ₁`.
  have hsmall : ∀ᶠ R in atTop, 2 * (C₀ * Real.exp κ) * Real.exp (-(κ * R)) < δ₁ :=
    (Real.tendsto_const_mul_exp_neg_mul_atTop _ hκ).eventually_lt_const hδ₁
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hud.and (hu.and hdu))
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (hvd.and (hv.and hdv))
  filter_upwards [hsmall, eventually_ge_atTop (s₁ + 1), eventually_ge_atTop (1 - s₂)]
    with R hR hR₁ hR₂ z hz
  obtain ⟨⟨hz₁, hz₁'⟩, hz₂⟩ := hz
  obtain ⟨hud', hu', hdu'⟩ := hs₁ (z.1 + R) (by linarith)
  obtain ⟨hvd', hv', hdv'⟩ := hs₂ (z.1 - R) (by linarith)
  -- The four distances on the neck are at most `C₀ e^κ e^{-κ R}`.
  have hexpu : C * Real.exp (-(κ * (z.1 + R))) ≤ C₀ * Real.exp κ * Real.exp (-(κ * R)) := by
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (by nlinarith)) (by positivity) hC₀
  have hexpv : C * Real.exp (κ * (z.1 - R)) ≤ C₀ * Real.exp κ * Real.exp (-(κ * R)) := by
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (by nlinarith)) (by positivity) hC₀
  have hzu : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  have hzv : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  have ha : ‖u (z + (R, 0)) - x z.2‖ ≤ C₀ * Real.exp κ * Real.exp (-(κ * R)) :=
    hzu ▸ (hu' z.2 hz₂).trans hexpu
  have hb : ‖fderiv ℝ u (z + (R, 0)) -
      (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖ ≤
        C₀ * Real.exp κ * Real.exp (-(κ * R)) := hzu ▸ (hdu' z.2 hz₂).trans hexpu
  have hc : ‖v (z - (R, 0)) - x z.2‖ ≤ C₀ * Real.exp κ * Real.exp (-(κ * R)) :=
    hzv ▸ (hv' z.2 hz₂).trans hexpv
  have hd : ‖fderiv ℝ v (z - (R, 0)) -
      (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H z.2) (x z.2))‖ ≤
        C₀ * Real.exp κ * Real.exp (-(κ * R)) := hzv ▸ (hdv' z.2 hz₂).trans hexpv
  -- So the pre-glued map lies in the `δ₁`-neighbourhood of the orbit, where the bounds apply.
  have hξ : ‖preglue x u v R z - x z.2‖ ≤ δ₁ := by
    refine norm_preglue_sub_le.trans ?_
    linarith
  obtain ⟨hJz, hXz⟩ := hbd z.2 hz₂ _ hξ
  have hK : 0 ≤ K := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hJz
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    positivity
  refine (ω.norm_floerOperator_preglue_le (J := fun p ↦ J p.2) (hx z.2)
    (hzu ▸ hud' z.2 hz₂) (hzv ▸ hvd' z.2 hz₂) hJz hL hXz (hB _) (hB _)).trans ?_
  calc _ ≤ K * (4 * (C₀ * Real.exp κ * Real.exp (-(κ * R)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
    _ = _ := by ring

/-- **The pre-gluing error is exponentially small.** Let `H` be a `C²` Hamiltonian, `J_t(y)` a
continuous family of endomorphisms and `x` an orbit of `X_{H_t}`. Suppose that `u` converges to
`x` in `C¹` at the exponential rate `κ > 0` as `s → +∞`, and `v` as `s → -∞`: on `t ∈ [0, 1]`,
eventually `‖u(s, t) - x(t)‖` and `‖du(s, t) - (σ, τ) ↦ τ X_{H_t}(x(t))‖` are at most
`C e^{-κ s}`, and the same quantities for `v` are at most `C e^{κ s}`. Then for every large
gluing parameter `R`, the Floer operator of the pre-glued map `w_R` is at most `C' e^{-κ R}` on
the neck `[-1, 1] × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglue_le (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s)) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z‖ ≤
        C' * Real.exp (-(κ * R)) :=
  ω.exists_eventually_norm_floerOperator_preglue_le_of_continuousOn hH isOpen_univ
    (fun _ _ ↦ mem_univ _) hJ.continuousOn hx hκ hud hu hdu hvd hv hdv

/-- **The pre-gluing error off the neck.** Let `z = (s, t)`. If the Floer operator of the
pre-glued map `w_R` is at most `c` on the segment `[-1, 1] × {t}` of the neck, `u` solves the Floer
equation at `(s + R, t)` if `s < -1`, and `v` solves it at `(s - R, t)` if `s > 1`, then the Floer
operator of `w_R` is at most `c` at `z`. -/
theorem norm_floerOperator_preglue_le_of_floerOperator_eq_zero (ω : SymplecticForm V)
    (J : ℝ → V → V →L[ℝ] V) (H : ℝ → V → ℝ) {x : ℝ → V} {u v : ℝ × ℝ → V} {R c : ℝ} {z : ℝ × ℝ}
    (hc : ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) (s, z.2)‖ ≤
        c)
    (huF : z.1 < -1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u (z + (R, 0)) = 0)
    (hvF : 1 < z.1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v (z - (R, 0)) = 0) :
    ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z‖ ≤ c := by
  by_cases hzN : z.1 ∈ Icc (-1 : ℝ) 1
  · exact hc z.1 hzN
  rw [ω.floerOperator_preglue_eq_zero J H x R huF hvF hzN, norm_zero]
  exact (norm_nonneg _).trans (hc 0 ⟨by norm_num, by norm_num⟩)

/-- **The pre-gluing error away from the neck.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le`, suppose moreover that `u`
solves the Floer equation on a set `A` and `v` on a set `B`. Then for every large gluing parameter
`R`, the Floer operator of the pre-glued map `w_R` is at most `C' e^{-κ R}` at every point
`z = (s, t)` with `t ∈ [0, 1]` such that `z + (R, 0) ∈ A` if `s < -1` and `z - (R, 0) ∈ B` if
`s > 1`: there `w_R` is a translate of `u` or of `v`, or `z` lies on the neck. -/
theorem exists_eventually_norm_floerOperator_preglue_le_of_eqOn (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {A B : Set (ℝ × ℝ)}
    (huF : EqOn (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) 0 A)
    (hvF : EqOn (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) 0 B) :
    ∃ C', ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → (z.1 < -1 → z + (R, 0) ∈ A) →
      (1 < z.1 → z - (R, 0) ∈ B) →
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z‖ ≤
        C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ :=
    ω.exists_eventually_norm_floerOperator_preglue_le hH hJ hx hκ hud hu hdu hvd hv hdv
  exact ⟨C', hC'.mono fun R hR z hz hA hB ↦
    ω.norm_floerOperator_preglue_le_of_floerOperator_eq_zero J H
      (fun s hs ↦ hR (s, z.2) ⟨hs, hz⟩) (fun h ↦ huF (hA h)) fun h ↦ hvF (hB h)⟩

/-- **The pre-gluing error of two Floer cylinders.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le`, suppose moreover that `u`
and `v` solve the Floer equation on `ℝ × [0, 1]`. Then for every large gluing parameter `R`, the
Floer operator of the pre-glued map `w_R` is at most `C' e^{-κ R}` on all of `ℝ × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglue_le_of_floerOperator_eq_zero
    (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R) z‖ ≤
        C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglue_le_of_eqOn hH hJ hx hκ hud hu
    hdu hvd hv hdv (fun z hz ↦ huF z hz) fun z hz ↦ hvF z hz
  exact ⟨C', hC'.mono fun R hR z hz ↦ hR z hz.2 (fun _ ↦ ⟨mem_univ _, by simpa using hz.2⟩)
    fun _ ↦ ⟨mem_univ _, by simpa using hz.2⟩⟩

/-- **The pre-gluing error on the neck in `Lᵖ`.** Let `H` be a `C¹` Hamiltonian, `J_t(y)` a
continuous family of endomorphisms, and `x`, `u`, `v` continuous. If the Floer
operator of the pre-glued map `w_R` is at most `c` on the neck `[-1, 1] × [0, 1]`, then its
restriction to the neck has `Lᵖ` norm at most `2 c` on the strip `ℝ × [0, 1]`, for every
`1 ≤ p ≤ ∞`: the neck has area `2`. -/
theorem eLpNorm_indicator_floerOperator_preglue_le (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {R c : ℝ}
    (hH : ContDiff ℝ 1 (uncurry H)) (hJ : Continuous (uncurry J)) (hxc : Continuous x)
    (huc : Continuous u) (hvc : Continuous v)
    (hR : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) (preglue x u v R) z‖ ≤ c)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm ((Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
        (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) (preglue x u v R))) p
        (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal (2 * c) := by
  have hFm := (ω.aestronglyMeasurable_floerOperator (J := fun z ↦ J z.2) (Ks := fun _ _ ↦ 0)
    (Kt := fun z ↦ H z.2) (μ := volume.restrict (univ ×ˢ Icc (0 : ℝ) 1))
    (hJ.comp (continuous_fst.snd.prodMk continuous_snd)) contDiff_const
    hH.uncurry_comp_snd
    (contDiff_zero.1 (contDiff_preglue (R := R) (contDiff_zero.2 hxc) (contDiff_zero.2 huc)
      (contDiff_zero.2 hvc))).aestronglyMeasurable).indicator
    (measurableSet_Icc.prod measurableSet_Icc : MeasurableSet (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  have hc : 0 ≤ c :=
    (norm_nonneg _).trans (hR (0, 0) ⟨⟨by norm_num, by norm_num⟩, le_rfl, by norm_num⟩)
  refine (StripSobolev.eLpNorm_le_of_ae_bound_of_ae_eq_zero_off_window (a := 0) (c := c) hp hFm
    ?_ (.of_forall fun z ↦ ?_)).trans_eq ?_
  · rw [zero_sub, zero_add]
    exact .of_forall fun _ hz ↦ indicator_of_notMem hz _
  · rw [norm_indicator_eq_indicator_norm]
    exact indicator_le' hR (fun _ _ ↦ hc) z
  · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- **The pre-gluing error in `Lᵖ`.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le_of_floerOperator_eq_zero`,
with `u` and `v` moreover continuous, for every large gluing parameter `R` the Floer operator of the
pre-glued map `w_R` has `Lᵖ` norm at most `C' e^{-κ R}` on the strip `ℝ × [0, 1]`, for every
`1 ≤ p ≤ ∞` with the same constant. Indeed the error is supported in the neck
`[-1, 1] × [0, 1]`, which has area `2`. -/
theorem exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero
    (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hκ : 0 < κ)
    (huc : Continuous u) (hvc : Continuous v)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ p : ℝ≥0∞, 1 ≤ p →
      eLpNorm (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)) p
          (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) ≤
        ENNReal.ofReal (C' * Real.exp (-(κ * R))) := by
  obtain ⟨C', hC'⟩ :=
    ω.exists_eventually_norm_floerOperator_preglue_le hH hJ hx hκ hud hu hdu hvd hv hdv
  refine ⟨2 * C', hC'.mono fun R hR p hp ↦ ?_⟩
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  set N : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  -- The error vanishes off the neck, so on the strip it is its indicator on the neck.
  have hFN : ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)
      =ᵐ[volume.restrict S] N.indicator
        (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)) := by
    refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc) fun z hz ↦ ?_
    by_cases hzN : z ∈ N
    · rw [indicator_of_mem hzN]
    · rw [indicator_of_notMem hzN]
      exact ω.floerOperator_preglue_eq_zero J H x R (fun _ ↦ huF _ (by simpa [S] using hz))
        (fun _ ↦ hvF _ (by simpa [S] using hz)) fun h ↦ hzN ⟨h, hz.2⟩
  rw [eLpNorm_congr_ae hFN, mul_assoc]
  exact ω.eLpNorm_indicator_floerOperator_preglue_le (hH.of_le one_le_two) hJ
    (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) huc hvc hR hp

/-- **The pre-gluing error lies in `Lᵖ`.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`, for every large
gluing parameter `R` and every `1 ≤ p ≤ ∞` the Floer operator of the pre-glued map `w_R` lies in
`Lᵖ` of the strip `ℝ × [0, 1]`, with `‖F(w_R)‖_{Lᵖ} ≤ C' e^{-κ R}`. -/
theorem exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero
    (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {C κ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hκ : 0 < κ)
    (huc : Continuous u) (hvc : Continuous v)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ p : ℝ≥0∞, 1 ≤ p →
      MemLp (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)) p
          (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) ∧
        (eLpNorm (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)) p (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1))).toReal ≤
        C' * Real.exp (-(κ * R)) := by
  obtain ⟨_, hC'⟩ := ω.exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero
    hH hJ hx hκ huc hvc hud hu hdu hvd hv hdv huF hvF
  exact exists_eventually_memLp_and_toReal_eLpNorm_le hC' (.of_forall fun _ ↦ (Real.exp_pos _).le)

end SymplecticForm

end TauCeti
