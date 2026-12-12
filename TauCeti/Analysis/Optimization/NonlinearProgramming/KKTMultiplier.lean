/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.TangentCone.Polar
public import TauCeti.Analysis.Optimization.NonlinearProgramming.LinearizedCone
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Karush–Kuhn–Tucker multipliers and the Gould–Tolle theorem

For a nonlinear program with objective `f`, inequality constraints `g i ≤ 0` and equality
constraints `h j = 0` (finitely many of each) in a real normed space `E`, a *Karush–Kuhn–Tucker
multiplier* at `x` is a pair `(μ, ν)` with `μ ≥ 0`, complementary slackness `μ i * g i x = 0`, and
`fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0`. This file defines
multipliers and the set of all of them, which is closed and convex, and characterizes when they
exist.

By Farkas' lemma for finitely many linear functionals
(`TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq`), a multiplier exists exactly
when `f` is nondecreasing to first order along the linearized cone. At a local minimizer `f` is
nondecreasing to first order along the tangent cone of the feasible set, so a multiplier exists
whenever every continuous linear functional nonpositive on the tangent cone is nonpositive on the
linearized cone: this is *Guignard's constraint qualification*, which says that the two cones have
the same polar. The *Gould–Tolle theorem* is the converse in finite dimension: if every objective
differentiable at `x` with a local minimum on the feasible set there has a multiplier, Guignard's
condition holds. Its proof realizes a functional nonpositive on the tangent cone as the negated
derivative of an objective minimized at `x`
(`TauCeti.exists_hasFDerivAt_neg_isMinOn_iff`).

Given a multiplier, stationarity writes `fderiv ℝ f x d` along the linearized cone as a sum of
nonnegative terms `-μ i * fderiv ℝ (g i) x d`, so the critical directions, those along which `f`
does not increase to first order, are exactly the directions of the linearized cone that keep the
constraints with positive multiplier stationary to first order.

No differentiability of the constraints is assumed: the definitions use `fderiv`, which is `0` at
a point of non-differentiability.

## Main definitions

* `TauCeti.NonlinearProgramming.IsKKTMultiplier f g h x μ ν`: `(μ, ν)` is a Karush–Kuhn–Tucker
  multiplier at `x`.
* `TauCeti.NonlinearProgramming.kktMultipliers f g h x`: the set of these multipliers.

## Main statements

* `TauCeti.NonlinearProgramming.IsKKTMultiplier.mem_criticalCone_iff`: given a multiplier, the
  critical directions are those of the linearized cone that keep every inequality constraint with
  positive multiplier stationary to first order.
* `TauCeti.NonlinearProgramming.isClosed_kktMultipliers`,
  `TauCeti.NonlinearProgramming.convex_kktMultipliers`: the multiplier set is closed and convex.
* `TauCeti.NonlinearProgramming.kktMultipliers_nonempty_iff`: a multiplier exists if and only if
  `f` is nondecreasing to first order along the linearized cone.
* `IsLocalMinOn.kktMultipliers_nonempty`: multipliers exist at a local minimizer under Guignard's
  condition; `IsLocalMinOn.kktMultipliers_nonempty_of_linearizedCone_subset`: the same under
  Abadie's condition.
* `TauCeti.NonlinearProgramming.forall_kktMultipliers_nonempty_iff`: the Gould–Tolle theorem.

## References

* N. Andréasson, A. Evgrafov and M. Patriksson, *An Introduction to Optimization: Foundations
  and Fundamental Algorithms*, Chalmers University of Technology, 2005, chapter 5: (5.17), p. 133
  (the multiplier conditions), and Theorem 5.33, p. 133 (multipliers under Abadie's condition).
* D. P. Bertsekas and A. E. Ozdaglar, *Pseudonormality and a Lagrange multiplier theory for
  constrained optimization*, J. Optim. Theory Appl. 114 (2002), 287–343, pp. 292–293 (Guignard's
  condition and the Gould–Tolle theorem).
* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, (2.11), p. 4 (the critical cone through a multiplier).
* F. J. Gould and J. W. Tolle, *A necessary and sufficient qualification for constrained
  optimization*, SIAM J. Appl. Math. 20 (1971), 164–172.
* M. Guignard, *Generalized Kuhn–Tucker conditions for mathematical programming problems in a
  Banach space*, SIAM J. Control 7 (1969), 232–241.
-/

public section

open Set

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]

section Multiplier

/-- `(μ, ν)` is a *Karush–Kuhn–Tucker multiplier* at `x` for the objective `f`, the inequality
constraints `g i ≤ 0` and the equality constraints `h j = 0`: the multipliers `μ i` of the
inequality constraints are nonnegative, satisfy complementary slackness `μ i * g i x = 0`, and the
sum `fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x` vanishes. When `f`,
the `g i` and the `h j` are differentiable at `x`, this sum is the derivative at `x` of the
Lagrangian `f + ∑ i, μ i • g i + ∑ j, ν j • h j`. -/
@[mk_iff]
structure IsKKTMultiplier (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) (μ : ι → ℝ)
    (ν : κ → ℝ) : Prop where
  /-- The multipliers of the inequality constraints are nonnegative. -/
  nonneg : ∀ i, 0 ≤ μ i
  /-- Complementary slackness. -/
  mul_eq_zero : ∀ i, μ i * g i x = 0
  /-- Stationarity of the Lagrangian. -/
  fderiv_add_sum_add_sum_eq_zero :
    fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0

variable {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x d : E} {μ : ι → ℝ} {ν : κ → ℝ}

/-- The stationarity condition of a multiplier holds exactly when it holds at every vector. -/
theorem fderiv_add_sum_add_sum_eq_zero_iff_forall :
    fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0 ↔
      ∀ v, fderiv ℝ f x v + ∑ i, μ i * fderiv ℝ (g i) x v + ∑ j, ν j * fderiv ℝ (h j) x v = 0 := by
  simp only [ContinuousLinearMap.ext_iff, add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply]

/-- A multiplier vanishes on the inactive inequality constraints. -/
theorem IsKKTMultiplier.eq_zero_of_ne_zero (hμ : IsKKTMultiplier f g h x μ ν) {i : ι}
    (hi : g i x ≠ 0) : μ i = 0 :=
  (_root_.mul_eq_zero.1 (hμ.mul_eq_zero i)).resolve_right hi

/-- Along a direction of the linearized cone, the stationarity condition of a multiplier reads
`fderiv ℝ f x d + ∑ i, μ i * fderiv ℝ (g i) x d = 0`. -/
theorem IsKKTMultiplier.fderiv_add_sum_eq_zero_of_mem_linearizedCone
    (hμ : IsKKTMultiplier f g h x μ ν) (hd : d ∈ linearizedCone g h x) :
    fderiv ℝ f x d + ∑ i, μ i * fderiv ℝ (g i) x d = 0 := by
  have hst := fderiv_add_sum_add_sum_eq_zero_iff_forall.1 hμ.fderiv_add_sum_add_sum_eq_zero d
  simpa only [(mem_linearizedCone.1 hd).2, mul_zero, Finset.sum_const_zero, add_zero] using hst

/-- Along a direction of the linearized cone, every inequality term
`μ i * fderiv ℝ (g i) x d` of the stationarity condition of a multiplier is nonpositive. -/
theorem IsKKTMultiplier.mul_fderiv_nonpos_of_mem_linearizedCone
    (hμ : IsKKTMultiplier f g h x μ ν) (hd : d ∈ linearizedCone g h x) (i : ι) :
    μ i * fderiv ℝ (g i) x d ≤ 0 := by
  by_cases hi : g i x = 0
  · exact mul_nonpos_of_nonneg_of_nonpos (hμ.nonneg i) ((mem_linearizedCone.1 hd).1 i hi)
  · simp [hμ.eq_zero_of_ne_zero hi]

/-- If a multiplier exists, the objective is nondecreasing to first order along the linearized
cone. -/
theorem IsKKTMultiplier.fderiv_nonneg_of_mem_linearizedCone (hμ : IsKKTMultiplier f g h x μ ν)
    (hd : d ∈ linearizedCone g h x) : 0 ≤ fderiv ℝ f x d := by
  have hle : ∑ i, μ i * fderiv ℝ (g i) x d ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ hμ.mul_fderiv_nonpos_of_mem_linearizedCone hd i
  linarith [hμ.fderiv_add_sum_eq_zero_of_mem_linearizedCone hd]

/-- If a multiplier exists, the objective is stationary to first order along every critical
direction. -/
theorem IsKKTMultiplier.fderiv_eq_zero_of_mem_criticalCone (hμ : IsKKTMultiplier f g h x μ ν)
    (hd : d ∈ criticalCone f g h x) : fderiv ℝ f x d = 0 :=
  le_antisymm (mem_criticalCone.1 hd).2
    (hμ.fderiv_nonneg_of_mem_linearizedCone (mem_criticalCone.1 hd).1)

/-- **The critical cone through a multiplier.** Given a multiplier `(μ, ν)`, a direction is
critical exactly when it lies in the linearized cone and keeps every inequality constraint with
positive multiplier stationary to first order. The active constraints with multiplier `0` are
only held to the first-order inequality of the linearized cone. -/
theorem IsKKTMultiplier.mem_criticalCone_iff (hμ : IsKKTMultiplier f g h x μ ν) :
    d ∈ criticalCone f g h x ↔
      d ∈ linearizedCone g h x ∧ ∀ i, 0 < μ i → fderiv ℝ (g i) x d = 0 := by
  rw [mem_criticalCone, and_congr_right_iff]
  intro hd
  -- Every term `μ i * fderiv ℝ (g i) x d` is nonpositive, and their sum is `-fderiv ℝ f x d`.
  have hle := hμ.mul_fderiv_nonpos_of_mem_linearizedCone hd
  have hst := hμ.fderiv_add_sum_eq_zero_of_mem_linearizedCone hd
  have hS : ∑ i, μ i * fderiv ℝ (g i) x d ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
  have hsum : fderiv ℝ f x d ≤ 0 ↔ ∑ i, μ i * fderiv ℝ (g i) x d = 0 :=
    ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  rw [hsum, Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hle i]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i ↦ ⟨fun h₀ hi ↦ (_root_.mul_eq_zero.1 h₀).resolve_left hi.ne',
    fun h₀ ↦ (hμ.nonneg i).eq_or_lt.elim (fun hi ↦ by simp [← hi]) fun hi ↦ by simp [h₀ hi]⟩

end Multiplier

section MultiplierSet

/-- The set of Karush–Kuhn–Tucker multipliers `(μ, ν)` at `x`. -/
def kktMultipliers (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) :
    Set ((ι → ℝ) × (κ → ℝ)) :=
  {p | IsKKTMultiplier f g h x p.1 p.2}

variable {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x : E} {p : (ι → ℝ) × (κ → ℝ)}

@[simp]
theorem mem_kktMultipliers : p ∈ kktMultipliers f g h x ↔ IsKKTMultiplier f g h x p.1 p.2 :=
  Iff.rfl

/-- The set of multipliers is closed. -/
theorem isClosed_kktMultipliers (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) :
    IsClosed (kktMultipliers f g h x) := by
  have hμ (i : ι) : Continuous fun p : (ι → ℝ) × (κ → ℝ) ↦ p.1 i :=
    (continuous_apply i).comp continuous_fst
  have hst : Continuous fun p : (ι → ℝ) × (κ → ℝ) ↦
      fderiv ℝ f x + ∑ i, p.1 i • fderiv ℝ (g i) x + ∑ j, p.2 j • fderiv ℝ (h j) x := by
    fun_prop
  simp only [kktMultipliers, isKKTMultiplier_iff, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (hμ i)).inter
    ((isClosed_iInter fun i ↦ isClosed_eq ((hμ i).mul continuous_const) continuous_const).inter
    (isClosed_eq hst continuous_const))

/-- The set of multipliers is convex. -/
theorem convex_kktMultipliers (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E) :
    Convex ℝ (kktMultipliers f g h x) := by
  rintro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hp.nonneg i)) (mul_nonneg hb (hq.nonneg i))
  · simp [add_mul, mul_assoc, hp.mul_eq_zero i, hq.mul_eq_zero i]
  · have h₁ := hp.fderiv_add_sum_add_sum_eq_zero
    have h₂ := hq.fderiv_add_sum_add_sum_eq_zero
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    linear_combination (norm := module) a • h₁ + b • h₂ - hab • fderiv ℝ f x

end MultiplierSet

section Existence

variable {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x : E}

/-- **Existence of multipliers, in terms of the linearized cone.** A Karush–Kuhn–Tucker multiplier
exists at `x` if and only if the objective is nondecreasing to first order along the linearized
cone. This is Farkas' lemma for the derivatives of the objective and the active constraints. -/
theorem kktMultipliers_nonempty_iff :
    (kktMultipliers f g h x).Nonempty ↔ ∀ d ∈ linearizedCone g h x, 0 ≤ fderiv ℝ f x d := by
  refine ⟨fun ⟨p, hp⟩ d hd ↦ hp.fderiv_nonneg_of_mem_linearizedCone hd, fun hf ↦ ?_⟩
  classical
  -- Apply Farkas' lemma to `-∇f`, the `∇gᵢ` with `i` active (`0` for `i` inactive) and the `∇hⱼ`.
  obtain ⟨μ, hμ, ν, hsum⟩ := (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
    (fun i ↦ if g i x = 0 then (fderiv ℝ (g i) x : Module.Dual ℝ E) else 0)
    (fun j ↦ (fderiv ℝ (h j) x : Module.Dual ℝ E)) (-(fderiv ℝ f x : Module.Dual ℝ E))).1
    fun d hg hh ↦ by
      simpa using hf d (mem_linearizedCone.2 ⟨fun i hi ↦ by simpa [hi] using hg i, hh⟩)
  -- The multiplier keeps the coefficients of the active constraints.
  refine ⟨(fun i ↦ if g i x = 0 then μ i else 0, ν), fun i ↦ ?_, fun i ↦ ?_,
    fderiv_add_sum_add_sum_eq_zero_iff_forall.2 fun v ↦ ?_⟩ <;> dsimp only
  · split_ifs
    exacts [hμ i, le_rfl]
  · split_ifs with hi <;> simp [hi]
  have hv := LinearMap.congr_fun hsum v
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, apply_ite
    (fun φ : Module.Dual ℝ E ↦ φ v), ContinuousLinearMap.coe_coe, LinearMap.zero_apply,
    LinearMap.neg_apply, smul_eq_mul, mul_ite, mul_zero] at hv
  simp only [ite_mul, zero_mul]
  linarith

/-- **Multipliers at a local minimizer under Guignard's condition.** If `f` is differentiable at
`x` and has a local minimum on the feasible set there, and every continuous linear functional
nonpositive on the tangent cone of the feasible set at `x` is nonpositive on the linearized cone,
then `f` has a Karush–Kuhn–Tucker multiplier at `x`. -/
theorem _root_.IsLocalMinOn.kktMultipliers_nonempty (hmin : IsLocalMinOn f (feasibleSet g h) x)
    (hf : DifferentiableAt ℝ f x)
    (hG : ∀ φ : StrongDual ℝ E, (∀ d ∈ posTangentConeAt (feasibleSet g h) x, φ d ≤ 0) →
      ∀ d ∈ linearizedCone g h x, φ d ≤ 0) :
    (kktMultipliers f g h x).Nonempty := by
  refine kktMultipliers_nonempty_iff.2 fun d hd ↦ ?_
  -- `-∇f` is nonpositive on the tangent cone, hence on the linearized cone.
  have hT (d' : E) (hd' : d' ∈ posTangentConeAt (feasibleSet g h) x) : (-fderiv ℝ f x) d' ≤ 0 := by
    simpa using hmin.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt hd'
  simpa using hG _ hT d hd

/-- **Multipliers at a local minimizer under Abadie's condition.** If `f` is differentiable at
`x` and has a local minimum on the feasible set there, and the linearized cone at `x` lies in the
tangent cone of the feasible set (the reverse inclusion always holds,
`posTangentConeAt_feasibleSet_subset_linearizedCone`), then `f` has a Karush–Kuhn–Tucker
multiplier at `x`. -/
theorem _root_.IsLocalMinOn.kktMultipliers_nonempty_of_linearizedCone_subset
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hf : DifferentiableAt ℝ f x)
    (hA : (linearizedCone g h x : Set E) ⊆ posTangentConeAt (feasibleSet g h) x) :
    (kktMultipliers f g h x).Nonempty :=
  hmin.kktMultipliers_nonempty hf fun _ hφ d hd ↦ hφ d (hA hd)

/-- **The Gould–Tolle theorem.** In finite dimension, every objective that is differentiable at
`x` and has a local minimum on the feasible set there has a Karush–Kuhn–Tucker multiplier at `x`
if and only if Guignard's condition holds at `x`: every continuous linear functional nonpositive
on the tangent cone of the feasible set at `x` is nonpositive on the linearized cone. No
differentiability of the constraints is assumed, nor that `x` be feasible. -/
theorem forall_kktMultipliers_nonempty_iff [FiniteDimensional ℝ E] :
    (∀ f : E → ℝ, DifferentiableAt ℝ f x → IsLocalMinOn f (feasibleSet g h) x →
      (kktMultipliers f g h x).Nonempty) ↔
    ∀ φ : StrongDual ℝ E, (∀ d ∈ posTangentConeAt (feasibleSet g h) x, φ d ≤ 0) →
      ∀ d ∈ linearizedCone g h x, φ d ≤ 0 := by
  refine ⟨fun H φ hφ d hd ↦ ?_, fun hG f hf hmin ↦ hmin.kktMultipliers_nonempty hf hG⟩
  -- `-φ` is the derivative of an objective minimized on the feasible set at `x`; the multiplier of
  -- that objective makes `φ` nonpositive on the linearized cone.
  obtain ⟨f, hf, hmin⟩ := TauCeti.exists_hasFDerivAt_neg_isMinOn_iff.2 hφ
  obtain ⟨p, hp⟩ := H f hf.differentiableAt hmin.isLocalMinOn
  simpa [hf.fderiv] using hp.fderiv_nonneg_of_mem_linearizedCone hd

end Existence

end TauCeti.NonlinearProgramming
