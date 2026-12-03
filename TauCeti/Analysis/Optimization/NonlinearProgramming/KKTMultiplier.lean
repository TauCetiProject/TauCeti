/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.TangentCone.Polar
public import TauCeti.Analysis.Optimization.NonlinearProgramming.LinearizedCone
public import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Karush–Kuhn–Tucker multipliers and the Gould–Tolle theorem

For a nonlinear program with objective `f`, inequality constraints `g i ≤ 0` and equality
constraints `h j = 0` (finitely many of each) in a real normed space `E`, a *Karush–Kuhn–Tucker
multiplier* at `x` is a pair `(μ, ν)` with `μ ≥ 0`, complementary slackness `μ i * g i x = 0`, and
`fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x = 0`. This file defines
multipliers and the set of all of them, which is closed and convex, and characterizes when they
exist.

By Farkas' lemma, applied through Tucker's theorem of the alternative, a multiplier exists exactly
when `f` is nondecreasing to first order along the linearized cone. At a local minimizer `f` is
nondecreasing to first order along the tangent cone of the feasible set, so a multiplier exists
whenever every continuous linear functional nonpositive on the tangent cone is nonpositive on the
linearized cone: this is *Guignard's constraint qualification*, which says that the two cones have
the same polar. The *Gould–Tolle theorem* is the converse in finite dimension: if every objective
differentiable at `x` with a local minimum on the feasible set there has a multiplier, Guignard's
condition holds. Its proof realizes a functional nonpositive on the tangent cone as the negated
derivative of an objective minimized at `x`
(`TauCeti.exists_hasFDerivAt_neg_isMinOn_iff`).

No differentiability of the constraints is assumed: the definitions use `fderiv`, which is `0` at
a point of non-differentiability.

## Main definitions

* `TauCeti.NonlinearProgramming.IsKKTMultiplier f g h x μ ν`: `(μ, ν)` is a Karush–Kuhn–Tucker
  multiplier at `x`.
* `TauCeti.NonlinearProgramming.kktMultipliers f g h x`: the set of these multipliers.

## Main statements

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
derivative of the Lagrangian `f + ∑ i, μ i • g i + ∑ j, ν j • h j` vanishes at `x`. -/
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

/-- A multiplier vanishes on the inactive inequality constraints. -/
theorem IsKKTMultiplier.eq_zero_of_ne_zero (hμ : IsKKTMultiplier f g h x μ ν) {i : ι}
    (hi : g i x ≠ 0) : μ i = 0 :=
  (_root_.mul_eq_zero.1 (hμ.mul_eq_zero i)).resolve_right hi

/-- If a multiplier exists, the objective is nondecreasing to first order along the linearized
cone. -/
theorem IsKKTMultiplier.fderiv_nonneg_of_mem_linearizedCone (hμ : IsKKTMultiplier f g h x μ ν)
    (hd : d ∈ linearizedCone g h x) : 0 ≤ fderiv ℝ f x d := by
  obtain ⟨hg, hh⟩ := mem_linearizedCone.1 hd
  have hst := congrArg (fun φ : StrongDual ℝ E ↦ φ d) hμ.fderiv_add_sum_add_sum_eq_zero
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hh, mul_zero, Finset.sum_const_zero, add_zero, zero_apply] at hst
  have hle : ∑ i, μ i * fderiv ℝ (g i) x d ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    by_cases hi : g i x = 0
    · exact mul_nonpos_of_nonneg_of_nonpos (hμ.nonneg i) (hg i hi)
    · simp [hμ.eq_zero_of_ne_zero hi]
  linarith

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

/-- A nonnegative relation among `-∇f`, the `-∇gᵢ` with `i` active, the `∇hⱼ` and the `-∇hⱼ`, in
which `-∇f` has a positive coefficient, gives a multiplier after division by that coefficient. -/
private theorem kktMultipliers_nonempty_of_relation {c : Option (ι ⊕ κ ⊕ κ) → ℝ} (hc : 0 ≤ c)
    (hc₀ : 0 < c none) (hrel : ∀ v, -(c none * fderiv ℝ f x v) +
      ∑ i, (if g i x = 0 then -(c (some (.inl i)) * fderiv ℝ (g i) x v) else 0) +
      (∑ j, c (some (.inr (.inl j))) * fderiv ℝ (h j) x v -
        ∑ j, c (some (.inr (.inr j))) * fderiv ℝ (h j) x v) = 0) :
    (kktMultipliers f g h x).Nonempty := by
  refine ⟨((fun i ↦ (if g i x = 0 then c (some (.inl i)) else 0) / c none),
    fun j ↦ (c (some (.inr (.inr j))) - c (some (.inr (.inl j)))) / c none), fun i ↦ ?_,
    fun i ↦ ?_, ?_⟩ <;> dsimp only
  · exact div_nonneg (by split_ifs; exacts [hc _, le_rfl]) hc₀.le
  · split_ifs with hi <;> simp [hi]
  ext v
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, zero_apply]
  have e₁ : ∑ i, (if g i x = 0 then c (some (.inl i)) else 0) / c none * fderiv ℝ (g i) x v =
      -(c none)⁻¹ * ∑ i, (if g i x = 0 then -(c (some (.inl i)) * fderiv ℝ (g i) x v) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [div_eq_inv_mul, mul_assoc]
  have e₂ : ∑ j, (c (some (.inr (.inr j))) - c (some (.inr (.inl j)))) / c none *
      fderiv ℝ (h j) x v = (c none)⁻¹ * (∑ j, c (some (.inr (.inr j))) * fderiv ℝ (h j) x v -
        ∑ j, c (some (.inr (.inl j))) * fderiv ℝ (h j) x v) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e₁, e₂]
  field_simp
  linear_combination -hrel v

/-- **Existence of multipliers, in terms of the linearized cone.** A Karush–Kuhn–Tucker multiplier
exists at `x` if and only if the objective is nondecreasing to first order along the linearized
cone. This is Farkas' lemma for the derivatives of the objective and the active constraints. -/
theorem kktMultipliers_nonempty_iff :
    (kktMultipliers f g h x).Nonempty ↔ ∀ d ∈ linearizedCone g h x, 0 ≤ fderiv ℝ f x d := by
  refine ⟨fun ⟨p, hp⟩ d hd ↦ hp.fderiv_nonneg_of_mem_linearizedCone hd, fun hf ↦ ?_⟩
  classical
  -- Apply Tucker's key lemma to `-∇f`, the `-∇gᵢ` with `i` active (`0` for `i` inactive), the
  -- `∇hⱼ` and the `-∇hⱼ`, at the index of `-∇f`.
  let a : Option (ι ⊕ κ ⊕ κ) → Module.Dual ℝ E := fun k ↦ k.elim (-(fderiv ℝ f x).toLinearMap)
    (Sum.elim (fun i ↦ if g i x = 0 then -(fderiv ℝ (g i) x).toLinearMap else 0)
      (Sum.elim (fun j ↦ (fderiv ℝ (h j) x).toLinearMap) fun j ↦ -(fderiv ℝ (h j) x).toLinearMap))
  -- Every linear functional on the finite-dimensional span of the family is evaluation at some
  -- vector `d`.
  set W := Submodule.span ℝ (range a)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range a)
  let a' : Option (ι ⊕ κ ⊕ κ) → W := fun k ↦ ⟨a k, Submodule.subset_span (mem_range_self k)⟩
  obtain ⟨c, y, hc, hsum, hy, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := ℝ) a' none
  obtain ⟨q, hq⟩ := (Subspace.quotDualCoannihilatorToDual_bijective W).2 y
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hyd (k : Option (ι ⊕ κ ⊕ κ)) : y (a' k) = a k d := by
    rw [← hq, Submodule.quotDualCoannihilatorToDual_apply]
  have hsum' : ∑ k, c k • a k = 0 := by simpa [a'] using congrArg Subtype.val hsum
  -- The vector `d` lies in the linearized cone ...
  have hd : d ∈ linearizedCone g h x := by
    refine mem_linearizedCone.2 ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
    · have h₁ := hyd (some (.inl i)) ▸ hy (some (.inl i))
      simpa [a, hi] using h₁
    · have h₁ := hyd (some (.inr (.inl j))) ▸ hy (some (.inr (.inl j)))
      have h₂ := hyd (some (.inr (.inr j))) ▸ hy (some (.inr (.inr j)))
      simp only [a, Option.elim_some, Sum.elim_inr, Sum.elim_inl, LinearMap.neg_apply,
        ContinuousLinearMap.coe_coe] at h₁ h₂
      linarith
  -- ... so `∇f d ≥ 0`, while `-∇f d ≥ 0`; hence `-∇f` carries a positive coefficient.
  have hc₀ : 0 < c none := by
    have h₁ := hyd none ▸ hy none
    have h₂ := hyd none ▸ hpos
    simp only [a, Option.elim_none, LinearMap.neg_apply, ContinuousLinearMap.coe_coe] at h₁ h₂
    linarith [hf d hd]
  -- Dividing the relation by this coefficient gives the multiplier.
  refine kktMultipliers_nonempty_of_relation hc hc₀ fun v ↦ ?_
  simpa [a, Fintype.sum_option, Fintype.sum_sum_type, apply_ite (fun φ : Module.Dual ℝ E ↦ φ v),
    sub_eq_add_neg, add_assoc] using LinearMap.congr_fun hsum' v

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
    (hA : linearizedCone g h x ⊆ posTangentConeAt (feasibleSet g h) x) :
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
