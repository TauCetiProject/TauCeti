/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Roots
public import TauCeti.Analysis.PDE.EllipticBoundary.PolyDerivOp
public import TauCeti.Analysis.Polynomial.UpperRootCount
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# Bounded solutions on the half-line

Freezing the coefficients of an elliptic boundary problem at a boundary point and Fourier
transforming in the tangential variables turns the operator into an ordinary differential operator
`p(D_t)`, `D_t = -i d/dt`, in the normal variable `t`, and the Lopatinskii–Shapiro condition asks
about its solutions that stay bounded as `t → ∞`. This file describes those solutions.

When `p` has no real root, `p = c M⁻ M⁺`
(`Polynomial.eq_C_leadingCoeff_mul_minusFactor_mul_plusFactor`), where
`M⁺ = Polynomial.plusFactor p` is the monic factor whose roots are the roots of `p` in the upper
half-plane and `M⁻ = Polynomial.minusFactor p` the one whose roots lie in the lower half-plane.
A smooth solution of `p(D_t) v = 0` is bounded on `[0, ∞)` exactly when it solves
`M⁺(D_t) v = 0` (`Polynomial.isBoundedHalfLineSolution_iff`): the exponentials `e^{iτt}` with
`Im τ > 0` decay, and those with `Im τ < 0` grow. So the bounded solutions form a space of dimension
`m⁺ = deg M⁺`, the number of roots of `p` in the upper half-plane
(`Polynomial.exists_linearIndependent_isBoundedHalfLineSolution`).

The proof does not write the solutions as exponential polynomials. Solutions of `M⁺(D_t) v = 0` are
bounded by induction on the factors `D_t - σ`, using `Im σ > 0` and the fencing form of the mean
value inequality. Conversely, a bounded solution has bounded derivatives
(`Polynomial.exists_norm_deriv_le_of_mem_polyDerivOpKer`): the space of solutions is
finite-dimensional and translation invariant, so `v'(0)` is a fixed linear combination of finitely
many values `v(s_i)` with `s_i ∈ [0, 1]`, and `v'(t)` the same combination of the `v(t + s_i)`.
Then `M⁺(D_t) v` is a bounded solution of `M⁻(D_t) w = 0`, and peeling off the factors `D_t - σ`,
`Im σ < 0`, shows that it vanishes.

## Main definitions

* `Polynomial.plusFactor p`: the monic factor `M⁺` of `p` with the roots of `p` in the upper
  half-plane.
* `Polynomial.minusFactor p`: the monic factor `M⁻` of `p` with the roots of `p` in the lower
  half-plane.
* `Polynomial.IsBoundedHalfLineSolution p v`: `v` is a smooth solution of `p(D_t) v = 0` that is
  bounded on `[0, ∞)`.

## Main results

* `Polynomial.eq_C_leadingCoeff_mul_minusFactor_mul_plusFactor`: without real roots,
  `p = c M⁻ M⁺` with `c` the leading coefficient.
* `Polynomial.isBoundedHalfLineSolution_iff`: for `p` without real roots, the bounded solutions are
  the smooth solutions of `M⁺(D_t) v = 0`.
* `Polynomial.exists_linearIndependent_isBoundedHalfLineSolution`: they form a space of dimension
  `deg M⁺`.

## References

* S. Agmon, A. Douglis, L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions II*, Comm. Pure Appl.
  Math. 17 (1964), Section 1.
* J. T. Wloka, B. Rowley, B. Lawruk, *Boundary value problems for elliptic systems*, Cambridge
  University Press (1995), Chapter 9.
-/

public section

noncomputable section

open Complex Set
open scoped ContDiff

namespace Polynomial

variable {p : ℂ[X]} {v : ℝ → ℂ}

/-! ### The factor `M⁺` -/

/-- The monic factor `M⁺` of `p` whose roots are the roots of `p` in the upper half-plane, with
their multiplicities. -/
def plusFactor (p : ℂ[X]) : ℂ[X] :=
  ((p.roots.filter fun z ↦ 0 < z.im).map fun z ↦ X - C z).prod

theorem plusFactor_def (p : ℂ[X]) :
    plusFactor p = ((p.roots.filter fun z ↦ 0 < z.im).map fun z ↦ X - C z).prod :=
  (rfl)

/-- `M⁺` is the factor `Polynomial.rootsFactor` of `p` for the roots in the upper half-plane. -/
theorem plusFactor_eq_rootsFactor (p : ℂ[X]) : plusFactor p = rootsFactor (0 < ·.im) p := by
  rw [plusFactor_def, rootsFactor_def]

theorem monic_plusFactor (p : ℂ[X]) : (plusFactor p).Monic :=
  plusFactor_eq_rootsFactor p ▸ monic_rootsFactor _ p

theorem plusFactor_ne_zero (p : ℂ[X]) : plusFactor p ≠ 0 :=
  plusFactor_eq_rootsFactor p ▸ rootsFactor_ne_zero _ p

@[simp]
theorem roots_plusFactor (p : ℂ[X]) :
    (plusFactor p).roots = p.roots.filter fun z ↦ 0 < z.im :=
  plusFactor_eq_rootsFactor p ▸ roots_rootsFactor _ p

theorem natDegree_plusFactor (p : ℂ[X]) :
    (plusFactor p).natDegree = Multiset.card (p.roots.filter fun z ↦ 0 < z.im) :=
  plusFactor_eq_rootsFactor p ▸ natDegree_rootsFactor _ p

/-- The degree `m⁺` of `M⁺ = Polynomial.plusFactor p` is the number of roots of `p` in the upper
half-plane, counted with multiplicity. -/
theorem natDegree_plusFactor_eq_upperRootCount (p : ℂ[X]) :
    (plusFactor p).natDegree = upperRootCount p := by
  rw [natDegree_plusFactor, upperRootCount_def, Multiset.countP_eq_card_filter]

theorem plusFactor_dvd (p : ℂ[X]) : plusFactor p ∣ p :=
  plusFactor_eq_rootsFactor p ▸ rootsFactor_dvd _ p

/-- The factor `M⁺` of `p ^ n` is the `n`-th power of that of `p`. -/
@[simp]
theorem plusFactor_pow (p : ℂ[X]) (n : ℕ) : plusFactor (p ^ n) = plusFactor p ^ n := by
  rw [plusFactor_eq_rootsFactor, plusFactor_eq_rootsFactor, rootsFactor_pow]

/-! ### The factor `M⁻` -/

/-- The monic factor `M⁻` of `p` whose roots are the roots of `p` in the lower half-plane, with
their multiplicities. -/
def minusFactor (p : ℂ[X]) : ℂ[X] :=
  ((p.roots.filter fun z ↦ z.im < 0).map fun z ↦ X - C z).prod

theorem minusFactor_def (p : ℂ[X]) :
    minusFactor p = ((p.roots.filter fun z ↦ z.im < 0).map fun z ↦ X - C z).prod :=
  (rfl)

/-- `M⁻` is the factor `Polynomial.rootsFactor` of `p` for the roots in the lower half-plane. -/
theorem minusFactor_eq_rootsFactor (p : ℂ[X]) : minusFactor p = rootsFactor (·.im < 0) p := by
  rw [minusFactor_def, rootsFactor_def]

theorem monic_minusFactor (p : ℂ[X]) : (minusFactor p).Monic :=
  minusFactor_eq_rootsFactor p ▸ monic_rootsFactor _ p

theorem minusFactor_ne_zero (p : ℂ[X]) : minusFactor p ≠ 0 :=
  minusFactor_eq_rootsFactor p ▸ rootsFactor_ne_zero _ p

@[simp]
theorem roots_minusFactor (p : ℂ[X]) :
    (minusFactor p).roots = p.roots.filter fun z ↦ z.im < 0 :=
  minusFactor_eq_rootsFactor p ▸ roots_rootsFactor _ p

theorem natDegree_minusFactor (p : ℂ[X]) :
    (minusFactor p).natDegree = Multiset.card (p.roots.filter fun z ↦ z.im < 0) :=
  minusFactor_eq_rootsFactor p ▸ natDegree_rootsFactor _ p

theorem minusFactor_dvd (p : ℂ[X]) : minusFactor p ∣ p :=
  minusFactor_eq_rootsFactor p ▸ rootsFactor_dvd _ p

/-- The factor `M⁻` of `p ^ n` is the `n`-th power of that of `p`. -/
@[simp]
theorem minusFactor_pow (p : ℂ[X]) (n : ℕ) : minusFactor (p ^ n) = minusFactor p ^ n := by
  rw [minusFactor_eq_rootsFactor, minusFactor_eq_rootsFactor, rootsFactor_pow]

/-- **The factorization `p = c M⁻ M⁺`.** If `p` has no real root, it is its leading coefficient
times the product of its lower and upper half-plane factors. -/
theorem eq_C_leadingCoeff_mul_minusFactor_mul_plusFactor
    (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) :
    p = C p.leadingCoeff * (minusFactor p * plusFactor p) := by
  have hp0 : p ≠ 0 := fun h ↦ hreal 0 (by simp [h])
  -- No root lies on the real axis, so the roots off the upper half-plane are in the lower one.
  have hfilter : (p.roots.filter fun z ↦ ¬0 < z.im) = p.roots.filter fun z ↦ z.im < 0 := by
    refine Multiset.filter_congr fun z hz ↦ ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) fun him ↦
      hreal z.re ?_, fun h ↦ not_lt.mpr h.le⟩
    rw [show ((z.re : ℂ)) = z from Complex.ext (by simp) (by simp [him])]
    exact (mem_roots hp0).mp hz
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
    (IsAlgClosed.card_roots_eq_natDegree (k := ℂ)),
    ← Multiset.filter_add_not (fun z : ℂ ↦ 0 < z.im) p.roots]
  rw [Multiset.map_add, Multiset.prod_add, hfilter]
  exact congrArg _ (mul_comm _ _)

/-! ### Bounded solutions -/

/-- A bounded solution of `p(D_t) v = 0` on `[0, ∞)`: a smooth solution on `ℝ` that is bounded on
`[0, ∞)`. -/
def IsBoundedHalfLineSolution (p : ℂ[X]) (v : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ v ∧ (∀ t, polyDerivOp p v t = 0) ∧ ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M

theorem isBoundedHalfLineSolution_def :
    IsBoundedHalfLineSolution p v ↔
      ContDiff ℝ ∞ v ∧ (∀ t, polyDerivOp p v t = 0) ∧ ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M :=
  (Iff.rfl)

/-- If `Im σ > 0` and `(D_t - σ) v` is bounded on `[0, ∞)`, then so is `v`. -/
private theorem exists_bound_of_polyDerivOp_X_sub_C {σ : ℂ} (hσ : 0 < σ.im)
    (hv : Differentiable ℝ v) {M : ℝ} (h : ∀ t ∈ Ici (0 : ℝ), ‖polyDerivOp (X - C σ) v t‖ ≤ M) :
    ∃ M', ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M' := by
  set a := σ.im
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 (mem_Ici.mpr le_rfl))
  refine ⟨‖v 0‖ + M / a, fun T hT ↦ ?_⟩
  -- `w = e^{-iσt} v` has `‖w'(t)‖ ≤ M e^{at}`.
  set w : ℝ → ℂ := fun x ↦ exp (-(I * σ) * x) * v x
  have hw : ∀ x : ℝ, HasDerivAt w (exp (-(I * σ) * x) * (I * polyDerivOp (X - C σ) v x)) x := by
    intro x
    convert (hasDerivAt_exp_mul_ofReal (-(I * σ)) x).fun_mul (hv x).hasDerivAt using 1
    rw [polyDerivOp_X_sub_C]
    linear_combination (-(exp (-(I * σ) * x) * deriv v x)) * I_sq
  have hB : ∀ x, HasDerivAt (fun x ↦ ‖v 0‖ + M / a * (Real.exp (a * x) - 1))
      (M * Real.exp (a * x)) x := by
    intro x
    have := (((hasDerivAt_id' x).const_mul a).exp.sub_const 1).const_mul (M / a)
    convert this.const_add ‖v 0‖ using 1
    field_simp
  have hwT := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := T) (f := w)
    (fun x _ ↦ (hw x).continuousAt.continuousWithinAt) (fun x _ ↦ (hw x).hasDerivWithinAt)
    (by simp [w]) hB (fun x hx ↦ ?_) (right_mem_Icc.mpr hT)
  · have hvT : v T = exp (I * σ * T) * w T := by
      simp only [w]
      rw [neg_mul, exp_neg, ← mul_assoc, mul_inv_cancel₀ (exp_ne_zero _), one_mul]
    have hIσ : (I * σ).re = -a := by simp [a]
    rw [hvT, norm_mul, norm_exp_mul_ofReal, hIσ, neg_mul]
    have hE : Real.exp (-(a * T)) * Real.exp (a * T) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hE1 : Real.exp (-(a * T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hT])
    have hMa : 0 ≤ M / a := div_nonneg hM hσ.le
    calc Real.exp (-(a * T)) * ‖w T‖
        ≤ Real.exp (-(a * T)) * (‖v 0‖ + M / a * (Real.exp (a * T) - 1)) :=
          mul_le_mul_of_nonneg_left hwT (Real.exp_pos _).le
      _ = Real.exp (-(a * T)) * ‖v 0‖ + M / a * (1 - Real.exp (-(a * T))) := by
          linear_combination (M / a) * hE
      _ ≤ ‖v 0‖ + M / a := by nlinarith [norm_nonneg (v 0), Real.exp_pos (-(a * T))]
  · have hre : (-(I * σ)).re = a := by simp [a]
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_exp_mul_ofReal, hre, mul_comm]
    exact mul_le_mul_of_nonneg_right (h x (mem_Ici.mpr hx.1)) (Real.exp_pos _).le

/-- If `Im σ < 0`, a solution of `(D_t - σ) v = 0` that is bounded on `[0, ∞)` vanishes. -/
private theorem eq_zero_of_polyDerivOp_X_sub_C_of_im_neg {σ : ℂ} (hσ : σ.im < 0)
    (hv : Differentiable ℝ v) (h : ∀ t, polyDerivOp (X - C σ) v t = 0) {M : ℝ}
    (hM : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M) : v = 0 := by
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖v 0‖ := norm_pos_iff.mpr hne
    set b := -σ.im
    have hb : 0 < b := by simp [b, hσ]
    set t := (|M| + 1) / (b * ‖v 0‖)
    have ht : 0 ≤ t := div_nonneg (by positivity) (by positivity)
    have hvt := hM t ht
    rw [eq_exp_mul_of_polyDerivOp_X_sub_C_eq_zero hv h 0 t, ofReal_zero, sub_zero, norm_mul,
      norm_exp_mul_ofReal] at hvt
    have hexp : 1 + b * t ≤ Real.exp ((I * σ).re * t) := by
      rw [add_comm, show (I * σ).re = b by simp [b]]
      exact Real.add_one_le_exp _
    have hbt : b * t * ‖v 0‖ = |M| + 1 := by
      simp only [t]
      field_simp
    nlinarith [le_abs_self M]
  ext t
  rw [eq_exp_mul_of_polyDerivOp_X_sub_C_eq_zero hv h 0 t, hv0, mul_zero, Pi.zero_apply]

/-- The product `∏ (X - σ)` over a multiset of complex numbers. -/
private abbrev prodXSubC (s : Multiset ℂ) : ℂ[X] := (s.map fun z ↦ X - C z).prod

/-- The solutions of `∏ (D_t - σ) v = 0` over `σ` in the upper half-plane are bounded on
`[0, ∞)`. -/
private theorem exists_bound_of_mem_polyDerivOpKer_prod {s : Multiset ℂ}
    (hs : ∀ z ∈ s, 0 < z.im) :
    ∀ v ∈ polyDerivOpKer (prodXSubC s), ∃ M, ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M := by
  induction s using Multiset.induction_on with
  | empty =>
    intro v hv
    refine ⟨0, fun t _ ↦ ?_⟩
    simpa [prodXSubC] using (mem_polyDerivOpKer.mp hv).2 t
  | cons σ s ih =>
    intro v hv
    rw [prodXSubC, Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C σ)] at hv
    have hy := polyDerivOp_mem_polyDerivOpKer_of_mul hv
    obtain ⟨M, hM⟩ := ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)) _ hy
    exact exists_bound_of_polyDerivOp_X_sub_C (hs σ (Multiset.mem_cons_self _ _))
      ((mem_polyDerivOpKer.mp hv).1.differentiable (by simp)) hM

/-- A solution of `p(D_t) v = 0` that vanishes on `[0, 1]` vanishes. -/
private theorem eq_zero_of_mem_polyDerivOpKer_of_eqOn (hp : p ≠ 0) (hv : v ∈ polyDerivOpKer p)
    (h : EqOn v 0 (Icc 0 1)) : v = 0 := by
  have hloc : v =ᶠ[nhds (1 / 2 : ℝ)] 0 :=
    Filter.mem_of_superset (Icc_mem_nhds (by norm_num) (by norm_num)) h
  refine eq_zero_of_polyDerivOp_eq_zero_of_iteratedDeriv_eq_zero hp (mem_polyDerivOpKer.mp hv).1
    (mem_polyDerivOpKer.mp hv).2 (t₀ := 1 / 2) fun k _ ↦ ?_
  rw [hloc.iteratedDeriv_eq k]
  simp

/-- **Bounded solutions have bounded derivatives.** If `p ≠ 0` and a solution of `p(D_t) v = 0`
is bounded on `[0, ∞)`, then so is its derivative. -/
theorem exists_norm_deriv_le_of_mem_polyDerivOpKer (hp : p ≠ 0) (hv : v ∈ polyDerivOpKer p)
    {M : ℝ} (hM : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M) :
    ∃ C, ∀ t ∈ Ici (0 : ℝ), ‖deriv v t‖ ≤ C := by
  have := finiteDimensional_polyDerivOpKer hp
  set K := polyDerivOpKer p
  let ev : ℝ → Module.Dual ℂ K := fun s ↦ LinearMap.proj s ∘ₗ K.subtype
  -- The evaluations at the points of `[0, 1]` span the dual of `K`.
  have hspan : Submodule.span ℂ (ev '' Icc 0 1) = ⊤ := by
    have hco : (Submodule.span ℂ (ev '' Icc 0 1)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [Submodule.mem_dualCoannihilator] at hu
      have h0 : EqOn (u : ℝ → ℂ) 0 (Icc 0 1) := fun s hs ↦
        hu _ (Submodule.subset_span ⟨s, hs, rfl⟩)
      exact (Submodule.mem_bot ℂ).mpr
        (Subtype.ext (eq_zero_of_mem_polyDerivOpKer_of_eqOn hp u.property h0))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (ev '' Icc 0 1)),
      hco, Submodule.dualAnnihilator_bot]
  -- So `u ↦ u'(0)` is a combination of finitely many evaluations.
  let d₀ : Module.Dual ℂ K :=
    { toFun u := deriv (u : ℝ → ℂ) 0
      map_add' u w := deriv_add
        (((mem_polyDerivOpKer.mp u.property).1.differentiable (by simp)) 0)
        (((mem_polyDerivOpKer.mp w.property).1.differentiable (by simp)) 0)
      map_smul' c u := by
        simp only [Submodule.coe_smul, RingHom.id_apply]
        exact deriv_const_smul_field c _ }
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp (hspan ▸ Submodule.mem_top : d₀ ∈ _)
  choose s hs hgs using fun i ↦ (g i).property
  refine ⟨∑ i, ‖f i‖ * M, fun t ht ↦ ?_⟩
  -- Apply that combination to the translate of `v` by `t`.
  have hvt := comp_add_const_mem_polyDerivOpKer hv t
  have hfgt := LinearMap.congr_fun hfg ⟨_, hvt⟩
  rw [LinearMap.sum_apply] at hfgt
  have key : deriv v t = ∑ i, f i * v (s i + t) := by
    calc deriv v t = d₀ ⟨_, hvt⟩ := by simp [d₀, deriv_comp_add_const]
      _ = ∑ i, f i * v (s i + t) := by
        rw [← hfgt]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.smul_apply, ← hgs i]
        simp [ev]
  rw [key]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _ (mem_Ici.mpr (by
    have := (hs i).1; have := mem_Ici.mp ht; linarith))) (norm_nonneg _)

/-- If `p ≠ 0` and a solution of `p(D_t) v = 0` is bounded on `[0, ∞)`, then so is `q(D_t) v`
for every polynomial `q`. -/
theorem exists_norm_polyDerivOp_le_of_mem_polyDerivOpKer (hp : p ≠ 0)
    (hv : v ∈ polyDerivOpKer p) {M : ℝ} (hM : ∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M) (q : ℂ[X]) :
    ∃ C, ∀ t ∈ Ici (0 : ℝ), ‖polyDerivOp q v t‖ ≤ C := by
  have hk : ∀ k, ∃ C, ∀ t ∈ Ici (0 : ℝ), ‖iteratedDeriv k v t‖ ≤ C := by
    intro k
    induction k with
    | zero => exact ⟨M, by simpa using hM⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      simpa [iteratedDeriv_succ] using
        exists_norm_deriv_le_of_mem_polyDerivOpKer hp (iteratedDeriv_mem_polyDerivOpKer hv k) hC
  choose C hC using hk
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖ * C k, fun t ht ↦ ?_⟩
  rw [polyDerivOp_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_I, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (hC k t ht) (norm_nonneg _)

/-- A solution of `∏ (D_t - σ) v = 0` over `σ` in the lower half-plane that is bounded on
`[0, ∞)` vanishes. -/
private theorem eq_zero_of_mem_polyDerivOpKer_prod {s : Multiset ℂ} (hs : ∀ z ∈ s, z.im < 0) :
    ∀ v ∈ polyDerivOpKer (prodXSubC s), ∀ M : ℝ, (∀ t ∈ Ici (0 : ℝ), ‖v t‖ ≤ M) → v = 0 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro v hv _ _
    ext t
    simpa [prodXSubC] using (mem_polyDerivOpKer.mp hv).2 t
  | cons σ s ih =>
    intro v hv M hM
    rw [prodXSubC, Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C σ)] at hv
    have hp : prodXSubC s * (X - C σ) ≠ 0 :=
      ((monic_multiset_prod_of_monic _ _ fun z _ ↦ monic_X_sub_C z).mul (monic_X_sub_C σ)).ne_zero
    have hy := polyDerivOp_mem_polyDerivOpKer_of_mul hv
    obtain ⟨C, hC⟩ := exists_norm_polyDerivOp_le_of_mem_polyDerivOpKer hp hv hM (X - C σ)
    have hy0 := ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)) _ hy C hC
    exact eq_zero_of_polyDerivOp_X_sub_C_of_im_neg (hs σ (Multiset.mem_cons_self _ _))
      ((mem_polyDerivOpKer.mp hv).1.differentiable (by simp))
      (fun t ↦ by rw [hy0, Pi.zero_apply]) hM

/-- **The bounded solutions on the half-line.** If `p` has no real root, the smooth solutions of
`p(D_t) v = 0` that are bounded on `[0, ∞)` are exactly the smooth solutions of `M⁺(D_t) v = 0`,
`M⁺ = plusFactor p` the factor of `p` with its roots in the upper half-plane. -/
theorem isBoundedHalfLineSolution_iff (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) :
    IsBoundedHalfLineSolution p v ↔
      ContDiff ℝ ∞ v ∧ ∀ t, polyDerivOp (plusFactor p) v t = 0 := by
  have hp0 : p ≠ 0 := fun h ↦ hreal 0 (by simp [h])
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hfac : ∀ u : ℝ → ℂ,
      polyDerivOp p u = p.leadingCoeff • polyDerivOp (minusFactor p * plusFactor p) u := by
    intro u
    conv_lhs => rw [eq_C_leadingCoeff_mul_minusFactor_mul_plusFactor hreal]
    rw [polyDerivOp_C_mul]
  constructor
  · rintro ⟨hv, hsol, M, hM⟩
    refine ⟨hv, fun t ↦ ?_⟩
    -- `M⁺(D_t) v` is a bounded solution of `M⁻(D_t) w = 0`, hence zero.
    have hy : polyDerivOp (plusFactor p) v ∈ polyDerivOpKer (minusFactor p) := by
      refine polyDerivOp_mem_polyDerivOpKer_of_mul
        (mem_polyDerivOpKer.mpr ⟨hv, fun t ↦ ?_⟩)
      have := congrFun (hfac v) t
      rw [hsol t, Pi.smul_apply, smul_eq_mul, eq_comm, mul_eq_zero] at this
      exact this.resolve_left hlead
    obtain ⟨C, hC⟩ :=
      exists_norm_polyDerivOp_le_of_mem_polyDerivOpKer hp0 (mem_polyDerivOpKer.mpr ⟨hv, hsol⟩) hM
        (plusFactor p)
    rw [minusFactor_def] at hy
    rw [eq_zero_of_mem_polyDerivOpKer_prod (fun z hz ↦ (Multiset.mem_filter.mp hz).2) _ hy C hC,
      Pi.zero_apply]
  · rintro ⟨hv, hplus⟩
    refine ⟨hv, fun t ↦ ?_, ?_⟩
    · rw [hfac v, polyDerivOp_mul hv,
        show polyDerivOp (plusFactor p) v = 0 from _root_.funext hplus]
      simp
    · rw [plusFactor_def] at hplus
      exact exists_bound_of_mem_polyDerivOpKer_prod (fun z hz ↦ (Multiset.mem_filter.mp hz).2) v
        (mem_polyDerivOpKer.mpr ⟨hv, hplus⟩)

/-- **Dimension of the bounded solutions.** If `p` has no real root, the smooth solutions of
`p(D_t) v = 0` that are bounded on `[0, ∞)` form a space of dimension `deg M⁺`, the number of
roots of `p` in the upper half-plane counted with multiplicity (`Polynomial.natDegree_plusFactor`).
-/
theorem exists_linearIndependent_isBoundedHalfLineSolution
    (hreal : ∀ τ : ℝ, p.eval (τ : ℂ) ≠ 0) :
    ∃ e : Fin (plusFactor p).natDegree → ℝ → ℂ, LinearIndependent ℂ e ∧
      ∀ v, IsBoundedHalfLineSolution p v ↔ v ∈ Submodule.span ℂ (range e) := by
  set K := polyDerivOpKer (plusFactor p)
  have := finiteDimensional_polyDerivOpKer (plusFactor_ne_zero p)
  let b := Module.finBasisOfFinrankEq ℂ K (finrank_polyDerivOpKer (plusFactor p))
  refine ⟨fun i ↦ (b i : ℝ → ℂ), b.linearIndependent.map' K.subtype K.ker_subtype,
    fun v ↦ ?_⟩
  have hspan : Submodule.span ℂ (range fun i ↦ (b i : ℝ → ℂ)) = K := by
    rw [show (range fun i ↦ (b i : ℝ → ℂ)) = K.subtype '' range b by
      rw [← range_comp]; rfl, Submodule.span_image, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  rw [hspan, isBoundedHalfLineSolution_iff hreal, mem_polyDerivOpKer]

/-- A bounded solution of `D_t² v = 0` on the half-line is constant: it is affine, and bounded on
`[0, ∞)`. Here `X²` has the real root `0`, so `Polynomial.isBoundedHalfLineSolution_iff` does not
apply. -/
theorem IsBoundedHalfLineSolution.eq_apply_zero_of_X_pow_two
    (hv : IsBoundedHalfLineSolution (X ^ 2) v) (t : ℝ) : v t = v 0 := by
  obtain ⟨hv, h, M, hM⟩ := isBoundedHalfLineSolution_def.mp hv
  have hd : Differentiable ℝ v := hv.differentiable (by simp)
  have hd' : Differentiable ℝ (deriv v) := (hv.iterate_deriv 1).differentiable (by simp)
  -- `v'' = 0`, so `v' = d` is constant and `v(t) = v(0) + d t`.
  have h2 : ∀ x, deriv (deriv v) x = 0 := fun x ↦ by
    simpa [iteratedDeriv_eq_iterate] using h x
  set d := deriv v 0
  have hw : ∀ y : ℝ, HasDerivAt (fun x : ℝ ↦ v x - d * x) (deriv v y - d) y := fun y ↦ by
    simpa using (hd y).hasDerivAt.fun_sub ((hasDerivAt_id y).ofReal_comp.const_mul d)
  have haff : ∀ x : ℝ, v x = v 0 + d * x := fun x ↦ by
    have hc := is_const_of_deriv_eq_zero (fun y ↦ (hw y).differentiableAt)
      (fun y ↦ by rw [(hw y).deriv, is_const_of_deriv_eq_zero hd' h2 y 0, sub_self]) x 0
    simp only [ofReal_zero, mul_zero, sub_zero] at hc
    linear_combination hc
  -- A nonzero slope would make `v` unbounded on `[0, ∞)`.
  have hd0 : d = 0 := by
    by_contra hne
    have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hne
    have hM0 : ‖v 0‖ ≤ M := hM 0 (Set.mem_Ici.mpr le_rfl)
    set T := (M + ‖v 0‖ + 1) / ‖d‖
    have hT : 0 ≤ T := div_nonneg (by linarith [norm_nonneg (v 0)]) hpos.le
    have hdT : ‖d * T‖ = M + ‖v 0‖ + 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hT, mul_div_cancel₀ _ hpos.ne']
    have hvT := hM T hT
    rw [haff T] at hvT
    have htri : ‖d * T‖ ≤ ‖v 0 + d * T‖ + ‖v 0‖ := by
      simpa using norm_sub_le (v 0 + d * T) (v 0)
    linarith
  rw [haff t, hd0, zero_mul, add_zero]

end Polynomial
