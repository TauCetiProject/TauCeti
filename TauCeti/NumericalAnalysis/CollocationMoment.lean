/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Polynomial.LebesgueConstant
import TauCeti.Analysis.Polynomial.Integral
import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.NumericalAnalysis.Quadrature.Interpolatory

/-!
# Orthogonality integrals of collocation parameters

For collocation parameters `c₁, …, cₘ` the orthogonality integrals are
`J(ν) = ∫₀¹ s^ν ∏ᵢ (s - cᵢ) ds`, `ν = 0, 1, …`. The number `κ` of leading moments that vanish
governs the superconvergence of collocation methods for Volterra integral equations at the mesh
points. If `J(ν) = 0` for all `ν < κ`, then `κ ≤ m`, and `κ ≤ m - 1` when `1` is one of the
parameters: the degree-`m` polynomial `p = ∏ᵢ (X - cᵢ)` is orthogonal on `[0, 1]` to every
polynomial of degree `< κ`, so it cannot be orthogonal to itself, and if `p = (X - 1) q` it cannot
be orthogonal to `q`, since `(s - 1) q(s)² ≤ 0` on `[0, 1]`. The parameters need not be distinct
or lie in `[0, 1]`.

The vanishing moments are what makes the integral over a cell `[a, b]` of a function vanishing at
the collocation points `a + cⱼ (b - a)` small. For distinct parameters, `J(ν) = 0` for all `ν < κ`
exactly when every polynomial of degree less than `m + κ` that vanishes at these points has
integral zero over `[a, b]`: in the coordinate of `[0, 1]` this is Jacobi's theorem on the
interpolatory quadrature rule at the parameters. Approximating a function `F` of class `C^(m + κ)`
on `[a, b]` by a polynomial of degree less than `m + κ`, and correcting that polynomial by its
interpolant at the collocation points, which is small because `F` vanishes there, gives
`|∫ₐᵇ F| ≤ (1 + m Λ) M (b - a)^(m + κ + 1) / (m + κ)!`, where `M` bounds `|F^(m + κ)|` on `[a, b]`
and `Λ` is the Lebesgue constant of the parameters on `[0, 1]`. Summed over the cells of a mesh of
width `h`, this bounds by `O(h^(m + κ))` the integral against a smooth weight of a function that
vanishes at the collocation points of every cell and is smooth on each cell, such as the defect
of a collocation solution; the error of the iterated collocation solution at the mesh points is
an integral of this kind.

## Main definitions

* `TauCeti.collocationMoment c ν`: the integral `J(ν)`.

## Main results

* `TauCeti.collocationMoment_order_le`: if `J(ν) = 0` for all `ν < κ`, then `κ ≤ m`, and
  `κ ≤ m - 1` when `1` is a collocation parameter.
* `TauCeti.quadrature_order_le`: an `m`-point quadrature rule that is exact on the monomials of
  degree `< p` over `[0, 1]` has `p ≤ 2 m`.
* `TauCeti.forall_integral_eval_eq_zero_iff_collocationMoment_eq_zero`: for distinct parameters,
  `J(ν) = 0` for all `ν < κ` iff every polynomial of degree less than `m + κ` vanishing at the
  collocation points of a cell `[a, b]`, `a ≠ b`, has integral zero over the cell.
* `TauCeti.abs_integral_le_of_collocationMoment_eq_zero`: if moreover the parameters lie in
  `[0, 1]`, a function of class `C^(m + κ)` on `[a, b]` that vanishes at the collocation points
  has integral at most `(1 + m Λ) M (b - a)^(m + κ + 1) / (m + κ)!` in absolute value.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, (2.2.42) and Theorem 2.2.6, p. 98.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, §1.4.1, Theorem 1.45, p. 22.
* J. C. Butcher, *B-Series: Algebraic Analysis of Numerical Methods*, Springer, 2021,
  Section 5.6, p. 202.
-/

public section

open Polynomial Finset

open scoped Nat

namespace TauCeti

/-- The orthogonality integrals `J(ν) = ∫₀¹ s^ν ∏ᵢ (s - cᵢ) ds` of collocation parameters
`c : Fin m → ℝ`. -/
noncomputable def collocationMoment {m : ℕ} (c : Fin m → ℝ) (ν : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s ^ ν * ∏ i, (s - c i)

/-- The defining formula of `TauCeti.collocationMoment`. -/
theorem collocationMoment_def {m : ℕ} (c : Fin m → ℝ) (ν : ℕ) :
    collocationMoment c ν = ∫ s in (0 : ℝ)..1, s ^ ν * ∏ i, (s - c i) :=
  (rfl)

/-- **How many collocation moments vanish.** If `J(ν) = 0` for all `ν < κ`, then `κ ≤ m`, and
`κ ≤ m - 1` when `1` is a collocation parameter. -/
theorem collocationMoment_order_le {m : ℕ} (c : Fin m → ℝ) {κ : ℕ}
    (hJ : ∀ ν < κ, collocationMoment c ν = 0) : κ ≤ m ∧ (1 ∈ Set.range c → κ ≤ m - 1) := by
  classical
  have horth : ∀ q : ℝ[X], q.natDegree < κ →
      ∫ s in (0 : ℝ)..1, (q * ∏ i, (X - C (c i))).eval s = 0 := fun q hq => by
    have h := Polynomial.integral_mul_eval_eq_zero_of_moments (m := κ) (μ := MeasureTheory.volume)
      (p := q) (u := fun s ↦ ∏ i, (s - c i))
      (by apply Continuous.intervalIntegrable; fun_prop) (fun i hi ↦ by
        simpa [collocationMoment_def, mul_comm] using hJ i hi)
      (Polynomial.mem_degreeLT.2 (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hq)))
    simpa [eval_prod, mul_comm] using h
  have hp : (∏ i, (X - C (c i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (c i)
  constructor
  · by_contra! h
    have hpos := integral_eval_pos (mul_ne_zero hp.ne_zero hp.ne_zero) zero_lt_one
      fun x _ => by rw [eval_mul]; exact mul_self_nonneg _
    rw [horth _ (by rwa [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin])]
      at hpos
    exact lt_irrefl _ hpos
  · rintro ⟨j, hj⟩
    by_contra! h
    set q := ∏ i ∈ univ.erase j, (X - C (c i))
    have hq : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (c i)
    have hpq : ∏ i, (X - C (c i)) = (X - C 1) * q := by
      rw [← hj]
      exact (mul_prod_erase _ _ (mem_univ j)).symm
    have hqdeg : q.natDegree < κ := by
      rwa [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem (mem_univ j), card_univ,
        Fintype.card_fin]
    have hpos := integral_eval_pos (p := -(q * ((X - C 1) * q)))
      (neg_ne_zero.mpr (mul_ne_zero hq.ne_zero (mul_ne_zero (X_sub_C_ne_zero 1) hq.ne_zero)))
      zero_lt_one fun x hx => by
        simp only [eval_neg, eval_mul, eval_sub, eval_X, eval_C]
        nlinarith [hx.2, mul_self_nonneg (q.eval x)]
    simp only [eval_neg, intervalIntegral.integral_neg] at hpos
    rw [← hpq, horth q hqdeg, neg_zero] at hpos
    exact lt_irrefl _ hpos

/-- **The degree bound for quadrature rules.** If an `m`-point rule with weights `b` and nodes `c`
integrates the monomials `x ^ q`, `q < p`, exactly over `[0, 1]`, then `p ≤ 2 m`. The nodes need
not be distinct and the weights need not be positive. -/
theorem quadrature_order_le {m p : ℕ} {b c : Fin m → ℝ}
    (h : ∀ q < p, ∑ i, b i * c i ^ q = 1 / (q + 1)) : p ≤ 2 * m := by
  by_contra! hp
  -- For `ν ≤ m` the rule integrates `x ^ ν ∏ i, (x - c i)` exactly, so this integral vanishes.
  refine absurd (collocationMoment_order_le c (κ := m + 1) fun ν hν ↦ ?_).1 (by simp)
  have hdeg : (X ^ ν * Lagrange.nodal univ c).degree < (p : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow, Lagrange.degree_nodal, card_fin]
    exact_mod_cast (by omega : ν + m < p)
  have hexact := sum_mul_eval_eq_integral_eval (a := 0) (b := 1) (μ := MeasureTheory.volume)
    (s := univ) (w := b) (v := c) (fun q hq ↦ by simpa using h q hq) hdeg
  rw [sum_eq_zero fun i hi ↦ by simp [Lagrange.eval_nodal_at_node hi]] at hexact
  simpa [collocationMoment_def, Lagrange.eval_nodal] using hexact.symm

/-- The integral over `[a, b]` in the coordinate `v` of `[0, 1]`, where `s = a + v (b - a)`. -/
private theorem integral_eq_sub_mul_integral_unitInterval (f : ℝ → ℝ) (a b : ℝ) :
    ∫ s in a..b, f s = (b - a) * ∫ v in (0 : ℝ)..1, f (a + v * (b - a)) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) f (b - a) a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h
  rw [← h]
  simp only [mul_comm _ (b - a), add_comm a]

/-- Vanishing orthogonality integrals `J(ν)`, `ν < κ`, make every polynomial of degree less than
`m + κ` that vanishes at the distinct parameters `c` integrate to zero over `[0, 1]`: by
Jacobi's theorem, the interpolatory rule at `c` is exact in degree `m + κ - 1`. -/
private theorem integral_unitInterval_eval_eq_zero {m κ : ℕ} {c : Fin m → ℝ}
    (hc : Function.Injective c) (hJ : ∀ ν < κ, collocationMoment c ν = 0) {r : ℝ[X]}
    (hr : r.degree < (m + κ : ℕ)) (h0 : ∀ j, r.eval (c j) = 0) :
    ∫ v in (0 : ℝ)..1, r.eval v = 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  set μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hint : ∀ j < Fintype.card (Fin m) + κ, MeasureTheory.Integrable (fun t : ℝ ↦ t ^ j) μ :=
    fun j _ ↦ ((continuous_pow j).integrableOn_Icc (a := 0) (b := 1)).mono_set
      Set.Ioc_subset_Icc_self
  have horth : ∀ s : ℝ[X], s.natDegree < κ →
      ∫ t, (Lagrange.nodal univ c).eval t * s.eval t ∂μ = 0 := fun s hs ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact integral_mul_eval_eq_zero_of_moments
      ((Lagrange.nodal univ c).continuous.intervalIntegrable 0 1)
      (fun i hi ↦ by simpa [collocationMoment_def, Lagrange.eval_nodal, mul_comm] using hJ i hi)
      (mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast hs)))
  have hrdeg : r.natDegree < Fintype.card (Fin m) + κ := by
    rw [Fintype.card_fin]
    exact_mod_cast (degree_eq_natDegree hr0) ▸ hr
  rw [intervalIntegral.integral_of_le zero_le_one,
    (forall_integral_eval_eq_sum_interpWeight_mul_iff κ hint hc).2 horth r hrdeg]
  exact sum_eq_zero fun j _ ↦ by rw [h0, mul_zero]

/-- **Exactness on a cell from vanishing moments.** For distinct collocation parameters `c` and
a cell `[a, b]` with `a ≠ b`, the orthogonality integrals `J(ν)`, `ν < κ`, all vanish iff every
polynomial of degree less than `m + κ` that vanishes at the collocation points `a + cⱼ (b - a)`
has integral zero over `[a, b]`. Equivalently, the interpolatory quadrature rule at the
collocation points of the cell is exact in degree `m + κ - 1`. -/
theorem forall_integral_eval_eq_zero_iff_collocationMoment_eq_zero {m : ℕ} {c : Fin m → ℝ}
    (hc : Function.Injective c) {a b : ℝ} (hab : a ≠ b) (κ : ℕ) :
    (∀ q : ℝ[X], q.degree < (m + κ : ℕ) → (∀ j, q.eval (a + c j * (b - a)) = 0) →
      ∫ s in a..b, q.eval s = 0) ↔ ∀ ν < κ, collocationMoment c ν = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨fun h ν hν ↦ ?_, fun hJ q hq h0 ↦ ?_⟩
  · -- Apply the hypothesis to `v ^ ν ∏ⱼ (v - cⱼ)`, written in the coordinate of `[a, b]`.
    set p : ℝ[X] := X ^ ν * Lagrange.nodal univ c
    set q : ℝ[X] := p.comp (C (b - a)⁻¹ * (X - C a))
    have hq (v : ℝ) : q.eval (a + v * (b - a)) = v ^ ν * ∏ i, (v - c i) := by
      simp only [q, p, eval_comp, eval_mul, eval_pow, eval_X, eval_C, eval_sub, Lagrange.eval_nodal]
      rw [add_sub_cancel_left, mul_comm v, inv_mul_cancel_left₀ hba]
    have hdeg : q.degree < (m + κ : ℕ) := by
      refine degree_le_natDegree.trans_lt ?_
      have hlin : (C (b - a)⁻¹ * (X - C a)).natDegree = 1 := by
        rw [natDegree_C_mul (inv_ne_zero hba), natDegree_X_sub_C]
      rw [natDegree_comp, hlin, mul_one, natDegree_mul (pow_ne_zero _ X_ne_zero)
        Lagrange.nodal_ne_zero, natDegree_X_pow, Lagrange.natDegree_nodal, card_univ,
        Fintype.card_fin]
      exact_mod_cast (by omega : ν + m < m + κ)
    have hint := h q hdeg fun j ↦ by
      rw [hq, prod_eq_zero (mem_univ j) (sub_self _), mul_zero]
    rw [integral_eq_sub_mul_integral_unitInterval] at hint
    simp only [hq] at hint
    exact (mul_eq_zero.mp hint).resolve_left hba
  · -- In the coordinate of `[0, 1]`, Jacobi's theorem makes the interpolatory rule at `c` exact.
    rw [integral_eq_sub_mul_integral_unitInterval]
    refine mul_eq_zero_of_right _ ?_
    set r := q.comp (C (b - a) * X + C a)
    have hr (v : ℝ) : r.eval v = q.eval (a + v * (b - a)) := by
      simp only [r, eval_comp, eval_add, eval_mul, eval_C, eval_X]
      ring_nf
    simp only [← hr]
    have hq0 : q.degree = r.degree := by
      rw [degree_comp (by rw [degree_linear hba]; exact one_pos), degree_linear hba, mul_one]
    exact integral_unitInterval_eval_eq_zero hc hJ (hq0 ▸ hq) fun j ↦ by rw [hr, h0]

/-- On a cell `[a, b]`, `a < b`, with distinct parameters and `J(ν) = 0` for `ν < κ`, a polynomial
`q` of degree less than `m + κ` has the same integral as its interpolant `I` at the collocation
points, and `|I| ≤ Λ ∑ⱼ |q(a + cⱼ (b - a))|` on the cell. -/
private theorem exists_integral_eval_eq_of_collocationMoment_eq_zero {m κ : ℕ} {c : Fin m → ℝ}
    (hc : Function.Injective c) (hJ : ∀ ν < κ, collocationMoment c ν = 0) {a b : ℝ} (hab : a < b)
    {q : ℝ[X]} (hq : q.degree < (m + κ : ℕ)) :
    ∃ I : ℝ[X], ∫ s in a..b, q.eval s = ∫ s in a..b, I.eval s ∧ ∀ s ∈ Set.Icc a b,
      |I.eval s| ≤ lebesgueConstant 0 1 univ c * ∑ j, |q.eval (a + c j * (b - a))| := by
  set x : Fin m → ℝ := fun j ↦ a + c j * (b - a)
  have hx : Set.InjOn x (univ : Finset (Fin m)) := fun i _ j _ hij ↦
    hc (mul_right_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel hij))
  set I := Lagrange.interpolate univ x (fun j ↦ q.eval (x j))
  have hIdeg : I.degree < (univ : Finset (Fin m)).card := Lagrange.degree_interpolate_lt _ hx
  have hIx (j : Fin m) : I.eval (x j) = q.eval (x j) :=
    Lagrange.eval_interpolate_at_node _ hx (mem_univ j)
  refine ⟨I, ?_, fun s hs ↦ ?_⟩
  · -- `q - I` vanishes at the collocation points, so it integrates to zero.
    have hqI := (forall_integral_eval_eq_zero_iff_collocationMoment_eq_zero hc hab.ne κ).2 hJ
      (q - I) ((degree_sub_le _ _).trans_lt (max_lt hq (hIdeg.trans_le ?_)))
      fun j ↦ by rw [eval_sub, hIx, sub_self]
    · simp only [eval_sub] at hqI
      rwa [intervalIntegral.integral_sub (q.continuous.intervalIntegrable a b)
        (I.continuous.intervalIntegrable a b), sub_eq_zero] at hqI
    · rw [card_univ, Fintype.card_fin]
      exact_mod_cast Nat.le_add_right m κ
  · refine (abs_eval_le_lebesgueConstant_mul_sum_abs_eval hc.injOn hab hIdeg hs).trans_eq ?_
    simp only [x, hIx]

/-- **Integrals of functions vanishing at the collocation points, from a polynomial
approximation.** Let the collocation parameters `c` be distinct and lie in `[0, 1]`, with
`J(ν) = 0` for all `ν < κ`. If `F` vanishes at the collocation points `a + cⱼ (b - a)` of `[a, b]`
and lies within `ε` of a polynomial of degree less than `m + κ` on `[a, b]`, then
`|∫ₐᵇ F| ≤ (1 + m Λ) ε (b - a)`, where `Λ` is the Lebesgue constant of `c` on `[0, 1]`. -/
theorem abs_integral_le_of_collocationMoment_eq_zero_of_abs_sub_eval_le {m κ : ℕ}
    {c : Fin m → ℝ} (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hJ : ∀ ν < κ, collocationMoment c ν = 0) {a b ε : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (h0 : ∀ j, F (a + c j * (b - a)) = 0)
    {q : ℝ[X]} (hq : q.degree < (m + κ : ℕ)) (hFq : ∀ x ∈ Set.Icc a b, |F x - q.eval x| ≤ ε) :
    |∫ s in a..b, F s| ≤ (1 + m * lebesgueConstant 0 1 univ c) * ε * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨I, hqI, hIq⟩ := exists_integral_eval_eq_of_collocationMoment_eq_zero hc hJ hab hq
  have hI (s : ℝ) (hs : s ∈ Set.Icc a b) : |I.eval s| ≤ m * lebesgueConstant 0 1 univ c * ε := by
    refine (hIq s hs).trans ?_
    rw [mul_comm (m : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ ε fun j _ ↦ ?_).trans_eq (by simp))
      lebesgueConstant_nonneg
    have hmem := (convex_Icc a b).add_smul_sub_mem (Set.left_mem_Icc.mpr hab.le)
      (Set.right_mem_Icc.mpr hab.le) (hc01 j)
    have h := hFq _ (by rwa [smul_eq_mul] at hmem)
    rwa [h0 j, zero_sub, abs_neg] at h
  by_cases hF : IntervalIntegrable F MeasureTheory.volume a b
  swap
  · -- A non-integrable `F` has integral `0` by convention.
    have hε := (abs_nonneg _).trans (hFq a (Set.left_mem_Icc.mpr hab.le))
    have := lebesgueConstant_nonneg (a := 0) (b := 1) (s := univ) (v := c)
    rw [intervalIntegral.integral_undef hF, abs_zero]
    have := (sub_pos.mpr hab).le
    positivity
  -- Since `∫ q = ∫ I`, we have `∫ F = ∫ (F - q + I)`, and `|F - q + I| ≤ (1 + m Λ) ε`.
  have hpoly (p : ℝ[X]) := p.continuous.intervalIntegrable (μ := MeasureTheory.volume) a b
  have hsplit : ∫ s in a..b, F s = ∫ s in a..b, (F s - q.eval s + I.eval s) := by
    rw [intervalIntegral.integral_add (hF.sub (hpoly q)) (hpoly I),
      intervalIntegral.integral_sub hF (hpoly q), hqI, sub_add_cancel]
  rw [hsplit, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (1 + m * lebesgueConstant 0 1 univ c) * ε) fun s hs ↦ ?_).trans_eq ?_
  · rw [Set.uIoc_of_le hab.le] at hs
    have hs' := Set.Ioc_subset_Icc_self hs
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans ((add_le_add (hFq s hs') (hI s hs')).trans_eq (by ring))
  · rw [abs_of_pos (sub_pos.mpr hab)]

/-- **Integrals of functions vanishing at the collocation points.** Let the collocation
parameters `c` be distinct and lie in `[0, 1]`, with `J(ν) = 0` for all `ν < κ`. If `F` is of
class `C^(m + κ)` on `[a, b]`, its derivative of order `m + κ` within `[a, b]` is bounded by `M`
in absolute value, and `F` vanishes at the collocation points `a + cⱼ (b - a)`, then
`|∫ₐᵇ F| ≤ (1 + m Λ) M (b - a)^(m + κ + 1) / (m + κ)!`, where `Λ` is the Lebesgue constant of `c`
on `[0, 1]`. -/
theorem abs_integral_le_of_collocationMoment_eq_zero {m κ : ℕ} {c : Fin m → ℝ}
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hJ : ∀ ν < κ, collocationMoment c ν = 0) {a b M : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ (m + κ : ℕ) F (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (m + κ) F (Set.Icc a b) x| ≤ M)
    (h0 : ∀ j, F (a + c j * (b - a)) = 0) :
    |∫ s in a..b, F s| ≤
      (1 + m * lebesgueConstant 0 1 univ c) * (M / (m + κ)!) * (b - a) ^ (m + κ + 1) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  set n := m + κ
  -- Approximate `F` by its interpolant `q` at the `n` points `a + (i / n) (b - a)`.
  set v : Fin n → ℝ := fun i ↦ (i : ℝ) / n
  have hv : Set.InjOn v (univ : Finset (Fin n)) := fun i _ j _ hij ↦ by
    have hn : (n : ℝ) ≠ 0 := by have := i.pos; positivity
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ hn).mp hij)
  have hv01 (i : Fin n) : v i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) (Nat.cast_nonneg n)⟩
  set u : Fin n → ℝ := fun i ↦ a + v i * (b - a)
  have hu : Set.InjOn u (univ : Finset (Fin n)) := fun i hi j hj hij ↦
    hv hi hj (mul_right_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel hij))
  set q := Lagrange.interpolate univ u (fun i ↦ F (u i))
  have hcard : (univ : Finset (Fin n)).card = n := by simp
  have hq : q.degree < (n : ℕ) := hcard ▸ Lagrange.degree_interpolate_lt _ hu
  refine (abs_integral_le_of_collocationMoment_eq_zero_of_abs_sub_eval_le hc hc01 hJ hab.le
    h0 hq (ε := M / n ! * (b - a) ^ n)
    fun x hx ↦ ?_).trans_eq (by ring)
  have h := (hcard ▸ hF).abs_sub_eval_le_of_nodal_error_le (hcard ▸ hM) hv (fun i _ ↦ hv01 i)
    subset_rfl (hcard ▸ hq) (ε := 0)
    (fun i hi ↦ by rw [Lagrange.eval_interpolate_at_node _ hu hi, sub_self, abs_zero]) hx
  simpa [hcard] using h

end TauCeti
