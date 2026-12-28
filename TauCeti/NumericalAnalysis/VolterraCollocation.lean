/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.MeasureTheory.Integral.Kernel.Volterra.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.Polynomial.InterpolationError
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Partition
import TauCeti.Order.Fin.Basic

/-!
# Piecewise polynomial collocation for Volterra equations

Let `0 = t₀ < t₁ < ⋯ < t_N = T` be a mesh of `[0, T]` and `c₁, …, cₘ` distinct collocation
parameters in `[0, 1]`. The collocation solution of the Volterra equation
`y(t) = g(t) + ∫₀ᵗ W(t, s) y(s) ds` is, on each cell `(tᵢ, tᵢ₊₁]`, a polynomial `pᵢ` of degree
less than `m` such that the equation holds at the `m` collocation points `tᵢ + c_j (tᵢ₊₁ - tᵢ)`
of the cell, earlier cells entering through their full integrals. The collocation solution need
not be continuous at the mesh points.

For `m > 0` and the kernel `W(t, s) = (t - s)^(-α) K(t, s)` with `α < 1` and `K` continuous on
the triangle `0 ≤ s ≤ t ≤ T`, the collocation equations have exactly one solution, for every `g`,
on every mesh fine enough. On each cell the equations are an `m × m` linear system
`I − h^(1 − α) Bᵢ`, with `Bᵢ` bounded uniformly in the mesh: in the Lagrange coordinates of the
cell, a polynomial of degree less than `m` is bounded on the cell by the Lebesgue constant of `c`
on `[0, 1]` times the sum of its absolute values at the collocation points
(`TauCeti.abs_eval_le_lebesgueConstant_mul_sum_abs_eval`). So the homogeneous equations have
only the trivial solution, cell by cell, and the whole square linear system is invertible.

For `W = K` of class `Cᵐ` on the triangle and `g` of class `Cᵐ` on `[0, T]`, we compare each
polynomial with the continuous solution `y`. The maximum error on each closed cell is bounded
by the interpolation remainder plus a multiple of the maximum nodal error. That error
depends on all cells up to and including the current one. For small enough mesh width, the
current-cell term can be absorbed on the left, and the discrete Grönwall inequality
`TauCeti.le_mul_exp_of_le_add_mul_sum` bounds the remaining propagation independently of the mesh.

## Main definitions

* `TauCeti.IsVolterraMesh T h t`: `t` is a mesh of `[0, T]` with widths at most `h`.
* `TauCeti.IsVolterraCollocation t c W g p`: the polynomials `p` solve the collocation equations.

## Main results

* `TauCeti.IsVolterraMesh.nonneg`, `TauCeti.IsVolterraMesh.le`, `TauCeti.IsVolterraMesh.sub_pos`,
  `TauCeti.IsVolterraMesh.mono`: the nodes lie in `[0, T]`, the cells have positive width, and
  the width bound can be enlarged.
* `TauCeti.existsUnique_volterraCollocation`: unique solvability of the collocation equations on
  fine meshes.
* `TauCeti.IsVolterraMesh.le_of_volterra_error_recurrence`: a discrete Grönwall bound for an
  implicit recurrence with sufficiently small weighted widths through the cell of interest.
* `TauCeti.IsVolterraCollocation.sub_eval_eq`: the error at a collocation point as integrals
  of the kernel row at that point times the cell errors.
* `TauCeti.IsVolterraCollocation.abs_sub_eval_le_sum_integral`,
  `TauCeti.IsVolterraCollocation.abs_sub_eval_le_integral` and
  `TauCeti.IsVolterraCollocation.abs_sub_eval_le`: nodal bounds from cellwise majorants,
  a common majorant and a bounded kernel, respectively.
* `TauCeti.IsVolterraCollocation.abs_sub_eval_le_of_continuousOn`: the nodal bound on a mesh
  for a continuous kernel and a continuous solution.
* `TauCeti.exists_volterraCollocation_error_le`: global order `m` for `Cᵐ` data.

The definitions follow `IsVolterraCollocation` in `NASC/IntegralEquations/Volterra.lean` of
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), where the solvability theorem
is stated. The solvability proof was written with AI assistance (Claude).

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Definition 2.2.1 and (2.2.6), pp. 84–85,
  Theorem 2.2.1, p. 87, Theorem 2.2.3, p. 92, and Theorem 6.2.1, p. 364.
-/

public section

noncomputable section

open Polynomial Finset Set MeasureTheory

namespace TauCeti

/-- A mesh `0 = t₀ < t₁ < ⋯ < t_N = T` of `[0, T]` with all widths at most `h`. -/
def IsVolterraMesh (T h : ℝ) {N : ℕ} (t : Fin (N + 1) → ℝ) : Prop :=
  StrictMono t ∧ t 0 = 0 ∧ t (Fin.last N) = T ∧ ∀ i : Fin N, t i.succ - t i.castSucc ≤ h

/-- The defining property of `TauCeti.IsVolterraMesh`. -/
theorem isVolterraMesh_iff {T h : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ} :
    IsVolterraMesh T h t ↔
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last N) = T ∧ ∀ i : Fin N, t i.succ - t i.castSucc ≤ h :=
  Iff.rfl

namespace IsVolterraMesh

variable {T h : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}

/-- The nodes of a mesh are strictly increasing. -/
theorem strictMono (ht : IsVolterraMesh T h t) : StrictMono t :=
  (isVolterraMesh_iff.1 ht).1

/-- The cells of a mesh have widths at most `h`. -/
theorem sub_le (ht : IsVolterraMesh T h t) (i : Fin N) : t i.succ - t i.castSucc ≤ h :=
  (isVolterraMesh_iff.1 ht).2.2.2 i

/-- The first node of a mesh of `[0, T]` is `0`. -/
theorem apply_zero (ht : IsVolterraMesh T h t) : t 0 = 0 :=
  (isVolterraMesh_iff.1 ht).2.1

/-- The last node of a mesh of `[0, T]` is `T`. -/
theorem apply_last (ht : IsVolterraMesh T h t) : t (Fin.last N) = T :=
  (isVolterraMesh_iff.1 ht).2.2.1

/-- The nodes of a mesh of `[0, T]` are nonnegative. -/
theorem nonneg (ht : IsVolterraMesh T h t) (k : Fin (N + 1)) : 0 ≤ t k :=
  ht.apply_zero ▸ ht.strictMono.monotone (Fin.zero_le k)

/-- The nodes of a mesh of `[0, T]` are at most `T`. -/
theorem le (ht : IsVolterraMesh T h t) (k : Fin (N + 1)) : t k ≤ T :=
  ht.apply_last ▸ ht.strictMono.monotone (Fin.le_last k)

/-- The cells of a mesh have positive widths. -/
theorem sub_pos (ht : IsVolterraMesh T h t) (i : Fin N) : 0 < t i.succ - t i.castSucc :=
  _root_.sub_pos.2 (ht.strictMono (Fin.castSucc_lt_succ (i := i)))

/-- A mesh with widths at most `h` has widths at most every `h' ≥ h`. -/
theorem mono {h' : ℝ} (ht : IsVolterraMesh T h t) (hh : h ≤ h') : IsVolterraMesh T h' t :=
  isVolterraMesh_iff.2
    ⟨ht.strictMono, ht.apply_zero, ht.apply_last, fun i ↦ (ht.sub_le i).trans hh⟩

end IsVolterraMesh

/-- **The collocation equations** for `y = g + ∫₀ᵗ W(t, s) y(s) ds`: on each cell
`(tᵢ, tᵢ₊₁]` the solution is the polynomial `p i` of degree less than `m`, and the equation holds
at the points `tᵢ + c_j (tᵢ₊₁ - tᵢ)`; earlier cells enter by their full integrals and the current
cell by its integral up to the collocation point. -/
def IsVolterraCollocation {N m : ℕ} (t : Fin (N + 1) → ℝ) (c : Fin m → ℝ) (W : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (p : Fin N → ℝ[X]) : Prop :=
  (∀ i, (p i).natDegree < m) ∧ ∀ (i : Fin N) (j : Fin m),
    (p i).eval (t i.castSucc + c j * (t i.succ - t i.castSucc)) =
      g (t i.castSucc + c j * (t i.succ - t i.castSucc)) +
      (∑ k ∈ Finset.univ.filter (· < i), ∫ s in t k.castSucc..t k.succ,
        W (t i.castSucc + c j * (t i.succ - t i.castSucc)) s * (p k).eval s) +
      ∫ s in t i.castSucc..(t i.castSucc + c j * (t i.succ - t i.castSucc)),
        W (t i.castSucc + c j * (t i.succ - t i.castSucc)) s * (p i).eval s

/-- The defining property of `TauCeti.IsVolterraCollocation`. -/
theorem isVolterraCollocation_iff {N m : ℕ} {t : Fin (N + 1) → ℝ} {c : Fin m → ℝ}
    {W : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {p : Fin N → ℝ[X]} :
    IsVolterraCollocation t c W g p ↔ (∀ i, (p i).natDegree < m) ∧ ∀ (i : Fin N) (j : Fin m),
      (p i).eval (t i.castSucc + c j * (t i.succ - t i.castSucc)) =
        g (t i.castSucc + c j * (t i.succ - t i.castSucc)) +
        (∑ k ∈ Finset.univ.filter (· < i), ∫ s in t k.castSucc..t k.succ,
          W (t i.castSucc + c j * (t i.succ - t i.castSucc)) s * (p k).eval s) +
        ∫ s in t i.castSucc..(t i.castSucc + c j * (t i.succ - t i.castSucc)),
          W (t i.castSucc + c j * (t i.succ - t i.castSucc)) s * (p i).eval s :=
  Iff.rfl

/-- **One cell**: if `q` of degree less than `m` solves the homogeneous collocation equations of
the kernel `(τ - s)^(-α) K(τ, s)` on the cell `[a, b]`, with `|K| ≤ C` there and
`m C Λ (b - a)^(1 - α) / (1 - α) < 1` with `Λ` the Lebesgue constant of `c` on `[0, 1]`, then
`q = 0`. -/
private theorem eq_zero_of_eval_eq_integral {m : ℕ} {c : Fin m → ℝ}
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    {α C a b : ℝ} (hα1 : α < 1) (hC0 : 0 ≤ C) {K : ℝ → ℝ → ℝ} (hab : a < b)
    (hK : ∀ τ ∈ Icc a b, ∀ s ∈ Icc a τ, |K τ s| ≤ C)
    (hsmall : m * C * lebesgueConstant 0 1 univ c / (1 - α) * (b - a) ^ (1 - α) < 1) {q : ℝ[X]}
    (hq : q.degree < m)
    (heq : ∀ j, q.eval (a + c j * (b - a)) = ∫ s in a..(a + c j * (b - a)),
      (a + c j * (b - a) - s) ^ (-α) * K (a + c j * (b - a)) s * q.eval s) :
    q = 0 := by
  set Λ := lebesgueConstant 0 1 univ c
  have hΛ0 : 0 ≤ Λ := lebesgueConstant_nonneg
  have hΛ (s : ℝ) (hs : s ∈ Icc a b) : |q.eval s| ≤ Λ * ∑ j, |q.eval (a + c j * (b - a))| :=
    abs_eval_le_lebesgueConstant_mul_sum_abs_eval hc.injOn hab
      (by rwa [card_univ, Fintype.card_fin]) hs
  set M := ∑ j, |q.eval (a + c j * (b - a))|
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ ↦ abs_nonneg _
  have : 0 < 1 - α := sub_pos.2 hα1
  have hj (j : Fin m) :
      |q.eval (a + c j * (b - a))| ≤ C * (Λ * M) * (b - a) ^ (1 - α) / (1 - α) := by
    set τ := a + c j * (b - a)
    have hτ : τ ∈ Icc a b := ⟨by nlinarith [(hc01 j).1], by nlinarith [(hc01 j).2]⟩
    rw [heq j, ← Real.norm_eq_abs]
    calc _ ≤ ∫ s in a..τ, C * (Λ * M) * (τ - s) ^ (-α) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 (ae_of_all _ fun s hs ↦ ?_)
            ((intervalIntegrable_sub_rpow (by linarith) _ _).const_mul _)
          have h0 : 0 ≤ (τ - s) ^ (-α) := Real.rpow_nonneg (sub_nonneg.2 hs.2) _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, mul_comm (C * _), mul_assoc]
          gcongr
          · exact hK τ hτ s ⟨hs.1.le, hs.2⟩
          · exact hΛ s ⟨hs.1.le, hs.2.trans hτ.2⟩
      _ = C * (Λ * M) * ((τ - a) ^ (1 - α) / (1 - α)) := by
          rw [intervalIntegral.integral_const_mul, integral_sub_rpow (by linarith), neg_add_eq_sub]
      _ ≤ _ := by
          rw [mul_div_assoc]
          gcongr
          · exact sub_nonneg.2 hτ.1
          · linarith [hτ.2]
  have hle : M ≤ M * (m * C * Λ / (1 - α) * (b - a) ^ (1 - α)) := by
    calc M ≤ ∑ _j : Fin m, C * (Λ * M) * (b - a) ^ (1 - α) / (1 - α) := sum_le_sum fun j _ ↦ hj j
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hM : M = 0 := le_antisymm (by nlinarith) hM0
  refine eq_zero_of_infinite_isRoot q ((Icc_infinite hab).mono fun s hs ↦ ?_)
  have : |q.eval s| ≤ Λ * M := hΛ s hs
  rw [hM, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- The `j`-th collocation point `tᵢ + c_j (tᵢ₊₁ - tᵢ)` of the cell `i`. -/
private def collocationPoint {N m : ℕ} (t : Fin (N + 1) → ℝ) (c : Fin m → ℝ) (i : Fin N)
    (j : Fin m) : ℝ :=
  t i.castSucc + c j * (t i.succ - t i.castSucc)

/-- The left side minus the integral terms of the collocation equations, without `g`. -/
private def collocationResidual {N m : ℕ} (t : Fin (N + 1) → ℝ) (c : Fin m → ℝ)
    (W : ℝ → ℝ → ℝ) (p : Fin N → ℝ[X]) (i : Fin N) (j : Fin m) : ℝ :=
  (p i).eval (collocationPoint t c i j) -
    ((∑ k ∈ univ.filter (· < i), ∫ s in t k.castSucc..t k.succ,
        W (collocationPoint t c i j) s * (p k).eval s) +
      ∫ s in t i.castSucc..collocationPoint t c i j, W (collocationPoint t c i j) s * (p i).eval s)

/-- The collocation equations as `collocationResidual t c W p = g` at the collocation points. -/
private theorem isVolterraCollocation_iff_collocationResidual {N m : ℕ}
    {t : Fin (N + 1) → ℝ} {c : Fin m → ℝ} {W : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {p : Fin N → ℝ[X]} :
    IsVolterraCollocation t c W g p ↔ (∀ i, (p i).natDegree < m) ∧
      collocationResidual t c W p = fun i j ↦ g (collocationPoint t c i j) := by
  simp only [isVolterraCollocation_iff, funext_iff, collocationResidual, collocationPoint,
    sub_eq_iff_eq_add, add_assoc]

/-- `collocationResidual` is additive when the integrands are integrable. -/
private theorem collocationResidual_add {N m : ℕ} {t : Fin (N + 1) → ℝ} {c : Fin m → ℝ}
    {W : ℝ → ℝ → ℝ}
    (hfull : ∀ i j, ∀ k < i, ∀ q : ℝ[X], IntervalIntegrable
      (fun s ↦ W (collocationPoint t c i j) s * q.eval s) volume (t k.castSucc) (t k.succ))
    (hcur : ∀ i j, ∀ q : ℝ[X], IntervalIntegrable
      (fun s ↦ W (collocationPoint t c i j) s * q.eval s) volume (t i.castSucc)
        (collocationPoint t c i j))
    (p q : Fin N → ℝ[X]) :
    collocationResidual t c W (p + q) =
      collocationResidual t c W p + collocationResidual t c W q := by
  funext i j
  simp only [collocationResidual, Pi.add_apply, eval_add, mul_add]
  rw [sum_congr rfl fun k hk ↦ intervalIntegral.integral_add (hfull i j k (mem_filter.1 hk).2 _)
    (hfull i j k (mem_filter.1 hk).2 _), sum_add_distrib,
    intervalIntegral.integral_add (hcur i j _) (hcur i j _)]
  ring

/-- `collocationResidual` is homogeneous. -/
private theorem collocationResidual_smul {N m : ℕ} {t : Fin (N + 1) → ℝ} {c : Fin m → ℝ}
    {W : ℝ → ℝ → ℝ} (a : ℝ) (p : Fin N → ℝ[X]) :
    collocationResidual t c W (a • p) = a • collocationResidual t c W p := by
  funext i j
  simp only [collocationResidual, Pi.smul_apply, smul_eq_mul, eval_smul, mul_left_comm (W _ _),
    intervalIntegral.integral_const_mul, ← mul_sum]
  ring

/-- The collocation points of a cell lie in the cell. -/
private theorem collocationPoint_mem {N m : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {c : Fin m → ℝ} (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) (i : Fin N) (j : Fin m) :
    collocationPoint t c i j ∈ Icc (t i.castSucc) (t i.succ) := by
  have := sub_pos.2 (ht (Fin.castSucc_lt_succ (i := i)))
  constructor <;> simp only [collocationPoint] <;> nlinarith [(hc01 j).1, (hc01 j).2]

/-- **Uniqueness, cell by cell**: on a mesh whose cells are small enough for
`eq_zero_of_eval_eq_integral`, the homogeneous collocation equations have only the trivial
solution. -/
private theorem eq_zero_of_collocationResidual_eq_zero {N m : ℕ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) {c : Fin m → ℝ} (hc : Function.Injective c)
    (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    {T α C : ℝ} (hα1 : α < 1) (hC0 : 0 ≤ C) {K : ℝ → ℝ → ℝ}
    (hK : ∀ x ∈ volterraTriangle T, |K x.1 x.2| ≤ C) (h0 : ∀ k, 0 ≤ t k) (hT : ∀ k, t k ≤ T)
    (hsmall : ∀ i : Fin N,
      m * C * lebesgueConstant 0 1 univ c / (1 - α) * (t i.succ - t i.castSucc) ^ (1 - α) < 1)
    {p : Fin N → ℝ[X]} (hp : ∀ i, (p i).degree < m)
    (h : collocationResidual t c (fun t s ↦ (t - s) ^ (-α) * K t s) p = 0) : p = 0 := by
  suffices ∀ i, p i = 0 from funext this
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine eq_zero_of_eval_eq_integral hc hc01 hα1 hC0 (ht (Fin.castSucc_lt_succ (i := i)))
      (fun τ hτ s hs ↦
        hK (τ, s) (mem_volterraTriangle.2 ⟨(h0 _).trans hs.1, hs.2, hτ.2.trans (hT _)⟩))
      (hsmall i) (hp i) fun j ↦ ?_
    have := congrFun (congrFun h i) j
    simp only [collocationResidual, collocationPoint, Pi.zero_apply] at this
    rw [sum_eq_zero fun k hk ↦ by simp [ih k (mem_filter.1 hk).2]] at this
    linarith

/-- **Unique solvability of the collocation equations**: for `K` continuous on the triangle and
`α < 1` there is `hbar > 0` such that on every mesh of width below `hbar` the collocation
equations of the kernel `(t - s)^(-α) K(t, s)` have exactly one solution, for every `g`. -/
theorem existsUnique_volterraCollocation {m : ℕ} (hm : 0 < m) {T α : ℝ} (hα1 : α < 1)
    {c : Fin m → ℝ} (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) :
    ∃ hbar > 0, ∀ (g : ℝ → ℝ) (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh T h t →
      h < hbar →
      ∃! p : Fin N → ℝ[X], IsVolterraCollocation t c (fun t s ↦ (t - s) ^ (-α) * K t s) g p := by
  obtain ⟨C, hC⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  set A := m * max C 0 * lebesgueConstant 0 1 univ c / (1 - α)
  have hα : 0 < 1 - α := sub_pos.2 hα1
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by positivity) lebesgueConstant_nonneg) hα.le
  refine ⟨(A + 1)⁻¹ ^ (1 - α)⁻¹, by positivity, fun g N t h hmesh hh ↦ ?_⟩
  have ht := hmesh.strictMono
  have h0 := hmesh.nonneg
  have hT := hmesh.le
  have hsmall (i : Fin N) : A * (t i.succ - t i.castSucc) ^ (1 - α) < 1 := by
    have h1 : (t i.succ - t i.castSucc) ^ (1 - α) < (A + 1)⁻¹ := by
      calc _ < ((A + 1)⁻¹ ^ (1 - α)⁻¹) ^ (1 - α) :=
            Real.rpow_lt_rpow (hmesh.sub_pos i).le ((hmesh.sub_le i).trans_lt hh) hα
        _ = (A + 1)⁻¹ := Real.rpow_inv_rpow (by positivity) hα.ne'
    calc A * _ ≤ A * (A + 1)⁻¹ := mul_le_mul_of_nonneg_left h1.le hA
      _ < 1 := by rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  have hint (i : Fin N) (j : Fin m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
      (hy : y ≤ collocationPoint t c i j) (q : ℝ[X]) :=
    intervalIntegrable_sub_rpow_mul_volterra_mul hα1 hK hx hxy hy
      ((collocationPoint_mem ht hc01 i j).2.trans (hT _)) (Polynomial.continuous q).continuousOn
  let Φ : (Fin N → degreeLT ℝ m) →ₗ[ℝ] Fin N → Fin m → ℝ :=
    { toFun := fun p ↦ collocationResidual t c (fun t s ↦ (t - s) ^ (-α) * K t s) fun i ↦ p i
      map_add' := fun p q ↦ collocationResidual_add
        (fun i j k hk ↦ by
          obtain ⟨h₁, h₂⟩ := ht.monotone.succ_mem_Icc_of_lt hk (collocationPoint_mem ht hc01 i j).1
          exact hint i j (h0 _) h₁ h₂)
        (fun i j ↦ hint i j (h0 _) (collocationPoint_mem ht hc01 i j).1 le_rfl) _ _
      map_smul' := fun a p ↦ collocationResidual_smul a _ }
  have hΦ (p : Fin N → degreeLT ℝ m) :
      Φ p = collocationResidual t c (fun t s ↦ (t - s) ^ (-α) * K t s) fun i ↦ p i :=
    by simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun p hp ↦ funext fun i ↦ Subtype.ext ?_
    exact congrFun (eq_zero_of_collocationResidual_eq_zero ht hc hc01 hα1 (le_max_right C 0)
      (fun x hx ↦ (hC x hx).trans (le_max_left C 0)) h0 hT hsmall
      (fun i ↦ mem_degreeLT.1 (p i).property) hp) i
  set e := LinearEquiv.piCongrRight fun _ : Fin N ↦ (degreeLTEquiv ℝ m).symm
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := Φ ∘ₗ e.toLinearMap)).1
    (hinj.comp e.injective) fun i j ↦ g (collocationPoint t c i j)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΦ] at hv
  have hnd (q : ℝ[X]) : q.natDegree < m ↔ q.degree < m := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [hm]
    · exact natDegree_lt_iff_degree_lt hq
  refine ⟨fun i ↦ e v i, isVolterraCollocation_iff_collocationResidual.2
    ⟨fun i ↦ (hnd _).2 (mem_degreeLT.1 (e v i).property), hv⟩, fun q hq ↦ ?_⟩
  obtain ⟨hqd, hqr⟩ := isVolterraCollocation_iff_collocationResidual.1 hq
  have := hinj (a₁ := fun i ↦ ⟨q i, mem_degreeLT.2 ((hnd _).1 (hqd i))⟩) (a₂ := e v)
    (by rw [hΦ, hΦ]; exact hqr.trans hv.symm)
  exact funext fun i ↦ congrArg Subtype.val (congrFun this i)

/-! ### Global error on a nonuniform mesh -/

variable {N m : ℕ} {T h : ℝ} {t : Fin (N + 1) → ℝ} {c : Fin m → ℝ}
  {K : ℝ → ℝ → ℝ} {g y : ℝ → ℝ} {p : Fin N → ℝ[X]}

/-- Let the knots be nondecreasing starting at zero. At a collocation point `τ ≥ tᵢ` where
`y` satisfies the integral equation, the error `y(τ) − pᵢ(τ)` is the sum of the integrals of
`K(τ, s) (y(s) − pₖ(s))` over each earlier cell `k < i` and over `[tᵢ, τ]` for `k = i`.
Only the kernel row at `τ` and its product with `y` need to be integrable on `[0, τ]`. -/
theorem IsVolterraCollocation.sub_eval_eq (hp : IsVolterraCollocation t c K g p)
    (ht : Monotone t) (h0 : t 0 = 0) {i : Fin N} {j : Fin m} {τ : ℝ}
    (hτ : t i.castSucc + c j * (t i.succ - t i.castSucc) = τ) (ha : t i.castSucc ≤ τ)
    (hK : IntervalIntegrable (K τ) volume 0 τ)
    (hy : IntervalIntegrable (fun s ↦ K τ s * y s) volume 0 τ)
    (heq : y τ = g τ + ∫ s in (0 : ℝ)..τ, K τ s * y s) :
    y τ - (p i).eval τ =
      (∑ k ∈ univ.filter (· < i), ∫ s in t k.castSucc..t k.succ, K τ s * (y s - (p k).eval s)) +
        ∫ s in t i.castSucc..τ, K τ s * (y s - (p i).eval s) := by
  have hnode := (isVolterraCollocation_iff.mp hp).2 i j
  rw [hτ] at hnode
  have hsub (k : Fin N) (b : ℝ) (hb : Set.uIcc (t k.castSucc) b ⊆ Set.uIcc 0 τ) :
      (∫ s in t k.castSucc..b, K τ s * y s) - (∫ s in t k.castSucc..b, K τ s * (p k).eval s) =
        ∫ s in t k.castSucc..b, K τ s * (y s - (p k).eval s) := by
    simp only [mul_sub]
    exact (intervalIntegral.integral_sub (hy.mono_set hb)
      ((hK.mono_set hb).mul_continuousOn (p k).continuous.continuousOn)).symm
  have hsplit := ht.integral_eq_sum_add ha (f := fun s ↦ K τ s * y s)
    (μ := volume) (by rwa [h0])
  rw [h0] at hsplit
  rw [heq, hsplit, hnode]
  have hmem {l : Fin (N + 1)} (hl : t l ≤ τ) : t l ∈ Set.uIcc 0 τ := by
    rw [← h0]
    exact Set.mem_uIcc_of_le (ht (Fin.zero_le l)) hl
  have hsum := sum_congr rfl fun k (hk : k ∈ univ.filter (· < i)) ↦
    have ⟨hk₁, hk₂⟩ := ht.succ_mem_Icc_of_lt (mem_filter.mp hk).2 ha
    hsub k _ (Set.uIcc_subset_uIcc (hmem (hk₁.trans hk₂)) (hmem hk₂))
  rw [sum_sub_distrib] at hsum
  linear_combination hsum + hsub i τ (Set.uIcc_subset_uIcc_right (hmem ha))

/-- Cellwise integrable majorants of the absolute kernel-weighted errors bound the
nodal error by the sum of their integrals, stopping at the collocation point in cell `i`. -/
theorem IsVolterraCollocation.abs_sub_eval_le_sum_integral (hp : IsVolterraCollocation t c K g p)
    (ht : Monotone t) (h0 : t 0 = 0) {i : Fin N} {j : Fin m} {τ : ℝ}
    (hτ : t i.castSucc + c j * (t i.succ - t i.castSucc) = τ) (ha : t i.castSucc ≤ τ)
    (hb : τ ≤ t i.succ) (hK : IntervalIntegrable (K τ) volume 0 τ)
    (hy : IntervalIntegrable (fun s ↦ K τ s * y s) volume 0 τ)
    (heq : y τ = g τ + ∫ s in (0 : ℝ)..τ, K τ s * y s)
    {F : Fin N → ℝ → ℝ} (hF : ∀ k ≤ i,
      IntervalIntegrable (F k) volume (t k.castSucc) (min (t k.succ) τ))
    (he : ∀ k ≤ i, ∀ s ∈ Icc (t k.castSucc) (t k.succ), s ≤ τ →
      |K τ s * (y s - (p k).eval s)| ≤ F k s) :
    |y τ - (p i).eval τ| ≤
      (∑ k ∈ univ.filter (· < i), ∫ s in t k.castSucc..t k.succ, F k s) +
        ∫ s in t i.castSucc..τ, F i s := by
  have hcell (k : Fin N) (hk : k ≤ i) {b : ℝ} (ha' : t k.castSucc ≤ b) (hb' : b ≤ t k.succ)
      (hbτ : b ≤ τ) : |∫ s in t k.castSucc..b, K τ s * (y s - (p k).eval s)| ≤
        ∫ s in t k.castSucc..b, F k s := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ha' (ae_of_all _ fun s hs ↦ ?_)
      ((hF k hk).mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le ha' (le_min hb' hbτ))))
    rw [Real.norm_eq_abs]
    exact he k hk s ⟨hs.1.le, hs.2.trans hb'⟩ (hs.2.trans hbτ)
  rw [hp.sub_eval_eq ht h0 hτ ha hK hy heq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans ?_)
    (hcell i le_rfl ha hb le_rfl))
  refine sum_le_sum fun k hk ↦ ?_
  have hki : k < i := (mem_filter.mp hk).2
  obtain ⟨hk₁, hk₂⟩ := ht.succ_mem_Icc_of_lt hki ha
  exact hcell k hki.le hk₁ le_rfl hk₂

/-- A common integrable majorant of the absolute kernel-weighted errors on the cells
up to a collocation point bounds the nodal error by its integral. -/
theorem IsVolterraCollocation.abs_sub_eval_le_integral (hp : IsVolterraCollocation t c K g p)
    (ht : Monotone t) (h0 : t 0 = 0) {i : Fin N} {j : Fin m} {τ : ℝ}
    (hτ : t i.castSucc + c j * (t i.succ - t i.castSucc) = τ) (ha : t i.castSucc ≤ τ)
    (hb : τ ≤ t i.succ) (hK : IntervalIntegrable (K τ) volume 0 τ)
    (hy : IntervalIntegrable (fun s ↦ K τ s * y s) volume 0 τ)
    (heq : y τ = g τ + ∫ s in (0 : ℝ)..τ, K τ s * y s)
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 τ)
    (he : ∀ k ≤ i, ∀ s ∈ Icc (t k.castSucc) (t k.succ), s ≤ τ →
      |K τ s * (y s - (p k).eval s)| ≤ F s) :
    |y τ - (p i).eval τ| ≤ ∫ s in (0 : ℝ)..τ, F s := by
  have hsplit := ht.integral_eq_sum_add ha (f := F) (μ := volume) (by rwa [h0])
  rw [h0] at hsplit
  rw [hsplit]
  refine hp.abs_sub_eval_le_sum_integral ht h0 hτ ha hb hK hy heq (F := fun _ ↦ F) ?_ he
  intro k hk
  have hleft := h0.ge.trans (ht (Fin.zero_le k.castSucc))
  have hτk := (ht (Fin.castSucc_le_castSucc_iff.mpr hk)).trans ha
  exact hF.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hleft hτk)
    (mem_uIcc_of_le (le_min (h0.ge.trans (ht (Fin.zero_le k.succ))) (hleft.trans hτk))
      (min_le_right _ _)))

/-- Let the knots be nondecreasing starting at zero. Suppose `y` solves the equation
at a collocation point `τ` in cell `i` and the kernel row and its product with `y` are
integrable up to `τ`. If the row is bounded by `B` in absolute value there, the nodal error
is at most `B` times the sum of the cell error bounds weighted by the full cell widths through
cell `i`. On cell `i` the error bound need only hold up to `τ`. -/
theorem IsVolterraCollocation.abs_sub_eval_le (hp : IsVolterraCollocation t c K g p)
    (ht : Monotone t) (h0 : t 0 = 0) {i : Fin N} {j : Fin m} {τ B : ℝ}
    (hτ : t i.castSucc + c j * (t i.succ - t i.castSucc) = τ)
    (hi : τ ∈ Icc (t i.castSucc) (t i.succ)) (hK : IntervalIntegrable (K τ) volume 0 τ)
    (hy : IntervalIntegrable (fun s ↦ K τ s * y s) volume 0 τ)
    (heq : y τ = g τ + ∫ s in (0 : ℝ)..τ, K τ s * y s)
    (hB : ∀ s ∈ Icc 0 τ, |K τ s| ≤ B) {e : Fin N → ℝ}
    (he : ∀ k ≤ i, ∀ s ∈ Icc (t k.castSucc) (t k.succ), s ≤ τ →
      |y s - (p k).eval s| ≤ e k) :
    |y τ - (p i).eval τ| ≤
      B * prefixSum (i.val + 1) (fun k ↦ (t k.succ - t k.castSucc) * e k) := by
  have hn (k : Fin (N + 1)) := h0.ge.trans (ht (Fin.zero_le k))
  have hB₀ := (abs_nonneg _).trans (hB τ ⟨(hn _).trans hi.1, le_rfl⟩)
  refine (hp.abs_sub_eval_le_sum_integral ht h0 hτ hi.1 hi.2 hK hy heq
    (F := fun k _ ↦ B * e k) (fun _ _ ↦ intervalIntegrable_const) ?_).trans ?_
  · intro k hk s hs hsτ
    rw [abs_mul]
    exact mul_le_mul (hB s ⟨(hn _).trans hs.1, hsτ⟩) (he k hk s hs hsτ) (abs_nonneg _) hB₀
  rw [prefixSum_succ i.isLt, mul_add, prefixSum_def, mul_sum]
  simp only [intervalIntegral.integral_const, smul_eq_mul, Fin.lt_def]
  refine add_le_add (le_of_eq (sum_congr rfl fun k _ ↦ by ring)) ?_
  have he₀ := (abs_nonneg _).trans (he i le_rfl τ hi le_rfl)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_right hi.2 _) he₀) hB₀

/-- On a Volterra mesh with parameters in `[0, 1]`, let `y` be a continuous solution and
let the continuous kernel be bounded in absolute value by `B` on the triangle. At every
collocation point of cell `i`, the error is at most `B` times the sum of the cell error
bounds through `i`, weighted by the cell widths. -/
theorem IsVolterraCollocation.abs_sub_eval_le_of_continuousOn
    (hp : IsVolterraCollocation t c K g p) (ht : IsVolterraMesh T h t)
    (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T))
    (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s)
    {B : ℝ} (hB : ∀ x ∈ volterraTriangle T, |K x.1 x.2| ≤ B) (i : Fin N) {e : Fin N → ℝ}
    (he : ∀ k ≤ i, ∀ s ∈ Icc (t k.castSucc) (t k.succ), |y s - (p k).eval s| ≤ e k)
    (j : Fin m) :
    |y (t i.castSucc + c j * (t i.succ - t i.castSucc)) -
      (p i).eval (t i.castSucc + c j * (t i.succ - t i.castSucc))| ≤
      B * prefixSum (i.val + 1) (fun k ↦ (t k.succ - t k.castSucc) * e k) := by
  have hj := collocationPoint_mem ht.strictMono hc01 i j
  rw [collocationPoint] at hj
  have hτ := Icc_subset_Icc (ht.nonneg i.castSucc) (ht.le i.succ) hj
  refine hp.abs_sub_eval_le ht.strictMono.monotone ht.apply_zero rfl hj
    ?_ (hK.intervalIntegrable_volterra_mul hy hτ) (heq _ hτ)
    (fun s hs ↦ hB (_, s) (mem_volterraTriangle.mpr ⟨hs.1, hs.2, hτ.2⟩))
    (fun k hk s hs _ ↦ he k hk s hs)
  simpa only [mul_one] using hK.intervalIntegrable_volterra_mul (y := fun _ ↦ 1)
    continuousOn_const hτ

/-- Discrete Grönwall estimate on a Volterra mesh. Suppose `A ≥ 0` and for every `k ≤ i`
the errors satisfy `0 ≤ e k ≤ D + A ∑_{j ≤ k} (t_{j+1} − t_j) e j`. The sum includes the
current cell `k`. If each width through `i` times `A` is at most `1/2`, then
`e i ≤ 2 D exp (2 A T)`. -/
theorem IsVolterraMesh.le_of_volterra_error_recurrence (ht : IsVolterraMesh T h t)
    {A D : ℝ} (hA : 0 ≤ A) {e : Fin N → ℝ} (i : Fin N)
    (hh : ∀ k ≤ i, A * (t k.succ - t k.castSucc) ≤ 1 / 2)
    (he : ∀ k ≤ i, 0 ≤ e k)
    (hrec : ∀ k ≤ i, e k ≤ D + A * prefixSum (k.val + 1)
      (fun j ↦ (t j.succ - t j.castSucc) * e j)) :
    e i ≤ 2 * D * Real.exp (2 * A * T) := by
  refine le_mul_exp_of_le_add_mul_prefixSum (h := fun k ↦ t k.succ - t k.castSucc)
    hA (fun k _ ↦ (ht.sub_pos k).le) ?_ hh he hrec
  refine (monotone_prefixSum (fun k ↦ (ht.sub_pos k).le) i.isLt.le).trans_eq ?_
  simp only [prefixSum_of_le le_rfl, Fin.sum_univ_succ_sub_castSucc t, ht.apply_last,
    ht.apply_zero, sub_zero]

/-- **Global order of Volterra collocation** (Brunner, Theorem 2.2.3).
For `m` distinct parameters in `[0, 1]`, a `Cᵐ` kernel on the triangle and `Cᵐ` data on `[0, T]`,
the error relative to a continuous solution is at most `C hᵐ` on every closed cell of every
sufficiently fine mesh. Both traces at a shared endpoint satisfy the same bound. -/
theorem exists_volterraCollocation_error_le
    (hc : Function.Injective c) (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1)
    (hK : ContDiffOn ℝ m (Function.uncurry K) (volterraTriangle T))
    (hg : ContDiffOn ℝ m g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, y t = g t + ∫ s in (0 : ℝ)..t, K t s * y s) :
    ∃ hbar > 0, ∃ C : ℝ, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh T h t →
      h < hbar → ∀ p : Fin N → ℝ[X], IsVolterraCollocation t c K g p →
        ∀ i : Fin N, ∀ s ∈ Icc (t i.castSucc) (t i.succ), |y s - (p i).eval s| ≤ C * h ^ m := by
  by_cases hT : 0 < T
  case neg =>
    refine ⟨1, one_pos, 0, fun N t h ht _ p _ i ↦ ?_⟩
    linarith [ht.nonneg i.castSucc, ht.sub_pos i, ht.le i.succ]
  have hdiff := hK.of_volterra_eq hg hy heq
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdiff.continuousOn_iteratedDerivWithin (m := m) le_rfl (uniqueDiffOn_Icc hT))
  obtain ⟨B, hB⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK.continuousOn
  have hM₀ := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hT.le))
  have hB₀ := (norm_nonneg _).trans (hB (0, 0) (mem_volterraTriangle.mpr ⟨le_rfl, le_rfl, hT.le⟩))
  let A := m * lebesgueConstant 0 1 univ c * B
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) lebesgueConstant_nonneg) hB₀
  let R := M / (m.factorial : ℝ)
  refine ⟨(1 / 2) / (A + 1), by positivity, 2 * R * Real.exp (2 * A * T),
    fun N t h ht hh p hp i s hs ↦ ?_⟩
  have hh₀ := (ht.sub_pos i).trans_le (ht.sub_le i)
  have hsmall : A * h ≤ 1 / 2 := by linarith [(lt_div_iff₀ (by positivity)).mp hh]
  have hsub (k : Fin N) := Icc_subset_Icc (ht.nonneg k.castSucc) (ht.le k.succ)
  -- Maximize separately on closed cells to retain both traces at a mesh point.
  choose x hx hmax using fun k : Fin N ↦ isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (sub_pos.mp (ht.sub_pos k)).le)
    ((hy.mono (hsub k)).sub (p k).continuous.continuousOn).abs
  let e (k : Fin N) := |y (x k) - (p k).eval (x k)|
  have he (k : Fin N) (z : ℝ) (hz : z ∈ Icc (t k.castSucc) (t k.succ)) :
      |y z - (p k).eval z| ≤ e k := by
    simpa only [Pi.sub_apply, e] using isMaxOn_iff.mp (hmax k) z hz
  refine (he i s hs).trans ((ht.le_of_volterra_error_recurrence (e := e) (D := R * h ^ m) hA i
    (fun k _ ↦ (mul_le_mul_of_nonneg_left (ht.sub_le k) hA).trans hsmall)
    (fun k _ ↦ abs_nonneg _) ?_).trans_eq (by ring))
  intro k _
  have hdeg : (p k).degree < (univ : Finset (Fin m)).card :=
    degree_le_natDegree.trans_lt (by simpa using (isVolterraCollocation_iff.mp hp).1 k)
  have hnode := hp.abs_sub_eval_le_of_continuousOn ht hc01 hK.continuousOn hy heq
    (B := B) (by simpa only [Function.uncurry_def, Real.norm_eq_abs] using hB)
    k (fun l _ ↦ he l)
  have herr := ContDiffOn.abs_sub_eval_le_of_nodal_error_le (f := y) (M := M)
    (by simpa using hdiff) (fun z hz ↦ by simpa using hM z (hsub k hz))
    hc.injOn (fun j _ ↦ hc01 j) (hsub k) hdeg (fun j _ ↦ hnode j) (hx k)
  rw [card_univ, Fintype.card_fin, ← mul_assoc _ B] at herr
  exact herr.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ht.sub_pos k).le (ht.sub_le k) m) (div_nonneg hM₀ (by positivity))) _)

end TauCeti
