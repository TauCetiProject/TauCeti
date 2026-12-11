/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.MeasureTheory.Integral.Kernel.Volterra
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Unique solvability of piecewise polynomial collocation for Volterra equations

Let `0 = t₀ < t₁ < ⋯ < t_N = T` be a mesh of `[0, T]` and `c₁, …, cₘ` distinct collocation
parameters in `[0, 1]`. The collocation solution of the Volterra equation
`y(t) = g(t) + ∫₀ᵗ W(t, s) y(s) ds` is, on each cell `(tᵢ, tᵢ₊₁]`, a polynomial `pᵢ` of degree
less than `m` such that the equation holds at the `m` collocation points `tᵢ + c_j (tᵢ₊₁ - tᵢ)`
of the cell, earlier cells entering through their full integrals. The collocation solution need
not be continuous at the mesh points.

For the weakly singular kernel `W(t, s) = (t - s)^(-α) K(t, s)` with `α < 1` and `K` continuous on
the triangle `0 ≤ s ≤ t ≤ T`, the collocation equations have exactly one solution, for every `g`,
on every mesh fine enough. On each cell the equations are an `m × m` linear system
`I − h^(1 − α) Bᵢ`, with `Bᵢ` bounded uniformly in the mesh: in the Lagrange coordinates of the
cell, a polynomial of degree less than `m` is bounded on the cell by a constant multiple, depending
on `c` only, of the sum of its values at the collocation points. So the homogeneous equations have
only the trivial solution, cell by cell, and the whole square linear system is invertible.

## Main definitions

* `TauCeti.IsVolterraMesh T h t`: `t` is a mesh of `[0, T]` with widths at most `h`.
* `TauCeti.IsVolterraCollocation t c W g p`: the polynomials `p` solve the collocation equations.

## Main results

* `TauCeti.exists_abs_eval_le_mul_sum_abs_eval`: for distinct nodes `c`, a polynomial of degree
  less than `m` is bounded on every interval `[a, b]` by `Λ ∑ⱼ |q(a + c_j (b - a))|`, with `Λ`
  depending on `c` only.
* `TauCeti.existsUnique_volterraCollocation`: unique solvability of the collocation equations on
  fine meshes.

The definitions follow `IsVolterraCollocation` in `NASC/IntegralEquations/Volterra.lean` of
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), where the solvability theorem
is stated; the proofs here are new, written with AI assistance (Claude).

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Definition 2.2.1 and (2.2.6), pp. 84–85,
  Theorem 2.2.1, p. 87, and Theorem 6.2.1, p. 364.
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

/-- **Lebesgue-constant bound under affine maps**: for distinct nodes `c₁, …, cₘ` there is
`Λ ≥ 0` such that every real polynomial `q` of degree less than `m` satisfies
`|q(s)| ≤ Λ ∑ⱼ |q(a + c_j (b - a))|` for `s ∈ [a, b]`, on every interval `[a, b]`. -/
theorem exists_abs_eval_le_mul_sum_abs_eval {m : ℕ} {c : Fin m → ℝ} (hc : Function.Injective c) :
    ∃ Λ ≥ 0, ∀ a b : ℝ, a < b → ∀ q : ℝ[X], q.degree < m → ∀ s ∈ Icc a b,
      |q.eval s| ≤ Λ * ∑ j, |q.eval (a + c j * (b - a))| := by
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun x ↦ ∑ j, |(Lagrange.basis univ c j).eval x|)
    (continuous_finsetSum _ fun j _ ↦ (Polynomial.continuous _).abs).continuousOn
  refine ⟨max Λ 0, le_max_right _ _, fun a b hab q hq s hs ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  -- `r(x) = q(a + x (b - a))`, the polynomial `q` in the coordinate of `[0, 1]`
  set r := q.comp (C (b - a) * X + C a)
  have hr (x : ℝ) : r.eval x = q.eval (a + x * (b - a)) := by
    simp only [r, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    ring_nf
  have hdeg : r.degree < #(univ : Finset (Fin m)) := by
    rw [card_univ, Fintype.card_fin, degree_comp (by rw [degree_linear hba.ne']; exact one_pos),
      degree_linear hba.ne', mul_one]
    exact hq
  set x := (s - a) / (b - a)
  have hx : x ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hs.1) hba.le, (div_le_one hba).2 (by linarith [hs.2])⟩
  have hs' : q.eval s = r.eval x := by
    rw [hr, div_mul_cancel₀ _ hba.ne', add_sub_cancel]
  rw [hs', Lagrange.eq_interpolate hc.injOn hdeg, Lagrange.interpolate_apply, eval_finsetSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [eval_mul, eval_C, abs_mul, hr, mul_comm]
  gcongr
  calc _ ≤ ∑ k, |(Lagrange.basis univ c k).eval x| :=
        single_le_sum (f := fun k ↦ |(Lagrange.basis univ c k).eval x|)
          (fun _ _ ↦ abs_nonneg _) (mem_univ j)
    _ ≤ ‖∑ k, |(Lagrange.basis univ c k).eval x|‖ := le_abs_self _
    _ ≤ max Λ 0 := (hΛ _ hx).trans (le_max_left _ _)

/-- **One cell**: if `q` of degree less than `m` solves the homogeneous collocation equations of
the kernel `(τ - s)^(-α) K(τ, s)` on the cell `[a, b]`, with `|K| ≤ C` there and
`m C Λ (b - a)^(1 - α) / (1 - α) < 1`, then `q = 0`. -/
private theorem eq_zero_of_eval_eq_integral {m : ℕ} {c : Fin m → ℝ}
    (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a b : ℝ, a < b → ∀ q : ℝ[X], q.degree < m → ∀ s ∈ Icc a b,
      |q.eval s| ≤ Λ * ∑ j, |q.eval (a + c j * (b - a))|)
    {α C a b : ℝ} (hα1 : α < 1) (hC0 : 0 ≤ C) {K : ℝ → ℝ → ℝ} (hab : a < b)
    (hK : ∀ τ ∈ Icc a b, ∀ s ∈ Icc a τ, |K τ s| ≤ C)
    (hsmall : m * C * Λ / (1 - α) * (b - a) ^ (1 - α) < 1) {q : ℝ[X]} (hq : q.degree < m)
    (heq : ∀ j, q.eval (a + c j * (b - a)) = ∫ s in a..(a + c j * (b - a)),
      (a + c j * (b - a) - s) ^ (-α) * K (a + c j * (b - a)) s * q.eval s) :
    q = 0 := by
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
          · exact hΛ a b hab q hq s ⟨hs.1.le, hs.2.trans hτ.2⟩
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
  have : |q.eval s| ≤ Λ * M := hΛ a b hab q hq s hs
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

/-- The integrand `(τ - s)^(-α) K(τ, s) q(s)` is integrable on `[x, y]` for
`0 ≤ x ≤ y ≤ τ ≤ T`. -/
private theorem intervalIntegrable_rpow_mul_mul_eval {T α : ℝ} (hα1 : α < 1) {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (volterraTriangle T)) {τ x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ τ) (hτ : τ ≤ T) (q : ℝ[X]) :
    IntervalIntegrable (fun s ↦ (τ - s) ^ (-α) * K τ s * q.eval s) volume x y := by
  have h1 := (intervalIntegrable_sub_rpow (r := -α) (by linarith) x τ).mono_set (by
    rw [uIcc_of_le hxy, uIcc_of_le (hxy.trans hy)]
    exact Icc_subset_Icc_right hy)
  refine (h1.mul_continuousOn ?_).mul_continuousOn (Polynomial.continuous q).continuousOn
  rw [uIcc_of_le hxy]
  exact hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
    mem_volterraTriangle.2 ⟨hx.trans hs.1, hs.2.trans hy, hτ⟩

/-- **Uniqueness, cell by cell**: on a mesh whose cells are small enough for
`eq_zero_of_eval_eq_integral`, the homogeneous collocation equations have only the trivial
solution. -/
private theorem eq_zero_of_collocationResidual_eq_zero {N m : ℕ} {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) {c : Fin m → ℝ} (hc01 : ∀ j, c j ∈ Icc (0 : ℝ) 1) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ a b : ℝ, a < b → ∀ q : ℝ[X], q.degree < m → ∀ s ∈ Icc a b,
      |q.eval s| ≤ Λ * ∑ j, |q.eval (a + c j * (b - a))|)
    {T α C : ℝ} (hα1 : α < 1) (hC0 : 0 ≤ C) {K : ℝ → ℝ → ℝ}
    (hK : ∀ x ∈ volterraTriangle T, |K x.1 x.2| ≤ C) (h0 : ∀ k, 0 ≤ t k) (hT : ∀ k, t k ≤ T)
    (hsmall : ∀ i : Fin N, m * C * Λ / (1 - α) * (t i.succ - t i.castSucc) ^ (1 - α) < 1)
    {p : Fin N → ℝ[X]} (hp : ∀ i, (p i).degree < m)
    (h : collocationResidual t c (fun t s ↦ (t - s) ^ (-α) * K t s) p = 0) : p = 0 := by
  suffices ∀ i, p i = 0 from funext this
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine eq_zero_of_eval_eq_integral hc01 hΛ0 hΛ hα1 hC0 (ht (Fin.castSucc_lt_succ (i := i)))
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
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_abs_eval_le_mul_sum_abs_eval hc
  obtain ⟨C, hC⟩ := (isCompact_volterraTriangle T).exists_bound_of_continuousOn hK
  set A := m * max C 0 * Λ / (1 - α)
  have hα : 0 < 1 - α := sub_pos.2 hα1
  have hA : 0 ≤ A := div_nonneg (by positivity) hα.le
  refine ⟨(A + 1)⁻¹ ^ (1 - α)⁻¹, by positivity, fun g N t h ⟨ht, ht0, htT, hth⟩ hh ↦ ?_⟩
  have h0 (k : Fin (N + 1)) : 0 ≤ t k := ht0 ▸ ht.monotone (Fin.zero_le k)
  have hT (k : Fin (N + 1)) : t k ≤ T := htT ▸ ht.monotone (Fin.le_last k)
  have hsmall (i : Fin N) : A * (t i.succ - t i.castSucc) ^ (1 - α) < 1 := by
    have hw := sub_pos.2 (ht (Fin.castSucc_lt_succ (i := i)))
    have h1 : (t i.succ - t i.castSucc) ^ (1 - α) < (A + 1)⁻¹ := by
      calc _ < ((A + 1)⁻¹ ^ (1 - α)⁻¹) ^ (1 - α) :=
            Real.rpow_lt_rpow hw.le ((hth i).trans_lt hh) hα
        _ = (A + 1)⁻¹ := Real.rpow_inv_rpow (by positivity) hα.ne'
    calc A * _ ≤ A * (A + 1)⁻¹ := mul_le_mul_of_nonneg_left h1.le hA
      _ < 1 := by rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  have hint (i : Fin N) (j : Fin m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
      (hy : y ≤ collocationPoint t c i j) :=
    intervalIntegrable_rpow_mul_mul_eval hα1 hK hx hxy hy
      ((collocationPoint_mem ht hc01 i j).2.trans (hT _))
  let Φ : (Fin N → degreeLT ℝ m) →ₗ[ℝ] Fin N → Fin m → ℝ :=
    { toFun := fun p ↦ collocationResidual t c (fun t s ↦ (t - s) ^ (-α) * K t s) fun i ↦ p i
      map_add' := fun p q ↦ collocationResidual_add
        (fun i j k hk ↦ hint i j (h0 _) (ht.monotone (Fin.castSucc_le_succ k))
          ((ht.monotone (Fin.succ_le_castSucc_iff.2 hk)).trans
            (collocationPoint_mem ht hc01 i j).1))
        (fun i j ↦ hint i j (h0 _) (collocationPoint_mem ht hc01 i j).1 le_rfl) _ _
      map_smul' := fun a p ↦ collocationResidual_smul a _ }
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun p hp ↦ funext fun i ↦ Subtype.ext ?_
    exact congrFun (eq_zero_of_collocationResidual_eq_zero ht hc01 hΛ0 hΛ hα1 (le_max_right C 0)
      (fun x hx ↦ (hC x hx).trans (le_max_left C 0)) h0 hT hsmall
      (fun i ↦ mem_degreeLT.1 (p i).property) hp) i
  set e := LinearEquiv.piCongrRight fun _ : Fin N ↦ (degreeLTEquiv ℝ m).symm
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := Φ ∘ₗ e.toLinearMap)).1
    (hinj.comp e.injective) fun i j ↦ g (collocationPoint t c i j)
  have hnd (q : ℝ[X]) : q.natDegree < m ↔ q.degree < m := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [hm]
    · exact natDegree_lt_iff_degree_lt hq
  refine ⟨fun i ↦ e v i, isVolterraCollocation_iff_collocationResidual.2
    ⟨fun i ↦ (hnd _).2 (mem_degreeLT.1 (e v i).property), hv⟩, fun q hq ↦ ?_⟩
  obtain ⟨hqd, hqr⟩ := isVolterraCollocation_iff_collocationResidual.1 hq
  have := hinj (a₁ := fun i ↦ ⟨q i, mem_degreeLT.2 ((hnd _).1 (hqd i))⟩) (a₂ := e v)
    (hqr.trans hv.symm)
  exact funext fun i ↦ congrArg Subtype.val (congrFun this i)

end TauCeti
