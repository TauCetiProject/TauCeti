/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import TauCeti.Analysis.ODE.RungeKutta.Collocation.Basic
import TauCeti.Analysis.ODE.RungeKutta.Solvability
import TauCeti.LinearAlgebra.Lagrange

/-!
# The collocation polynomial

An `E`-valued polynomial of degree at most `s` is written through its coefficients
`p : Fin (s + 1) → E` as `polyValue p σ = ∑ₘ σ ^ m • p m`, with derivative
`polyDeriv p σ = ∑ₘ m σ ^ (m - 1) • p m`; it stands for `u (t₀ + σ)`. For nodes `c` and a step `h`,
a collocation polynomial for `y' = f (t, y)` satisfies `u (t₀) = y₀` and
`u' (t₀ + c i h) = f (t₀ + c i h, u (t₀ + c i h))` for every stage `i`.

For a tableau satisfying `C(s)`, the slopes `kⱼ = u' (t₀ + cⱼ h)` of every such polynomial solve
the stage equations, since `u (t₀ + c i h) - y₀ = h ∑ⱼ A i j kⱼ` is the quadrature of `u'` by the
row `A i`; with `B(s)`, `u (t₀ + h) = y₀ + h ∑ⱼ bⱼ kⱼ` is the Runge–Kutta step. This holds for
every `h`. For distinct nodes, the coefficients of `u'` are recovered from its values at the
nodes `cⱼ h` when `h ≠ 0`. With the unique solvability of the stage equations for `f` Lipschitz in
the state and `|h|` small, for `0 < |h| < h₀` the collocation polynomial exists and is unique, its
slopes at the nodes are the stages of the collocation tableau, and its value at `t₀ + h` is the
Runge–Kutta step. At `h = 0` uniqueness fails for `s ≥ 2`, since the `s` collocation conditions
coincide.

## Main definitions

* `TauCeti.polyValue p σ` and `TauCeti.polyDeriv p σ`: an `E`-valued polynomial of degree at most
  `s` and its derivative (`TauCeti.hasDerivAt_polyValue`).

## Main results

* `TauCeti.smul_sum_smul_polyDeriv_of_sum_mul_pow`: a quadrature rule exact on the monomials of
  degree `< s` integrates the derivative of a polynomial of degree at most `s` exactly.
* `TauCeti.ButcherTableau.SimplifyingC.isStage_polyDeriv`: under `C(s)`, the slopes of a
  collocation polynomial at the nodes solve the stage equations.
* `TauCeti.ButcherTableau.SimplifyingB.polyValue_eq`: under `B(s)`, its value after one step is
  the Runge–Kutta step.
* `TauCeti.sum_coeff_basis_smul_polyDeriv`: the coefficients of `u'` from its values at distinct
  nodes.
* `TauCeti.existsUnique_collocationPolynomial`: for `0 < |h| < h₀`, the collocation polynomial
  exists and is unique, its slopes are the stages of the collocation tableau, and its value at
  `t₀ + h` is the Runge–Kutta step.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Definition II.7.6, p. 211, and Theorem II.7.7 with the
  remark after it, p. 212.
-/

public section

open Finset Function

namespace TauCeti

variable {s : ℕ}

section Polynomial

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The `E`-valued polynomial `σ ↦ ∑ₘ σ ^ m • p m` of degree at most `s` with coefficients
`p : Fin (s + 1) → E`. -/
noncomputable def polyValue (p : Fin (s + 1) → E) (σ : ℝ) : E :=
  ∑ m : Fin (s + 1), σ ^ (m : ℕ) • p m

/-- The defining formula of `polyValue`. -/
theorem polyValue_def (p : Fin (s + 1) → E) (σ : ℝ) :
    polyValue p σ = ∑ m : Fin (s + 1), σ ^ (m : ℕ) • p m :=
  (rfl)

/-- The derivative `σ ↦ ∑ₘ m σ ^ (m - 1) • p m` of the polynomial `polyValue p`. -/
noncomputable def polyDeriv (p : Fin (s + 1) → E) (σ : ℝ) : E :=
  ∑ m : Fin (s + 1), ((m : ℕ) * σ ^ ((m : ℕ) - 1)) • p m

/-- The defining formula of `polyDeriv`. -/
theorem polyDeriv_def (p : Fin (s + 1) → E) (σ : ℝ) :
    polyDeriv p σ = ∑ m : Fin (s + 1), ((m : ℕ) * σ ^ ((m : ℕ) - 1)) • p m :=
  (rfl)

/-- The polynomial is its constant coefficient plus `∑_{n < s} σ ^ (n + 1) • p (n + 1)`. -/
theorem polyValue_eq_add_sum (p : Fin (s + 1) → E) (σ : ℝ) :
    polyValue p σ = p 0 + ∑ n : Fin s, σ ^ ((n : ℕ) + 1) • p n.succ := by
  simp [polyValue_def, Fin.sum_univ_succ]

/-- The value of the polynomial at `0` is its constant coefficient. -/
@[simp]
theorem polyValue_zero (p : Fin (s + 1) → E) : polyValue p 0 = p 0 := by
  simp [polyValue_eq_add_sum]

/-- The derivative is `∑_{n < s} (n + 1) σ ^ n • p (n + 1)`. -/
theorem polyDeriv_eq_sum (p : Fin (s + 1) → E) (σ : ℝ) :
    polyDeriv p σ = ∑ n : Fin s, (((n : ℕ) + 1 : ℝ) * σ ^ (n : ℕ)) • p n.succ := by
  simp [polyDeriv_def, Fin.sum_univ_succ]

end Polynomial

/-- `polyDeriv p` is the derivative of `polyValue p`. -/
theorem hasDerivAt_polyValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Fin (s + 1) → E) (σ : ℝ) : HasDerivAt (polyValue p) (polyDeriv p σ) σ := by
  have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin (s + 1)))) fun m _ ↦
    (hasDerivAt_pow (m : ℕ) σ).smul_const (p m)
  have he : polyValue p = fun σ ↦ ∑ m : Fin (s + 1), σ ^ (m : ℕ) • p m :=
    funext (polyValue_def p)
  rw [he, polyDeriv_def]
  simpa [Finset.sum_fn] using h

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Quadrature of a derivative.** If the weights `w` at the nodes `c` integrate the monomials of
degree `< s` exactly over `[0, γ]`, `∑ⱼ wⱼ cⱼ ^ n = γ ^ (n + 1) / (n + 1)`, then
`h ∑ⱼ wⱼ u' (t₀ + cⱼ h) = u (t₀ + γ h) - u (t₀)` for every polynomial `u` of degree at most `s`. -/
theorem smul_sum_smul_polyDeriv_of_sum_mul_pow {w c : Fin s → ℝ} {γ : ℝ}
    (hw : ∀ n < s, ∑ j, w j * c j ^ n = γ ^ (n + 1) / (n + 1)) (p : Fin (s + 1) → E) (h : ℝ) :
    h • ∑ j, w j • polyDeriv p (c j * h) = polyValue p (γ * h) - p 0 := by
  have key (n : Fin s) : ∑ j, h * (w j * (((n : ℕ) + 1 : ℝ) * (c j * h) ^ (n : ℕ))) =
      (γ * h) ^ ((n : ℕ) + 1) := by
    calc _ = h * ((n : ℕ) + 1) * h ^ (n : ℕ) * ∑ j, w j * c j ^ (n : ℕ) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [hw n n.isLt]
          field_simp
          ring
  simp only [polyDeriv_eq_sum, polyValue_eq_add_sum, add_sub_cancel_left, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun n _ ↦ by rw [← Finset.sum_smul, key]

namespace ButcherTableau

variable {T : ButcherTableau s}

/-- Under `C(s)`, `h ∑ⱼ A i j u' (t₀ + cⱼ h) = u (t₀ + c i h) - u (t₀)` for every polynomial `u`
of degree at most `s`. -/
theorem SimplifyingC.smul_sum_A_smul_polyDeriv (hC : T.SimplifyingC s) (p : Fin (s + 1) → E)
    (h : ℝ) (i : Fin s) :
    h • ∑ j, T.A i j • polyDeriv p (T.c j * h) = polyValue p (T.c i * h) - p 0 :=
  smul_sum_smul_polyDeriv_of_sum_mul_pow (fun n hn ↦ simplifyingC_iff.1 hC n hn i) p h

/-- Under `B(s)`, `h ∑ⱼ bⱼ u' (t₀ + cⱼ h) = u (t₀ + h) - u (t₀)` for every polynomial `u` of
degree at most `s`. -/
theorem SimplifyingB.smul_sum_b_smul_polyDeriv (hB : T.SimplifyingB s) (p : Fin (s + 1) → E)
    (h : ℝ) : h • ∑ j, T.b j • polyDeriv p (T.c j * h) = polyValue p h - p 0 := by
  simpa using smul_sum_smul_polyDeriv_of_sum_mul_pow (γ := 1)
    (fun n hn ↦ by rw [simplifyingB_iff.1 hB n hn, one_pow]) p h

/-- **Collocation gives stages.** Under `C(s)`, the slopes `u' (t₀ + cⱼ h)` of a polynomial `u`
of degree at most `s` with `u (t₀) = y₀` and `u' (t₀ + c i h) = f (t₀ + c i h, u (t₀ + c i h))`
for every `i` solve the stage equations, for every step `h`. -/
theorem SimplifyingC.isStage_polyDeriv (hC : T.SimplifyingC s) {f : ℝ → E → E} {t₀ : ℝ} {y₀ : E}
    {h : ℝ} {p : Fin (s + 1) → E} (h0 : polyValue p 0 = y₀)
    (hcol : ∀ i, polyDeriv p (T.c i * h) = f (t₀ + T.c i * h) (polyValue p (T.c i * h))) :
    T.IsStage f t₀ y₀ h (fun j ↦ polyDeriv p (T.c j * h)) := by
  refine isStage_iff.2 fun i ↦ ?_
  rw [hC.smul_sum_A_smul_polyDeriv, ← h0, polyValue_zero, add_sub_cancel]
  exact hcol i

/-- **Collocation gives the step.** Under `B(s)`, a polynomial `u` of degree at most `s` with
`u (t₀) = y₀` satisfies `u (t₀ + h) = y₀ + h ∑ⱼ bⱼ u' (t₀ + cⱼ h)`, for every step `h`. -/
theorem SimplifyingB.polyValue_eq (hB : T.SimplifyingB s) {y₀ : E} {h : ℝ} {p : Fin (s + 1) → E}
    (h0 : polyValue p 0 = y₀) :
    polyValue p h = y₀ + h • ∑ j, T.b j • polyDeriv p (T.c j * h) := by
  rw [hB.smul_sum_b_smul_polyDeriv, ← h0, polyValue_zero, add_sub_cancel]

end ButcherTableau

variable {c : Fin s → ℝ}

/-- For distinct nodes `c` and the Lagrange basis `ℓⱼ` of the nodes, the coefficients of the
derivative of a polynomial of degree at most `s` are recovered from its values at the points
`cⱼ h`: `∑ⱼ (ℓⱼ).coeff n • u' (cⱼ h) = (n + 1) hⁿ • p (n + 1)`. -/
theorem sum_coeff_basis_smul_polyDeriv (hc : Injective c) (p : Fin (s + 1) → E) (h : ℝ)
    (n : Fin s) :
    ∑ j, (Lagrange.basis univ c j).coeff n • polyDeriv p (c j * h) =
      (((n : ℕ) + 1 : ℝ) * h ^ (n : ℕ)) • p n.succ := by
  have key (m : Fin s) : ∑ j, (Lagrange.basis univ c j).coeff n *
      (((m : ℕ) + 1 : ℝ) * (c j * h) ^ (m : ℕ)) =
      if n = m then ((m : ℕ) + 1 : ℝ) * h ^ (m : ℕ) else 0 := by
    have hL := Lagrange.sum_coeff_basis_mul_pow (s := univ) hc.injOn
      (m := m) (by simp) n
    calc _ = ((m : ℕ) + 1 : ℝ) * h ^ (m : ℕ) *
          ∑ j, (Lagrange.basis univ c j).coeff n * c j ^ (m : ℕ) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [hL]
          simp [Fin.val_inj]
  simp only [polyDeriv_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, key, ite_smul, zero_smul, Finset.sum_ite_eq, mem_univ, ite_true]

/-- The interpolating polynomial of the slopes: for distinct nodes and `h ≠ 0`, the polynomial
with constant coefficient `y₀` and `p (n + 1) = ((n + 1) hⁿ)⁻¹ ∑ⱼ (ℓⱼ).coeff n • kⱼ` has slope
`kᵢ` at `c i h`. -/
private theorem polyDeriv_cons (hc : Injective c) {h : ℝ} (hh : h ≠ 0) (y₀ : E)
    (k : Fin s → E) (i : Fin s) :
    polyDeriv (Fin.cons y₀ fun n : Fin s ↦ ((((n : ℕ) + 1 : ℝ) * h ^ (n : ℕ))⁻¹ •
      ∑ j, (Lagrange.basis univ c j).coeff n • k j) : Fin (s + 1) → E) (c i * h) = k i := by
  have hterm (n : Fin s) : (((n : ℕ) + 1 : ℝ) * (c i * h) ^ (n : ℕ)) •
      ((((n : ℕ) + 1 : ℝ) * h ^ (n : ℕ))⁻¹ • ∑ j, (Lagrange.basis univ c j).coeff n • k j) =
      ∑ j, ((Lagrange.basis univ c j).coeff n * c i ^ (n : ℕ)) • k j := by
    rw [smul_smul, Finset.smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 1
    field_simp
    ring
  have heval (j : Fin s) : ∑ n : Fin s, (Lagrange.basis univ c j).coeff n * c i ^ (n : ℕ) =
      if i = j then 1 else 0 := by
    have hdeg : (Lagrange.basis univ c j).natDegree < s := by
      rw [Lagrange.natDegree_basis hc.injOn (mem_univ j), card_univ,
        Fintype.card_fin]
      exact Nat.sub_lt_self one_pos (Fin.pos j)
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (Lagrange.basis univ c j).coeff n * c i ^ n),
      ← Polynomial.eval_eq_sum_range' hdeg]
    split_ifs with hij
    · rw [hij, Lagrange.eval_basis_self hc.injOn (mem_univ j)]
    · exact Lagrange.eval_basis_of_ne (Ne.symm hij) (mem_univ i)
  simp only [polyDeriv_eq_sum, Fin.cons_succ, hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, heval, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    mem_univ, ite_true]

/-- **The collocation polynomial.** Let `E` be complete, the nodes `c` distinct and `f`
`L`-Lipschitz in the state for every time (no continuity in time is needed). There is `h₀ > 0`
such that for `0 < |h| < h₀` the collocation polynomial `u (t₀ + σ) = polyValue p σ`, with
`u (t₀) = y₀` and `u' (t₀ + c i h) = f (t₀ + c i h, u (t₀ + c i h))` for every `i`, exists and is
unique, the slopes `u' (t₀ + cⱼ h)` of a collocation polynomial solve the stage equations of the
collocation tableau, and `u (t₀ + h)` is its Runge–Kutta step. Those two conclusions hold for
every step `h` (`TauCeti.ButcherTableau.SimplifyingC.isStage_polyDeriv`,
`TauCeti.ButcherTableau.SimplifyingB.polyValue_eq`). -/
theorem existsUnique_collocationPolynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hc : Injective c) {f : ℝ → E → E} {L : NNReal}
    (hL : ∀ t, LipschitzWith L (f t)) (t₀ : ℝ) (y₀ : E) :
    ∃ h₀ > 0, ∀ h : ℝ, h ≠ 0 → |h| < h₀ →
      (∃! p : Fin (s + 1) → E, polyValue p 0 = y₀ ∧
        ∀ i, polyDeriv p (c i * h) = f (t₀ + c i * h) (polyValue p (c i * h))) ∧
      ∀ p : Fin (s + 1) → E, polyValue p 0 = y₀ →
        (∀ i, polyDeriv p (c i * h) = f (t₀ + c i * h) (polyValue p (c i * h))) →
        (collocationTableau c).IsStage f t₀ y₀ h (fun j ↦ polyDeriv p (c j * h)) ∧
          polyValue p h = y₀ + h • ∑ j, (collocationTableau c).b j • polyDeriv p (c j * h) := by
  set T := collocationTableau c
  have hTc : T.c = c := collocationTableau_c c
  have hC : T.SimplifyingC s := simplifyingC_collocationTableau hc
  have hB : T.SimplifyingB s := simplifyingB_collocationTableau hc
  have hstage (h : ℝ) (p : Fin (s + 1) → E) (h0 : polyValue p 0 = y₀)
      (hcol : ∀ i, polyDeriv p (c i * h) = f (t₀ + c i * h) (polyValue p (c i * h))) :
      T.IsStage f t₀ y₀ h (fun j ↦ polyDeriv p (c j * h)) := by
    have h' := hC.isStage_polyDeriv (f := f) (t₀ := t₀) (h := h) h0 (by rw [hTc]; exact hcol)
    rwa [hTc] at h'
  set α := ∑ i, ∑ j, |T.A i j|
  have hα (i : Fin s) : ∑ j, |T.A i j| ≤ α :=
    single_le_sum (fun i _ ↦ sum_nonneg fun j _ ↦ abs_nonneg (T.A i j)) (mem_univ i)
  have hα0 : 0 ≤ (L : ℝ) * α := mul_nonneg L.coe_nonneg (sum_nonneg fun i _ ↦
    sum_nonneg fun j _ ↦ abs_nonneg (T.A i j))
  refine ⟨1 / (L * α + 1), by positivity, fun h hh hsmall ↦ ⟨?_, fun p h0 hcol ↦
    ⟨hstage h p h0 hcol, by simpa only [hTc] using hB.polyValue_eq (h := h) h0⟩⟩⟩
  have hsmall' : |h| * L * α < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hsmall
    nlinarith [abs_nonneg h, hα0]
  obtain ⟨k, hk, hku⟩ := T.existsUnique_isStage hα hL hsmall' t₀ y₀
  set p₀ : Fin (s + 1) → E := Fin.cons y₀ fun n : Fin s ↦
    ((((n : ℕ) + 1 : ℝ) * h ^ (n : ℕ))⁻¹ • ∑ j, (Lagrange.basis univ c j).coeff n • k j)
  have hp₀ (i : Fin s) : polyDeriv p₀ (c i * h) = k i := polyDeriv_cons hc hh y₀ k i
  have hp₀0 : p₀ 0 = y₀ := Fin.cons_zero _ _
  refine ⟨p₀, ⟨by rw [polyValue_zero, hp₀0], fun i ↦ ?_⟩, fun p ⟨h0, hcol⟩ ↦ ?_⟩
  · -- the value at a node is the stage argument, by `C(s)`
    have hv := hC.smul_sum_A_smul_polyDeriv p₀ h i
    have hki := ButcherTableau.isStage_iff.1 hk i
    simp only [hTc, hp₀, hp₀0] at hv hki
    rw [hp₀, hki, hv, add_sub_cancel]
  · -- the slopes of `p` are the stages, and they determine the coefficients
    have hslope : (fun j ↦ polyDeriv p (c j * h)) = k := hku _ (hstage h p h0 hcol)
    refine funext fun m ↦ Fin.cases (by rw [hp₀0, ← h0, polyValue_zero]) (fun n ↦ ?_) m
    have hrec := sum_coeff_basis_smul_polyDeriv hc p h n
    simp_rw [congrFun hslope] at hrec
    have hsucc : p₀ n.succ = ((((n : ℕ) + 1 : ℝ) * h ^ (n : ℕ))⁻¹ •
        ∑ j, (Lagrange.basis univ c j).coeff n • k j) := Fin.cons_succ _ _ _
    rw [hsucc, hrec, inv_smul_smul₀ (by positivity)]

end TauCeti
