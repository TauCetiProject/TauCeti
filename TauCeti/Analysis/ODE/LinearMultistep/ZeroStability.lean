/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.LinearRecurrence.NatShift
public import TauCeti.Analysis.ODE.LinearMultistep.Order
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.ODE.LinearMultistep.Generated

/-!
# The root condition and zero-stability of linear multistep methods

A linear `k`-step method `m` satisfies the *root condition* (`LinearMultistepMethod.RootCondition`)
when every complex root of its first characteristic polynomial `ρ` lies in the closed unit disc
and every root on the unit circle is simple. It is *zero-stable*
(`LinearMultistepMethod.IsZeroStable`) when the real solutions of the homogeneous recurrence
`∑ j, α j y (n + j) = 0` are bounded by a fixed multiple `K` of their starting values,
`|y n| ≤ K ∑ s < k, |y s|`; such a `K` is a zero-stability constant
(`LinearMultistepMethod.IsZeroStableWith`). Zero-stability is what makes the errors committed in
each step of a method stay bounded as they propagate, and it is the stability half of Dahlquist's
equivalence theorem.

The main result, `LinearMultistepMethod.IsZeroStable.rootCondition`, says that a zero-stable
method satisfies the root condition. A root `z` of `ρ` gives the solution `n ↦ z ^ n`, and a root
of both `ρ` and `ρ'` gives `n ↦ n z ^ n` (`LinearMultistepMethod.sum_smul_pow_eq_zero` and
`LinearMultistepMethod.sum_smul_natCast_mul_pow_eq_zero`). These solutions are complex, but a
zero-stability constant also bounds the solutions with values in any real normed space
(`LinearMultistepMethod.IsZeroStableWith.norm_le`), through a norming functional. For `|z| > 1`
the first solution is unbounded, and for a multiple root with `|z| = 1` the second one is.

Further API: the root condition fails when `ρ = 0`
(`LinearMultistepMethod.RootCondition.rho_ne_zero`) and holds when `ρ = X - r`
with `|r| ≤ 1` (`LinearMultistepMethod.rootCondition_of_rho_eq_X_sub_C`), and a root `z` of `ρ` is
simple exactly when `ρ'(z) ≠ 0` (`LinearMultistepMethod.rootMultiplicity_rho_map_eq_one_iff`), so
under the root condition `ρ'(z) ≠ 0` for every root on the unit circle
(`LinearMultistepMethod.RootCondition.aeval_derivative_rho_ne_zero`). Together with consistency
the root condition makes `1` a simple root of `ρ`, so that `σ(1) = ρ'(1) ≠ 0`
(`LinearMultistepMethod.RootCondition.sigma_eval_one_ne_zero`). When `α k ≠ 0` the homogeneous
recurrence has a real solution with any starting values
(`LinearMultistepMethod.exists_sum_mul_eq_zero_of_ne_zero`); if moreover `0 < k`, every
zero-stability constant is then at least `1` (`LinearMultistepMethod.IsZeroStableWith.one_le`).

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 3.3, Definition 4 and Theorem 6.
-/

public section

open Finset Polynomial

namespace TauCeti

namespace LinearMultistepMethod

variable {k : ℕ} (m : LinearMultistepMethod k)

/-! ### Solutions of the homogeneous recurrence from roots of `ρ` -/

/-- The first characteristic polynomial `ρ`, evaluated at the shift of sequences in a real vector
space, sends `y` to `n ↦ ∑ j, α j • y (n + j)`. -/
theorem aeval_funLeft_succ_rho_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] (y : ℕ → E)
    (n : ℕ) : aeval (LinearMap.funLeft ℝ E Nat.succ) m.rho y n =
      ∑ j : Fin (k + 1), m.α j • y (n + j) := by
  rw [aeval_funLeft_succ_apply_of_natDegree_le m.natDegree_rho_le,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ m.rho.coeff j • y (n + j))]
  simp

/-- If `z` is a root of `ρ`, then `n ↦ z ^ n` solves the homogeneous recurrence
`∑ j, α j y (n + j) = 0`. -/
theorem sum_smul_pow_eq_zero {A : Type*} [Semiring A] [Algebra ℝ A] {z : A}
    (hz : aeval z m.rho = 0) (n : ℕ) :
    ∑ j : Fin (k + 1), m.α j • z ^ (n + j) = 0 := by
  rw [← aeval_funLeft_succ_rho_apply m (fun n ↦ z ^ n), aeval_funLeft_succ_apply_pow, hz, zero_mul]

/-- If `z` is a root of both `ρ` and `ρ'`, then `n ↦ n z ^ n` solves the homogeneous recurrence
`∑ j, α j y (n + j) = 0`. -/
theorem sum_smul_natCast_mul_pow_eq_zero {A : Type*} [CommRing A] [Algebra ℝ A] {z : A}
    (hz : aeval z m.rho = 0) (hz' : aeval z (derivative m.rho) = 0) (n : ℕ) :
    ∑ j : Fin (k + 1), m.α j • (((n + j : ℕ) : A) * z ^ (n + j)) = 0 := by
  rw [aeval_rho] at hz
  rw [aeval_derivative_rho] at hz'
  simp only [Algebra.smul_def] at hz hz' ⊢
  -- `(n + j) z ^ (n + j) = n z ^ n · z ^ j + z ^ (n + 1) · j z ^ (j - 1)`, also for `j = 0`
  calc ∑ j : Fin (k + 1), algebraMap ℝ A (m.α j) * (((n + j : ℕ) : A) * z ^ (n + j))
      = (n : A) * z ^ n * ∑ j : Fin (k + 1), algebraMap ℝ A (m.α j) * z ^ (j : ℕ) +
          z ^ (n + 1) *
            ∑ j : Fin (k + 1), algebraMap ℝ A (m.α j * (j : ℕ)) * z ^ ((j : ℕ) - 1) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        obtain ⟨_ | i, hi⟩ := j
        · simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, map_zero, zero_mul,
            add_zero]
          ring
        · simp only [map_mul, map_natCast, Nat.add_sub_cancel]
          push_cast
          ring
    _ = 0 := by rw [hz, hz', mul_zero, mul_zero, add_zero]

/-! ### The root condition -/

/-- The root condition: every complex root `z` of `ρ` has `‖z‖ ≤ 1`, and every root with
`‖z‖ = 1` is simple. When `ρ = 0` every complex number is a root, so the condition fails. -/
def RootCondition : Prop :=
  ∀ z : ℂ, aeval z m.rho = 0 →
    ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → rootMultiplicity z (m.rho.map (algebraMap ℝ ℂ)) = 1)

/-- Unfolding the root condition. -/
theorem rootCondition_iff :
    m.RootCondition ↔ ∀ z : ℂ, aeval z m.rho = 0 →
      ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → rootMultiplicity z (m.rho.map (algebraMap ℝ ℂ)) = 1) :=
  Iff.rfl

variable {m}

/-- Under the root condition every complex root of `ρ` lies in the closed unit disc. -/
theorem RootCondition.norm_le_one (h : m.RootCondition) {z : ℂ} (hz : aeval z m.rho = 0) :
    ‖z‖ ≤ 1 :=
  (h z hz).1

/-- Under the root condition every complex root of `ρ` on the unit circle is simple. -/
theorem RootCondition.rootMultiplicity_eq_one (h : m.RootCondition) {z : ℂ}
    (hz : aeval z m.rho = 0) (hz1 : ‖z‖ = 1) :
    rootMultiplicity z (m.rho.map (algebraMap ℝ ℂ)) = 1 :=
  (h z hz).2 hz1

/-- If every complex root of `ρ` lies in the closed unit disc, then `ρ`, viewed as a complex
polynomial, is nonzero: otherwise `2` would be a root. -/
theorem rho_map_ne_zero_of_forall_norm_le_one (h : ∀ z : ℂ, aeval z m.rho = 0 → ‖z‖ ≤ 1) :
    m.rho.map (algebraMap ℝ ℂ) ≠ 0 := by
  intro h0
  have h2 := h 2 (by rw [← eval_map_algebraMap, h0, eval_zero])
  norm_num at h2

/-- The root condition implies `ρ ≠ 0`: otherwise `2` would be a root. -/
theorem RootCondition.rho_ne_zero (h : m.RootCondition) : m.rho ≠ 0 := fun h0 ↦
  rho_map_ne_zero_of_forall_norm_le_one (fun _ hz ↦ h.norm_le_one hz)
    (by rw [h0, Polynomial.map_zero])

/-- A complex root `z` of `ρ` is simple exactly when `ρ'(z) ≠ 0`. -/
theorem rootMultiplicity_rho_map_eq_one_iff {z : ℂ} (hz : aeval z m.rho = 0) :
    rootMultiplicity z (m.rho.map (algebraMap ℝ ℂ)) = 1 ↔ aeval z (derivative m.rho) ≠ 0 := by
  rw [rootMultiplicity_eq_one_iff]
  simp [IsRoot.def, derivative_map, eval_map_algebraMap, hz]

/-- A method with `ρ = X - r`, where `|r| ≤ 1`, satisfies the root condition. -/
theorem rootCondition_of_rho_eq_X_sub_C {r : ℝ} (h : m.rho = X - C r) (hr : |r| ≤ 1) :
    m.RootCondition := by
  refine m.rootCondition_iff.2 fun z hz ↦ ?_
  have hz₁ : z = r := by simpa [h, sub_eq_zero] using hz
  exact ⟨by simpa [hz₁] using hr, fun _ ↦ (rootMultiplicity_rho_map_eq_one_iff hz).2 (by simp [h])⟩

/-- Under the root condition, a complex root `z` of `ρ` on the unit circle is simple:
`ρ'(z) ≠ 0`. -/
theorem RootCondition.aeval_derivative_rho_ne_zero (h : m.RootCondition) {z : ℂ}
    (hz : aeval z m.rho = 0) (hz1 : ‖z‖ = 1) : aeval z (derivative m.rho) ≠ 0 :=
  (rootMultiplicity_rho_map_eq_one_iff hz).1 (h.rootMultiplicity_eq_one hz hz1)

/-- Under the root condition, a root `1` of `ρ` is simple: `ρ'(1) ≠ 0`. -/
theorem RootCondition.derivative_rho_eval_one_ne_zero (h : m.RootCondition)
    (h1 : m.rho.eval 1 = 0) : (derivative m.rho).eval 1 ≠ 0 := by
  have hcast (p : ℝ[X]) : aeval (1 : ℂ) p = algebraMap ℝ ℂ (p.eval 1) := by
    rw [← map_one (algebraMap ℝ ℂ), aeval_algebraMap_apply_eq_algebraMap_eval]
  intro hd
  exact h.aeval_derivative_rho_ne_zero (by rw [hcast, h1, map_zero]) norm_one
    (by rw [hcast, hd, map_zero])

/-- For a consistent method satisfying the root condition, `σ(1) = ρ'(1) ≠ 0`. -/
theorem RootCondition.sigma_eval_one_ne_zero (h : m.RootCondition) (hc : m.IsConsistent) :
    m.sigma.eval 1 ≠ 0 :=
  (m.isConsistent_iff.1 hc).2 ▸ h.derivative_rho_eval_one_ne_zero (m.isConsistent_iff.1 hc).1

variable (m)

/-! ### Zero-stability -/

/-- `K` is a zero-stability constant of `m`: every real solution of the homogeneous recurrence
`∑ j, α j y (n + j) = 0` satisfies `|y n| ≤ K ∑ s < k, |y s|` for every `n`. -/
def IsZeroStableWith (K : ℝ) : Prop :=
  ∀ y : ℕ → ℝ, (∀ n, ∑ j : Fin (k + 1), m.α j * y (n + j) = 0) →
    ∀ n, |y n| ≤ K * ∑ s ∈ range k, |y s|

/-- Unfolding the definition of a zero-stability constant. -/
theorem isZeroStableWith_iff {K : ℝ} :
    m.IsZeroStableWith K ↔ ∀ y : ℕ → ℝ, (∀ n, ∑ j : Fin (k + 1), m.α j * y (n + j) = 0) →
      ∀ n, |y n| ≤ K * ∑ s ∈ range k, |y s| :=
  Iff.rfl

/-- A method is zero-stable if it has a zero-stability constant: the real solutions of the
homogeneous recurrence `∑ j, α j y (n + j) = 0` are bounded by a fixed multiple of the sum of the
absolute values of their `k` starting values. -/
def IsZeroStable : Prop :=
  ∃ K, m.IsZeroStableWith K

/-- Unfolding zero-stability. -/
theorem isZeroStable_iff : m.IsZeroStable ↔ ∃ K, m.IsZeroStableWith K :=
  Iff.rfl

/-- If the newest state coefficient `α k` is nonzero, the homogeneous recurrence
`∑ j, α j y (n + j) = 0` has a real solution with any starting values `y 0, …, y (k - 1)`. -/
theorem exists_sum_mul_eq_zero_of_ne_zero (hα : m.α (Fin.last k) ≠ 0) (init : Fin k → ℝ) :
    ∃ y : ℕ → ℝ, (∀ n, ∑ j : Fin (k + 1), m.α j * y (n + j) = 0) ∧
      ∀ s : Fin k, y s = init s := by
  -- the real case of the `E`-valued existence statement `exists_sum_smul_eq_zero`
  obtain ⟨y, hy, hinit⟩ :=
    exists_sum_smul_eq_zero hα fun n : ℕ ↦ if h : n < k then init ⟨n, h⟩ else 0
  exact ⟨y, by simpa only [smul_eq_mul] using hy, fun s ↦ by simp [hinit s s.isLt]⟩

variable {m}

/-- A method with a zero-stability constant is zero-stable. -/
theorem IsZeroStableWith.isZeroStable {K : ℝ} (h : m.IsZeroStableWith K) : m.IsZeroStable :=
  ⟨K, h⟩

/-- Any number at least a zero-stability constant is a zero-stability constant. -/
theorem IsZeroStableWith.mono {K K' : ℝ} (h : m.IsZeroStableWith K) (hKK' : K ≤ K') :
    m.IsZeroStableWith K' :=
  fun y hy n ↦ (h y hy n).trans
    (mul_le_mul_of_nonneg_right hKK' (sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- A zero-stability constant also bounds the solutions of the homogeneous recurrence with values
in a real normed space: `‖y n‖ ≤ K ∑ s < k, ‖y s‖`. -/
theorem IsZeroStableWith.norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ}
    (h : m.IsZeroStableWith K) {y : ℕ → E}
    (hy : ∀ n, ∑ j : Fin (k + 1), m.α j • y (n + j) = 0) (n : ℕ) :
    ‖y n‖ ≤ K * ∑ s ∈ range k, ‖y s‖ := by
  -- applying a functional `g` of norm at most `1` gives a real solution
  have hg (g : StrongDual ℝ E) (n : ℕ) : |g (y n)| ≤ K * ∑ s ∈ range k, |g (y s)| := by
    refine h (fun n ↦ g (y n)) (fun n ↦ ?_) n
    have hgn := congrArg g (hy n)
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using hgn
  have hle (g : StrongDual ℝ E) (hg1 : ‖g‖ ≤ 1) (x : E) : |g x| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs, one_mul] using (g.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hg1 (norm_nonneg x))
  -- each value is bounded by `K` times a sum that is at most `∑ s < k, ‖y s‖`
  have hn (n : ℕ) : ∃ S, 0 ≤ S ∧ S ≤ ∑ s ∈ range k, ‖y s‖ ∧ ‖y n‖ ≤ K * S := by
    obtain ⟨g, hg1, hgy⟩ := exists_dual_vector'' ℝ (y n)
    refine ⟨∑ s ∈ range k, |g (y s)|, sum_nonneg fun _ _ ↦ abs_nonneg _,
      sum_le_sum fun s _ ↦ hle g hg1 (y s), ?_⟩
    simpa [hgy] using hg g n
  obtain ⟨S, -, hSle, hyn⟩ := hn n
  rcases le_or_gt 0 K with hK | hK
  · exact hyn.trans (mul_le_mul_of_nonneg_left hSle hK)
  -- for `K < 0` every value of `y` vanishes, and both sides are `0`
  have hzero (n : ℕ) : ‖y n‖ = 0 := by
    obtain ⟨S, hS0, -, hyn⟩ := hn n
    exact le_antisymm (hyn.trans (mul_nonpos_of_nonpos_of_nonneg hK.le hS0)) (norm_nonneg _)
  simp [hzero]

/-- If `0 < k` and the newest state coefficient `α k` is nonzero, every zero-stability constant
is at least `1`: the solution with starting values `0, …, 0, 1` has the value `1` at `k - 1`. -/
theorem IsZeroStableWith.one_le {K : ℝ} (h : m.IsZeroStableWith K) (hk : 0 < k)
    (hα : m.α (Fin.last k) ≠ 0) : 1 ≤ K := by
  classical
  let s₀ : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  obtain ⟨y, hy, hinit⟩ := m.exists_sum_mul_eq_zero_of_ne_zero hα (Pi.single s₀ 1)
  have hsum : ∑ s ∈ range k, |y s| = 1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun s ↦ |y s|), sum_eq_single s₀]
    · simp [hinit]
    · intro s _ hs
      simp [hinit, hs]
    · simp
  have := h y hy (k - 1)
  rw [hsum, mul_one] at this
  have hval : y (k - 1) = 1 := by simpa using hinit s₀
  simpa [hval] using this

/-- **Zero-stability implies the root condition.** A root `z` of `ρ` with `‖z‖ > 1` would give
the unbounded solution `n ↦ z ^ n`, and a multiple root with `‖z‖ = 1` the unbounded solution
`n ↦ n z ^ n`. -/
theorem IsZeroStable.rootCondition (h : m.IsZeroStable) : m.RootCondition := by
  obtain ⟨K, hK⟩ := h
  have hdisc (z : ℂ) (hz : aeval z m.rho = 0) : ‖z‖ ≤ 1 := by
    by_contra! hz1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K * ∑ s ∈ range k, ‖z‖ ^ s) hz1
    have hb := hK.norm_le (y := fun n ↦ z ^ n) (m.sum_smul_pow_eq_zero hz) n
    simp only [norm_pow] at hb
    linarith
  refine fun z hz ↦ ⟨hdisc z hz, fun hz1 ↦ ?_⟩
  refine (rootMultiplicity_rho_map_eq_one_iff hz).2 fun hd ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (K * ∑ s ∈ range k, (s : ℝ))
  have hb := hK.norm_le (y := fun n ↦ (n : ℂ) * z ^ n)
    (m.sum_smul_natCast_mul_pow_eq_zero hz hd) n
  simp only [norm_mul, norm_pow, hz1, one_pow, mul_one, Complex.norm_natCast] at hb
  linarith

-- The method `y (n + 1) = y n` is zero-stable with constant `1`, so its `ρ = X - 1` satisfies the
-- root condition.
example : (⟨![-1, 1], ![1, 0]⟩ : LinearMultistepMethod 1).IsZeroStableWith 1 ∧
    (⟨![-1, 1], ![1, 0]⟩ : LinearMultistepMethod 1).RootCondition := by
  have h : (⟨![-1, 1], ![1, 0]⟩ : LinearMultistepMethod 1).IsZeroStableWith 1 := by
    intro y hy n
    have hconst : ∀ n, y n = y 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        have := hy n
        simp [Fin.sum_univ_succ] at this
        linarith
    simp [hconst n]
  exact ⟨h, h.isZeroStable.rootCondition⟩

-- The method `y (n + 1) = 2 y n` is not zero-stable: `2` is a root of `ρ = X - 2`.
example : ¬(⟨![-2, 1], ![1, 0]⟩ : LinearMultistepMethod 1).IsZeroStable := by
  intro h
  have h2 := h.rootCondition.norm_le_one (z := 2) (by
    rw [aeval_rho, Fin.sum_univ_two]
    norm_num)
  norm_num at h2

end LinearMultistepMethod

end TauCeti
