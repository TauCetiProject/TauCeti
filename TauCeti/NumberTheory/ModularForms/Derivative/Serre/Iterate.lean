/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative

import Mathlib.Analysis.Complex.Liouville

/-!
# Iterated Serre derivatives with changing weights

The Serre derivative `∂_k = D - (k / 12) E₂` of `Derivative.serreDerivative` raises the weight
of a holomorphic function by two: it intertwines the weight-`k` and weight-`(k + 2)` slash actions
of `SL(2, ℤ)`. Iterating it therefore requires the weight to change at every step:

`∂_k^[0] f = f`, `∂_k^[j + 1] f = ∂_(k + 2j) (∂_k^[j] f)`,

so that `∂_k^[j] f` has weight `k + 2j`. Applying `∂_k` twice at the same weight does not give
a covariant operator; `∂_(k + 2) ∘ ∂_k` does.

These iterates are the columns of the modular Wronskian of a vector-valued modular form and the
terms of its modular linear differential equation. This file develops their basic API: the
recursion in both directions, composition of iterates, holomorphy, linearity, and their
equivariance for the slash action of `SL(2, ℤ)`. The last includes the componentwise form for a
family of functions whose weight-`k` slashes are constant linear combinations of the family, which
is the transformation law of a vector-valued modular form `F(γτ) = (cτ + d)^k ρ(γ) F(τ)`.

Finally, `∂_k^[j] f` is unit upper triangular in the iterates `D^[t] f` of the normalized
derivative `D = (2πi)⁻¹ d/dτ`: it is `D^[j] f` plus a combination of the `D^[t] f` with `t < j`,
whose holomorphic coefficients are built from `E₂` and its derivatives and do not depend on `f`.
This compares determinants of Serre iterates with determinants of ordinary derivatives.

## Main definitions

* `TauCeti.serreIter k j f`: the `j`-th iterated Serre derivative `∂_k^[j] f`, starting in
  weight `k`.
* `TauCeti.serreIterCoeff k j t`: the coefficient of `D^[t] f` in `∂_k^[j] f`.

## Main results

* `TauCeti.serreIter_serreIter`: `∂_(k + 2a)^[b] (∂_k^[a] f) = ∂_k^[a + b] f`.
* `TauCeti.mdifferentiable_serreIter`: iterates of holomorphic functions are holomorphic.
* `TauCeti.serreIter_add`, `TauCeti.serreIter_smul`, `TauCeti.serreIter_sum`: linearity on
  holomorphic functions; scalar multiplication needs no holomorphy
  (`TauCeti.serreDerivative_smul'`).
* `TauCeti.serreIter_slash`: `(∂_k^[j] f) ∣[k + 2j] γ = ∂_k^[j] (f ∣[k] γ)` for
  `γ ∈ SL(2, ℤ)`.
* `TauCeti.serreIter_slash_eq_sum`: if `F i ∣[k] γ = ∑ₗ A i l • F l`, then
  `∂_k^[j] (F i) ∣[k + 2j] γ = ∑ₗ A i l • ∂_k^[j] (F l)`.
* `TauCeti.serreIter_eq_sum`: `∂_k^[j] f = ∑_{t ≤ j} c_{j,t} D^[t] f` for holomorphic `f`, with
  `c_{j,j} = 1` (`TauCeti.serreIterCoeff_self`) and `c_{j,t} = 0` for `t > j`
  (`TauCeti.serreIterCoeff_eq_zero_of_lt`).

* `TauCeti.normalizedDerivOfComplex_isBigO_exp`: the normalized derivative preserves an
  exponential cusp bound by Cauchy's estimate.
* `TauCeti.serreIter_isBigO_exp`: every Serre iterate preserves the same exponential rate.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §2.4, equation (15).
-/

public noncomputable section

open UpperHalfPlane
open scoped MatrixGroups Manifold ModularForm

namespace TauCeti

/-- The iterated Serre derivative `∂_k^[j] f` with changing weights: `∂_k^[0] f = f` and
`∂_k^[j + 1] f = ∂_(k + 2j) (∂_k^[j] f)`, where `∂_w = Derivative.serreDerivative w`. If `f`
is holomorphic, integral starting weights give slash covariance from weight `k` to weight
`k + 2j` (`TauCeti.serreIter_slash`). The recursion itself allows every complex starting weight. -/
def serreIter (k : ℂ) : ℕ → (ℍ → ℂ) → ℍ → ℂ
  | 0, f => f
  | j + 1, f => Derivative.serreDerivative (k + 2 * j) (serreIter k j f)

variable {k : ℂ} {f g : ℍ → ℂ}

@[simp]
theorem serreIter_zero (k : ℂ) (f : ℍ → ℂ) : serreIter k 0 f = f :=
  (rfl)

theorem serreIter_succ (k : ℂ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k (j + 1) f =
      Derivative.serreDerivative (k + 2 * j) (serreIter k j f) :=
  (rfl)

@[simp]
theorem serreIter_one (k : ℂ) (f : ℍ → ℂ) :
    serreIter k 1 f = Derivative.serreDerivative (k : ℂ) f := by
  simp [serreIter_succ]

/-- Composition of iterates: running `b` steps from weight `k + 2a` after `a` steps from weight
`k` is running `a + b` steps from weight `k`. -/
theorem serreIter_serreIter (k : ℂ) (a b : ℕ) (f : ℍ → ℂ) :
    serreIter (k + 2 * a) b (serreIter k a f) = serreIter k (a + b) f := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, serreIter_succ, serreIter_succ, ih]
    congr 1
    push_cast
    ring

/-- The recursion of `serreIter` peeled from the inside: the first Serre derivative is taken at
weight `k`, and the remaining `j` steps start at weight `k + 2`. -/
theorem serreIter_succ' (k : ℂ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k (j + 1) f = serreIter (k + 2) j (Derivative.serreDerivative (k : ℂ) f) := by
  simpa [add_comm 1 j] using (serreIter_serreIter k 1 j f).symm

/-- Iterated Serre derivatives of a holomorphic function are holomorphic. -/
theorem mdifferentiable_serreIter (hf : MDiff f) (k : ℂ) (j : ℕ) : MDiff (serreIter k j f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => exact Derivative.serreDerivative_mdifferentiable _ ih

/-- Iterated Serre derivatives are additive on holomorphic functions. -/
theorem serreIter_add (hf : MDiff f) (hg : MDiff g) (k : ℂ) (j : ℕ) :
    serreIter k j (f + g) = serreIter k j f + serreIter k j g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [serreIter_succ, serreIter_succ, serreIter_succ, ih,
      Derivative.serreDerivative_add _ (mdifferentiable_serreIter hf k j)
        (mdifferentiable_serreIter hg k j)]

/-- The normalized derivative `D` commutes with scalar multiplication. Unlike
`Derivative.normalizedDerivOfComplex_smul`, no holomorphy is needed, since the derivative of
`c • F` is `c` times the derivative of `F` even where `F` is not differentiable. -/
@[simp]
theorem normalizedDerivOfComplex_smul' (c : ℂ) (F : ℍ → ℂ) :
    Derivative.normalizedDerivOfComplex (c • F) = c • Derivative.normalizedDerivOfComplex F := by
  ext τ
  have h : (c • F) ∘ ofComplex = fun z ↦ c * (F ∘ ofComplex) z := rfl
  simp only [Derivative.normalizedDerivOfComplex, h, deriv_const_mul_field, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The Serre derivative commutes with scalar multiplication. Unlike
`Derivative.serreDerivative_smul`, no holomorphy is needed. -/
theorem serreDerivative_smul' (k c : ℂ) (F : ℍ → ℂ) :
    Derivative.serreDerivative k (c • F) = c • Derivative.serreDerivative k F := by
  ext τ
  simp only [Derivative.serreDerivative_apply, normalizedDerivOfComplex_smul', Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The Serre derivative of the zero function is zero. -/
theorem serreDerivative_zero_fun (k : ℂ) : Derivative.serreDerivative k 0 = 0 := by
  simpa using serreDerivative_smul' k 0 0

/-- Iterated Serre derivatives commute with scalar multiplication. No holomorphy is needed, by
`TauCeti.serreDerivative_smul'`. -/
@[simp]
theorem serreIter_smul (c : ℂ) (k : ℂ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k j (c • f) = c • serreIter k j f := by
  induction j with
  | zero => simp
  | succ j ih => rw [serreIter_succ, serreIter_succ, ih, serreDerivative_smul']

@[simp]
theorem serreIter_zero_fun (k : ℂ) (j : ℕ) : serreIter k j (0 : ℍ → ℂ) = 0 := by
  simpa using serreIter_smul 0 k j 0

/-- The Serre derivative commutes with finite sums of holomorphic functions. -/
theorem serreDerivative_sum {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, MDiff (F i)) (k : ℂ) :
    Derivative.serreDerivative k (∑ i ∈ s, F i) = ∑ i ∈ s, Derivative.serreDerivative k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, serreDerivative_zero_fun]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Derivative.serreDerivative_add k hF.1 (MDifferentiable.sum hF.2), ih hF.2]

/-- Iterated Serre derivatives commute with finite sums of holomorphic functions. -/
theorem serreIter_sum {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, MDiff (F i)) (k : ℂ) (j : ℕ) :
    serreIter k j (∑ i ∈ s, F i) = ∑ i ∈ s, serreIter k j (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      serreIter_add hF.1 (MDifferentiable.sum hF.2), ih hF.2]

/-- Iterated Serre derivatives commute with constant linear combinations of holomorphic
functions. In particular, applying them coordinatewise to a vector-valued function commutes with
any constant linear map, such as a change of basis or an intertwiner of representations. -/
theorem serreIter_sum_smul {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, MDiff (F i)) (a : ι → ℂ) (k : ℂ) (j : ℕ) :
    serreIter k j (∑ i ∈ s, a i • F i) = ∑ i ∈ s, a i • serreIter k j (F i) := by
  rw [serreIter_sum (fun i hi ↦ (hF i hi).const_smul (a i))]
  exact Finset.sum_congr rfl fun i _ ↦ serreIter_smul _ k j _

/-- The iterated Serre derivative is equivariant for the slash action of `SL(2, ℤ)`, the weight
changing from `k` to `k + 2j`. -/
theorem serreIter_slash (hf : MDiff f) (k : ℤ) (j : ℕ) (γ : SL(2, ℤ)) :
    serreIter k j f ∣[k + 2 * j] γ = serreIter k j (f ∣[k] γ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [serreIter_succ, serreIter_succ, ← ih,
      show k + 2 * ((j + 1 : ℕ) : ℤ) = (k + 2 * j) + 2 by push_cast; ring]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
      (Derivative.serreDerivative_slash_equivariant (k := k + 2 * (j : ℤ))
        (mdifferentiable_serreIter hf k j))

/-- Componentwise slash covariance of iterated Serre derivatives. If the weight-`k` slashes of a
family of holomorphic functions by `γ` are the constant linear combinations given by the rows of
`A`, then so are the weight-`(k + 2j)` slashes of their `j`-th iterates. For a vector-valued
modular form `F` with representation `ρ`, take `A = ρ γ`. -/
theorem serreIter_slash_eq_sum {k : ℤ} {ι : Type*} [Fintype ι] {F : ι → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ}
    (hA : ∀ i, F i ∣[k] γ = ∑ l, A i l • F l) (j : ℕ) (i : ι) :
    serreIter k j (F i) ∣[k + 2 * j] γ = ∑ l, A i l • serreIter k j (F l) := by
  rw [serreIter_slash (hF i), hA, serreIter_sum_smul (fun l _ ↦ hF l)]

/-! ### Comparison with the iterated normalized derivative

The Serre iterate `∂_k^[j] f` is `D^[j] f` plus a combination of the lower iterates `D^[t] f`
with holomorphic coefficients that do not depend on `f`. The coefficients are built from `E₂`
and its derivatives by the recursion below. -/

section NormalizedDeriv

open scoped Derivative

/-- The coefficient of `D^[t] f` in the iterated Serre derivative `∂_k^[j] f`:
`∂_k^[j] f = ∑_{t ≤ j} serreIterCoeff k j t * D^[t] f` for holomorphic `f`
(`TauCeti.serreIter_eq_sum`). It is given by `c_{0,0} = 1`, `c_{0,t+1} = 0` and

`c_{j+1,0} = ∂_(k+2j) c_{j,0}`, `c_{j+1,t+1} = ∂_(k+2j) c_{j,t+1} + c_{j,t}`,

so `c_{j,j} = 1` and `c_{j,t} = 0` for `t > j`. -/
def serreIterCoeff (k : ℂ) : ℕ → ℕ → ℍ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => Derivative.serreDerivative (k + 2 * j) (serreIterCoeff k j 0)
  | j + 1, t + 1 => Derivative.serreDerivative (k + 2 * j) (serreIterCoeff k j (t + 1)) +
      serreIterCoeff k j t

theorem serreIterCoeff_zero_zero (k : ℂ) : serreIterCoeff k 0 0 = 1 :=
  (rfl)

@[simp]
theorem serreIterCoeff_zero_succ (k : ℂ) (t : ℕ) : serreIterCoeff k 0 (t + 1) = 0 :=
  (rfl)

theorem serreIterCoeff_succ_zero (k : ℂ) (j : ℕ) :
    serreIterCoeff k (j + 1) 0 =
      Derivative.serreDerivative (k + 2 * j) (serreIterCoeff k j 0) :=
  (rfl)

theorem serreIterCoeff_succ_succ (k : ℂ) (j t : ℕ) :
    serreIterCoeff k (j + 1) (t + 1) =
      Derivative.serreDerivative (k + 2 * j) (serreIterCoeff k j (t + 1)) +
        serreIterCoeff k j t :=
  (rfl)

/-- The coefficient of `D^[t]` in `∂_k^[j]` vanishes above the diagonal `t = j`. -/
theorem serreIterCoeff_eq_zero_of_lt (k : ℂ) {j t : ℕ} (h : j < t) : serreIterCoeff k j t = 0 := by
  induction j generalizing t with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
    rfl
  | succ j ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt h)
    rw [serreIterCoeff_succ_succ, ih (by omega), ih (by omega), serreDerivative_zero_fun, add_zero]

/-- The leading coefficient of `∂_k^[j]` in terms of `D^[j]` is one. -/
@[simp]
theorem serreIterCoeff_self (k : ℂ) (j : ℕ) : serreIterCoeff k j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [serreIterCoeff_succ_succ, ih, serreIterCoeff_eq_zero_of_lt k (Nat.lt_succ_self j),
      serreDerivative_zero_fun, zero_add]

/-- The first Serre derivative `∂_k f = D f - (k / 12) E₂ f` has constant coefficient
`-(k / 12) E₂`. -/
theorem serreIterCoeff_one_zero (k : ℂ) :
    serreIterCoeff k 1 0 = fun τ ↦ -((k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ) := by
  ext τ
  have h : Derivative.normalizedDerivOfComplex (1 : ℍ → ℂ) = 0 :=
    Derivative.normalizedDerivOfComplex_const 1
  simp [serreIterCoeff_succ_zero, h]

/-- The coefficients of the iterated Serre derivative are holomorphic. -/
theorem mdifferentiable_serreIterCoeff (k : ℂ) (j t : ℕ) : MDiff (serreIterCoeff k j t) := by
  induction j generalizing t with
  | zero => cases t <;> exact mdifferentiable_const
  | succ j ih =>
    cases t with
    | zero => exact Derivative.serreDerivative_mdifferentiable _ (ih 0)
    | succ t => exact (Derivative.serreDerivative_mdifferentiable _ (ih (t + 1))).add (ih t)

/-- The recursion of `TauCeti.serreIterCoeff` at the level of sums: pairing the coefficients of
`∂_k^[j + 1]` with any sequence `g` gives the Serre derivatives of the coefficients of `∂_k^[j]`
paired with `g`, plus the coefficients of `∂_k^[j]` paired with the shifted sequence `g (t + 1)`. -/
theorem sum_range_serreIterCoeff_succ_mul (k : ℂ) (j : ℕ) (g : ℕ → ℍ → ℂ) :
    ∑ t ∈ Finset.range (j + 2), serreIterCoeff k (j + 1) t * g t =
      ∑ t ∈ Finset.range (j + 1),
          Derivative.serreDerivative (k + 2 * j) (serreIterCoeff k j t) * g t +
        ∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * g (t + 1) := by
  rw [Finset.sum_range_succ' _ (j + 1)]
  simp only [serreIterCoeff_succ_succ, serreIterCoeff_succ_zero, add_mul, Finset.sum_add_distrib]
  conv_lhs => rw [Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [serreIterCoeff_eq_zero_of_lt k (Nat.lt_succ_self j), serreDerivative_zero_fun,
    zero_mul, add_zero]
  abel

/-- **Triangular form of the iterated Serre derivative.** For holomorphic `f`,
`∂_k^[j] f = D^[j] f + ∑_{t < j} c_{j,t} D^[t] f`, where the holomorphic coefficients
`c_{j,t} = serreIterCoeff k j t` do not depend on `f` and the leading one is `c_{j,j} = 1`
(`TauCeti.serreIterCoeff_self`). -/
theorem serreIter_eq_sum (hf : MDiff f) (k : ℂ) (j : ℕ) :
    serreIter k j f = ∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * D^[t] f := by
  have hD : ∀ t, MDiff (D^[t] f) := fun t ↦
    Function.Iterate.rec (fun g : ℍ → ℂ ↦ MDiff g) hf
      (fun _ ↦ Derivative.normalizedDerivOfComplex_mdifferentiable) t
  induction j with
  | zero => simp
  | succ j ih =>
    -- The Leibniz rule at weights `k + 2j` and `0` differentiates each term of the sum.
    have hterm : ∀ t, Derivative.serreDerivative (k + 2 * j)
        (serreIterCoeff k j t * D^[t] f) =
          Derivative.serreDerivative (k + 2 * j) (serreIterCoeff k j t) * D^[t] f +
            serreIterCoeff k j t * D^[t + 1] f := by
      intro t
      have h := Derivative.serreDerivative_mul (k + 2 * j) 0
        (mdifferentiable_serreIterCoeff k j t) (hD t)
      rw [add_zero] at h
      rw [h, Function.iterate_succ_apply']
      congr 2
      ext τ
      simp
    rw [serreIter_succ, ih,
      serreDerivative_sum fun t _ ↦ (mdifferentiable_serreIterCoeff k j t).mul (hD t),
      sum_range_serreIterCoeff_succ_mul k j fun t ↦ D^[t] f]
    simp only [hterm, Finset.sum_add_distrib]

end NormalizedDeriv

section
open Asymptotics Complex Derivative Filter Function Metric
open scoped Manifold

private theorem abs_im_sub_le_one_of_mem_closedBall {z : ℍ} {w : ℂ}
    (hw : w ∈ closedBall (z : ℂ) 1) : |w.im - z.im| ≤ 1 := by
  simpa only [Complex.sub_im, UpperHalfPlane.coe_im] using
    (abs_im_le_norm (w - (z : ℂ))).trans (mem_closedBall_iff_norm.mp hw)

private theorem mul_im_le_add_abs {C x y : ℝ} (h : |x - y| ≤ 1) :
    C * x ≤ C * y + |C| := by
  calc
    C * x = C * y + C * (x - y) := by ring
    _ ≤ C * y + |C * (x - y)| := add_le_add_right (le_abs_self _) _
    _ = C * y + |C| * |x - y| := by rw [abs_mul]
    _ ≤ C * y + |C| := by
      simpa only [mul_one] using
        add_le_add_right (mul_le_mul_of_nonneg_left h (abs_nonneg C)) (C * y)

private theorem norm_comp_ofComplex_le_of_mem_sphere {f : ℍ → ℂ} {A C c : ℝ}
    (hA : ∀ w : ℍ, A ≤ w.im → ‖f w‖ ≤ c * ‖Real.exp (C * w.im)‖)
    {z : ℍ} (hzA : A + 1 ≤ z.im) (hz2 : 2 ≤ z.im)
    {w : ℂ} (hw : w ∈ sphere (z : ℂ) 1) :
    ‖(f ∘ ofComplex) w‖ ≤ max c 0 * Real.exp (C * z.im + |C|) := by
  have hdist := abs_im_sub_le_one_of_mem_closedBall (sphere_subset_closedBall hw)
  have hwpos : 0 < w.im := by linarith [(abs_le.mp hdist).1]
  have hwim : (ofComplex w).im = w.im := by
    rw [ofComplex_apply_of_im_pos hwpos, UpperHalfPlane.mk_im]
  have hwA : A ≤ (ofComplex w).im := by
    rw [hwim]
    linarith [(abs_le.mp hdist).1]
  have hAw := hA _ hwA
  rw [hwim, Real.norm_eq_abs, Real.abs_exp] at hAw
  exact hAw.trans <| mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (mul_im_le_add_abs hdist))
    (Real.exp_nonneg _) (le_max_right _ _)

/-- The normalized derivative of a holomorphic function preserves an exponential cusp bound. -/
theorem normalizedDerivOfComplex_isBigO_exp {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    normalizedDerivOfComplex f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp hgrowth
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  refine isBigO_iff.mpr ⟨(2 * Real.pi)⁻¹ * max c 0 * Real.exp |C|, ?_⟩
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨max (A + 1) 2, fun z hz ↦ ?_⟩
  obtain ⟨hzA, hz2⟩ := max_le_iff.mp hz
  -- The closed unit disk lies in the upper half-plane, where the complex chart is holomorphic.
  have hball : DiffContOnCl ℂ (f ∘ ofComplex) (ball (z : ℂ) 1) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).diffContOnCl_ball fun w hw ↦ by
      have him := abs_im_sub_le_one_of_mem_closedBall hw
      exact show 0 < w.im by linarith [(abs_le.mp him).1]
  -- Apply Cauchy's estimate on the unit circle and restore the normalization by 2πi.
  have hd : ‖deriv (f ∘ ofComplex) (z : ℂ)‖ ≤ max c 0 * Real.exp (C * z.im + |C|) := by
    simpa only [div_one] using norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hball
      (fun w hw ↦ norm_comp_ofComplex_le_of_mem_sphere hA hzA hz2 hw)
  calc
    ‖normalizedDerivOfComplex f z‖ =
        (2 * Real.pi)⁻¹ * ‖deriv (f ∘ ofComplex) (z : ℂ)‖ := by
          simp [normalizedDerivOfComplex]
    _ ≤ (2 * Real.pi)⁻¹ * (max c 0 * Real.exp (C * z.im + |C|)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = ((2 * Real.pi)⁻¹ * max c 0 * Real.exp |C|) * ‖Real.exp (C * z.im)‖ := by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_add]
      ring

end

open Filter Function in
open scoped Derivative in
/-- Every iterated Serre derivative `TauCeti.serreIter k n f` of a holomorphic function keeps the
exponential cusp rate of `f`. -/
theorem serreIter_isBigO_exp {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) (k : ℤ) :
    ∀ n, serreIter k n f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)
  | 0 => by simpa using hgrowth
  | n + 1 => by
      have hn := serreIter_isBigO_exp hf hgrowth k n
      have hderiv := normalizedDerivOfComplex_isBigO_exp
        (TauCeti.mdifferentiable_serreIter hf k n) hn
      have hcorr : (fun τ ↦ ((k + 2 * n : ℤ) : ℂ) * 12⁻¹ *
          EisensteinSeries.E2 τ * serreIter k n f τ) =O[atImInfty]
          fun τ ↦ Real.exp (C * τ.im) := by
        simpa only [Function.const_apply, Pi.mul_apply, Pi.one_apply, one_mul] using
          Asymptotics.IsBigO.mul ((Filter.const_boundedAtFilter atImInfty
              (((k + 2 * n : ℤ) : ℂ) * 12⁻¹)).mul
            EisensteinSeries.isBoundedAtImInfty_E2) hn
      rw [TauCeti.serreIter_succ, Derivative.serreDerivative_eq]
      exact hderiv.sub hcorr


end TauCeti
