/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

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
* `TauCeti.serreIterCoeff_succ_self`: the coefficient of `D^[n] f` in
  `∂_k^[n + 1] f` is `-((n + 1) * (k + n) / 12) * E₂`.
* `TauCeti.serreIter_eq_sum`: `∂_k^[j] f = ∑_{t ≤ j} c_{j,t} D^[t] f` for holomorphic `f`, with
  `c_{j,j} = 1` (`TauCeti.serreIterCoeff_self`) and `c_{j,t} = 0` for `t > j`
  (`TauCeti.serreIterCoeff_eq_zero_of_lt`).
* `TauCeti.serreIter_eq_sum_range`: for `f` analytic at the point, the normalized-derivative
  expansion of `serreIter k j f` over any common range `m > j`, using zero coefficients above
  `j`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §2.4, equation (15).
-/

public noncomputable section

open UpperHalfPlane
open scoped MatrixGroups Manifold ModularForm Topology Derivative

namespace TauCeti.SerreDerivative

open _root_.Complex Filter Real Derivative

/-- At a positive lift, the normalized derivative preserves an analytic germ. -/
theorem analyticAt_normalizedDerivOfComplex_comp_ofComplex {F : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hF : AnalyticAt ℂ (F ∘ ofComplex) z) :
    AnalyticAt ℂ (normalizedDerivOfComplex F ∘ ofComplex) z := by
  have hD : AnalyticAt ℂ (fun w ↦ (2 * Real.pi * Complex.I)⁻¹ *
      deriv (F ∘ ofComplex) w) z := analyticAt_const.mul hF.deriv
  apply hD.congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp only [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]

/-- At a positive lift, a Serre derivative of any complex weight preserves an analytic germ. -/
theorem analyticAt_serreDerivative_comp_ofComplex (k : ℂ) {F : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hF : AnalyticAt ℂ (F ∘ ofComplex) z) :
    AnalyticAt ℂ (serreDerivative k F ∘ ofComplex) z := by
  have hD := analyticAt_normalizedDerivOfComplex_comp_ofComplex hz hF
  have hE := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex E2_mdifferentiable hz
  have hA : AnalyticAt ℂ (fun w ↦ (normalizedDerivOfComplex F ∘ ofComplex) w -
      (k * 12⁻¹) * (EisensteinSeries.E2 ∘ ofComplex) w * (F ∘ ofComplex) w) z :=
    hD.sub ((analyticAt_const.mul hE).mul hF)
  convert hA using 1
  ext w
  simp only [Function.comp_apply, serreDerivative_apply]

end TauCeti.SerreDerivative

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

/-- The coefficient of `D^[n] f` in the changing-weight Serre iterate `∂_k^[n + 1] f` is
`-((n + 1) * (k + n) / 12) * E₂`. Here `(n + 1) * (k + n)` is the sum of the
weights `k, k + 2, …, k + 2n` of the successive Serre derivatives. -/
theorem serreIterCoeff_succ_self (k : ℂ) (n : ℕ) :
    serreIterCoeff k (n + 1) n = fun τ ↦
      -(((n + 1 : ℕ) : ℂ) * (k + (n : ℂ)) * 12⁻¹ * EisensteinSeries.E2 τ) := by
  induction n with
  | zero => simpa using serreIterCoeff_one_zero k
  | succ n ih =>
    rw [serreIterCoeff_succ_succ, serreIterCoeff_self, ih]
    have h : Derivative.normalizedDerivOfComplex (1 : ℍ → ℂ) = 0 :=
      Derivative.normalizedDerivOfComplex_const 1
    ext τ
    simp only [Pi.add_apply, Derivative.serreDerivative_apply,
      h, Pi.zero_apply, Pi.one_apply]
    push_cast
    ring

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

private theorem serreIterCoeff_expansion_serreDerivative (k : ℂ) (j : ℕ) {f : ℍ → ℂ}
    (τ : ℍ) (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) :
    Derivative.serreDerivative (k + 2 * j)
        (∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * D^[t] f) τ =
      (∑ t ∈ Finset.range (j + 2), serreIterCoeff k (j + 1) t * D^[t] f) τ := by
  have hD (t : ℕ) : DifferentiableAt ℂ ((D^[t] f) ∘ ofComplex) (τ : ℂ) := by
    have hA := Function.Iterate.rec
      (fun g : ℍ → ℂ ↦ AnalyticAt ℂ (g ∘ ofComplex) (τ : ℂ)) hf
      (fun _ hg ↦ SerreDerivative.analyticAt_normalizedDerivOfComplex_comp_ofComplex τ.im_pos hg) t
    exact hA.differentiableAt
  have hC (t : ℕ) : DifferentiableAt ℂ (serreIterCoeff k j t ∘ ofComplex) (τ : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_serreIterCoeff k j t τ)
  -- Differentiability of each composed summand, shared by `hterm` and `hsum`.
  have hmul (t : ℕ) :
      DifferentiableAt ℂ ((serreIterCoeff k j t * D^[t] f) ∘ ofComplex) (τ : ℂ) :=
    (hC t).mul (hD t)
  have hterm (t : ℕ) : Derivative.serreDerivative (k + 2 * j)
      (serreIterCoeff k j t * D^[t] f) τ =
      Derivative.serreDerivative (k + 2 * j) (serreIterCoeff k j t) τ * D^[t] f τ +
        serreIterCoeff k j t τ * D^[t + 1] f τ := by
    simp only [Derivative.serreDerivative_apply, Derivative.normalizedDerivOfComplex,
      Function.iterate_succ_apply', Pi.mul_apply]
    -- Composition distributes over the pointwise product definitionally, which is what lets
    -- `deriv_mul` apply to the two composed factors.
    rw [show (serreIterCoeff k j t * D^[t] f) ∘ ofComplex =
      (serreIterCoeff k j t ∘ ofComplex) * ((D^[t] f) ∘ ofComplex) from rfl,
      deriv_mul (hC t) (hD t)]
    simp only [Function.comp_apply, ofComplex_apply]
    ring
  have hsum : Derivative.serreDerivative (k + 2 * j)
      (∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * D^[t] f) τ =
      ∑ t ∈ Finset.range (j + 1),
        Derivative.serreDerivative (k + 2 * j) (serreIterCoeff k j t * D^[t] f) τ := by
    -- Push the composition inside the finite sum first, so that `deriv_fun_sum` leaves both
    -- sides in the same composed form and no definitional step is needed at the end.
    rw [Derivative.serreDerivative_apply, Derivative.normalizedDerivOfComplex,
      show (∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * D^[t] f) ∘ ofComplex =
          fun z ↦ ∑ t ∈ Finset.range (j + 1),
            ((serreIterCoeff k j t * D^[t] f) ∘ ofComplex) z by funext z; simp,
      deriv_fun_sum (fun t _ ↦ hmul t)]
    simp only [Derivative.serreDerivative_apply, Derivative.normalizedDerivOfComplex,
      Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hsum, sum_range_serreIterCoeff_succ_mul]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, hterm, Finset.sum_add_distrib]

private theorem serreIter_eq_sum_germ (k : ℂ) {f : ℍ → ℂ} {z : ℂ}
    (hz : 0 < z.im) (hf : AnalyticAt ℂ (f ∘ ofComplex) z) (j : ℕ) :
    (serreIter k j f) ∘ ofComplex =ᶠ[𝓝 z]
      (∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * D^[t] f) ∘ ofComplex := by
  induction j with
  | zero => exact Filter.Eventually.of_forall fun w ↦ by simp
  | succ j ih =>
    filter_upwards [hf.eventually_analyticAt, ih, ih.deriv,
      isOpen_upperHalfPlaneSet.mem_nhds hz] with w hfw he hd hw
    let τ := ofComplex w
    have hstep : Derivative.serreDerivative (k + 2 * j) (serreIter k j f) τ =
        Derivative.serreDerivative (k + 2 * j)
          (∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * D^[t] f) τ := by
      -- Both the function value and its derivative are determined by the induction germ.
      have he' := he
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw] at he'
      simp only [Derivative.serreDerivative_apply, Derivative.normalizedDerivOfComplex,
        τ, ofComplex_apply_of_im_pos hw]
      rw [hd, he']
    -- Unfold only function composition and the local abbreviation for the lift.
    change serreIter k (j + 1) f τ =
      (∑ t ∈ Finset.range (j + 2), serreIterCoeff k (j + 1) t * D^[t] f) τ
    rw [serreIter_succ, hstep, serreIterCoeff_expansion_serreDerivative k j τ
      (by simpa only [τ, ofComplex_apply_of_im_pos hw] using hfw)]

/-- For a function analytic at the point, the normalized-derivative expansion of a Serre iterate,
padded to any common range `m > j`. Coefficients above the iterate order vanish, so enlarging
the summation range does not change the value. -/
theorem serreIter_eq_sum_range (k : ℂ) {f : ℍ → ℂ} (τ : ℍ)
    (hf : AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ)) {j m : ℕ} (hj : j < m) :
    serreIter k j f τ = ∑ t ∈ Finset.range m, serreIterCoeff k j t τ * D^[t] f τ := by
  have h := (serreIter_eq_sum_germ k τ.im_pos hf j).eq_of_nhds
  simp only [Function.comp_apply, ofComplex_apply, Finset.sum_apply, Pi.mul_apply] at h
  rw [h]
  apply Finset.sum_subset (Finset.range_mono hj)
  intro t _ ht
  have hjt : j < t := by simpa [Finset.mem_range, Nat.lt_succ_iff] using ht
  rw [serreIterCoeff_eq_zero_of_lt k hjt, Pi.zero_apply, zero_mul]

/-- **Triangular form of the iterated Serre derivative.** For holomorphic `f`,
`∂_k^[j] f = D^[j] f + ∑_{t < j} c_{j,t} D^[t] f`, where the holomorphic coefficients
`c_{j,t} = serreIterCoeff k j t` do not depend on `f` and the leading one is `c_{j,j} = 1`
(`TauCeti.serreIterCoeff_self`). -/
theorem serreIter_eq_sum (hf : MDiff f) (k : ℂ) (j : ℕ) :
    serreIter k j f = ∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * D^[t] f := by
  funext τ
  simpa only [Finset.sum_apply, Pi.mul_apply] using serreIter_eq_sum_range k τ
    (UpperHalfPlane.analyticAt_comp_ofComplex hf τ.im_pos) (Nat.lt_succ_self j)

end NormalizedDeriv

end TauCeti
