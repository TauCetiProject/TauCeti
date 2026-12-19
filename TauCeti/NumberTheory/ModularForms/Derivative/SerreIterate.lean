/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.NumberTheory.ModularForms.QExpansion.Derivative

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

## Main definitions

* `TauCeti.serreIter k j f`: the `j`-th iterated Serre derivative `∂_k^[j] f`, starting in
  weight `k`.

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
is holomorphic and transforms with weight `k`, then `serreIter k j f` transforms with weight
`k + 2j` (`TauCeti.serreIter_slash`). -/
def serreIter (k : ℤ) : ℕ → (ℍ → ℂ) → ℍ → ℂ
  | 0, f => f
  | j + 1, f => Derivative.serreDerivative ((k + 2 * j : ℤ) : ℂ) (serreIter k j f)

variable {k : ℤ} {f g : ℍ → ℂ}

@[simp]
theorem serreIter_zero (k : ℤ) (f : ℍ → ℂ) : serreIter k 0 f = f :=
  (rfl)

theorem serreIter_succ (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k (j + 1) f =
      Derivative.serreDerivative ((k + 2 * j : ℤ) : ℂ) (serreIter k j f) :=
  (rfl)

@[simp]
theorem serreIter_one (k : ℤ) (f : ℍ → ℂ) :
    serreIter k 1 f = Derivative.serreDerivative (k : ℂ) f := by
  simp [serreIter_succ]

/-- Composition of iterates: running `b` steps from weight `k + 2a` after `a` steps from weight
`k` is running `a + b` steps from weight `k`. -/
theorem serreIter_serreIter (k : ℤ) (a b : ℕ) (f : ℍ → ℂ) :
    serreIter (k + 2 * a) b (serreIter k a f) = serreIter k (a + b) f := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, serreIter_succ, serreIter_succ, ih]
    congr 2
    push_cast
    ring

/-- The recursion of `serreIter` peeled from the inside: the first Serre derivative is taken at
weight `k`, and the remaining `j` steps start at weight `k + 2`. -/
theorem serreIter_succ' (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k (j + 1) f = serreIter (k + 2) j (Derivative.serreDerivative (k : ℂ) f) := by
  simpa [add_comm 1 j] using (serreIter_serreIter k 1 j f).symm

/-- Iterated Serre derivatives of a holomorphic function are holomorphic. -/
theorem mdifferentiable_serreIter (hf : MDiff f) (k : ℤ) (j : ℕ) : MDiff (serreIter k j f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => exact Derivative.serreDerivative_mdifferentiable _ ih

/-- Iterated Serre derivatives are additive on holomorphic functions. -/
theorem serreIter_add (hf : MDiff f) (hg : MDiff g) (k : ℤ) (j : ℕ) :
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

/-- Iterated Serre derivatives commute with scalar multiplication. No holomorphy is needed, by
`TauCeti.serreDerivative_smul'`. -/
@[simp]
theorem serreIter_smul (c : ℂ) (k : ℤ) (j : ℕ) (f : ℍ → ℂ) :
    serreIter k j (c • f) = c • serreIter k j f := by
  induction j with
  | zero => simp
  | succ j ih => rw [serreIter_succ, serreIter_succ, ih, serreDerivative_smul']

@[simp]
theorem serreIter_zero_fun (k : ℤ) (j : ℕ) : serreIter k j (0 : ℍ → ℂ) = 0 := by
  simpa using serreIter_smul 0 k j 0

/-- Iterated Serre derivatives commute with finite sums of holomorphic functions. -/
theorem serreIter_sum {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, MDiff (F i)) (k : ℤ) (j : ℕ) :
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
    (hF : ∀ i ∈ s, MDiff (F i)) (a : ι → ℂ) (k : ℤ) (j : ℕ) :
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
    exact Derivative.serreDerivative_slash_equivariant (mdifferentiable_serreIter hf k j)

/-- Componentwise slash covariance of iterated Serre derivatives. If the weight-`k` slashes of a
family of holomorphic functions by `γ` are the constant linear combinations given by the rows of
`A`, then so are the weight-`(k + 2j)` slashes of their `j`-th iterates. For a vector-valued
modular form `F` with representation `ρ`, take `A = ρ γ`. -/
theorem serreIter_slash_eq_sum {ι : Type*} [Fintype ι] {F : ι → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ}
    (hA : ∀ i, F i ∣[k] γ = ∑ l, A i l • F l) (j : ℕ) (i : ι) :
    serreIter k j (F i) ∣[k + 2 * j] γ = ∑ l, A i l • serreIter k j (F l) := by
  rw [serreIter_slash (hF i), hA, serreIter_sum_smul (fun l _ ↦ hF l)]

end TauCeti

/-! ## Serre derivatives in a cusp coordinate -/

open Complex Filter Function Real UpperHalfPlane Derivative
open scoped Topology Manifold

namespace TauCeti

/-- The Serre derivative written in a cusp coordinate with Eisenstein series `e`. -/
def serreEuler (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) : ℂ :=
  TauCeti.eulerDeriv y q - k / 12 * e q * y q


/-- The Serre derivative in the Euler coordinate evaluated at a point. -/
@[simp] theorem serreEuler_apply (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) :
    serreEuler k e y q = TauCeti.eulerDeriv y q - k / 12 * e q * y q := by rfl


namespace UpperHalfPlane

/-- A native Serre derivative pulls back to its Euler-coordinate expression. -/
theorem cuspFunction_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) q = serreEuler k
      (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction 1) F) q :=
      by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0, serreEuler,
    TauCeti.UpperHalfPlane.eulerDeriv_cuspFunction one_pos.le (fun _ ↦ hF) hq hq1,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0]
  simp only [serreDerivative, div_eq_mul_inv, Complex.ofReal_one, one_mul]

end UpperHalfPlane

/-- The inner Serre derivative agrees as a germ with the cusp pullback of the native inner
operator. -/
theorem serreEuler_eventuallyEq_cuspFunction_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction
      1) F) =ᶠ[𝓝 q]
      (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) := by
  have hinv := TauCeti.Periodic.analyticAt_invQParam (h := 1) hq
  filter_upwards [hinv.differentiableAt.continuousAt.tendsto.eventually
      hF.eventually_analyticAt, isOpen_slitPlane.mem_nhds hq,
    continuous_norm.continuousAt.eventually_lt continuousAt_const hq1]
    with z hFz hz hz1
  exact (TauCeti.UpperHalfPlane.cuspFunction_serreDerivative k
    (by
      have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
        (by simpa using hz1) (slitPlane_ne_zero hz)
      apply UpperHalfPlane.mdifferentiableAt_iff.mpr
      simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos him] using
        hFz.differentiableAt) hz (by simpa using hz1)).symm

end TauCeti
