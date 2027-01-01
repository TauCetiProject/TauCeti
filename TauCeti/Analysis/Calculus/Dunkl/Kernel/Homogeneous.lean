/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.MvPolynomial.Dunkl.Pairing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.Calculus.Dunkl.Eigenfunction
import TauCeti.Analysis.Calculus.Dunkl.Polynomial
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The homogeneous parts of the type-A Dunkl kernel

For a multiplicity `k` with `0 ≤ re k` the Dunkl pairing is nondegenerate in each degree, so
evaluation at a point `z` is represented on the homogeneous polynomials of degree `m` by a unique
polynomial `Kₘ(z, ·)`, homogeneous of degree `m`:
`[Kₘ(z, ·), q]ₖ = q(z)`.
These polynomials satisfy `Dᵢ Kₘ₊₁(z, ·) = zᵢ Kₘ(z, ·)`, so their sum over `m` is the Dunkl kernel,
the joint eigenfunction of the Dunkl operators with spectral parameter `z`. At `k = 0` they are
`⟨z, x⟩ᵐ / m!`. This file constructs them and proves the symmetries and the factorial bound from
which the kernel is assembled.

## Main definitions

* `TauCeti.dunklKernelPart k m z`: the polynomial `Kₘ(z, ·)`.

## Main results

* `TauCeti.forall_dunkl_eq_zero_iff`: only constants are killed by all Dunkl operators.
* `TauCeti.eq_zero_of_forall_dunklPairing_eq_zero`: the Dunkl pairing is nondegenerate on
  homogeneous polynomials of a given degree.
* `TauCeti.dunklPairing_dunklKernelPart`, `TauCeti.eq_dunklKernelPart`: the reproducing property
  and its uniqueness.
* `TauCeti.dunkl_dunklKernelPart_succ`: `Dᵢ Kₘ₊₁(z, ·) = zᵢ Kₘ(z, ·)`.
* `TauCeti.dunklKernelPart_zero`: the value `⟨z, x⟩ᵐ / m!` at `k = 0`.
* `TauCeti.dunklKernelPart_smul`, `TauCeti.rename_dunklKernelPart_comp`: homogeneity and
  permutation equivariance in the spectral parameter, as identities of polynomials.
* `TauCeti.eval_dunklKernelPart_comm`, `TauCeti.eval_comp_dunklKernelPart_comp`: symmetry in the
  two arguments and invariance under simultaneous reindexing.
* `TauCeti.norm_eval_dunklKernelPart_le`: `|Kₘ(z, x)| ≤ √n! Mᵐ / m!`, where `n` is the number of
  variables and `M` bounds the pairings of `z` with the permutations of `x`.

## References

* C. F. Dunkl, *Integral kernels with reflection group invariance*, Canad. J. Math. 43 (1991),
  1213–1227, for the homogeneous parts of the kernel and the pairing.
* M. Rösler, *Dunkl operators: theory and applications*, arXiv:math/0210366v1 (2002), §2.
-/

public section

open MvPolynomial Equiv
open scoped ComplexConjugate

namespace TauCeti

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {k : 𝕜} {m : ℕ}

/-- For `0 ≤ re k` the polynomials killed by all Dunkl operators are the constants. -/
theorem forall_dunkl_eq_zero_iff (hk : 0 ≤ RCLike.re k) {p : MvPolynomial ι 𝕜} :
    (∀ i, dunkl k i p = 0) ↔ p = C (constantCoeff p) := by
  refine ⟨fun h ↦ MvPolynomial.funext fun x ↦ ?_, fun h i ↦ by rw [h, dunkl_C]⟩
  have hd (q : MvPolynomial ι 𝕜) : DifferentiableOn 𝕜 (fun y ↦ eval y q) Set.univ :=
    fun y _ ↦ (q.hasFDerivAt_eval y).differentiableAt.differentiableWithinAt
  refine eqOn_of_dunklFun_eq (z := 0) hk isOpen_univ (convex_univ.starConvex (Set.mem_univ _))
    (fun _ _ _ ↦ Set.mem_univ _) (hd p) (hd (C (constantCoeff p))) (fun i y _ ↦ ?_)
    (fun i y _ ↦ ?_) ?_ (Set.mem_univ x)
  · simp [dunklFun_eval, h]
  · simp only [dunklFun_eval, dunkl_C, map_zero, Pi.zero_apply, zero_mul]
  · simp [constantCoeff_eq]

/-- For `0 ≤ re k` a homogeneous polynomial of positive degree killed by all Dunkl operators is
zero. -/
theorem eq_zero_of_forall_dunkl_eq_zero (hk : 0 ≤ RCLike.re k) {p : MvPolynomial ι 𝕜}
    (hp : p.IsHomogeneous m) (hm : m ≠ 0) (h : ∀ i, dunkl k i p = 0) : p = 0 := by
  rw [(forall_dunkl_eq_zero_iff hk).1 h, constantCoeff_eq,
    hp.coeff_eq_zero (by simpa using hm.symm), C_0]

/-- **Nondegeneracy of the Dunkl pairing in a fixed degree**, for `0 ≤ re k`. -/
theorem eq_zero_of_forall_dunklPairing_eq_zero (hk : 0 ≤ RCLike.re k) {p : MvPolynomial ι 𝕜}
    (hp : p.IsHomogeneous m) (h : ∀ q : MvPolynomial ι 𝕜, q.IsHomogeneous m →
      dunklPairing k p q = 0) : p = 0 := by
  induction m generalizing p with
  | zero =>
    have h1 := h 1 (isHomogeneous_one ι 𝕜)
    rw [dunklPairing_one_right] at h1
    rw [hp.eq_C_constantCoeff, h1, C_0]
  | succ m ih =>
    refine eq_zero_of_forall_dunkl_eq_zero hk hp m.succ_ne_zero fun i ↦ ?_
    refine ih (dunkl_isHomogeneous k i hp) fun q hq ↦ ?_
    rw [← dunklPairing_X_mul_right]
    exact h _ (by simpa [add_comm] using (isHomogeneous_X 𝕜 i).mul hq)

/-- Every linear functional on the homogeneous polynomials of degree `m` is represented by the
Dunkl pairing with a homogeneous polynomial of degree `m`, for `0 ≤ re k`. -/
theorem exists_dunklPairing_eq (hk : 0 ≤ RCLike.re k)
    (φ : Module.Dual 𝕜 (homogeneousSubmodule ι 𝕜 m)) :
    ∃ p : MvPolynomial ι 𝕜, p.IsHomogeneous m ∧
      ∀ q (hq : q.IsHomogeneous m), dunklPairing k p q = φ ⟨q, hq⟩ := by
  let B : LinearMap.BilinForm 𝕜 (homogeneousSubmodule ι 𝕜 m) := (dunklPairing k).restrict _
  have hBapply (p q : homogeneousSubmodule ι 𝕜 m) :
      B p q = dunklPairing k (p : MvPolynomial ι 𝕜) q := by
    simp only [B, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
  have hB : B.Nondegenerate := .ofSeparatingLeft fun p hp ↦ Subtype.ext <|
    eq_zero_of_forall_dunklPairing_eq_zero hk ((mem_homogeneousSubmodule m _).1 p.property)
      fun q hq ↦ by rw [← hBapply p ⟨q, hq⟩, hp]
  refine ⟨(B.toDual hB).symm φ, (mem_homogeneousSubmodule m _).1 ((B.toDual hB).symm φ).property,
    fun q hq ↦ ?_⟩
  rw [← hBapply _ ⟨q, hq⟩, LinearMap.BilinForm.apply_toDual_symm_apply]

open Classical in
/-- The part of degree `m` of the type-A Dunkl kernel, as a polynomial in the second argument: the
homogeneous polynomial `Kₘ(z, ·)` with `[Kₘ(z, ·), q]ₖ = q(z)` for every homogeneous `q` of
degree `m`. It exists for `0 ≤ re k`; if there is no such polynomial the value is `0`. -/
noncomputable def dunklKernelPart (k : 𝕜) (m : ℕ) (z : ι → 𝕜) : MvPolynomial ι 𝕜 :=
  if h : ∃ p : MvPolynomial ι 𝕜, p.IsHomogeneous m ∧
    ∀ q : MvPolynomial ι 𝕜, q.IsHomogeneous m → dunklPairing k p q = eval z q
  then h.choose else 0

/-- The part of degree `m` of the Dunkl kernel is homogeneous of degree `m`. -/
theorem isHomogeneous_dunklKernelPart (k : 𝕜) (m : ℕ) (z : ι → 𝕜) :
    (dunklKernelPart k m z).IsHomogeneous m := by
  rw [dunklKernelPart]
  split_ifs with h
  · exact h.choose_spec.1
  · exact isHomogeneous_zero ι 𝕜 m

/-- **The reproducing property**: pairing with `Kₘ(z, ·)` evaluates a homogeneous polynomial of
degree `m` at `z`. -/
theorem dunklPairing_dunklKernelPart (hk : 0 ≤ RCLike.re k) (z : ι → 𝕜) {q : MvPolynomial ι 𝕜}
    (hq : q.IsHomogeneous m) : dunklPairing k (dunklKernelPart k m z) q = eval z q := by
  have h : ∃ p : MvPolynomial ι 𝕜, p.IsHomogeneous m ∧
      ∀ q : MvPolynomial ι 𝕜, q.IsHomogeneous m → dunklPairing k p q = eval z q := by
    simpa [aeval_eq_eval] using
      exists_dunklPairing_eq hk ((aeval z).toLinearMap ∘ₗ (homogeneousSubmodule ι 𝕜 m).subtype)
  rw [dunklKernelPart, dite_eq_left h]
  exact h.choose_spec.2 q hq

/-- The reproducing property characterizes `Kₘ(z, ·)` among the homogeneous polynomials of
degree `m`. -/
theorem eq_dunklKernelPart (hk : 0 ≤ RCLike.re k) {z : ι → 𝕜} {p : MvPolynomial ι 𝕜}
    (hp : p.IsHomogeneous m)
    (h : ∀ q : MvPolynomial ι 𝕜, q.IsHomogeneous m → dunklPairing k p q = eval z q) :
    p = dunklKernelPart k m z :=
  sub_eq_zero.1 <| eq_zero_of_forall_dunklPairing_eq_zero hk
    (hp.sub (isHomogeneous_dunklKernelPart k m z)) fun q hq ↦ by
      rw [map_sub, LinearMap.sub_apply, h q hq, dunklPairing_dunklKernelPart hk z hq, sub_self]

/-- The part of degree zero of the Dunkl kernel is `1`, for every multiplicity `k`: in degree zero
the Dunkl pairing is the product of the constant terms. -/
@[simp]
theorem dunklKernelPart_degree_zero (k : 𝕜) (z : ι → 𝕜) : dunklKernelPart k 0 z = 1 := by
  have h : ∃ p : MvPolynomial ι 𝕜, p.IsHomogeneous 0 ∧
      ∀ q : MvPolynomial ι 𝕜, q.IsHomogeneous 0 → dunklPairing k p q = eval z q :=
    ⟨1, isHomogeneous_one ι 𝕜, fun q hq ↦ by rw [hq.eq_C_constantCoeff]; simp⟩
  rw [dunklKernelPart, dite_eq_left h]
  have h1 := h.choose_spec.2 1 (isHomogeneous_one ι 𝕜)
  rw [dunklPairing_one_right, map_one] at h1
  rw [h.choose_spec.1.eq_C_constantCoeff, h1, C_1]

/-- **The Dunkl equations** for the homogeneous parts: `Dᵢ Kₘ₊₁(z, ·) = zᵢ Kₘ(z, ·)`. -/
@[simp]
theorem dunkl_dunklKernelPart_succ (hk : 0 ≤ RCLike.re k) (i : ι) (m : ℕ) (z : ι → 𝕜) :
    dunkl k i (dunklKernelPart k (m + 1) z) = z i • dunklKernelPart k m z := by
  refine sub_eq_zero.1 <| eq_zero_of_forall_dunklPairing_eq_zero hk
    ((dunkl_isHomogeneous k i (isHomogeneous_dunklKernelPart k (m + 1) z)).sub
      (by simpa only [smul_eq_C_mul, Nat.add_sub_cancel] using
        (isHomogeneous_dunklKernelPart k m z).C_mul (z i)))
    fun q hq ↦ ?_
  rw [Nat.add_sub_cancel] at hq
  have hX : (X i * q).IsHomogeneous (m + 1) := by
    simpa [add_comm] using (isHomogeneous_X 𝕜 i).mul hq
  rw [map_sub, LinearMap.sub_apply, ← dunklPairing_X_mul_right,
    dunklPairing_dunklKernelPart hk z hX, map_smul, LinearMap.smul_apply,
    dunklPairing_dunklKernelPart hk z hq]
  simp

/-- At multiplicity zero the homogeneous parts are those of the exponential:
`Kₘ(z, ·) = ⟨z, ·⟩ᵐ / m!`. -/
@[simp]
theorem dunklKernelPart_zero (m : ℕ) (z : ι → 𝕜) :
    dunklKernelPart (0 : 𝕜) m z = C (m.factorial : 𝕜)⁻¹ * (∑ i, C (z i) * X i) ^ m := by
  have hk : 0 ≤ RCLike.re (0 : 𝕜) := by simp
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : (C ((m + 1).factorial : 𝕜)⁻¹ * (∑ i, C (z i) * X i) ^ (m + 1) :
        MvPolynomial ι 𝕜).IsHomogeneous (m + 1) := by
      simpa only [smul_eq_C_mul] using ((mem_homogeneousSubmodule _ _).1
        (sum_smul_X_pow_mem_homogeneousSubmodule z (m + 1))).C_mul ((m + 1).factorial : 𝕜)⁻¹
    refine sub_eq_zero.1 <| eq_zero_of_forall_dunkl_eq_zero hk
      ((isHomogeneous_dunklKernelPart 0 (m + 1) z).sub hp) m.succ_ne_zero fun i ↦ ?_
    have hd : pderiv i (∑ j, C (z j) * X j : MvPolynomial ι 𝕜) = C (z i) := by
      simp [pderiv_X, Pi.single_apply]
    have hm : (C ((m + 1).factorial : 𝕜)⁻¹ * (m + 1 : MvPolynomial ι 𝕜)) =
        C (m.factorial : 𝕜)⁻¹ := by
      rw [← C_1, ← map_natCast C, ← C_add, ← C_mul, Nat.factorial_succ]
      congr 1
      push_cast
      field_simp
    rw [map_sub, dunkl_dunklKernelPart_succ hk, ih, dunkl_zero, Derivation.coeFn_coe, pderiv_C_mul,
      pderiv_pow, hd, ← hm, smul_eq_C_mul, Nat.add_sub_cancel]
    push_cast
    ring

/-- **Homogeneity in the spectral parameter**: `Kₘ(c z, ·) = cᵐ Kₘ(z, ·)`. -/
theorem dunklKernelPart_smul (hk : 0 ≤ RCLike.re k) (m : ℕ) (c : 𝕜) (z : ι → 𝕜) :
    dunklKernelPart k m (c • z) = c ^ m • dunklKernelPart k m z :=
  (eq_dunklKernelPart hk
    (by simpa only [smul_eq_C_mul] using (isHomogeneous_dunklKernelPart k m z).C_mul (c ^ m))
    fun q hq ↦ by
      rw [map_smul, LinearMap.smul_apply, dunklPairing_dunklKernelPart hk z hq, hq.eval_smul,
        smul_eq_mul]).symm

/-- **Equivariance**: renaming the variables of `Kₘ(z ∘ e, ·)` along a bijection `e`, for instance a
permutation of the variables, gives `Kₘ(z, ·)`. -/
@[simp]
theorem rename_dunklKernelPart_comp {τ : Type*} [Fintype τ] [DecidableEq τ]
    (hk : 0 ≤ RCLike.re k) (m : ℕ) (e : ι ≃ τ) (z : τ → 𝕜) :
    rename e (dunklKernelPart k m (z ∘ e)) = dunklKernelPart k m z :=
  eq_dunklKernelPart hk (isHomogeneous_dunklKernelPart k m (z ∘ e)).rename_isHomogeneous
    fun q hq ↦ by
      rw [dunklPairing_rename_left, dunklPairing_dunklKernelPart hk _ hq.rename_isHomogeneous,
        eval_rename, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- **Symmetry**: `Kₘ(z, x) = Kₘ(x, z)`. -/
theorem eval_dunklKernelPart_comm (hk : 0 ≤ RCLike.re k) (m : ℕ) (z x : ι → 𝕜) :
    eval x (dunklKernelPart k m z) = eval z (dunklKernelPart k m x) := by
  rw [← dunklPairing_dunklKernelPart hk x (isHomogeneous_dunklKernelPart k m z),
    ← dunklPairing_dunklKernelPart hk z (isHomogeneous_dunklKernelPart k m x), dunklPairing_comm]

/-- **Invariance**: `Kₘ(z ∘ e, x ∘ e) = Kₘ(z, x)` for every bijection `e` of the index types, for
instance a permutation of the variables. -/
@[simp]
theorem eval_comp_dunklKernelPart_comp {τ : Type*} [Fintype τ] [DecidableEq τ]
    (hk : 0 ≤ RCLike.re k) (m : ℕ) (e : ι ≃ τ) (z x : τ → 𝕜) :
    eval (x ∘ e) (dunklKernelPart k m (z ∘ e)) = eval x (dunklKernelPart k m z) := by
  rw [← eval_rename, rename_dunklKernelPart_comp hk]

/-- The Euler identity for `Kₘ₊₁(z, ·)` at the permutations of `x`: the Dunkl equations express the
polynomial by `Kₘ(z, ·)` and the reflection terms. -/
private theorem two_mul_eval_dunklKernelPart_succ (hk : 0 ≤ RCLike.re k) (m : ℕ) (z x : ι → 𝕜)
    (σ : Perm ι) :
    2 * (((m + 1 : ℝ) : 𝕜) * eval (x ∘ σ) (dunklKernelPart k (m + 1) z)) =
      2 * ((∑ i, z i * x (σ i)) * eval (x ∘ σ) (dunklKernelPart k m z)) -
        k * ∑ i, ∑ j, (eval (x ∘ σ) (dunklKernelPart k (m + 1) z) -
          eval (x ∘ (σ * swap i j : Perm ι)) (dunklKernelPart k (m + 1) z)) := by
  have h1 := two_mul_fderiv_comp_perm_self (k := k) (z := z) (x := x) (σ := σ)
    (f := fun y ↦ eval y (dunklKernelPart k (m + 1) z)) (c := eval (x ∘ σ) (dunklKernelPart k m z))
    fun i ↦ by rw [dunklFun_eval, dunkl_dunklKernelPart_succ hk, smul_eval]
  have h2 : fderiv 𝕜 (fun y ↦ eval y (dunklKernelPart k (m + 1) z)) (x ∘ σ) (x ∘ σ) =
      (m + 1) * eval (x ∘ σ) (dunklKernelPart k (m + 1) z) := by
    have := congrArg (eval (x ∘ σ)) (isHomogeneous_dunklKernelPart k (m + 1) z).sum_X_mul_pderiv
    rw [(hasFDerivAt_eval _ _).fderiv]
    simpa [mul_comm] using this
  simpa only [h2, RCLike.ofReal_add, RCLike.ofReal_natCast, RCLike.ofReal_one] using h1

/-- The orbit sums of the squares of consecutive homogeneous parts: one step of the factorial
bound. -/
private theorem mul_sqrt_sum_eval_dunklKernelPart_succ_le (hk : 0 ≤ RCLike.re k) (m : ℕ)
    {z x : ι → 𝕜} {M : ℝ} (hM : ∀ σ : Perm ι, ‖∑ i, z i * x (σ i)‖ ≤ M) :
    (m + 1) * √(∑ σ : Perm ι, ‖eval (x ∘ σ) (dunklKernelPart k (m + 1) z)‖ ^ 2) ≤
      M * √(∑ σ : Perm ι, ‖eval (x ∘ σ) (dunklKernelPart k m z)‖ ^ 2) := by
  set u : Perm ι → 𝕜 := fun σ ↦ eval (x ∘ σ) (dunklKernelPart k (m + 1) z)
  set v : Perm ι → 𝕜 := fun σ ↦ eval (x ∘ σ) (dunklKernelPart k m z)
  have hle : ∑ σ, RCLike.re (conj (u σ) * (((m + 1 : ℝ) : 𝕜) * u σ)) ≤
      ∑ σ, RCLike.re (conj (u σ) * ((∑ i, z i * x (σ i)) * v σ)) :=
    sum_re_conj_mul_le hk fun σ ↦ two_mul_eval_dunklKernelPart_succ hk m z x σ
  have hb (σ : Perm ι) : RCLike.re (conj (u σ) * ((∑ i, z i * x (σ i)) * v σ)) ≤
      M * (‖u σ‖ * ‖v σ‖) := by
    refine (RCLike.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    nlinarith [mul_le_mul_of_nonneg_right (hM σ) (by positivity : 0 ≤ ‖u σ‖ * ‖v σ‖)]
  have hu2 (σ : Perm ι) :
      RCLike.re (conj (u σ) * (((m + 1 : ℝ) : 𝕜) * u σ)) = (m + 1) * ‖u σ‖ ^ 2 := by
    rw [mul_left_comm, RCLike.re_ofReal_mul, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  simp only [hu2] at hle
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have h1 := hle.trans (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hb σ)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun σ ↦ ‖u σ‖) fun σ ↦ ‖v σ‖) hM0)
  rcases (Real.sqrt_nonneg (∑ σ, ‖u σ‖ ^ 2)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    linarith

/-- **The factorial bound**: if `M` bounds the pairings `∑ᵢ zᵢ x_{σ i}` of `z` with the permutations
of `x`, then `|Kₘ(z, x)| ≤ √n! Mᵐ / m!`, where `n` is the number of variables. -/
theorem norm_eval_dunklKernelPart_le (hk : 0 ≤ RCLike.re k) (m : ℕ) {z x : ι → 𝕜} {M : ℝ}
    (hM : ∀ σ : Perm ι, ‖∑ i, z i * x (σ i)‖ ≤ M) :
    ‖eval x (dunklKernelPart k m z)‖ ≤ √(Fintype.card ι).factorial * (M ^ m / m.factorial) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hsum (m : ℕ) : √(∑ σ : Perm ι, ‖eval (x ∘ σ) (dunklKernelPart k m z)‖ ^ 2) ≤
      √(Fintype.card ι).factorial * (M ^ m / m.factorial) := by
    induction m with
    | zero => simp [Fintype.card_perm]
    | succ m ih =>
      have h := (mul_sqrt_sum_eval_dunklKernelPart_succ_le hk m hM).trans
        (mul_le_mul_of_nonneg_left ih hM0)
      rw [← le_div_iff₀' (by positivity)] at h
      refine h.trans_eq ?_
      rw [Nat.factorial_succ, pow_succ']
      push_cast
      field_simp
  refine le_trans (Real.le_sqrt_of_sq_le ?_) (hsum m)
  simpa using Finset.single_le_sum
    (f := fun σ : Perm ι ↦ ‖eval (x ∘ σ) (dunklKernelPart k m z)‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ 1)

/-- The homogeneous parts of the Dunkl kernel are jointly analytic in both arguments: they are
polynomials in the coordinates of `z` and `x`. -/
theorem analyticOnNhd_eval_dunklKernelPart (hk : 0 ≤ RCLike.re k) (m : ℕ) :
    AnalyticOnNhd 𝕜 (fun p : (ι → 𝕜) × (ι → 𝕜) ↦ eval p.2 (dunklKernelPart k m p.1))
      Set.univ := by
  let b := Module.finBasis 𝕜 (homogeneousSubmodule ι 𝕜 m)
  choose e he hpair using fun a ↦ exists_dunklPairing_eq hk (b.coord a)
  -- Expanding the evaluation at `z` in the basis `b` separates the two arguments.
  have hK (z : ι → 𝕜) :
      dunklKernelPart k m z = ∑ a, eval z (b a : MvPolynomial ι 𝕜) • e a := by
    refine (eq_dunklKernelPart hk (IsHomogeneous.sum _ _ _ fun a _ ↦ by
      simpa only [smul_eq_C_mul] using (he a).C_mul _) fun q hq ↦ ?_).symm
    have hq' := congrArg (fun r : homogeneousSubmodule ι 𝕜 m ↦ eval z (r : MvPolynomial ι 𝕜))
      (b.sum_repr ⟨q, hq⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, smul_eval] at hq'
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hpair _ q hq,
      Module.Basis.coord_apply, smul_eq_mul, ← hq']
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  simp only [hK, map_sum, smul_eval]
  refine Finset.univ.analyticOnNhd_fun_sum fun a _ ↦ AnalyticOnNhd.mul ?_ ?_
  · exact (AnalyticOnNhd.eval_mvPolynomial (b a : MvPolynomial ι 𝕜)).fun_comp analyticOnNhd_fst
      (Set.mapsTo_univ _ _)
  · exact (AnalyticOnNhd.eval_mvPolynomial (e a)).fun_comp analyticOnNhd_snd (Set.mapsTo_univ _ _)

end TauCeti
